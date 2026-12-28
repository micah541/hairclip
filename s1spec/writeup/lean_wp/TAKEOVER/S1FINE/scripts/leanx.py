"""leanx: a small translator from Lean definition text to Python callables (INDEP_CHECK).

Reads `def`s (real-valued closed formulas) straight from the .lean files; nothing is retyped by hand.
Supported: + - * / ^, unary -, numerals, |x|, x⁻¹, √, application, field access, ![..] i, if/match on literals,
fun, let, max/min, Real.sqrt/exp/log/rpow, `where` records, anonymous constructors, deriv (through number class AD).
Names are resolved through namespaces/open lists like Lean does (current namespace prefixes, then opens, then root).
Auto-bound `variable`s are added as leading parameters exactly when the body mentions them (Lean's rule).
"""
import re, sys, os
from fractions import Fraction as Fr
USED=set()
ROOT='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'

def strip_comments(s):
    out=[];d=0;i=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2
        elif s.startswith('-/',i) and d: d-=1;i+=2
        elif d:
            if s[i]=='\n': out.append('\n')
            i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i); i=j if j>=0 else n
        else: out.append(s[i]);i+=1
    return ''.join(out)

KW=('theorem','lemma','def','structure','abbrev','instance','example','end','namespace','section','variable','open','#',
    'set_option','inductive','include','omit','import','noncomputable section','attribute','local','universe','class')
HEAD=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|irreducible_def|local|scoped)\s+)*(theorem|lemma|def|structure|abbrev|instance|example|end|namespace|section|variable|open|#|set_option|inductive|include|omit|import|attribute|universe|class|notation|macro)\b|^#')

TOK=re.compile(r"""\s*(?:
 (?P<num>\d+(?:\.\d+)?(?:[eE][-+]?\d+)?(?![A-Za-z_]))|
 (?P<id>[A-Za-z_α-ωΑ-Ωϑℝℕℚℂ₀-₉ℓξ∞][A-Za-z0-9_'α-ωΑ-Ωϑ₀-₉!?ₐ-ₜ]*(?:\.[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'α-ωΑ-Ωϑ₀-₉]*|\.\d+)*)|
 (?P<op>⁻¹|:=|=>|∑|∈|≤|≥|∫|∘|∂|↑|√|!\[|\.\.|<=|[-+*/^()|,\[\]{}⟨⟩:=<>;∧∨¬·•.@&→])
)""",re.X)

class T:
    __slots__=('k','v','bol','col')
    def __init__(s,k,v,bol,col): s.k=k;s.v=v;s.bol=bol;s.col=col
    def __repr__(s): return s.v

def tokenize(s):
    r=[];i=0
    while True:
        m=re.compile(r'\s*').match(s,i); ws=m.group(); i=m.end()
        if i>=len(s): break
        m=TOK.match(s,i)
        if not m: raise SyntaxError('tok '+repr(s[i:i+30]))
        ls=s.rfind('\n',0,i)+1
        bol=(not r) or ('\n' in ws)
        r.append(T(m.lastgroup,m.group(m.lastgroup),bol,i-ls)); i=m.end()
    return r

class P:
    def __init__(s,toks): s.t=toks;s.i=0;s.absd=0;s.arm=0;s.wherecol=None
    def pk(s,o=0): return s.t[s.i+o] if s.i+o<len(s.t) else T('eof','',True,-1)
    def nx(s): t=s.pk(); s.i+=1; return t
    def ex(s,v):
        t=s.nx()
        if t.v!=v: raise SyntaxError(f'expected {v} got {t.v} near {s.t[max(0,s.i-8):s.i+5]}')
    # term
    def term(s):
        t=s.pk()
        if t.v=='fun':
            s.nx(); a=[]
            while s.pk().v!='=>':
                x=s.nx()
                if x.v=='(':
                    while s.pk().v not in (':',')'): a.append(s.nx().v)
                    if s.pk().v==':': s.nx(); s.skip_type(')')
                    s.ex(')')
                elif x.v==':': s.skip_type('=>')
                else: a.append(x.v)
            s.ex('=>'); return ('fun',a,s.term())
        if t.v=='let':
            s.nx(); n=s.nx().v
            if s.pk().v==':': s.nx(); s.skip_type(':=')
            s.ex(':='); e=s.term_line()
            if s.pk().v==';': s.nx()
            return ('let',n,e,s.term())
        if t.v=='if':
            s.nx(); c=s.cond(); s.ex('then'); a=s.term(); s.ex('else'); b=s.term(); return ('if',c,a,b)
        if t.v=='match':
            s.nx(); xs=[s.term()]
            while s.pk().v==',': s.nx(); xs.append(s.term())
            s.ex('with'); return ('match',xs,s.arms())
        return s.add()
    def term_line(s):
        s.letstop=True
        r=s.term(); return r
    def fieldterm(s):
        # a field value inside {..}: stop before `name :=`
        j=s.i; d=0
        while j<len(s.t):
            v=s.t[j].v
            if v in ('(','[','{','⟨','!['): d+=1
            if v in (')',']','}','⟩'):
                if d==0: break
                d-=1
            if d==0 and (v==',' or (s.t[j].bol and j+1<len(s.t) and s.t[j+1].v==':=')): break
            j+=1
        q=P(s.t[s.i:j]); e=q.term(); assert q.pk().k=='eof'; s.i=j; return e
    def arms(s):
        arms=[]
        while s.pk().v=='|':
            s.nx(); pats=[s.pat()]
            while s.pk().v==',': s.nx(); pats.append(s.pat())
            s.ex('=>'); s.arm+=1; e=s.term(); s.arm-=1; arms.append((pats,e))
        return arms
    def pat(s):
        if s.pk().v=='(':
            s.nx(); p=s.pat(); s.ex(')'); return p
        t=s.nx()
        if t.k=='num': p=('plit',int(t.v))
        else:
            p=('pvar',t.v)
            if t.v.startswith('.'): p=('pcon',t.v)
        if s.pk().v=='+': s.nx(); p=('psucc',p,int(s.nx().v))
        elif s.pk().v not in ('=>',',',')'):
            args=[]
            while s.pk().v not in ('=>',',',')'): args.append(s.pat())
            p=('pcon',t.v,args)
        return p
    def skip_type(s,end):
        d=0
        while True:
            v=s.pk().v
            if d==0 and v==end: return
            if v in '([{⟨' and v: d+=1
            if v in ')]}⟩' and v: d-=1
            if s.pk().k=='eof': raise SyntaxError('type')
            s.nx()
    def cond(s):
        a=s.add(); c=s.cond1(a)
        while s.pk().v in ('∨','∧'):
            o=s.nx().v; a=s.add(); c=('bool',o,c,s.cond1(a))
        return c
    def cond1(s,a):
        if s.pk().v in ('≤','<','=','≥','>'):
            o=s.nx().v; b=s.add(); return ('cmp',o,a,b)
        return a
    def add(s):
        a=s.mul()
        while s.pk().v in('+','-'):
            o=s.nx().v; a=(o,a,s.mul())
        return a
    def mul(s):
        a=s.una()
        while s.pk().v in('*','/'):
            o=s.nx().v; a=(o,a,s.una())
        return a
    def una(s):
        if s.pk().v=='-': s.nx(); return ('neg',s.una_pow())
        if s.pk().v=='↑': s.nx(); return s.una()
        if s.pk().v=='∑':
            s.nx(); v=s.nx().v; s.ex('∈'); r=s.app(); s.ex(','); return ('sum',v,r,s.mul())
        return s.pow()
    def una_pow(s):
        if s.pk().v=='-': s.nx(); return ('neg',s.una_pow())
        return s.pow()
    def pow(s):
        a=s.app()
        if s.pk().v=='^':
            s.nx()
            b=('neg',s.pow()) if s.pk().v=='-' and s.nx() else s.pow()
            return ('^',a,b)
        return a
    def is_atom(s):
        t=s.pk()
        if t.k=='eof': return False
        if t.v in ('then','else','with','fun','let','if','match','from','by'): return t.v=='fun'
        if t.k in('num','id'):
            return True
        if t.v in('(','⟨','![','√','['): return True
        if t.v=='|':
            if s.absd>0: return False
            if s.arm>0 and t.bol: return False
            return True
        return False
    def app(s):
        f=s.atom(); args=[]
        line0=s.t[s.i-1]
        while s.is_atom():
            if getattr(s,'letstop',False) and s.pk().bol: break
            if s.pk().v=='fun': args.append(s.term()); break
            args.append(s.atom())
        if getattr(s,'letstop',False) and s.pk().bol: s.letstop=False
        return ('app',f,args) if args else f
    def atom(s):
        t=s.nx(); 
        if t.k=='num': e=('num',t.v)
        elif t.v=='(':
            sv=s.absd,s.arm; s.absd=0; s.arm=0
            if s.pk().v in('+','*','-') and s.pk(1).v==')': raise SyntaxError('section')
            e=s.term()
            if s.pk().v==':': s.nx(); s.skip_type(')')
            if s.pk().v==',':
                l=[e]
                while s.pk().v==',': s.nx(); l.append(s.term())
                e=('tuple',l)
            s.ex(')'); s.absd,s.arm=sv
        elif t.v=='![':
            sv=s.absd,s.arm; s.absd=0; s.arm=0
            l=[s.term()]
            while s.pk().v==',': s.nx(); l.append(s.term())
            s.ex(']'); e=('vec',l); s.absd,s.arm=sv
        elif t.v=='⟨':
            l=[s.term()]
            while s.pk().v==',': s.nx(); l.append(s.term())
            s.ex('⟩'); e=('anon',l)
        elif t.v=='[':
            l=[]
            while s.pk().v!=']':
                l.append(s.term())
                if s.pk().v==',': s.nx()
            s.ex(']'); e=('vec',l)
        elif t.v=='{':
            l=[];base=None
            if s.pk(1).v=='with': base=s.term(); s.ex('with')
            while s.pk().v!='}':
                n=s.nx().v; s.ex(':='); s.letstop=False; l.append((n,s.fieldterm()))
                if s.pk().v==',': s.nx()
            s.ex('}'); e=('recw',base,l)
        elif t.v=='∫':
            v=s.nx().v; s.ex('in'); a=s.app(); s.ex('..'); b=s.app(); s.ex(','); e=('int',v,a,b,s.add())
        elif t.v=='|':
            s.absd+=1; e=s.term(); s.ex('|'); s.absd-=1; e=('abs',e)
        elif t.v=='√': e=('sqrt',s.atom())
        elif t.v=='↑': e=s.atom()
        elif t.k=='id': e=('id',t.v)
        elif t.v=='-': return ('neg',s.atom())
        else: raise SyntaxError(f'atom {t.v} near {s.t[max(0,s.i-8):s.i+5]}')
        while True:
            if s.pk().v=='⁻¹': s.nx(); e=('inv',e)
            elif s.pk().k=='op' and s.pk().v=='.' and s.pk(1).v=='sum': s.nx(); s.nx(); e=('lsum',e)
            elif s.pk().k=='op' and s.pk().v=='.': break
            else: break
        return e

def ids(e,acc):
    if isinstance(e,tuple):
        if e and e[0]=='id': acc.add(e[1].split('.')[0]); return acc
        for x in e[1:] if e and isinstance(e[0],str) else e: ids(x,acc)
    elif isinstance(e,list):
        for x in e: ids(x,acc)
    return acc

class Def:
    __slots__=('name','params','body','ns','opens','file','kind','fields','text','fn')

class Lean:
    def __init__(L): L.d={}; L.structs={}; L.files=[]
    def load(L,*files):
        for f in files: L.load1(f)
        return L
    def load1(L,f):
        if f in L.files: return
        L.files.append(f)
        USED.add(ROOT+f); s=strip_comments(open(ROOT+f,encoding='utf-8').read())
        lines=s.split('\n'); blocks=[];cur=[]
        for ln in lines:
            if HEAD.match(ln) or ln.startswith('noncomputable section'):
                if cur: blocks.append('\n'.join(cur))
                cur=[ln]
            else: cur.append(ln)
        blocks.append('\n'.join(cur))
        ns=[];sect=[];opens=[];vars_=[]
        for b in blocks:
            m=HEAD.match(b); 
            if not m:
                if b.startswith('noncomputable section'): sect.append(('s',None,len(vars_),len(opens)))
                continue
            k=m.group(1); rest=b[m.end():].strip() if k else ''
            if k=='namespace': sect.append(('n',rest.split()[0],len(vars_),len(opens))); ns.append(rest.split()[0])
            elif k=='section': sect.append(('s',rest.split()[0] if rest else None,len(vars_),len(opens)))
            elif k=='end':
                if not sect: continue
                a=sect.pop(); 
                if a[0]=='n': ns.pop()
                vars_=vars_[:a[2]]; opens=opens[:a[3]]
            elif k=='open':
                opens=opens+[x for x in re.sub(r'\bscoped\b','',rest).split() if x not in('in',)]
            elif k=='variable': vars_=vars_+L.binders(rest)
            elif k in('def','abbrev'):
                try: L.adddef(rest,ns,opens,vars_,f)
                except SyntaxError as e:
                    nm=rest.split()[0]; L.d['.'.join(ns+[nm])]=('ERR',str(e),f)
            elif k=='structure':
                nm=rest.split()[0]; body=rest.split('where',1)[1] if 'where' in rest else ''
                fl=[]
                ext=re.search(r'extends\s+([^\n]*?)(?:where|:|$)',rest.split('where')[0]) if 'extends' in rest else None
                if ext:
                    for e in ext.group(1).split(','):
                        e=e.strip()
                        for q in L.cands(e,'.'.join(ns),opens):
                            if q in L.structs: fl+=L.structs[q][0]; break
                for m2 in re.finditer(r'^\s+([A-Za-z_][\w\'₀-₉α-ωΑ-Ω ]*?)\s*:',body,re.M):
                    fl+=m2.group(1).split()
                L.structs['.'.join(ns+[nm])]=(fl,rest,f)
    def binders(L,s):
        r=[]
        for m in re.finditer(r'[\(\{]([^:(){}]+):([^(){}]*(?:\([^()]*\)[^(){}]*)*)[\)\}]',s):
            for n in m.group(1).split(): r.append((n,m.group(2).strip()))
        return r
    def adddef(L,rest,ns,opens,vars_,f):
        # header up to := or where or first '|' arm at BOL, at depth 0
        i=0;d=0;n=len(rest);mode=None
        while i<n:
            c=rest[i]
            if c in'([{⟨':d+=1
            elif c in')]}⟩':d-=1
            elif d==0:
                if rest.startswith(':=',i): mode=':=';break
                if re.match(r'where\b',rest[i:]) and rest[i-1] in' \n': mode='where';break
                if c=='|' and re.search(r'\n\s*$',rest[:i]): mode='arms';break
            i+=1
        if mode is None: raise SyntaxError('no body')
        hd=rest[:i]; body=re.sub(r'\n@\[[^\]]*\]\s*$','',rest)[i+(2 if mode==':=' else 5 if mode=='where' else 0):]
        nm=re.match(r'\S+',hd).group(); hb=hd[len(nm):]
        # binders until ':' depth0
        j=0;d=0
        while j<len(hb):
            c=hb[j]
            if c in'([{⟨':d+=1
            elif c in')]}⟩':d-=1
            elif c==':' and d==0: break
            j+=1
        typ=hb[j+1:].strip()
        pr=[p[0] for p in L.binders(hb[:j])]
        D=Def(); D.name='.'.join(ns+[nm]); D.ns='.'.join(ns); D.opens=list(opens); D.file=f; D.kind=mode; D.fields=None; D.fn=None
        if re.search(r'\bProp\b\s*$',typ): D.text=body; D.kind='Prop'; D.params=pr; D.body=None; L.d[D.name]=D; return
        D.text=None
        if mode=='where':
            fl=[];parts=re.split(r'^\s+([A-Za-z_][\w\'₀-₉α-ωΑ-Ω]*)\s*(?=:=)',body,flags=re.M)
            for a,b in zip(parts[1::2],parts[2::2]):
                p=P(tokenize(b[2:])); e=p.term()
                if p.pk().k!='eof': raise SyntaxError('trail '+str(p.t[p.i:p.i+5]))
                fl.append((a,e))
            D.body=('record',fl,typ)
        elif mode=='arms':
            p=P(tokenize(body)); ar=p.arms()
            if p.pk().k!='eof': raise SyntaxError('trail '+str(p.t[p.i:p.i+5]))
            k=len(ar[0][0]); xs=[f'_m{q}' for q in range(k)]; pr=pr+xs
            D.body=('match',[('id',x) for x in xs],ar)
        else:
            p=P(tokenize(body)); D.body=p.term()
            if p.pk().k!='eof': raise SyntaxError('trail '+str(p.t[p.i:p.i+6]))
            if D.body[0]=='anon': D.body=('record_anon',D.body[1],typ)
        used=ids(D.body,set())
        auto=[v[0] for v in vars_ if v[0] in used and v[0] not in pr]
        D.params=auto+pr; L.d[D.name]=D
    def cands(L,n,ns,opens):
        r=[];p=ns.split('.') if ns else []
        for i in range(len(p),-1,-1): r.append('.'.join(p[:i]+[n]))
        for o in opens:
            for i in range(len(p),-1,-1): r.append('.'.join(p[:i]+[o,n]))
        return r
    def resolve(L,n,ns,opens):
        for c in L.cands(n,ns,opens):
            if c in L.d: return c
        return None
    def struct_fields(L,typ,ns,opens):
        for c in L.cands(typ.split()[0],ns,opens):
            if c in L.structs: return L.structs[c][0]
        return None

class Rec:
    def __init__(s,**k): s.__dict__.update(k)
    def __repr__(s): return 'Rec('+','.join(f'{k}={v}' for k,v in s.__dict__.items())+')'

def pw(x,n):
    """x^n by repeated multiplication (python-flint's arb**int returns nan for balls containing 0)"""
    if n==0: return 1
    r=None; b=x
    while n:
        if n&1: r=b if r is None else r*b
        n>>=1
        if n: b=b*b
    return r

def apply_(v,a):
    a=list(a)
    while a:
        if isinstance(v,(list,tuple)): v=v[a.pop(0)]
        else: v=v(*a); a=[]
    return v

class Ev:
    """evaluator. num: Fraction->number class value; prims: dict name->callable overriding definitions."""
    def __init__(E,L,num,prims,sqrt,mx,mn,ab,le=None,powf=None):
        E.L=L;E.num=num;E.pr=prims;E.sqrt=sqrt;E.mx=mx;E.mn=mn;E.ab=ab;E.le=le;E.cache={};E.powf=powf
        E.numc={}
        E.pr=dict(E.pr); E.pr.setdefault('Real.sqrt',lambda x:E.sqrt(E.num(Fr(x)) if isinstance(x,int) else x)); E.pr.setdefault('max',mx); E.pr.setdefault('min',mn)
    def __getitem__(E,name): return E.get(name)
    def get(E,full):
        if full in E.cache: return E.cache[full]
        short=full.split('.')[-1]
        if full in E.pr: r=E.pr[full]
        else:
            D=E.L.d[full]
            if isinstance(D,tuple): raise SyntaxError(f'{full}: {D}')
            if not D.params: r=E.ev(D.body,{},D)
            else:
                def r(*a,D=D):
                    k=len(D.params)
                    if len(a)<k:
                        return lambda *b: r(*a,*b)
                    v=E.ev(D.body,dict(zip(D.params,a[:k])),D)
                    return apply_(v,a[k:])
                r.D=D
        E.cache[full]=r; return r
    def ident(E,n,env,D):
        parts=n.split('.')
        if parts[0] in env:
            v=env[parts[0]]
            for f in parts[1:]:
                if f.isdigit() and isinstance(v,tuple):
                    j=int(f)-1; v=v[j] if j==0 or len(v)==2 else tuple(v[1:]); continue      # right-nested pairs
                if f=='choose': v=(lambda n_:lambda k_:__import__('math').comb(n_,k_))(v); continue
                if f=='map' and isinstance(v,list): v=(lambda l:lambda g:[g(x) for x in l])(v); continue
                g=getattr(v,f,None)
                if g is None: raise NameError(f'field {n} in {D.name}')
                v=g
            return v
        for j in range(len(parts),0,-1):
            h='.'.join(parts[:j])
            v=None
            for c in E.L.cands(h,D.ns,D.opens):
                if c in E.pr: v=E.pr[c]; break
                if c in E.L.d: v=E.get(c); break
            if v is None and h in E.pr: v=E.pr[h]
            if v is not None:
                for f in parts[j:]:
                    v=v[int(f)-1] if f.isdigit() else getattr(v,f)
                return v
        raise NameError(f'{n} in {D.name}')
    def isint(E,x): return isinstance(x,int)
    def ev(E,e,env,D):
        k=e[0]
        if k=='num':
            s=e[1]
            if re.fullmatch(r'\d+',s): return int(s)
            r=E.numc.get(s)
            if r is None: r=E.numc[s]=E.num(Fr(s))
            return r
        if k=='id': return E.ident(e[1],env,D)
        if k=='+': return E.ev(e[1],env,D)+E.ev(e[2],env,D)
        if k=='-': return E.ev(e[1],env,D)-E.ev(e[2],env,D)
        if k=='*': return E.ev(e[1],env,D)*E.ev(e[2],env,D)
        if k=='/':
            a=E.ev(e[1],env,D);b=E.ev(e[2],env,D)
            if isinstance(a,(int,Fr)) and isinstance(b,(int,Fr)): return E.num(Fr(a)/Fr(b))
            return a/b
        if k=='lsum': return sum(E.ev(e[1],env,D),0)
        if k=='neg': return -E.ev(e[1],env,D)
        if k=='inv':
            a=E.ev(e[1],env,D); return E.num(Fr(1)/Fr(a)) if isinstance(a,(int,Fr)) else 1/a
        if k=='^':
            a=E.ev(e[1],env,D);b=E.ev(e[2],env,D)
            if isinstance(b,int):
                if isinstance(a,int): return a**b if b>=0 else E.num(Fr(a)**b)
                if type(a).__name__ in ('Po','Dg'): return a**b
                return pw(a,b) if b>=0 else 1/pw(a,-b)
            return E.powf(a,b)
        if k=='abs':
            a=E.ev(e[1],env,D); return abs(a) if isinstance(a,int) else E.ab(a)
        if k=='sqrt':
            a=E.ev(e[1],env,D); return E.sqrt(E.num(Fr(a)) if isinstance(a,int) else a)
        if k=='app':
            f=E.ev(e[1],env,D)
            a=[E.ev(x,env,D) for x in e[2]]
            return apply_(f,a)
        if k=='fun':
            ps=e[1]
            def g(*a):
                if len(a)<len(ps): return lambda *b: g(*a,*b)
                env2=dict(env); env2.update(zip(ps,a))
                r=E.ev(e[2],env2,D); return apply_(r,a[len(ps):])
            return g
        if k=='let':
            env2=dict(env); env2[e[1]]=E.ev(e[2],env,D); return E.ev(e[3],env2,D)
        if k=='vec': return [E.ev(x,env,D) for x in e[1]]
        if k=='tuple': return tuple(E.ev(x,env,D) for x in e[1])
        if k=='if':
            return E.ev(e[2],env,D) if E.cond(e[1],env,D) else E.ev(e[3],env,D)
        if k=='sum':
            n=E.ev(e[2],env,D); r=0
            for i in n:
                env2=dict(env); env2[e[1]]=i; r=r+E.ev(e[3],env2,D)
            return r
        if k=='match':
            xs=[E.ev(x,env,D) for x in e[1]]
            for pats,b in e[2]:
                env2=dict(env)
                if all(E.pm(p,x,env2) for p,x in zip(pats,xs)): return E.ev(b,env2,D)
            raise ValueError('match')
        if k=='record':
            return Rec(**{a:E.ev(b,env,D) for a,b in e[1]})
        if k=='record_anon':
            fl=E.L.struct_fields(e[2],D.ns,D.opens); assert fl and len(fl)==len(e[1]),(D.name,fl)
            return Rec(**{a:E.ev(b,env,D) for a,b in zip(fl,e[1])})
        if k=='recw':
            r=Rec(**(E.ev(e[1],env,D).__dict__ if e[1] else {})); r.__dict__.update({a:E.ev(b,env,D) for a,b in e[2]}); return r
        if k=='int': return E.integ(lambda x: E.ev(e[4],{**env,e[1]:x},D),E.ev(e[2],env,D),E.ev(e[3],env,D),(e,D))
        if k=='anon': return tuple(E.ev(x,env,D) for x in e[1])
        raise NotImplementedError(k)
    def pm(E,p,x,env):
        if p[0]=='plit': return x==p[1]
        if p[0]=='pvar':
            if p[1]!='_': env[p[1]]=x
            return True
        if p[0]=='psucc':
            if x<p[2]: return False
            return E.pm(p[1],x-p[2],env)
        raise NotImplementedError(p)
    def cond(E,c,env,D):
        if c[0]=='bool':
            a=E.cond(c[2],env,D);b=E.cond(c[3],env,D); return (a or b) if c[1]=='∨' else (a and b)
        assert c[0]=='cmp',c
        a=E.ev(c[2],env,D);b=E.ev(c[3],env,D)
        if isinstance(a,int) and isinstance(b,int):
            return {'≤':a<=b,'<':a<b,'=':a==b,'≥':a>=b,'>':a>b}[c[1]]
        return E.le(c[1],a,b)
