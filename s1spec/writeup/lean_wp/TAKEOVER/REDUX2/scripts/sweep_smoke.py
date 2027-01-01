"""Float smoke test of the premise fields: the literal Lean propositions (parsed from the .lean text) are evaluated at end points, breakpoints,
corner values and out-of-box-excluded extreme values of every bound variable.  NOT a certificate: finds false or junk-value clauses only.
Junk conventions of Lean/Mathlib: x/0=0, 0^-1=0, sqrt(neg)=0, log(0)=0; iteratedDeriv j of zeta, chi (C^3) is 0 at their joints for j>=4,
of psi3, h2 (C^4) at the slow breakpoints for j>=5.  usage: sweep_smoke.py [structure ...]"""
import sys,os,re,itertools,random,json,time
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/scripts')
import base; from chk import *; import chk,leanx; from leanx import P,tokenize
ctx.prec=160; random.seed(1)
FL='''Defs2Far.lean HandOff.lean DefsEnergy.lean EIS/ConstS.lean EIS/ConstT.lean EIS/Const.lean EIS/Defs.lean EIS/NumW.lean EIS/NumT.lean K6/EIStatement.lean K6/HairDefs.lean
K6/HairWeight.lean K6/CLinkDefs.lean GraphOpDefs.lean E02S/Defs.lean E02S/Const.lean E02S/Gard.lean E02S/NumE0T.lean E02S/E0TDefs.lean Flux3/Defs.lean Flux3/ShellNum.lean SA/Consts.lean SA/Defs.lean
ModM/FFields.lean SAD1/ChartTrue.lean TipRay/RampBoxDefs.lean TipRay/ChartNum.lean ModM/Const.lean CertRed/Structs.lean Glue/RegOpenField.lean Glue/TipRayCompare.lean Glue/GS2Boot.lean LemmaO/Defs.lean SAD1/Coef.lean
SAD1/Cutoff.lean SAD1/NumD1Basis.lean SAD1/NumD1Comps.lean SAD1/NumD1.lean SAD1/NumD1L2Basis.lean SAD1/NumD1L2Comps.lean SAD1/NumD1L2.lean LemmaU/NumUHairBasis.lean LemmaU/NumUHairComps.lean LemmaU/NumUHairSweeps.lean
LemmaU/NumUHair.lean LemmaU/Profile.lean LemmaU/Weight.lean LemmaU/LaunchDefs.lean LemmaU/QHDefs.lean LemmaU/QHLink.lean LemmaU/NumUOuter.lean LemmaU/QHOuter.lean LemmaU/QLinkOuter.lean'''.split()
L=leanx.Lean()
for f in FL:
    if os.path.exists(leanx.ROOT+f): L.load(f)
    else: print('missing',f)
for z in list(L.d):
    if isinstance(L.d[z],tuple) or z.split('.')[-1] in('zeta','dpsi','wW','rho','phi','dphi','cosTh','sinTh','psi2'): del L.d[z]
BRf=[float(Q(z)) if not isinstance(z,arb) else float(z) for z in base.BR]; X0f,X1f=float(xChi0),float(xChi1)
ZJ=[10.25,16.25,57.,60.]
def near(x,l): x=float(const(x) if not isinstance(x,(int,Fr)) else x); return any(abs(abs(x)-z)<1e-13 for z in l)
DEP=[0]
def Dd(f,j):
    def g(y):
        if DEP[0] and j==1 and not isinstance(y,arb_series) and getattr(f,'__code__',None) is not None and f.__code__.co_filename.endswith('leanx.py'):
            op=ctx.prec; ctx.prec=900                       # inner derivative in a variable on which the outer series does not depend
            try: h=arb(10)**-60; r=(f(y+h)-f(y-h))/(2*h)
            finally: ctx.prec=op
            if isinstance(r,arb_series) or r.rad()<1e-9: return r      # otherwise f contains the profile (balls): it does not depend on the outer variable
        DEP[0]+=1
        try: return Dd_(f,j)(y)
        finally: DEP[0]-=1
    return g
def Dd_(f,j):       # D_ that accepts functions which are constant in their argument
    def g(y):
        a=f(arb_series([y[0],1],y.prec+j) if isinstance(y,arb_series) else arb_series([Q(y) if isinstance(y,(int,Fr)) else y,1],j+1))
        if not isinstance(a,arb_series): return arb(0)
        n=y.prec if isinstance(y,arb_series) else 1; r=[a[i+j]*(math.factorial(i+j)//math.factorial(i)) if i+j<a.prec else arb(0) for i in range(n)]
        return arb_series(r,n) if isinstance(y,arb_series) else r[0]
    return g
def itd(j,f=None,x=None):
    if f is None: return lambda g,y=None: itd(j,g,y)
    def h(y):
        if j>=4 and f is zeta and near(y,ZJ) or j>=4 and f is chi and near(y,[X0f,X1f]) or j>=5 and f in(psi3,h2) and near(y,BRf): return arb(0)
        return f(y) if j==0 else Dd(f,j)(y)
    return h if x is None else h(x)
JUNK=[0]
E_=mkE(L,**{'iteratedDeriv':itd,'deriv':lambda f,x=None:itd(1,f,x),'Real.pi':arb.pi(),'Real.log':lambda x:(Q(x) if not isinstance(x,(arb,arb_series)) else x).log(),'Real.cos':lambda x:x.cos(),'Real.sin':lambda x:x.sin(),
   'Finset.Icc':lambda a,b:range(a,b+1),'Finset.range':range})
E_.pr['max']=lambda a,b:(lambda x,y:x if bool(x>y) else y)(*[Q(z) if isinstance(z,(int,Fr)) else const(z) for z in(a,b)])
def _tco(S_,X,X1,X2,x,U0,U1,U2,i,j):      # same expression as Lean's tco (the `if` inside an application is not parsed by leanx)
    f=E_.get('CWFlow.Hairclip.E02S.TcXat'); W=[1 if j==r else 0 for r in range(3)]; U=[U0,U1,U2]
    # midpoints of the profile, weight and base values: the difference quotient needs exact numbers
    Sm=leanx.Rec(**{n:(lambda F:(lambda y:_mid(F(y))))(getattr(Sx,n)) for n in 'kmpq'}); X,X1,X2,x=[_mid(z) for z in(X,X1,X2,x)]; U=[_mid(z) for z in U]
    def g(e): V=list(U); V[i]=V[i]+e; return f(Sm,X,X1,X2,x,*V,*W)
    h=arb(10)**-20; op=ctx.prec; ctx.prec=600
    try: return (g(h)-g(-h))/(2*h)
    finally: ctx.prec=op
E_.pr['CWFlow.Hairclip.E02S.tco']=_tco
E_.pr['CWFlow.Hairclip.E02S.deriv']=lambda f,x=None:itd(1,f,x)
def _mid(z): z=const(z) if isinstance(z,arb_series) else Q(z) if isinstance(z,(int,Fr)) else z; return arb(z.mid())
def _atB(nm):       # literal B0C / B1C at the midpoints of the profile and base values (the nested differences need exact arguments)
    H='CWFlow.Hairclip.'; F=E_.get(H+'Step3.EIS.'+nm) if H+'Step3.EIS.'+nm in L.d else E_.get(H+'EIS.'+nm); u=[z for z in L.d if z.endswith('.u0d')][0]
    def g(S,D,al,x,w0,w1):
        U=[_mid(E_.get(u)(D,al,x,j)) for j in range(6)]; A=[_mid(z(x)) for z in(S.k,S.m,S.p,S.q)]; op=ctx.prec; sv=E_.numc; E_.numc={}; ctx.prec=900
        try: return F(*A,U[0]+_mid(w0),U[1]+_mid(w1),*U[2:])
        finally: ctx.prec=op; E_.numc=sv
    return g
for z in list(L.d):
    if z.split('.')[-1] in('atB0','atB1'): E_.pr[z]=_atB(z.split('.')[-1][2:]+'C')
_ev=E_.ev
def ev(e,env,D):
    if e[0] in('/','inv'):
        b=_ev(e[2] if e[0]=='/' else e[1],env,D); z=const(b) if isinstance(b,arb_series) else b
        if (z==0) if isinstance(z,(int,Fr)) else bool(z==0): JUNK[0]+=1; return arb(0)
    return _ev(e,env,D)
E_.ev=ev
E_.le=lambda o,a,b:{'≤':float(const(a) if isinstance(a,arb_series) else a)<=float(const(b) if isinstance(b,arb_series) else b)+1e-15,'<':float(const(a) if isinstance(a,arb_series) else a)<float(const(b) if isinstance(b,arb_series) else b)}[o]
class NA(Exception): pass
def tk(s):
    r=tokenize(s.replace('∀','&').replace('∃','@').replace('∉','•'))
    for x in r: x.v={'&':'∀','@':'∃','•':'∉'}.get(x.v,x.v)
    return r
def _int(*a): raise NA('integral')
E_.integ=_int
def split(t,sep):
    o=[];d=0;c=[]
    ab=0
    for x in t:
        if x.v in('(','[','{','⟨','!['): d+=1
        if x.v in(')',']','}','⟩'): d-=1
        if d==0 and x.v==sep: o.append(c); c=[]
        else: c.append(x)
    return o+[c]
def term(t,env,D):
    p=P(list(t)); e=p.term()
    if p.pk().k!='eof': raise NA('trail '+' '.join(x.v for x in p.t[p.i:p.i+4]))
    return E_.ev(e,env,D)
NS=int(os.environ.get('NS','700'))
AL=[0,1e-7,1.25e-4,1.5e-4,2.5e-4,5e-4,1e-3]; WV=[0,1e-3,.0153,.01,.02,.5]
def fl(x): return float(const(x)) if isinstance(x,arb_series) else float(x)
def cands(v,lits):
    s=[Fr(0)]+[Fr(repr(z)) for z in (AL if v in('α','a') else WV)]+lits; r=[]
    for z in s:
        for w in (z,-z):
            if w not in r: r.append(w)
    return r+[Fr(10**6)]
def clauses(t,env,D,out,hyp,budget):
    """enumerate assignments; out collects (lhs,rhs,env,op)"""
    if not t: return
    if t[0].v=='(' :
        d=0
        for i,x in enumerate(t):
            if x.v in('(','⟨','!['): d+=1
            if x.v in(')','⟩',']'): d-=1
            if d==0: break
        if i==len(t)-1 and (t[1].v=='∀' or any(x.v in('≤','→','∧') for x in t)): return clauses(t[1:-1],env,D,out,hyp,budget)
    if t[0].v=='∀':
        d=0
        for i,x in enumerate(t):
            if x.v in('(','⟨','!['): d+=1
            if x.v in(')','⟩',']'): d-=1
            if d==0 and x.v==',': break
        h,rest=t[1:i],t[i+1:]; js=[j for j,x in enumerate(h) if x.v in('∈',':','≤')]; j=js[0]; vs=[x.v for x in h[:j] if x.v!='(']; dom=h[j+1:]
        if h[j].v=='≤': vals=list(range(0,E_.ev(P(list(dom)).term(),env,D)+1))
        elif h[j].v==':':
            ty=' '.join(x.v for x in dom)
            if ty.startswith('Fin'): vals=list(range(int(dom[1].v)))
            elif ty=='ℕ': vals=list(range(0,4))
            elif ty=='ℝ':
                lits=[]
                for a in rest:
                    if a.k=='num' and len(lits)<6 and ('.' in a.v or 'e' in a.v): lits.append(Fr(a.v))
                vals=[Q(z) for z in cands(vs[0],lits)]
                if vs[0] in('J',"J'",'mt'):      # box values themselves (just inside)
                    g=lambda n:E_.get([z for z in L.d if z.endswith('.'+n)][0]); f=1-arb(10)**-30
                    c1=lambda v:[-v*f,arb(0),v*f]; t=Q(g('FSL.t_c')) if any(z.endswith('FSL.t_c') for z in L.d) else Q(g('t_c'))
                    D3={'J':[1-t*f,arb(1),1+t*f],"J'":None,'mt':None}
                    if vs==['J',"J'"]: 
                        for a in D3['J']:
                            for b in c1(Q(g('c1F'))): clauses(rest,{**env,'J':a,"J'":b},D,out,hyp,budget)
                        return
                    vals=D3['J'] if vs==['J'] else c1(g('mTb')(Sx,env['x']))
            else: raise NA('type '+ty)
        else:
            if dom[0].v!='Icc' : raise NA('dom '+dom[0].v)
            p=P(list(dom)); e=p.term(); a,b=[E_.ev(z,env,D) for z in e[2][:2]]; a,b=Q(a) if not isinstance(a,arb) else a,Q(b) if not isinstance(b,arb) else b
            vals=[a,b]+[a+(b-a)*Q(Fr(i,9)) for i in range(1,9)]+[z for z in [Q(z) if not isinstance(z,arb) else z for z in base.BR+[Fr(z) for z in ZJ]]+[xChi0,xChi1,arb(26),arb(32),arb(28)] if bool(z>a) and bool(z<b)][:12]
            if len(vs)>1: raise NA('multi')
        combos=[vals]*len(vs); n=len(vals)**len(vs)
        it=itertools.product(*combos) if n<=NS else (tuple(random.choice(vals) for _ in vs) for _ in range(NS))
        for c in it: clauses(rest,{**env,**dict(zip(vs,c))},D,out,hyp,budget)
        return
    if t[0].v=='∃': raise NA('exists')
    s=split(t,'→')
    if len(s)>1:
        if not holds(s[0],env,D): return
        k=len(s[0])+1; return clauses(t[k:],env,D,out,hyp,budget)
    s=split(t,'∧')
    if len(s)>1:
        i=0
        for q in range(len(s)):
            seg=s[q]
            if seg and seg[0].v=='∀': seg=t[i:]; clauses(seg,env,D,out,hyp,budget); return
            clauses(seg,env,D,out,hyp,budget); i+=len(s[q])+1
        return
    if any(x.v=='∉' for x in t): out['n']=out.get('n',0)+1; return      # x not a breakpoint: tested as if true (values from one side)
    s=split(t,'≤')
    if len(s)==1:
        nm=t[0].v; c=L.resolve(nm,D.ns,D.opens)
        if c and L.d[c].kind=='Prop':
            Dn=L.d[c]; p=P(list(t)); p.nx(); a=[]
            while p.is_atom(): a.append(E_.ev(p.atom(),env,D))
            pr=Dn.params; 
            if len(pr)!=len(a): raise NA('args %s %s %d'%(c,pr,len(a)))
            return clauses(tk(Dn.text),{**dict(env0),**dict(zip(pr,a))},Dn,out,hyp,budget)
        raise NA('form '+' '.join(x.v for x in t[:5]))
    if any(x.v=='∫' for x in t): out['int']=out.get('int',0)+1; return
    vals=[]
    for q in s: vals.append(term(q,env,D))
    for a,b in zip(vals,vals[1:]):
        a,b=[const(z) if isinstance(z,arb_series) else Q(z) if isinstance(z,(int,Fr)) else z for z in(a,b)]; out['n']=out.get('n',0)+1
        if not a.is_finite() or not b.is_finite(): out['nan']=out.get('nan',0)+1; out.setdefault('nanat',{k:fl(v) for k,v in env.items() if isinstance(v,(int,arb,Fr))}); continue
        if a.rad()>1e-3*(abs(b).mid()+arb('1e-60')): out['wide']=out.get('wide',0)+1
        if bool(a>b): 
            out['BAD']=out.get('BAD',0)+1; out.setdefault('badat',(float(a),float(b),{k:fl(v) for k,v in env.items() if isinstance(v,(int,arb,Fr))}))
        r=float(a/b) if not bool(b==0) and b.is_finite() and not b.contains(0) else None
        if r is not None and r>out.get('ratio',-1e9): out['ratio']=r
def holds(t,env,D):
    o={}
    try: clauses(t,env,D,o,1,0)
    except NA:
        raise
    return not o.get('BAD') and not o.get('nan')
env0={'S':Sx,'D':Dx}
def body(full):
    fl_,rest,f=L.structs[full]; b=rest.split('where',1)[1]; b=re.split(r'\n(?=\S)',b)[0]
    return [(a,c) for a,c in re.findall(r'^  (\w+) :\s*(.*?)(?=^  \w+ :|\Z)',b,re.S|re.M)]
def DD(ns,opens=()):
    d=leanx.Def(); d.ns=ns; d.opens=['CWFlow.Hairclip.LemmaO','LemmaO','NumD1','Real','CWFlow.Hairclip','CWFlow.Hairclip.Step3','Step3','K6','EIS','GraphOp','E02S']+list(opens); d.name=ns; return d
def run(full,env={},skip=()):
    ns=full.rsplit('.',1)[0]; D=DD(ns); rows=[]; t0=time.time()
    if full in L.structs: fs=body(full)
    else: Dn=L.d[full]; fs=[('def',Dn.text)]; D=DD(Dn.ns,Dn.opens)
    for a,c in fs:
        if a in skip or os.environ.get('ONLY') and a not in os.environ['ONLY'].split(): continue
        if c.count('∫') and '∧' not in c: rows.append((full.split('.')[-1]+'.'+a,{'NA':'integral'})); continue
        global env0; env0={'S':Sx,'D':Dx,**env}; o={}; JUNK[0]=0
        try: clauses(tk(c),dict(env0),D,o,0,0)
        except NA as x: o['NA']=str(x)
        except Exception as x:
            if os.environ.get('TB'): raise
            o['ERR']=type(x).__name__+' '+str(x)[:120]
        o['junkdiv']=JUNK[0]; rows.append((full.split('.')[-1]+'.'+a,o)); print(rows[-1],flush=True)
    return rows
if __name__=='__main__':
    H='CWFlow.Hairclip.'; find=lambda n:[x for x in list(L.structs)+list(L.d) if x.split('.')[-1]==n][0]
    eiC=E_.get(H+'EIS.eiC'); e02C=E_.get(H+'E02S.e02C'); modC=E_.get(H+'ModM.modC')
    envs={'NumEIW':{'C':eiC},'NumEIT':{'C':eiC},'NumE0T':{'C':e02C},'NumGard':{'C':e02C},'NumModFFR':{'C':modC}}
    out={}
    for n in sys.argv[1:]:
        for a,o in run(find(n),envs.get(n,{})): out[a]=o
    p='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/REDUX2/out/sweep_smoke_'+'_'.join(sys.argv[1:])[:60]+'.json'; json.dump(out,open(p,'w'),indent=1,default=str,ensure_ascii=False)
