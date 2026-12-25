"""R4: Cell.E of S1LINK/scripts/chart.py (deviation power series) = the Lean chart expressions, exactly: for free Y, rY, rH, u, k_i, b_0, b_1 and the
replaced jets t2, t3, t4,   E_k(program) = Ek k (setB v t2 t3 t4) - Dat k s (b0,b1,t2,t3,t4),  k <= 4, and aux: v[1] = dEB22 v - 2 s.
The Lean side is read from the text of TipRay/CE.lean, Jets.lean, Split.lean (own reader of the pattern matching definitions).  arg run|neg"""
import sys,os,re,ast; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sym import *
neg=len(sys.argv)>1 and sys.argv[1]=='neg'
src=''
for f in ('TipRay/CE.lean','TipRay/Jets.lean','TipRay/Split.lean'): leanx.USED.add(leanx.ROOT+f); src+='\n'+leanx.strip_comments(open(leanx.ROOT+f,encoding='utf-8').read())
def block(n):
    m=re.search(r'^def (?:ChartSys\.)?'+re.escape(n)+r'\b(.*?)(?=^(?:theorem|def|section|end|variable|@\[|namespace|structure|inductive|lemma|/-|#)|\Z)',src,re.S|re.M); assert m,n; return m.group(1)
TK=re.compile(r"\s*([A-Za-z_][\w']*|\d+|:=|=>|->|→|\^|[-+*/().|:])")
def toks(s):
    r=[];i=0; s=s.rstrip()
    while i<len(s): m=TK.match(s,i); assert m,s[i:i+20]; r.append(m.group(1)); i=m.end()
    return r
# prefix terms: atoms, application by juxtaposition, `.C i` constructors, `x.d R`
def term(t,i):
    a=[]
    while i<len(t) and t[i]!=')':
        if t[i]=='(': x,i=term(t,i+1); assert t[i]==')'; i+=1
        elif t[i]=='.': x=('con',t[i+1]); i+=2
        elif t[i]=='-': x=('neg1',int(t[i+1])); i+=2
        elif t[i]=='+': x=('plus',int(t[i+1])); i+=2; a[-1]=('succ',a[-1],x[1]); continue
        else: x=int(t[i]) if t[i].isdigit() else ('id',t[i]); i+=1
        if i<len(t)-1 and t[i]=='.' and t[i+1]=='d': i+=2; y=a+[x]; assert len(y)==1; a=[('id','d')]; dr=y[0]; R_=t[i]; i+=1; return ('app',[('id','d'),('id',R_),dr]),i
        a.append(x)
    return (a[0] if len(a)==1 else ('app',a)),i
def clauses(n):
    b=block(n); 
    if '|' not in b: return [(None,term(toks(b.split(':=')[1]),0)[0])]
    o=[]
    for c in re.split(r'\n\s*\|',b)[1:]: l,r=c.split('=>'); o.append((toks(l),term(toks(r),0)[0]))
    return o
DEF={n:clauses(n) for n in ('alE','RB','N0E','NJ','PJ','RM','FXJ','RJ','ECE','neg','sub')}
class T:     # tree
    def __init__(s,k,*a): s.k=k;s.a=a
def atom(a): return T('atom',a)
def ev1(x,env):
    if isinstance(x,int): return x
    k=x[0]
    if k=='neg1': return -x[1]
    if k=='succ': return ev1(x[1],env)+x[2]
    if k=='con': return (x[1],)
    if k=='id':
        n=x[1]
        if n in env: return env[n]
        if n in ('atom','const','add','mul','d','neg','sub'): return FN[n]
        return call(n) if DEF[n][0][0] is None else (lambda *a:call(n,*a))
    f=x[1][0]; a=[ev1(z,env) for z in x[1][1:]]
    if f[0]=='con': return (f[1],)+tuple(a)
    return ev1(f,env)(*a)
def call(n,*a):
    for l,r in DEF[n]:
        if l is None: return ev1(r,{})
        if l[0].isdigit():
            if a[0]==int(l[0]): return ev1(r,{})
        elif l[0]=='_': return ev1(r,{})
        elif l[0]=='.':
            if a[0][0]==l[1]: return ev1(r,dict(zip(l[2:],a[0][1:])))
        else:
            assert l[1:]==['+','1']
            if a[0]>0: return ev1(r,{l[0]:a[0]-1})
    raise KeyError((n,a))
def d_(R,e):         # CE.d (CE.lean)
    if e.k=='atom': return R(e.a[0])
    if e.k=='const': return T('const',0)
    if e.k=='add': return T('add',d_(R,e.a[0]),d_(R,e.a[1]))
    return T('add',T('mul',d_(R,e.a[0]),e.a[1]),T('mul',e.a[0],d_(R,e.a[1])))
FN=dict(atom=atom,const=lambda c:T('const',c),add=lambda a,b:T('add',a,b),mul=lambda a,b:T('mul',a,b),d=d_,neg=lambda e:T('mul',T('const',-1),e),sub=lambda a,b:T('add',a,T('mul',T('const',-1),b)))
assert DEF['neg'] and block('neg').split(':=')[1].split()==['mul','(const','(-1))','e'] and block('sub').split(':=')[1].split()==['add','e','(neg','f)']
assert [l.strip() for l in block('d').split('\n') if '|' in l]==['| atom a => R a','| const _ => const 0','| add e f => add (d R e) (d R f)','| mul e f => add (mul (d R e) f) (mul e (d R f))']
def value(R,e,v): return v(e.a[0]) if e.k=='atom' else R.c(e.a[0]) if e.k=='const' else value(R,e.a[0],v)+value(R,e.a[1],v) if e.k=='add' else value(R,e.a[0],v)*value(R,e.a[1],v)
Po.g=[]; Po.v=property(lambda s:s)
seg=open(os.path.join(SL,'chart.py'),encoding='utf-8').read(); cls=[n for n in ast.parse(seg).body if isinstance(n,ast.ClassDef) and n.name=='Cell'][0]
Esrc=ast.get_source_segment(seg,[n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='E'][0]); Esrc='\n'.join(l[4:] if l.startswith('    ') else l for l in ('    '+Esrc).split('\n'))
import types
def prog(R,cut_):
    J=lambda v,g=None:v if isinstance(v,Po) else R.c(v)
    ns=dict(arb=lambda v:v if isinstance(v,Po) else R.c(Fr(v)),FAC=[1,1,2,6,24,120],J=J,numu=types.SimpleNamespace(Z0=0)); src_=seg
    t=ast.parse(seg)
    for n in t.body:
        if getattr(n,'name','') in ('D2','smul','sinv'): exec(compile(ast.Module([n],[]),'chart.py','exec'),ns)
    e=Esrc
    if cut_==1: a="    c.P0=P_[0]\n"; assert a in e; e=e.replace(a,"    return N,P_\n")
    else:
        a="    c.P0=P_[0]\n"; i=e.index(a); h=e.index("    n=K+1; z,o=c.z,c.one"); e=e[:h]+"    n=K+1; z,o=c.z,c.one; N,P_=c.NP; rY,rH=c.R; u=k=None\n"+e[i+len(a):]
        assert "out=[F[0].d]" in e and "out.append(F[0].d)" in e; e=e.replace("out=[F[0].d]","out=[F[0]]").replace("out.append(F[0].d)","out.append(F[0])")
    exec(e,ns); return ns
fac=[1,1,2,6,24]
def jets(R,b): 
    def v(a):
        n=a[0]
        if n in 'kb' and len(a)>1: return R['k%d'%a[1]] if n=='k' else b[a[1]]
        return R[n]
    return v
# stage 1: N_i, P_i
R=Ring(['s','Y','rY','rH','u','b0','b1','t2','t3','t4']+['k%d'%i for i in range(6)],nfree=0,nlog=0,nphi=0,nabs=0,ninv=2); CUR[0]=R; ns=prog(R,1)
c=types.SimpleNamespace(z=R.c(0),one=R.c(1),k=[R['k%d'%i] for i in range(5)],u=R['u'],b0=R['b0'],b1=R['b1'],rY1=R['rY']-1,rH=R['rH'],s=R['s'],e=R['Y']-R['s'])
ns['arb']=lambda v:v if isinstance(v,Po) else R.c(Fr(v)); N_,P_=ns['E'](c,R['t2'],R['t3'],R['t4'] if not neg else R['t4']*2,4); b=[R[n] for n in ('b0','b1','t2','t3','t4')]; v=jets(R,b)
for i in range(5):
    chk('N_%d'%i,value(R,call('NJ',i),v)-N_[i].tot()*fac[i]); chk('P_%d'%i,value(R,call('PJ',i),v)-P_[i].tot()*fac[i])
    chk('flat N_%d'%i,N_[i].f*fac[i]-b[i]); chk('flat P_%d'%i,P_[i].f-(1 if i==0 else 0))
# stage 2: E_k from free N_i, P_i
R=Ring(['s','Y','rY','rH','k0','b0','b1','t2','t3','t4']+['N%d'%i for i in range(5)]+['P%d'%i for i in range(5)],nfree=0,nlog=0,nphi=0,nabs=0,ninv=2); CUR[0]=R; ns=prog(R,2); ns['arb']=lambda v:v if isinstance(v,Po) else R.c(Fr(v)); D2=ns['D2']
b=[R[n] for n in ('b0','b1','t2','t3','t4')]; s=R['s']
def mk(K): 
    q=lambda x,i:x*Fr(1,fac[i])
    return types.SimpleNamespace(z=R.c(0),one=R.c(1),s=s,e=R['Y']-s,NP=([D2(q(b[i],i),q(R['N%d'%i]-b[i],i)) for i in range(K+1)],[D2(R.c(1 if i==0 else 0),q(R['P%d'%i],i)-(1 if i==0 else 0)) for i in range(K+1)]),
        R=([D2(R.c(1),R['rY']-1),D2(R.c(0),-R['k0']*R['rH'])],[D2(R.c(0),R['rH']),D2(R.c(0),R['k0']*R['rY'])]))
iq=1/R['P0']
def mid(a): return R['Y'] if a[0]=='Y' else iq if a[0]=='iq' else R[a[0]+str(a[1])]
Dtxt=block('Dat'); 
def Dat(k):
    r=re.search(r'\| %d => (.*)'%k,Dtxt).group(1); x=r.replace('^','**'); x=re.sub(r'\bb (\d)',r'b[\1]',x); x=x.replace('σ','s'); return eval(x,{'b':b,'s':s})
out=ns['E'](mk(4),0,0,0,4)
for k in range(5): chk('flat E_%d = D^k b'%k,out[k].f-Dat(k)); chk('E_%d'%k,value(R,call('ECE',k),mid)-out[k].tot())
aux=ns['E'](mk(1),0,0,0,1,True)
Y,P0,P1,N0,N1,k0,rY,rH=[R[n] for n in ('Y','P0','P1','N0','N1','k0','rY','rH')]; vv=lambda n:R[n]
txt={n:re.sub(r'\s+',' ',block(n).split(':=',1)[1]) for n in ('rr','cB','dcB','dEB22')}
def lt(n):
    x=txt[n]
    for a_,b_ in ((r'\(PJ (\d)\)\.eval v',r'P\1'),(r'\(NJ (\d)\)\.eval v',r'N\1'),(r'\(RJ 1\)\.eval \(menvOf v\)','RJ1'),(r'v \(\.k 0\)','k0'),(r'v \.(\w+)',r'\1'),(r'\brr v','rr'),(r'\bcB v','cB'),(r'\bdcB v','dcB')): x=re.sub(a_,b_,x)
    return eval(x.replace('^','**').strip(),EN)
EN=dict(Y=Y,P0=P0,P1=P1,N0=N0,N1=N1,k0=k0,rY=rY,rH=rH,RJ1=value(R,call('RJ',1),mid)); 
for n in ('rr','cB','dcB'): EN[n]=lt(n)
d=lt('dEB22'); chk('aux v[1]',aux[1].tot()-d); chk('aux flat',aux[1].f-2*s if False else aux[1].f-s*2)
done('id_chart'+('_neg' if neg else ''))
