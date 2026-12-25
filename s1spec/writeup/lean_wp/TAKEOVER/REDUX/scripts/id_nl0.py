"""R10: Qs and dCser of S1LINK/scripts/nl0.py = literal QR, dF of ModM/NlPairDefs.lean, exactly, for a generic smooth background u0 (atoms a0..a9) and test
function Psi (atoms ps, ps1, ps2), z0, z1, z2 free.  The program text is executed unchanged with exact numbers; the class M (Taylor in small variables)
is replaced by the function itself, Dz, dx by the exact derivations.  arg run|neg"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sym; from sym import *
neg=len(sys.argv)>1 and sys.argv[1]=='neg'
L=leanx.Lean().load('GraphOpDefs.lean','DefsEnergy.lean','ModM/NlPairDefs.lean'); N='CWFlow.Hairclip.'
class Rt:                      # square root of a Po, only even powers may be left
    def __init__(s,x): s.x=x
    def inv(s): return Rt(s.x.inv())
    def __mul__(s,o):
        if isinstance(o,Rt): assert (s.x-o.x).p.is_zero(); return s.x
        raise TypeError("odd power of a root")
    __rmul__=__mul__
    def __rtruediv__(s,o): assert o==1; return s.inv()
    def __pow__(s,n): assert n%2==0,n; return s.x**(n//2)
Po.sqrt=lambda s:Rt(s); Po.rsq=lambda s:Rt(s.inv())
class Vec:
    def __init__(s,f): s.f=f
    def __call__(s,j): return s.f(j)
    __getitem__=__call__
def ring(extra=(),alpha=False):
    A=['x','k','m','p','q','z0','z1','z2','ps','ps1','ps2','ps3']+list(extra)
    R=Ring(A,nfree=6,nphi=0,nlog=0,nabs=0,ninv=16); g=lambda n:R[n]
    ru={'k':g('m'),'m':g('p')*Fr(1,4),'p':-g('k')*g('q'),'q':1+g('k')*g('p'),'ps':g('ps1'),'ps1':g('ps2'),'ps2':g('ps3')}     # (Sys) of S1
    for a in 'aPH':
        for j in range(9):
            if a+str(j) in A and a+str(j+1) in A: ru[a+str(j)]=g(a+str(j+1))
    R.rules={'x':ru}; return R
def lean(R):
    def upd(U,i,v): return Vec(lambda j:v if j==i else (U(j) if callable(U) else U[j]))
    E=ev(L,R,{'Function.update':upd}); E.__dict__.update({}); 
    pr={'deriv':lambda f,x=None:deriv(f,x),'iteratedDeriv':itd,'Function.update':upd}
    no=lambda *a:(_ for _ in ()).throw(NotImplementedError('order'))
    return leanx.Ev(L,R.c,pr,lambda x:x.sqrt(),no,no,abs,None,no)
at=lambda R,n:(lambda x:R[n] if x is R['x'] or (isinstance(x,Po) and x.atom()=='x') else 1/0)
class MS:
    """function of the small variables instead of its Taylor polynomial"""
    def __init__(s,c,K=None): s.c=dict(c); s.K=K
    def v(s):
        z=[e for e in s.c if not any(e)][0]; r=s.c[z]
        for e in s.c:
            if len(e)==3 and e in((0,1,0),(0,0,1)): r=r+CR['e0' if e[1] else 'e1']
        return r
def V_(b): return b.v() if isinstance(b,MS) else b
for o in ('add','radd','sub','rsub','mul','rmul','truediv','rtruediv'): setattr(MS,'__%s__'%o,(lambda o:lambda a,b:getattr(a.v(),'__%s__'%o)(V_(b)))(o))
MS.rsq=lambda a:a.v().rsq(); MS.__neg__=lambda a:-a.v()
_ps=Po.L; Po.L=lambda s,b:_ps(s,V_(b))
def common(R,E):
    return dict(Fr=Fr,arb=lambda v:R.c(v),Q=lambda v:v if isinstance(v,Po) else R.c(v),M=MS,CF={n:E.get(N+'GraphOp.'+n) for n in ('c000','c100','c010','c001','c110','c200','c300')},arb_series=lambda l,n=None:l[0],
        cut=lambda s,n:s,dx=lambda s,j=1:s if j==0 else D(V_(s),'x') if j==1 else 1/0,range=range,out=None)
# ---- Q0, Q1, Q2
R=ring(['a%d'%j for j in range(8)]); CR=R; E=lean(R); x=R['x']; z0,z1,z2=R['z0'],R['z1'],R['z2']
S=leanx.Rec(k=at(R,'k'),m=at(R,'m'),p=at(R,'p'),q=at(R,'q')); Dd=leanx.Rec(psi3=at(R,'a0'),h2=lambda y:R.c(0)); one=R.c(1); ps=at(R,'ps')
ns=common(R,E); ns.update(KZ={4:None},base=lambda x0,n:([R[c] for c in 'kmpq'],[R['a%d'%j] for j in range(5)],[R.c(0)]*5),ser=lambda *a:None,Psi=lambda *a:[R['ps']],
    Dz=lambda X,i:D(V_(X),'z%d'%i),Dxm=lambda X:D(V_(X),'x'),Tz=lambda X,n:V_(X))
take('nl0.py',['coef','Qs'],ns); q0,q1,q2=ns['Qs'](None,one if not neg else one+Fr(1,1000),z0,z1,4)[0]
P=N+'ModM.'; QR=E.get(P+'QR')(S,Dd,ps,one,x,z0,z1,z2); print('literal QR',len(QR.p.to_dict()),'terms',len(R.inv),'inverses',flush=True)
l0=subst(QR,'z2',0); d1=D(QR,'z2'); l1=subst(d1,'z2',0); l2=subst(D(d1,'z2'),'z2',0)*Fr(1,2)
for a,b in ((0,0),(0,1),(1,1)): chk('d%d d%d Q0'%(a,b),D(D(l0-q0,'z%d'%a),'z%d'%b))
for a in (0,1): chk('d%d Q1'%a,D(l1-q1,'z%d'%a))
chk('Q2',l2-q2)
if neg: done("id_nl0_neg")
# ---- dC_i
R=ring(['P%d'%j for j in range(6)]+['H%d'%j for j in range(6)]+['al','e0','e1']); CR=R; E=lean(R); x=R['x']; al=R['al']
S=leanx.Rec(k=at(R,'k'),m=at(R,'m'),p=at(R,'p'),q=at(R,'q')); Dd=leanx.Rec(psi3=at(R,'P0'),h2=at(R,'H0'))
import ast,inspect
src=open(os.path.join(SL,'nl0.py'),encoding='utf-8').read(); f=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=='dCser'][0]
def pick(X,e):           # Taylor coefficient e=(j,s,t) in (alpha,eps0,eps1)
    v=V_(X); j,s,t=e
    if s: v=D(v,'e0')
    if t: v=D(v,'e1')
    v=subst(subst(v,'e0',0),'e1',0)
    for i in range(j): v=D(v,'al')
    return v*Fr(1,[1,1,2][j])
class Cx:                # X.c.get(e, 0)
    pass
class Po2: pass
ns=common(R,E); ns.update(KL=None,base=lambda x0,n:([R[c] for c in 'kmpq'],[R['P%d'%j] for j in range(5)],[R['H%d'%j] for j in range(5)]),arb=lambda v:R.c(v)); take('nl0.py',['coef'],ns); ns['PICK']=lambda e,X:pick(X,e)
# the only textual change: the coefficient selector g (Taylor coefficient of the M-polynomial) becomes the derivative
seg=ast.get_source_segment(src,f); old="g=lambda e,X:arb_series([arb(0)],n)+X.c.get(e,arb(0))"; assert old in seg
exec(compile(seg.replace(old,"g=PICK"),'nl0.py','exec'),ns); C=ns['dCser'](None,1,al if not neg else al*2)
dFX=E.get(P+'dFX'); aV=E.get(P+'aV')(S,Dd,al,x) if False else (lambda j:E.get(P+'aV')(Dd,al,x)(j))
for i in range(5):
    lit=E.get(P+'dF')(i,R['k'],R['m'],R['p'],R['q'],Vec(aV))
    for j in (0,1,2):
        v=lit
        for _ in range(j): v=D(v,'al')
        chk('dC_%d alpha^%d'%(i,j),v*Fr(1,[1,1,2][j])-C[j][i])
done('id_nl0'+('_neg' if neg else ''))
