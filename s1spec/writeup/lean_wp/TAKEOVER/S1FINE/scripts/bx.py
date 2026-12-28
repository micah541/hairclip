"""suprema over (x, alpha, w0, w1) boxes of the Lean coefficient tables: symbolic expression from the Lean text (sympy), total gradient in the
four box variables by forward differentiation over arb balls, monotone corners + mean-value form, bisection."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
from ad import V,gen,symEv
import sympy as sp, math
SY=sp.symbols('k m p q ct st U0 U1 u0 a1 a2 a3 a4 a5')
k_,m_,p_,q_,ct_,st_,U0_,U1_,u0_,a1_,a2_,a3_,a4_,a5_=SY
ES=symEv('GraphOpDefs.lean','K6/CLinkDefs.lean','EIS/Defs.lean')
nE='CWFlow.Hairclip.EIS.'
def F9(n): return ES.get(nE+n)
S9=(k_,m_,p_,q_,U0_,U1_,a2_,a3_,a4_)
def atB(n): return F9(n)(*S9)
def atBa(n): return ES.get(nE+'Dtot')(F9(n),*S9,a5_)
def atBb(n): return ES.get(nE+'dU1')(F9(n),*S9)
XD={k_:m_,m_:p_/4,p_:-k_*q_,q_:1+k_*p_,ct_:-k_*st_,st_:k_*ct_}
fact=[math.factorial(i) for i in range(12)]
_jc={}
def jets(x,n=8):
    """k,m,p,q,ct,st and psi3,h2 derivatives 0..n-1 at x (ball or point)"""
    key=(x.mid().str(50,radius=False),x.rad().str(12))
    if key in _jc: return _jc[key]
    X=ser(x,n); s=psi3(X); h=h2(X); X1=ser(x,1)
    kk,mm,pp,qq=[f(X1)[0] for f in (k,m,p,q)]; t=S.theta(x)
    r=(kk,mm,pp,qq,t.sin(),-t.cos(),[s[i]*fact[i] for i in range(n)],[h[i]*fact[i] for i in range(n)])
    if len(_jc)>30000: _jc.clear()
    _jc[key]=r; return r
EXT=None      # optional: x -> (values, x-derivatives) of extra x-dependent inputs appended to SY
def inputs(x,al,w0,w1,grad):
    v=inputs0(x,al,w0,w1,grad)
    if EXT is None: return v
    a,b=EXT(x)
    if not grad: return v+list(a)
    z=arb(0); return v+[V(p_,[q_,z,z,z]) for p_,q_ in zip(a,b)]
def inputs0(x,al,w0,w1,grad):
    kk,mm,pp,qq,c,s,P,H=jets(x)
    u=[al*P[j]+al*al*H[j] for j in range(7)]
    v=[kk,mm,pp,qq,c,s,u[0]+w0,u[1]+w1]+u[:6]
    if not grad: return v
    z=arb(0); o=arb(1)
    gx=[mm,pp/4,-kk*qq,1+kk*pp,-kk*s,kk*c,u[1],u[2]]+u[1:7]
    ga=[P[j]+2*al*H[j] for j in range(6)]
    G=[[gx[i],z,z,z] for i in range(6)]+[[u[1],ga[0],o,z],[u[2],ga[1],z,o]]+[[gx[8+j],ga[j],z,z] for j in range(6)]
    return [V(a,g) for a,g in zip(v,G)]
def bsup(f,cells,wbox,C,amax=Fr(1,4000),maxn=60000,both=True,tmin=1e-7):
    """sup of |f| (both) or f over x in cells, |alpha|<=amax, |w0|<=W0(x), |w1|<=W1. wbox(a,b)->(W0,W1). Returns lo,hi (certified)."""
    C=Q(C); lo=None; hi=None; st=[]; am=Q(amax)
    for a,b in cells:
        W0,W1=wbox(a,b); st.append([(Q(a),Q(b)),(-am,am),(-Q(W0),Q(W0)),(-Q(W1),Q(W1))])
    n=0
    def pt(B,side):
        nonlocal lo
        v=f(*inputs(*B,False))[0]; v=abs(v) if both else v; l=arb(v.lower())
        if lo is None or bool(l>lo): lo=l
        return v
    while st:
        B=st.pop(); n+=1
        ball=[hull(a,b) for a,b in B]; F=f(*inputs(*ball,True))[0]
        ub=None; 
        for sg in ((1,-1) if both else (1,)):
            c=[];ex=arb(0);r=[]
            for i,(a,b) in enumerate(B):
                g=F.g[i]*sg
                if bool(g>=0): c.append(b); r.append(0)
                elif bool(g<=0): c.append(a); r.append(0)
                else:
                    md=arb(((a+b)/2).mid()); c.append(md); h=(b-a)/2; e=(abs(g)*h).upper(); ex=ex+arb(e); r.append(float(e))
            v=f(*inputs(*c,False))[0]*sg; l=arb(v.lower())
            if lo is None or bool(l>lo): lo=l
            u=(v+ex).upper(); u2=(F.v*sg).upper(); u=u if not bool(u2<u) else u2
            if not u.is_finite(): ub=arb('nan'); R=[z if z==z else float('inf') for z in r]; break      # one sign not finite: the cell is not bounded
            if ub is None or bool(arb(u)>ub): ub=arb(u); R=r
        if bool(lo>C): return lo,None
        if bool(ub<=C) : hi=keep(hi,ub); continue
        i=max(range(4),key=lambda j:R[j]) if max(R)>0 else 0
        w=float((B[0][1]-B[0][0]).upper())
        if n>maxn or w<tmin or not ub.is_finite() and w<1e-4: hi=keep(hi,ub); continue
        a,b=B[i]; md=arb(((a+b)/2).mid()); B1=list(B);B2=list(B); B1[i]=(a,md);B2[i]=(md,b); st+=[B1,B2]
    return lo,hi
# cumulative PhiH(x)=int_{16.25}^x 1/W on the 1/16 grid
class Cum:
    def __init__(C,f,a,b):
        C.a=Fr(a); C.f=f; C.kn=[]; C.v=[arb(0)]; x=C.a; C.kn.append(x); bp=[z for z in list(BR)+BPW]
        pts=sorted(set([C.a,Fr(b)]+[Fr(i,16) for i in range(int(C.a*16)+1,int(Fr(b)*16)+1)]+[z for z in bp if C.a<z<b])); C.kn=pts
        for u,w in zip(pts,pts[1:]): C.v.append(C.v[-1]+tint(f,u,w,14))
    def __call__(C,x):
        x0=const(x); fl=Fr(float(x0.mid())); i=max(j for j in range(len(C.kn)-1) if C.kn[j]<=fl); a=Q(C.kn[i]); m0=arb(x0.mid())
        v=C.v[i]+(tint(C.f,a,m0,14) if bool(m0>a) else 0)
        if x0.rad()>0: v=v+const(C.f(x0))*arb(0,x0.rad())
        if not isinstance(x,arb_series): return v
        n=x.prec; d=C.f(x) if n>1 else None; return arb_series([v]+[d[j]/(j+1) for j in range(n-1)],n)
