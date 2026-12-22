"""Transcription of the Lean definitions (Shrinker, DefsCutoff, DefsEnergy, SDDef, F3Def, HandOff, LemmaO/Gauge Defs).
Written from the Lean text; no step-4/verifier definition is imported."""
import numpy as np, re, os
from fractions import Fraction
from numpy.polynomial import polynomial as Pl, chebyshev as Ch
HERE=os.path.dirname(os.path.abspath(__file__)); OUT=HERE+'/out'
REPO='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
GLx,GLw=np.polynomial.legendre.leggauss(20)
# ---------------------------------------------------------------- Shrinker S1
class S1:
    def __init__(s):
        d=np.load(OUT+'/s1.npz'); s.C,s.H=d['C'],float(d['H']); s.D,s.k0,s.sig=float(d['D']),float(d['k0']),float(d['stip'])
        s.ray=complex(*d['ray']); s.xe=36.0; s.Y36=float(d['Y36'])
    def st(s,x):
        """p,q,k,m,Gamma,T at arrays x of any sign; Gamma(-x)=conj Gamma(x)"""
        x=np.asarray(x,float); a=np.abs(x); i=np.minimum((a/s.H).astype(int),len(s.C)-1); h=np.where(a<s.xe,a-i*s.H,0)
        o=[sum(s.C[i,j,n]*h**n for n in range(24)) for j in range(8)]
        p,q,k,m,X,Y,c,sn=o; far=a>=s.xe
        q=np.where(far,a+s.sig,q); G=X+1j*Y; T=c+1j*sn
        G=np.where(far,s.ray*(s.Y36+a-s.xe),G); T=np.where(far,s.ray,T); p,k,m=[np.where(far,0,v) for v in (p,k,m)]
        n=x<0
        return dict(p=p,q=np.where(n,-q,q),k=k,m=np.where(n,-m,m),G=np.where(n,G.conj(),G),T=np.where(n,-T.conj(),T))
    # Lean cutoffs
def smooth7(t): t=np.clip(t,0,1); return t**4*(35-84*t+70*t**2-20*t**3)
def dsmooth7(t): t=np.clip(t,0,1); return 140*t**3*(1-t)**3
def d2smooth7(t): t=np.clip(t,0,1); return 420*t**2*(1-t)**2*(1-2*t)
def chi(S,x): return smooth7((32-(x+S.sig))/3)
def chi1(S,x): return -dsmooth7((32-(x+S.sig))/3)/3
def chi2(S,x): return d2smooth7((32-(x+S.sig))/3)/9
def zeta(x): return smooth7((x-10.25)/6)*smooth7((60-x)/3)
def zeta1(x): return dsmooth7((x-10.25)/6)/6*smooth7((60-x)/3)-smooth7((x-10.25)/6)*dsmooth7((60-x)/3)/3
def zeta2(x): return d2smooth7((x-10.25)/6)/36*smooth7((60-x)/3)-2*dsmooth7((x-10.25)/6)/6*dsmooth7((60-x)/3)/3+smooth7((x-10.25)/6)*d2smooth7((60-x)/3)/9
def phi(x): return (1+x**2)**(2/3)/4
def rho(x): return np.exp(-phi(x))
def dphi(x): return x/3*(1+x**2)**(-1/3)
def dpsi(x): s=smooth7((x-30.25)/8); return (1-s)*4*x/(1+x**2)+s*dphi(x)
def psi(x):
    x=np.atleast_1d(x); out=np.empty(len(x))
    for i,X in enumerate(x):
        br=[b for b in (0,5,10,20,30.25,34,38.25,50) if b<X]+[X]; v=0
        for a,b in zip(br,br[1:]): v+=(b-a)/2*np.dot(GLw,dpsi((a+b)/2+(b-a)/2*GLx))
        out[i]=v
    return out
def W(x): return np.exp(-psi(x))
# ---------------------------------------------------------------- SDDef: psi3C, h2C from Data.lean
def _lean_data():
    t=open(REPO+'/SDDef/Data.lean').read(); num=lambda s: float(Fraction(*[int(v) for v in re.match(r'\(?\s*(-?\d+)\s*(?:/\s*(\d+))?',s).groups(default='1')]))
    d={}
    for nm in ('slowLAMT','psiSTIP','psiXC','psiC1','psiC2','h2STIP','h2XC','h2C1','h2C2'):
        d[nm]=num(re.search(r'def '+nm+r' : ℝ := (.*)',t).group(1))
    for nm in ('psiCoefL','h2CoefL'):
        b=re.search(r'def '+nm+r' : List \(List ℝ\) := \[(.*?)\n\n',t,re.S).group(1)
        v=[float(Fraction(int(a),int(c or 1))) for a,c in re.findall(r'(-?\d+)\s*(?:/\s*(\d+))?',b)]
        d[nm]=np.array(v).reshape(20,-1)
    return d
DAT=_lean_data(); BR=np.array([0,.5,1,1.5,2,2.5,3,3.5,4,5,6,7,8,10,12,14,17,20,23,26,28.])
LAMT=DAT['slowLAMT']
def _ext(LAM,ST,XC,C1,C2):
    A=1-4*LAM; AJ=[1.0]
    for j in range(1,4): AJ.append(AJ[-1]*(A-4*j+4)*(A-4*j+3)*(A-4*j+2)*(A-4*j+1)/j)
    def f(x,d):                                                  # derivatives by complex-free Taylor: closed powers + finite jets of exp
        s=np.asarray(x,float)+ST; v=0
        for j in range(4):
            e=A-4*j; c=AJ[j]
            for i in range(d): c*=e-i
            v=v+C1*c*s**(e-d)
        return v+C2*_expd(s,d,XC+ST)
    return f
import sympy as sp
_s,_a=sp.symbols('s a',positive=True); _E=sp.exp(-3*(_s/4)**sp.Rational(4,3)+3*(_a/4)**sp.Rational(4,3))
_expf=[sp.lambdify((_s,_a),sp.diff(_E,_s,i),'numpy') for i in range(5)]
def _expd(s,d,a): return _expf[d](s,a)
class Slow:
    """spline with degree-9 Hermite corrections (SDDef/Spline: Hl, Hr), even"""
    def __init__(s,co,ext):
        s.P=[]; s.ext=ext; n=20
        for e in range(n):
            a,b=BR[e],BR[e+1]                                   # y = 1-2(x-a)/(b-a)
            s.P.append(Ch.Chebyshev(co[e],domain=[b,a]).convert(kind=np.polynomial.Polynomial,domain=[a,b],window=[-1,1]))
        P=s.P; D=lambda e,d,x: P[e].deriv(d)(x) if d else P[e](x)
        s.jump=0; s.Q=[]
        for e in range(n):
            a,b=BR[e],BR[e+1]; L=b-a
            Hl=[(-D(0,d,0.) if d in(1,3) else 0.) if e==0 else D(e-1,d,a)-D(e,d,a) for d in range(5)]
            Hr=[ext(28.,d)-D(e,d,b) if e==n-1 else 0. for d in range(5)]
            M=np.zeros((10,10)); r=np.zeros(10)
            for d in range(5):
                for i in range(10):
                    f=np.prod([i-j for j in range(d)]) if d else 1.
                    M[d,i]=f*(1. if i==d else 0.); M[5+d,i]=f if i>=d else 0.
                r[d]=Hl[d]*L**d; r[5+d]=Hr[d]*L**d
            s.jump=max(s.jump,max(map(abs,Hl)),max(map(abs,Hr)))
            s.Q.append((P[e],np.polynomial.Polynomial(np.linalg.solve(M,r)),a,L))
    def __call__(s,x,d=0):
        x=np.asarray(x,float); a=np.abs(x); out=np.empty(a.shape); 
        far=a>28; out[far]=s.ext(a[far],d)
        i=np.clip(np.searchsorted(BR,a,side='left')-1,0,19)
        for e in range(20):
            m=(~far)&(i==e)
            if m.any():
                P,c,x0,L=s.Q[e]; out[m]=(P.deriv(d) if d else P)(a[m])+(c.deriv(d) if d else c)((a[m]-x0)/L)/L**d
        return out*np.where(x<0,(-1)**d,1)
psi3=Slow(DAT['psiCoefL'],_ext(LAMT,DAT['psiSTIP'],DAT['psiXC'],DAT['psiC1'],DAT['psiC2']))
h2=Slow(DAT['h2CoefL'],_ext(2*LAMT,DAT['h2STIP'],DAT['h2XC'],DAT['h2C1'],DAT['h2C2']))
# ---------------------------------------------------------------- curves given by curvature data (rescaled base frame)
class Base:
    def __init__(s,fn,SE=True):
        d=np.load(fn); s.Cs,s.X=d['C'],d['X']; s.ell,s.lnlam,s.t=float(d['ell']),float(d['lnlam']),float(d['t'])
        s.N=len(s.Cs); s.a=(0.,0.); D1=2.500806276619802
        s.h=np.diff(s.X); s.K=[s.Cs]
        for _ in range(4): s.K.append(np.array([np.pad(Pl.polyder(c),(0,1)) for c in s.K[-1]])*(2/s.h)[:,None])
        s.I=np.array([Pl.polyint(c,lbnd=-1) for c in s.Cs])*(s.h/2)[:,None]
        s.th0=np.empty(s.N+1); s.th0[0]=-np.pi/2
        for e in range(s.N): s.th0[e+1]=s.th0[e]+Pl.polyval(1.,s.I[e])
        s.D1=D1; s._pos()
        s.end_raw=(s.th0[-1]+1.5*np.pi,s.Z[-1].imag)
        if SE:                                                  # symmetric closure: dk=(a1/l)B(u)+(a2/l^2)B'(u) on u in [.6,.8]
            a1=-s.end_raw[0]; a2=0.
            for _ in range(6):
                s.a=(a1,a2); s._pos(); f=s.Z[-1].imag; eps=1.0; s.a=(a1,a2+eps); s._pos(); g=s.Z[-1].imag; a2-=f*eps/(g-f)
            s.a=(a1,a2); s._pos()
    @staticmethod
    def _B(u):                                                   # B, int B, B' for the bump t^6(1-t)^6*12012, t=(u-.6)/.2
        t=np.clip((u-.6)/.2,0,1); q=Pl.polymul([0,0,0,0,0,0,1],Pl.polypow([1,-1],6))*12012.
        return Pl.polyval(t,q)/.2,Pl.polyval(t,Pl.polyint(q)),Pl.polyval(t,Pl.polyder(q))/.04
    def _loc(s,x): e=np.clip(np.searchsorted(s.X,x,side='right')-1,0,s.N-1); return e,(x-s.X[e])*2/s.h[e]-1
    def theta(s,x):
        x=np.asarray(x,float); e,z=s._loc(x); v=s.th0[e]+_pv(s.I[e],z); B,IB,_=s._B(x/s.ell); return v+s.a[0]*IB+s.a[1]/s.ell*B
    def kap(s,x,d=0):
        x=np.asarray(x,float); e,z=s._loc(x); v=_pv(s.K[d][e],z)
        if d==0: B,_,B1=s._B(x/s.ell); v=v+s.a[0]/s.ell*B+s.a[1]/s.ell**2*B1
        return v                                                 # d>=1: SE correction (|dk^(d)|<1e-20) not added
    def _pos(s):
        s.Z=np.zeros(s.N+1,complex); s.Z[0]=-s.D1
        for e in range(s.N): s.Z[e+1]=s.Z[e]+s._int(np.array([s.X[e]]),np.array([s.X[e+1]]))[0]
    def _int(s,a,b):
        x=(a+b)[...,None]/2+(b-a)[...,None]/2*GLx; return (b-a)/2*np.sum(GLw*np.exp(1j*s.theta(np.clip(x,0,s.ell))),-1)
    def pos(s,x): x=np.asarray(x,float); e,_=s._loc(x); return s.Z[e]+s._int(s.X[e],x)
    def full(s,x):
        """position, tangent, curvature jets at signed arclength x from the tip, any x in [-ell, 2 ell] (reflection in the axis)"""
        x=np.asarray(x,float); far=x>s.ell; y=np.where(far,2*s.ell-x,x); n=(y<0)^far; a=np.abs(y)
        G=s.pos(a); T=np.exp(1j*s.theta(a)); k=[s.kap(a,d) for d in range(4)]
        G=np.where(n,G.conj(),G); T=np.where(n,-T.conj(),T); k=[np.where(n,(-1)**d*v,v) for d,v in enumerate(k)]
        return G,T,k
def _pv(C,z):
    v=np.zeros(np.shape(z))
    for j in range(C.shape[-1]-1,-1,-1): v=v*z+C[...,j]
    return v
