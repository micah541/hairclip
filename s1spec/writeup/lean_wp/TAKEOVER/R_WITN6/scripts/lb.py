"""Own evaluator of the Lean base (P2K/Base.lean, Spline.lean: x, h, H, v, ec, el, rf) at one slab time; stored numbers only through lean_link.lean_data. prec 192, balls."""
import sys,json,types
from fractions import Fraction as Fr
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'P2CERT/scripts'); _a=sys.argv; sys.argv=['x']
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN6/scripts/'); import dx; sys.argv=_a
from flint import arb,arb_poly,acb,acb_poly,fmpq,ctx
import bisect
Q=lambda a,b=1:arb(fmpq(a,b))
def FR(s):
    f=Fr(s); return arb(fmpq(f.numerator,f.denominator))
def ec(a,b,p,q):
    return [a[0],a[1],a[2]/2,a[3]/6,a[4]/24,
     -126*a[0]-70*a[1]-35*a[2]/2-5*a[3]/2-5*a[4]/24+126*b[0]-56*b[1]+21*b[2]/2-b[3]+b[4]/24+p,
     420*a[0]+224*a[1]+105*a[2]/2+20*a[3]/3+5*a[4]/12-420*b[0]+196*b[1]-77*b[2]/2+23*b[3]/6-b[4]/6-5*p+q,
     -540*a[0]-280*a[1]-63*a[2]-15*a[3]/2-5*a[4]/12+540*b[0]-260*b[1]+53*b[2]-11*b[3]/2+b[4]/4+10*p-5*q,
     315*a[0]+160*a[1]+35*a[2]+4*a[3]+5*a[4]/24-315*b[0]+155*b[1]-65*b[2]/2+7*b[3]/2-b[4]/6-10*p+10*q,
     -70*a[0]-35*a[1]-15*a[2]/2-5*a[3]/6-a[4]/24+70*b[0]-35*b[1]+15*b[2]/2-5*b[3]/6+b[4]/24+5*p-10*q,
     -p+5*q,-q]
class Base:
    def __init__(S,i,s,prec=320):
        ctx.prec=320; X_=dx.exact(i); vec=lambda v:(lambda r:arb(v[r])); D=types.SimpleNamespace(nC=len(X_['C']),tk=lambda j:arb(dx.TK[j]),C=lambda j:arb(X_['C'][j]),K0=arb(dx.dq(1.5398206378719341)),lc=vec(X_['lc']),gc=vec(X_['gc']),nd=lambda j:lambda m:vec(X_['nd'][j,m]),bb=lambda e:lambda k:vec(X_['bb'][e,k])); ctx.prec=prec; s=arb(s)
        pol=lambda a:sum((a(r)*s**r for r in range(9)),arb(0)); n=40+D.nC; S.n=n; S.l=l=pol(D.lc); S.lam=pol(D.gc).exp()
        x=[D.tk(j) if j<=40 else (40*(1+D.C(j-41)*l**3)**Q(1,3) if j<=n else l) for j in range(n+2)]; h=[x[e+1]-x[e] for e in range(n+1)]
        H=lambda j:h[0] if j==0 else (h[n] if j==n+1 else (h[j-1]*h[j]).sqrt())
        v=lambda j,m: arb(0) if j in(0,n+1) and m in(1,3) else (D.K0 if j==0 and m==0 else pol(D.nd(j)(m))/H(j)**m)
        V=[[v(j,m) for m in range(5)] for j in range(n+2)]; S.x,S.h=x,h; S.xf=[float(z) for z in x]
        S.P=[arb_poly(ec([h[e]**m*V[e][m] for m in range(5)],[h[e]**m*V[e+1][m] for m in range(5)],pol(D.bb(e)(0)),pol(D.bb(e)(1)))) for e in range(n+1)]
        S.th0=[arb(0)]; S.I=[p.integral() for p in S.P]
        for e in range(n+1): S.th0.append(S.th0[-1]+S.I[e](arb(1))*h[e])
        S.D=[[p] for p in S.P]
        for L in S.D:
            for _ in range(5): L.append(L[-1].derivative())
        d=S.D[0]; S.c=-(d[4](arb(0))/h[0]**4+D.K0**2*d[2](arb(0))/h[0]**2)/D.K0; S.G=[None]*(n+2); S.G[0]=acb(0); S.gl=None
    def el(S,x): return max(0,min(S.n,bisect.bisect_right(S.xf,float(x))-1))
    def th(S,j,x,e=None):
        """th 1 j x, x<=l (element by float; x<0: polynomial of element 0)"""
        x=arb(x); e=S.el(x) if e is None else e; u=(x-S.x[e])/S.h[e]
        return S.th0[e]+S.h[e]*S.I[e](u) if j==0 else S.D[e][j-1](u)/S.h[e]**(j-1)
    def rf(S,j,x):
        """reflected: th j for x<=l, else 2 th0(l)-th0(2l-x) (j=0), (-1)^(j+1) th j (2l-x)"""
        if float(x)<=S.xf[-1]: return S.th(j,x)
        y=2*S.l-x; return 2*S.th0[-1]-S.th(0,y) if j==0 else (-1)**(j+1)*S.th(j,y)
    # position gt(x)=int_0^x exp(i(th0-pi/2)): Gauss-Legendre 40 points on m equal parts of the piece  [non-rigorous error, tested by doubling]
    def _gl(S,e,a,b,m):
        if S.gl is None: S.gl=[arb.legendre_p_root(40,k,weight=True) for k in range(40)]
        s=acb(0); w=(b-a)/m
        for i in range(m):
            for r,wt in S.gl: t=S.th(0,a+w*(i+(1+r)/2),e)-arb.pi()/2; s+=acb(t.cos(),t.sin())*wt
        return s*w/2
    def g(S,x):
        x=arb(x); e=S.el(x)
        for k in range(e):
            if S.G[k+1] is None: S.G[k+1]=S.G[k]+S._gl(k,S.x[k],S.x[k+1],max(1,int(float(S.h[k])*abs(float(S.th(1,S.x[k])))/2+1)))
        return S.G[e]+S._gl(e,S.x[e],x,max(1,int(abs(float(x-S.x[e]))*2/2+1)) if S.xf[e]<30 else 1)
ND=[0,2,4,6,8,10,13,16]; HV=[Fr(0),Fr(9,20),Fr(1,2),Fr(7,10),Fr(3,5),Fr(13,20),Fr(3,5),Fr(5,32)]
def lnw(x):
    """log wA rW = int_0^x phW, phW=-(Hw(min x 16) 16/max x 16)"""
    x=arb(x); s=arb(0); f=float(x)
    for j in range(7):
        a,b=ND[j],ND[j+1]; sl=(HV[j+1]-HV[j])/(b-a)
        if f<=a: return -s
        y=(x if f<b else arb(b))-a; s+=FR(HV[j])*y+FR(sl)*y*y/2
    return -s if f<=16 else -s-FR(Fr(5,2))*(x/16).log()
w=lambda x:lnw(x).exp()
sg=lambda x:1+arb(x)*arb(x)/64
def sstep(t): return t**3*(10-15*t+6*t*t)
def cz(l,x):
    t=(arb(x)/l-Q(51,50))/Q(22,25); f=float(t); return 1-(arb(0) if f<=0 else (arb(1) if f>=1 else sstep(t)))
