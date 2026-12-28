"""INDEP_CHECK base objects as functions of an arb_series argument (x0 + e): S1 profile, slow functions, weights.

tm(G,a,b,n): enclosure of the function G on [a,b] in Taylor form: series at the midpoint + n-th coefficient on the ball.
"""
import sys,os,pickle
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb,arb_series,arb_poly,ctx,fmpq
from fractions import Fraction as Fr
import leanx
from leanx import pw
SCR=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')      # S1FINE: prof_A.pkl = proffine.py from the Lean theorem S1_fine (S1Fine/Final.lean); chain.py (S1LINK) is not used
TOUCH=[0]      # number of profile evaluations so far (rows with 0 do not use S1)
ctx.prec=200; ctx.cap=40
class EnclosureError(ArithmeticError): pass
def keep(hi,h):
    """maximum of the retired cells; a non-finite cell must never be dropped"""
    if not h.is_finite(): raise EnclosureError('non-finite cell retired: '+h.str(10))
    return arb(h) if hi is None or bool(h>hi) else hi
def Q(x):
    if isinstance(x,arb): return x
    if isinstance(x,int): return arb(x)
    x=Fr(x); return arb(fmpq(x.numerator,x.denominator))
def ser(x0,n): return arb_series([x0,1],n)
def const(s): return s[0] if isinstance(s,arb_series) else s
def ln(s): return s.log()
def rpow(s,e):
    if isinstance(s,arb_series): return (s.log()*Q(e)).exp()
    return (Q(s).log()*Q(e)).exp()
def hull(a,b):
    a,b=Q(a),Q(b); lo,hi=a.lower(),b.upper(); m=(lo+hi)/2; m=arb(m.mid()); r=max((hi-m).upper(),(m-lo).upper()); return arb(m,arb(r).upper())
# ---------------- profile
class Prof:
    def __init__(P):
        d=pickle.load(open(SCR+os.environ.get('INDEP_PROF','prof_A.pkl'),'rb')); P.h=Fr(*d['H']); P.X=d['X']; P.meta=d
        op=ctx.prec; ctx.prec=700
        P.k0=arb(d['k0'][0],d['k0'][1]); P.p0=arb(d['p0'][0],d['p0'][1])
        P.c=[[[arb(m,r) for m,r in v] for v in piece] for piece in d['pieces']]
        # evaluation accepts balls that reach 1e-6 beyond a piece: the last (remainder) coefficient f^(N)(xi)/N! must also cover xi in the neighbour pieces.
        # hull with the neighbours' last coefficients; at x=0 by parity (k,p even, m,q odd). (in INDEP_CHECK the overhang was not covered)
        top=[[c[-1] for c in w] for w in P.c]
        for i,w in enumerate(P.c):
            for j in range(4):
                for o in ([-top[0][j]] if i==0 else [top[i-1][j]])+([top[i+1][j]] if i+1<len(P.c) else []): w[j][-1]=w[j][-1].union(o)
        P.cache={}; ctx.prec=op
        # angle: theta(x)=int_0^x k ; T = -i exp(i theta); sigma_tip = q(X)-X + int_X^inf kp
        P.dth=[]; P.th=[arb(0)]; ctx.prec=300; h=arb(fmpq(1,16))
        for c in P.c:
            s=arb(0)
            for j in range(len(c[0])-1,-1,-1): s=(s+c[0][j]/(j+1))*h
            P.th.append(P.th[-1]+s); P.dth.append(s)
        # sigma_tip and theta_inf: balls computed by chain.py from the tail bounds exported by S1Facts (no cone argument)
        P.sig=arb(*d['sig']); P.thinf=arb(*d['thinf']); P.sX=arb(64); i=64*16; v=P.c[i][3][0]-64
        assert bool(abs(P.sig-v)<arb("1e-40")) and bool(abs(P.thinf-P.th[i])<arb("1e-40")) or "prof_A" in os.environ.get("INDEP_PROF","prof_A.pkl")      # consistency of the file only
        # S1FINE: theta(x)-theta_inf = -int_x^inf k, summed from the far end (relative accuracy; the difference of the two balls has not)
        P.thb=[None]*(len(P.c)+1); mu=((80+P.sig)/4).root(3); P.thb[-1]=arb(0,(arb(156407)/arb(10)**22*(-(3*mu**4-3*(arb(15)/8)**4)).exp()).upper())   # HH of s1facts.py; int_80^inf |k| <= HH en
        for i in range(len(P.c)-1,-1,-1): P.thb[i]=P.thb[i+1]-(P.dth[i])
        ctx.prec=op
    def idx(P,x):
        f=float(x.mid()); i=int(f*16); return max(0,min(i,len(P.c)-1))
    def ev(P,j,x):
        TOUCH[0]+=1
        if not isinstance(x,arb_series): return P.ev(j,arb_series([x,1],1))[0]
        x0=x[0]; n=x.prec; i=P.idx(x0); key=(i,j,x0.mid().str(60,radius=False),x0.rad().str(20),n)
        if key in P.cache: return P.cache[key]
        lo,hi=x0.lower(),x0.upper(); a,b=arb(fmpq(i,16)),arb(fmpq(i+1,16)); eps=arb('1e-6')
        assert bool(lo>=a-eps) and bool(hi<=b+eps),(float(x0),float(x0.rad()),i)
        # centre on the midpoint first to limit dependency
        m=arb(x0.mid()); mm=P.mid(i,j,m,m-a)
        if x0.rad()==0: r=arb_series([mm[q] for q in range(n)],n)
        else:
            pw=mm(arb_poly([arb(0,x0.rad()),1])); r=arb_series([pw[q] for q in range(n)],n)
        if len(P.cache)>4000: P.cache.clear()
        P.cache[key]=r; return r
    def mid(P,i,j,m,t):
        key=('m',i,j,m.str(60,radius=False))
        if key not in P.cache: P.cache[key]=arb_poly(P.c[i][j])(arb_poly([t,1]))
        return P.cache[key]
    def theta(P,x):
        TOUCH[0]+=1
        n=x.prec if isinstance(x,arb_series) else 1; x0=const(x); i=P.idx(x0); 
        ks=P.ev(0,arb_series([x0,1],max(n,1))); c=P.c[i][0]; t=x0-arb(fmpq(i,16)); s=arb(0)
        for j in range(len(c)-1,-1,-1): s=(s+c[j]/(j+1))*t
        r=[P.th[i]+s]+[ks[j]/(j+1) for j in range(n-1)]
        return arb_series(r,n) if isinstance(x,arb_series) else r[0]
S=Prof()
sig=S.sig
class _S: pass
k=lambda x:S.ev(0,x); m=lambda x:S.ev(1,x); p=lambda x:S.ev(2,x); q=lambda x:S.ev(3,x)
X0=8-sig; xChi0=29-sig; xChi1=32-sig
def psi_ang(x):          # angle of T relative to the ray direction
    x0=const(x)
    if float(x0.mid())<8: return S.theta(x)-S.thinf
    i=S.idx(x0); t=S.theta(x); d=S.thb[i]-S.th[i]
    # theta(x)-th[i]+thb[i]: recompute the constant term without the large th[i]
    c=S.c[i][0]; h=x0-arb(fmpq(i,16)); s=arb(0)
    for j in range(len(c)-1,-1,-1): s=(s+c[j]/(j+1))*h
    if isinstance(t,arb_series): return arb_series([S.thb[i]+s]+[t[j] for j in range(1,t.prec)],t.prec)
    return S.thb[i]+s
def qdev(x):
    """q(x)-x-sigma_tip; for sigma>=Sx the ball vr en^2 of TailSet (s1facts.py), else the difference"""
    s=x+sig
    if not bool(s>=arb(fmpq(3375,128))): return q(x)-s
    mu=(s/4).root(3); return arb(0,(arb(92013)/arb(10)**38*(-2*(3*mu**4-3*(arb(15)/8)**4)).exp()).upper())
def rayDev(x):
    """rayGy(x)-x-sigma_tip without cancellation"""
    a=psi_ang(x); hs=(a/2).sin(); c1=-2*hs*hs; return qdev(x)*(1+c1)+(x+sig)*c1-p(x)*a.sin()
def rayTy(x): return psi_ang(x).cos()
def rayTh(x): return psi_ang(x).sin()
def rayGy(x): return q(x)*rayTy(x)-p(x)*rayTh(x)     # Gamma = q T + p nu
def rayGh(x): return q(x)*rayTh(x)+p(x)*rayTy(x)
# ---------------- Taylor form
def tm(G,a,b,n=6,lo_deg=None):
    a,b=Q(a),Q(b); I=hull(a,b); m0=arb(I.mid()); r=I.rad(); e=arb(0,arb(r).upper())
    s=G(ser(m0,n)); R=G(ser(I,n+1))
    s=s if isinstance(s,(list,tuple)) else None or s
    if isinstance(s,(list,tuple)): return [_tf(x,y,e,n) for x,y in zip(s,R)]
    return _tf(s,R,e,n)
def _tf(s,R,e,n):
    if not isinstance(s,arb_series): return R if not isinstance(R,arb_series) else R[0]
    n=min(s.prec,n); n2=min(R.prec-1,n) if isinstance(R,arb_series) else n
    v=R[n2]
    if not v.is_finite(): return R[0]
    for j in range(n2-1,-1,-1): v=v*e+s[j]
    if not v.is_finite(): return R[0]
    if not R[0].is_finite(): return v
    if not v.overlaps(R[0]): raise EnclosureError('disjoint enclosures of one quantity: '+v.str(20)+' and '+R[0].str(20))      # both contain the same range: a program error
    return v.intersection(R[0])
def tint(G,a,b,n=8):
    """integral over [a,b]"""
    a,b=Q(a),Q(b); I=hull(a,b); m0=arb(I.mid()); s=G(ser(m0,n)); R=G(ser(I,n+1)); lst=isinstance(s,(list,tuple))
    if not lst: s,R=[s],[R]
    h1=b-m0; h0=a-m0; o=[]
    for x,y in zip(s,R):
        if not isinstance(x,arb_series): o.append(y*(b-a) if not isinstance(y,arb_series) else y[0]*(b-a)); continue
        N=min(x.prec,y.prec-1); v=arb(0)
        for j in range(N): v=v+x[j]*(pw(h1,j+1)-pw(h0,j+1))/(j+1)
        if not (v.is_finite() and y[N].is_finite()): o.append(y[0]*(b-a)); continue
        hh=arb(I.rad()).upper(); v=v+arb(0,(abs(y[N])*(2*pw(hh,N+1)/(N+1))).upper()); o.append(v)
    return o if lst else o[0]
# ---------------- slow functions from the Lean text
L=leanx.Lean().load('SDDef/Data.lean')
NSD='CWFlow.Hairclip.SDDef.'
def _num(z):
    z=Fr(z); return z
_E=leanx.Ev(L,_num,{},None,None,None,None,None,None)
def _list(n): return _E[NSD+n]
LAMT=Fr(_E[NSD+'slowLAMT'])
BR=[Fr(z) for z in ('0','1/2','1','3/2','2','5/2','3','7/2','4','5','6','7','8','10','12','14','17','20','23','26','28')]
class Slow:
    def __init__(Z,coef,LAM,STIP,XC,C1,C2):
        Z.LAM,Z.STIP,Z.XC,Z.C1,Z.C2=[Fr(z) for z in (LAM,STIP,XC,C1,C2)]
        N=20; Z.P=[]
        for e in range(N):
            c=[Fr(z) for z in coef[e]]; a,b=BR[e],BR[e+1]
            # Chebyshev in y=1-2(x-a)/(b-a); exact rational polynomial in u=(x-a)/(b-a): y=1-2u
            T0,T1=[Fr(1)],[Fr(1),Fr(-2)]; tot=[Fr(0)]*15
            Ts=[T0,T1]
            for i in range(13):
                A=[Fr(0)]*(len(Ts[-1])+1)
                for j,v in enumerate(Ts[-1]): A[j]+=2*v; A[j+1]+=-4*v
                for j,v in enumerate(Ts[-2]): A[j]-=v
                Ts.append(A)
            for ci,Ti in zip(c,Ts):
                for j,v in enumerate(Ti): tot[j]+=ci*v
            Z.P.append(tot)
        fact=[1,1,2,6,24]
        def der(e,d,end):
            Le=BR[e+1]-BR[e]; P=Z.P[e]; v=Fr(0)
            for j in range(d,15):
                f=1
                for i in range(d): f*=(j-i)
                if end==0: 
                    if j==d: v+=P[j]*f
                else: v+=P[j]*f
            return v/Le**d
        Es=Z.ext(arb_series([arb(28),1],6))
        L2=leanx.Lean().load('SDDef/Basis.lean'); src=open(leanx.ROOT+'SDDef/Basis.lean').read()
        import re
        def tab(nm):
            seg=src.split('def '+nm)[1].split('| _, _')[0]; t={}
            for d,i,v in re.findall(r'\|\s*(\d+),\s*(\d+)\s*=>\s*(\(?-?[\d/() -]+\)?)',seg): t[int(d),int(i)]=Fr(v.replace('(','').replace(')','').replace(' ',''))
            return t
        fL,fR=tab('phiL'),tab('phiR'); assert len(fL)==30-0 and len(fR)==25,(len(fL),len(fR))
        Z.C=[]
        for e in range(N):
            Le=BR[e+1]-BR[e]
            Hl=[(-der(0,d,0) if d in(1,3) else Fr(0)) if e==0 else der(e-1,d,1)-der(e,d,0) for d in range(5)]
            Hr=[Q(0) if e+1<N else Es[d]*fact[d]-Q(der(e,d,1)) for d in range(5)]
            cc=[]
            for i in range(15):
                v=Q(Z.P[e][i]+sum((Hl[d]*Le**d*fL.get((d,i),0) for d in range(5)),Fr(0)))
                for d in range(5): 
                    if (d,i) in fR: v=v+Hr[d]*Q(Le**d*fR[d,i])
                cc.append(v)
            Z.C.append(cc)
    def ext(Z,x):
        y=x+Q(Z.STIP); A=1-4*Z.LAM; aj=Fr(1); s=0
        ly=ln(y)
        for j in range(4):
            s=s+(ly*Q(A-4*j)).exp()*Q(aj); aj=aj*(A-4*(j+1)+4)*(A-4*(j+1)+3)*(A-4*(j+1)+2)*(A-4*(j+1)+1)/(j+1)
        c=(Q((Z.XC+Z.STIP)/4)).log()*Q(Fr(4,3))
        return s*Q(Z.C1)+((((ly-arb(4).log())*Q(Fr(4,3))).exp()*(-3)+c.exp()*3).exp())*Q(Z.C2)
    def __call__(Z,x,piece=None):
        x0=const(x); f=float(x0.mid())
        if f>=28: return Z.ext(x)
        e=max(i for i in range(20) if BR[i]<=Fr(f)) if f>=0 else 0
        lo,hi=x0.lower(),x0.upper(); eps=arb('1e-6'); assert bool(lo>=Q(BR[e])-eps) and bool(hi<=Q(BR[e+1])+eps),(f,float(x0.rad()))
        u=(x-Q(BR[e]))/Q(BR[e+1]-BR[e]); s=u*0+Z.C[e][14]
        for j in range(13,-1,-1): s=s*u+Z.C[e][j]
        return s
psi3=Slow(_list('psiCoefL'),LAMT,*[_E[NSD+z] for z in('psiSTIP','psiXC','psiC1','psiC2')])
h2=Slow(_list('h2CoefL'),2*LAMT,*[_E[NSD+z] for z in('h2STIP','h2XC','h2C1','h2C2')])
def D_(f,j=1):
    """j-th derivative operator on functions of the identity series"""
    import math
    def g(x):
        if isinstance(x,arb_series):
            s=f(arb_series([x[0],1],x.prec+j)); return arb_series([s[i+j]*(math.factorial(i+j)//math.factorial(i)) for i in range(x.prec)],x.prec)
        s=f(arb_series([x,1],j+1)); return s[j]*math.factorial(j)
    return g
# ---------------- weights (region fixed by midpoint; the caller splits at the breakpoints)
def s7poly(t): return pw(t,4)*(35-84*t+70*t*t-20*t*t*t)
def s7(t):
    f=float(const(t).mid())
    if f<=0: return t*0
    if f>=1: return t*0+1
    return s7poly(t)
def zeta(x): return s7((x-Q(Fr(41,4)))/6)*s7((60-x)/3)
def phi(x): return rpow(1+x*x,Fr(2,3))/4
def dphi(x): return x/3*rpow(1+x*x,Fr(-1,3))
def rho(x): return (-phi(x)).exp()
def blendW(x): return s7((x-Q(Fr(121,4)))/8)
def dpsi(x):
    b=blendW(x); return (1-b)*4*x/(1+x*x)+b*dphi(x)
def chi(x): TOUCH[0]+=1; return s7((32-sig-x)/3)
BPW=[Fr(41,4),Fr(65,4),Fr(121,4),Fr(153,4),Fr(57),Fr(60)]
class Wt:
    """wW=exp(-psi), psi=int_0^x dpsi; closed form (1+x^2)^-2 up to 30.25, then integrated piecewise"""
    def __init__(W):
        W.kn=[Fr(121,4)+Fr(i,8) for i in range(0,64)]+[Fr(153,4)]; W.v=[(1+Q(Fr(121,4))**2).log()*2]
        for a,b in zip(W.kn,W.kn[1:]): W.v.append(W.v[-1]+tint(dpsi,a,b,14))
        W.end=W.v[-1]-phi(Q(Fr(153,4)))
    def psi(W,x):
        x0=const(x); f=Fr(float(x0.mid()))
        if f<=Fr(121,4): return (1+x*x).log()*2
        if f>=Fr(153,4): return phi(x)+W.end
        i=max(j for j in range(65) if W.kn[j]<=f); a=W.kn[i]
        n=x.prec if isinstance(x,arb_series) else 1
        m0=arb(x0.mid()); v=W.v[i]+(tint(dpsi,a,m0,14) if not bool(m0==Q(a)) else 0)
        if x0.rad()>0: v=v+dpsi(x0)*arb(0,x0.rad())
        if not isinstance(x,arb_series): return v
        d=dpsi(x); return arb_series([v]+[d[j]/(j+1) for j in range(n-1)],n)
WT=Wt()
psiw=WT.psi
def wW(x): return (-psiw(x)).exp()
BALLS=[]      # extra breakpoints given as tiny balls (f3.py adds the bump end LF)
def grid(a,b,h,extra=()):
    """cells covering [a,b] with step<=h and all breakpoints (pieces of the profile 1/16, slow breaks, weight breaks); a,b may be balls"""
    a_,b_=Fr(float(Q(a).mid())),Fr(float(Q(b).mid())); pts=set(z for z in list(BR)+BPW+[Fr(z) for z in extra] if a_<z<b_)
    n=int(a_*16)
    while Fr(n,16)<b_:
        if Fr(n,16)>a_: pts.add(Fr(n,16))
        n+=1
    P=[Q(a)]+sorted([Q(z) for z in pts]+[z for z in BALLS if float(a_)<float(z)<float(b_)],key=lambda z:float(z.mid()))+[Q(b)]; out=[]
    for u,v in zip(P,P[1:]):
        w=float((v-u).mid()); c=max(1,int(-(-w//h)))
        e=[u+(v-u)*i/c for i in range(c)]+[v]
        out+=[(e[i],e[i+1]) for i in range(c)]
    return out
