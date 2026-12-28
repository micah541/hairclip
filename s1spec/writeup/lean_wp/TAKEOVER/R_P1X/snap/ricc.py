"""[cert] level-0 rate of one slab by Riccati certificates.  Statement checked, for every time piece q and every s in it:
  structure `Rate` of Hairclip/P1X/Level0.lean with t = grid, P = piecewise linear (node values are the stored doubles), mu = the stored double.
Rounding: every float operation on enclosures is followed by one nextafter outwards (class IV); transforms are done in arb.
The float part (choice of mu, P, grid) needs no justification."""
from cert import *
INF=np.inf
def dn(x): return np.nextafter(x,-INF)
def up(x): return np.nextafter(x,INF)
class IV:
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    def __add__(a,b): b=iv(b); return IV(dn(a.l+b.l),up(a.h+b.h))
    __radd__=__add__
    def __neg__(a): return IV(-a.h,-a.l)
    def __sub__(a,b): b=iv(b); return IV(dn(a.l-b.h),up(a.h-b.l))
    def __rsub__(a,b): return iv(b)-a
    def __mul__(a,b):
        b=iv(b); p=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]; return IV(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def sq(a):
        x,y=a.l*a.l,a.h*a.h; lo=np.where((a.l<=0)&(a.h>=0),0.,dn(np.minimum(x,y))); return IV(np.maximum(lo,0.),up(np.maximum(x,y)))
    def inv(a): return IV(dn(1/a.h),up(1/a.l))     # only used for a.l>0
def iv(x): return x if isinstance(x,IV) else IV(x)
def arbiv(x): return float(np.nextafter(float(x.lower()),-INF)),float(np.nextafter(float(x.upper()),INF))
def fields(C,Nb,J=5,prec=90):
    """enclosures at x_j=pi j/Nb of A[p][i] = d_x^p (i-th Taylor coefficient in s at s=0) of theta, p=1..5, i<J; remainders"""
    K=len(C)-1;M=len(C[0]);old=ctx.prec
    # Taylor coefficients of T_k at 0, and max of |T_k^(J)|/J! on [-1,1] (= value at 1)
    Tc=[[1],[0,1]]
    for k in range(2,K+1):
        a=[0]+[2*v for v in Tc[-1]]; b=Tc[-2]+[0]*(k+1-len(Tc[-2])); Tc.append([u-v for u,v in zip(a,b)])
    from math import comb
    Rk=[sum(c*comb(i,J) for i,c in enumerate(t)) for t in Tc]
    a=[sum((abs(C[k][n]) for k in range(K+1)),arb(0)) for n in range(M)]
    rem=[ub(sum((sum((abs(C[k][n])*Rk[k] for k in range(J,K+1)),arb(0))*arb(n+1)**p for n in range(M)),arb(0))) for p in range(1,6)]
    sup=[ub(sum((x*arb(n+1)**p for n,x in enumerate(a)),arb(0))) for p in range(1,7)]
    ti=[[sum((C[k][n]*Tc[k][i] for k in range(i,K+1)),arb(0)) for n in range(M)] for i in range(J)]
    ctx.prec=prec; ti=[[+x for x in r] for r in ti]; A=[[None]*J for _ in range(6)]; N2=2*Nb; assert M<N2
    supt=[[ub(sum((abs(x)*arb(n+1)**p for n,x in enumerate(r)),arb(0))) for p in range(1,7)] for r in ti]
    def ends_(z):
        l=np.array([float(v.lower()) for v in z]);h=np.array([float(v.upper()) for v in z]); return IV(dn(l),up(h))
    for i in range(J):
        for p,p2 in ((1,2),(3,4),(5,None)):
            X=[acb(0)]*N2; sg=1 if p!=3 else -1     # d^p sin = sg*cos (p=1,3,5: +,-,+), d^{p+1} sin = -sg*sin
            for n,c in enumerate(ti[i],1):
                q=c*arb(n)**p*sg; X[n]=acb(q,-q*n if p2 else 0)   # sum X e^{-inx}: Re=sum q cos + (-qn)... see below
            # e^{-inx}=cos-i sin: (q+i r)(cos-i sin): Re=q cos+r sin, Im=r cos-q sin ; use the index reversal to separate
            v=acb.dft(X); 
            if p2:
                # Re v(x)=E+O, v(-x)=E-O with E=sum q cos, O=sum r sin
                re=[z.real for z in v]; E=[(re[j]+re[(N2-j)%N2])/2 for j in range(Nb+1)]; O=[(re[j]-re[(N2-j)%N2])/2 for j in range(Nb+1)]
                A[p][i]=ends_(E); A[p2][i]=ends_(O)
            else: A[p][i]=ends_([z.real for z in v[:Nb+1]])
    ctx.prec=old
    return dict(A=A,rem=rem,sup=sup,supt=supt,J=J,Nb=Nb)
def horner(c,x):
    r=c[-1]
    for a in c[-2::-1]: r=r*x+a
    return r
PI_L,PI_H=arbiv(arb.pi())
def cellfields(F,sI,g):
    """k,w,k'' on the cells [g_i,g_{i+1}] for all s in sI (IV of length 1)"""
    Nb=F['Nb']; a,b=g[:-1],g[1:]; j=np.clip(np.rint((a+b)/2/np.pi*Nb).astype(int),0,Nb); xj=IV(j)*IV(PI_L,PI_H)*IV(dn(1/Nb),up(1/Nb))
    d=IV(a,b)-xj; r=up(np.maximum(abs(d.l),abs(d.h))); out=[]
    smax=float(np.maximum(abs(sI.l),abs(sI.h)).max()); val={}
    for p in range(1,6):
        v=horner([IV(F['A'][p][i].l[j],F['A'][p][i].h[j]) for i in range(F['J'])],sI); e=up(F['rem'][p-1]*up(smax**F['J']*(1+1e-15))); val[p]=v+IV(-e,e)
    for p in (1,2,3):
        s3=F['sup'][p+2]; e=up(up(up(r*r)*r)*s3); e=up(e/6)      # third order remainder with the l1 bound of theta^(p+3)
        out.append(horner([val[p],val[p+1],val[p+2]*0.5],d)+IV(-e,e))
    out[0]=out[0]+1; return out
def ricverify(k,w,k2,m,mu,eps,g,P):
    """P: nodes x 4 x 4 (symmetric doubles).  Interval LDL of minus the 4x4 Schur complement in v, on every cell."""
    n=len(g)-1; dx=IV(g[1:])-IV(g[:-1]); idx=dx.inv(); E=(IV(1.)-IV(eps)).inv()   # eps is an exact double
    Q={};dQ={}
    for i in range(4):
        for j in range(i,4):
            u,v=P[:-1,i,j],P[1:,i,j]; Q[i,j]=Q[j,i]=IV(np.minimum(u,v),np.maximum(u,v)); dQ[i,j]=(IV(v)-IV(u))*idx
    kk=k.sq(); b=[Q[0,1]-kk*.5,Q[1,1],Q[2,1]-w,Q[3,1]]
    PA=lambda i,j:(Q[i,2]*k,Q[i,0],Q[i,3],IV(np.zeros(n)))[j]
    H={}
    for i in range(4):
        for j in range(i,4): H[i,j]=-(dQ[i,j]+PA(i,j)+PA(j,i)+E*(b[i].sq() if i==j else b[i]*b[j]))
    H[0,0]=H[0,0]-(w.sq()*.5+k*k2+m*.5-IV(mu))
    piv=[]
    for i in (1,0,2,3):                                    # elimination order
        rest=[j for j in (1,0,2,3)[len(piv)+1:]]; p=H[i,i]; piv.append(p.l/ (abs(p.h)+1e-300))
        if not (p.l>0).all(): return False,(i,int(np.argmin(p.l)),float(g[int(np.argmin(p.l))]))
        q=p.inv()
        for a in rest:
            for c in rest:
                if a<=c: H[a,c]=H[a,c]-(H[min(i,a),max(i,a)].sq() if a==c else H[min(i,a),max(i,a)]*H[min(i,c),max(i,c)])*q
    # ends: y0=y3=0 : P(0) <= 0 , P(pi) >= 0 on (y1,y2)
    def nsd(M): a,b_,c=-M[1,1],-M[1,2],-M[2,2]; D=IV(a)*IV(c)-IV(b_).sq(); return (a>0 and c>0 and D.l>0)
    if not nsd(P[0]): return False,'left'
    R=-P[-1]; 
    if not ((P[-1][1:3,1:3]==0).all() or nsd(R)): return False,'right'
    return True,min(float(p.min()) for p in piv)
def ricfloat(kf,wf,k2f,m,mu,eps,dl,Nf,g):   # dl=(dE,D_z/K^4,D_z'/K^2,D_Z/K^3,D_W/K^3), Nf=(N_z,N_W)/K^3
    """float Riccati solution, backward from pi, on the coarse grid g (RK4 with fields at nodes and midpoints)"""
    E=(1+dl[0])/(1-eps); K=abs(kf).max(); D=np.diag([dl[1]*K**4,dl[2]*K**2,dl[3]*K**3,dl[4]*K**3]); P=np.zeros((4,4)); P[0,0]=-Nf[0]*K**3; P[3,3]=-Nf[1]*K**3
    loc=.5*wf*wf+kf*k2f+.5*m-mu; cap=1e6*K**3; n=len(g)-1; out=np.empty((n+1,4,4)); der=np.empty((n+1,4,4))
    def rhs(P,j):
        k=kf[j]; PA=np.empty((4,4)); PA[:,0]=P[:,2]*k; PA[:,1]=P[:,0]; PA[:,2]=P[:,3]; PA[:,3]=0
        b=P[:,1].copy(); b[0]-=k*k/2; b[2]-=wf[j]; R=-(PA+PA.T)-E*b[:,None]*b-D; R[0,0]-=loc[j]; return R
    out[n]=P
    for i in range(n,0,-1):
        dx=g[i]-g[i-1]; j=2*i; a=rhs(P,j); der[i]=a; b=rhs(P-dx/2*a,j-1); c=rhs(P-dx/2*b,j-1); d=rhs(P-dx*c,j-2); P=P-dx/6*(a+2*b+2*c+d); out[i-1]=P
        if not abs(P[0,0])<cap: return None
    der[0]=rhs(P,0); q=P[1:3,1:3]
    return (out,der) if q[0,0]<0 and q[1,1]<0 and q[0,0]*q[1,1]-q[0,1]**2>1e-9*q[0,0]*q[1,1] else None
def meanw2(C,s):
    """arb enclosure of (1/pi) int theta''^2 for s in the ball s"""
    T=[arb(1),s]; K=len(C)-1
    for k in range(2,K+1): T.append(2*s*T[-1]-T[-2])
    T=[t.intersection(arb(0,1)) for t in T]; return sum((sum((C[k][n]*T[k] for k in range(K+1)),arb(0))**2*arb(n+1)**4 for n in range(len(C[0]))),arb(0))/2
def rate(C,h,Q=16,Nb=16384,eps=2**-10,dl=(.01,.01,.01,.02,.005),Nf=(3.,1.),fine=1.5e-4,coarse=.03,log=None,mu_hint=None):
    t0=time.time(); F=fields(C,Nb); t1=time.time(); out=[]; mup=mu_hint
    for q in range(Q):
        sI=IV(np.array([2*q/Q-1]),np.array([2*(q+1)/Q-1])) if Q in (1,2,4,8,16,32,64,128) else None; sm=(2*q+1)/Q-1
        x=np.linspace(0,np.pi,Nb+1); fl=lambda p:sum((F['A'][p][i].l+F['A'][p][i].h)/2*sm**i for i in range(F['J'])); k,w,k2=1+fl(1),fl(2),fl(3)
        K=abs(k).max(); dens=np.maximum(abs(k),np.sqrt(abs(w)))+K/40; cum=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2*x[1])])
        nc=int(cum[-1]/coarse); gc_=np.interp(np.linspace(0,cum[-1],nc+1),cum,x); gc_[0]=0.; gc_[-1]=np.pi
        xx=np.empty(2*nc+1); xx[::2]=gc_; xx[1::2]=(gc_[1:]+gc_[:-1])/2; 
        from scipy.interpolate import CubicSpline
        kf,wf,k2f=(CubicSpline(x,f_)(xx) for f_ in (k,w,k2)); m=I_=((w[1:]**2+w[:-1]**2)/2).sum()*x[1]/np.pi
        ts=lambda mu:ricfloat(kf,wf,k2f,m,mu,eps,dl,Nf,gc_)
        lo,hi=(.05*K**4,1.*K**4) if mup is None else (.9*mup,1.1*mup)
        while ts(hi) is None: lo=hi; hi*=1.5
        while mup is not None and ts(lo) is not None: hi=lo; lo*=.8
        while hi-lo>.004*hi:
            mm=(lo+hi)/2
            if ts(mm) is None: lo=mm
            else: hi=mm
        mu=hi*1.003; O,Dv=ts(mu); mup=mu
        nf=int(cum[-1]/fine); r=max(1,int(np.ceil(nf/nc))); t=np.arange(r)/r; dx=np.diff(gc_)
        g=np.append((gc_[:-1,None]+t*dx[:,None]).ravel(),np.pi); H=[(1+2*t)*(1-t)**2,t*(1-t)**2,t*t*(3-2*t),t*t*(t-1)]; A=O[:-1],Dv[:-1]*dx[:,None,None],O[1:],Dv[1:]*dx[:,None,None]
        Pn=sum(a[:,None]*h_[None,:,None,None] for a,h_ in zip(A,H)).reshape(-1,4,4); Pn=np.append(Pn,O[-1:],axis=0); Pn=(Pn+Pn.transpose(0,2,1))/2
        smb=arb(sm,1/Q); mI=IV(*arbiv(meanw2(C,smb))) if len(C[0])<20000 else None
        kI,wI,k2I=cellfields(F,sI,g); ok,info=ricverify(kI,wI,k2I,mI,mu,eps,g,Pn)
        out.append((bool(ok),mu,K,info,len(g)));
        if log: log(f'   ric q={q} ok={ok} mu/K4={mu/K**4:.4f} info={info} cells={len(g)} t={time.time()-t0:.1f} (fields {t1-t0:.1f})')
        if not ok: break
    return out
