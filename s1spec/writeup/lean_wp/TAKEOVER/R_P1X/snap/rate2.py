"""Riccati rate, faster search; grid ends at the real number pi (last node = the ball [PI_L,PI_H]); every cell width asserted positive.
genP (float) is untrusted; ricverify2 is the [cert] part (interval LDL, outward)."""
from ricc import *
from scipy.interpolate import CubicSpline
def samples(F,sm):
    Nb=F['Nb']; x=np.linspace(0,np.pi,Nb+1); fl=lambda p:sum((F['A'][p][i].l+F['A'][p][i].h)/2*sm**i for i in range(F['J'])); return x,1+fl(1),fl(2),fl(3)
def setup(F,sm,coarse=.03):
    x,k,w,k2=samples(F,sm); K=float(abs(k).max()); dens=np.maximum(abs(k),np.sqrt(abs(w)))+K/40; cum=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2*x[1])])
    nc=int(cum[-1]/coarse); g=np.interp(np.linspace(0,cum[-1],nc+1),cum,x); g[0]=0.; g[-1]=np.pi; xx=np.empty(2*nc+1); xx[::2]=g; xx[1::2]=(g[1:]+g[:-1])/2
    fs=[CubicSpline(x,f_)(xx) for f_ in (k,w,k2)]; m=((w[1:]**2+w[:-1]**2)/2).sum()*x[1]/np.pi; return K,cum[-1],g,fs,m
def genP(su,mu,eps,dl,Nf,fine):
    K,tot,gc_,fs,m=su; r_=ricfloat(*fs,m,mu,eps,dl,Nf,gc_)
    if r_ is None: return None
    O,Dv=r_; nc=len(gc_)-1; r=max(1,int(np.ceil(tot/fine/nc))); t=np.arange(r)/r; dx=np.diff(gc_); g=np.append((gc_[:-1,None]+t*dx[:,None]).ravel(),np.pi)
    H=[(1+2*t)*(1-t)**2,t*(1-t)**2,t*t*(3-2*t),t*t*(t-1)]; A=O[:-1],Dv[:-1]*dx[:,None,None],O[1:],Dv[1:]*dx[:,None,None]
    P=sum(a[:,None]*h_[None,:,None,None] for a,h_ in zip(A,H)).reshape(-1,4,4); P=np.append(P,O[-1:],axis=0); return g,(P+P.transpose(0,2,1))/2
def cells2(F,sI,g):
    g=g.copy(); g[-1]=PI_H; return cellfields(F,sI,g)
def ricverify2(k,w,k2,m,mu,eps,g,P):
    if not (np.isfinite(P).all() and np.isfinite(g).all() and np.isfinite(mu)): return False,'non-finite'
    if not all(np.isfinite(z.l).all() and np.isfinite(z.h).all() for z in (k,w,k2,m)): return False,'non-finite field'
    if g[0]!=0 or not (P==P.transpose(0,2,1)).all(): return False,'grid/symmetry'
    lo,hi=g.copy(),g.copy(); lo[-1]=PI_L; hi[-1]=PI_H; dx=IV(lo[1:],hi[1:])-IV(lo[:-1],hi[:-1])
    if not (dx.l>0).all(): return False,'cell width'
    idx=dx.inv(); E=(IV(1.)-IV(eps)).inv(); n=len(g)-1; Q={};dQ={}
    for i in range(4):
        for j in range(i,4): u,v=P[:-1,i,j],P[1:,i,j]; Q[i,j]=Q[j,i]=IV(np.minimum(u,v),np.maximum(u,v)); dQ[i,j]=(IV(v)-IV(u))*idx
    kk=k.sq(); b=[Q[0,1]-kk*.5,Q[1,1],Q[2,1]-w,Q[3,1]]; Z=IV(np.zeros(n)); PA=lambda i,j:(Q[i,2]*k,Q[i,0],Q[i,3],Z)[j]; H={}
    for i in range(4):
        for j in range(i,4): H[i,j]=-(dQ[i,j]+PA(i,j)+PA(j,i)+E*(b[i].sq() if i==j else b[i]*b[j]))
    H[0,0]=H[0,0]-(w.sq()*.5+k*k2+m*.5-IV(mu)); piv=[]; od=(1,0,2,3)
    for a_,i in enumerate(od):
        rest=od[a_+1:]; p=H[i,i]; piv.append(p.l/(abs(p.h)+1e-300))
        if not (np.isfinite(p.h).all() and (p.l>0).all()): return False,(i,float(g[int(np.argmin(p.l))]))
        q=p.inv()
        for a in rest:
            for c in rest:
                if a<=c: H[a,c]=H[a,c]-(H[min(i,a),max(i,a)].sq() if a==c else H[min(i,a),max(i,a)]*H[min(i,c),max(i,c)])*q
    def nsd(M): a,b_,c=-M[1,1],-M[1,2],-M[2,2]; return bool(a>0 and c>0 and (IV(a)*IV(c)-IV(b_).sq()).l>0)
    if not nsd(P[0]): return False,'left'
    if not ((P[-1][1:3,1:3]==0).all() or nsd(-P[-1])): return False,'right'
    return True,min(float(p.min()) for p in piv)
DLS=((.01,.015,.015,.04,.03),(.01,.02,.02,.08,.05),(.01,.02,.02,.12,.06),(.01,.03,.03,.16,.12))
def rate2(C,h,Q,Nb=16384,eps=2**-10,Nf=(3.,1.),dls=DLS,hint=None,first=0,log=print):
    """[(mu, dl index, fine, pivot)] for the Q sub-pieces, or raises"""
    F=fields(C,Nb); out=[]; cur=first; fine=6e-4; mu1,mu0=hint if hint else (None,None)
    for q in range(Q):
        sI=IV(np.array([2*q/Q-1]),np.array([2*(q+1)/Q-1])); sm=(2*q+1)/Q-1; su=setup(F,sm); K=su[0]; mI=IV(*arbiv(meanw2(C,arb(sm,1/Q)))); kI=None; done=False
        for a in range(cur,len(dls)):
            dl=dls[a]; ts=lambda mu:ricfloat(*su[3],su[4],mu,eps,dl,Nf,su[2]) is not None
            pr=None if mu1 is None else (mu1*(mu1/mu0) if mu0 else mu1)
            if pr is None or a!=cur: lo,hi=.05*K**4,K**4
            else: lo,hi=.99*pr,1.01*pr
            w=.02
            while not ts(hi): lo=hi; hi*=1+w; w*=2
            w=.02
            while ts(lo): hi=lo; lo*=1-min(w,.5); w*=2
            while hi-lo>.005*hi:
                mm=(lo+hi)/2
                if ts(mm): hi=mm
                else: lo=mm
            mu=float(hi*1.003)
            for fine in ((fine,) if fine<2e-4 else (fine,fine/2,fine/4)):
                gp=genP(su,mu,eps,dl,Nf,fine)
                if gp is None: ok,info=False,'float'; break
                ok,info=ricverify2(*cells2(F,sI,gp[0]),mI,mu,eps,*gp)
                if ok: break
            if ok: done=True; mu0=mu1 if a==cur else None; mu1=mu; cur=a; break
            log(f'   rate: slack {dl} fails at sub-piece {q}: {info}'); fine=6e-4; mu1=mu0=None
        if not done: raise ArithmeticError(f'rate field fails at sub-piece {q}: {info}')
        out.append((mu,cur,fine,info))
    return out,(mu1,mu0),cur

def sub(C,a,b):
    """[cert] Chebyshev coefficients on [a,b] (floats or arbs in [-1,1], exact) of the same polynomials (degree K re-expansion, balls)"""
    K=len(C)-1; a,b=arb(a),arb(b); ent=[]
    for i in range(K+1):
        x=(a+b)/2+(b-a)/2*S.arb_cos_pi(i,K); T0,T1=arb(1),x; row=[T0,T1]
        for k in range(2,K+1): row.append(2*x*row[-1]-row[-2])
        ent+=row[:K+1]
    return (S.cheb_arb(K)*arb_mat(K+1,K+1,ent)*S.mat_from_rows(C)).tolist()
def rateall(C,h,G,Q,**kw):
    """G equal groups of Q sub-pieces; returns the G*Q entries"""
    out=[]; hint=kw.pop('hint',None); cur=kw.pop('first',0)
    for g in range(G):
        Cg=C if G==1 else sub(C,2*g/G-1,2*(g+1)/G-1); r_,hint,cur=rate2(Cg,h/G,Q,hint=hint,first=cur,**kw); out+=r_
    return out,hint,cur
