"""Independent CDF solver [float]: curvature k(sigma,t) on the half curve, s=sigma*mu(t), mu=l(t)/l0, s=0 at alpha=pi (orientation reversed, k_tip>0).
 k_t|sigma = -k_ssss - k^2 k_ss - (w(s)-w(l)s/l) k_s,  w=int_0^s k k_ss = k k_s - int k_s^2,  l'=w(l).
 Galerkin B-splines degree p, k_s=0 essential / k_sss=0 natural at both ends. Radau IIA order 5.
 usage: cdf.py run TAG p c h0 tol KMAX            (adaptive steps; writes step list)
        cdf.py replay TAG REFTAG p c h0 nsub KMAX (same steps, each split in nsub)"""
import sys,os,time,json,math,numpy as np
from scipy.linalg.lapack import dgbtrf,dgbtrs,zgbtrf,zgbtrs
from scipy.linalg import solve_banded
from scipy.interpolate import BSpline
from scipy.integrate._ivp.radau import T as RT,TI as RTI,MU_REAL,MU_COMPLEX,E as RE,C as RC
import g0
SCR='/home/claude/s1spec/step4_indep_scratch/'
# Radau IIA A matrix (textbook)
r6=math.sqrt(6.)
RA=np.array([[(88-7*r6)/360,(296-169*r6)/1800,(-2+3*r6)/225],[(296+169*r6)/1800,(88+7*r6)/360,(-2-3*r6)/225],[(16-r6)/36,(16+r6)/36,1/9]])
def basis(kn,p,x,el,nd):
    """derivs 0..nd of the p+1 B-splines alive on element el (knot index i: kn[i]<=x<kn[i+1]) ; x:(n,) el:(n,) -> (nd+1,n,p+1)  (NURBS-book A2.3 vectorised)"""
    n=len(x); ndu=np.zeros((p+1,p+1,n)); left=np.zeros((p+1,n)); right=np.zeros((p+1,n)); ndu[0,0]=1
    for j in range(1,p+1):
        left[j]=x-kn[el+1-j]; right[j]=kn[el+j]-x; saved=np.zeros(n)
        for r in range(j):
            ndu[j,r]=right[r+1]+left[j-r]; tmp=ndu[r,j-1]/ndu[j,r]
            ndu[r,j]=saved+right[r+1]*tmp; saved=left[j-r]*tmp
        ndu[j,j]=saved
    D=np.zeros((nd+1,n,p+1)); D[0]=ndu[:,p].T
    for r in range(p+1):
        a=np.zeros((2,p+1,n)); a[0,0]=1; s1,s2=0,1
        for k in range(1,nd+1):
            d=np.zeros(n); rk=r-k; pk=p-k
            if r>=k: a[s2,0]=a[s1,0]/ndu[pk+1,rk]; d=a[s2,0]*ndu[rk,pk]
            j1=1 if rk>=-1 else -rk; j2=k-1 if r-1<=pk else p-r
            for j in range(j1,j2+1):
                a[s2,j]=(a[s1,j]-a[s1,j-1])/ndu[pk+1,rk+j]; d=d+a[s2,j]*ndu[rk+j,pk]
            if r<=pk: a[s2,k]=-a[s1,k-1]/ndu[pk+1,r]; d=d+a[s2,k]*ndu[r,pk]
            D[k,:,r]=d; s1,s2=s2,s1
    f=p
    for k in range(1,nd+1): D[k]*=f; f*=p-k
    return D
class Space:
    def __init__(S,br,p):
        S.br=np.asarray(br,float); S.p=p; S.ne=len(br)-1; S.kn=np.r_[[br[0]]*p,br,[br[-1]]*p]; S.nb=S.ne+p
        S.q=q=p+3; x,w=np.polynomial.legendre.leggauss(q); h=np.diff(S.br); S.h=h
        S.x=(S.br[:-1,None]+h[:,None]*(x+1)/2); S.w=h[:,None]*w/2
        # partial integration matrix on reference (exact for degree q-1)
        Vl=np.polynomial.legendre.legvander(x,q-1); Pi=np.linalg.inv(Vl)
        I=np.zeros((q,q))
        for n in range(q):
            c=np.zeros(n+1); c[n]=1; ci=np.polynomial.legendre.legint(c,lbnd=-1); I[:,n]=np.polynomial.legendre.legval(x,ci)
        S.PI=(I@Pi)/2  # times h
        el=np.repeat(np.arange(S.ne)+p,q)
        B=basis(S.kn,p,S.x.ravel(),el,3); S.B=B.reshape(4,S.ne,q,p+1)
        # essential k'(ends)=0 : c0=c1, c_{n-1}=c_{n-2}. dof map
        m=np.arange(S.nb); m[1:]-=1; m[-1]=m[-2]; S.N=S.nb-2
        S.map=m; S.dof=m[np.arange(S.ne)[:,None]+np.arange(p+1)]
        S.kl=p; I_,J_=S.dof[:,:,None],S.dof[:,None,:]
        S.ld=3*p+1; S.bi=((2*p+I_-J_)+S.ld*J_).ravel()  # fortran-order band index with kl fill rows
        S.wB=S.B*S.w[None,:,:,None]
        S.M=S.band(np.einsum('eqi,eqj->eij',S.wB[0],S.B[0],optimize=True))
        S.K=np.einsum('eqi,eqj->eij',S.wB[2],S.B[2],optimize=True)
        S.Mloc=np.einsum('eqi,eqj->eij',S.wB[0],S.B[0],optimize=True)
        S.Mf=dgbtrf(S.M,p,p)[:2]
        S.ends=[basis(S.kn,p,np.array([S.br[0]]),np.array([p]),6)[:,0],basis(S.kn,p,np.array([S.br[-1]]),np.array([p+S.ne-1]),6)[:,0]]
    def band(S,loc): return np.asfortranarray(np.bincount(S.bi,loc.ravel(),minlength=S.ld*S.N).reshape(S.N,S.ld).T)
    def vec(S,loc): return np.bincount(S.dof.ravel(),loc.ravel(),minlength=S.N)
    def Mv(S,c): return S.vec(np.einsum('eij,ej->ei',S.Mloc,c[S.dof]))
    def ev(S,c,nd=3): C=c[S.dof]; return [np.einsum('eqi,ei->eq',S.B[j],C) for j in range(nd+1)]
    def end(S,c,which):  # derivatives 0..6 at an end
        C=c[S.dof[0 if which==0 else -1]]; return S.ends[which]@C
    def full(S,c): return c[S.map]
    def project(S,f):
        r=S.vec(np.einsum('eqi,eq->ei',S.wB[0],f)); return dgbtrs(S.Mf[0],S.p,S.p,r,S.Mf[1])[0]
l0=None
def rhs(S,c,l):
    """weak F(k) (without mass), and [l',xt',xf']"""
    mu=l/l0; k,k1,k2=S.ev(c,2); k1=k1/mu; k2=k2/mu**2
    g=k1*k1; h=S.h*mu; loc=(g@S.PI.T)*h[:,None]; tot=(g*S.w).sum(1)*mu; cum=np.r_[0,np.cumsum(tot)]
    w=k*k1-(cum[:-1,None]+loc); wl=-cum[-1]
    a=w-wl*S.x/l0
    F=-np.einsum('eqi,eq->ei',S.wB[2],k2)/mu**2-np.einsum('eqi,eq->ei',S.wB[0],k*k*k2+a*k1)
    e0=S.end(c,0)/1.; e1=S.end(c,1)
    # orientation: tip T=-i,N=+1 ; far end T=+i? (turning pi) N=-1 ; X'=V N
    return S.vec(F),np.array([wl,-e0[2]/mu**2,e1[2]/mu**2]),(k,k1,k2,a)
def jac(S,st,l):
    mu=l/l0; k,k1,k2,a=st
    R=2*k*k2; loc=-S.K/mu**4
    P=R[:,:,None]*S.B[0]+(k*k/mu**2)[:,:,None]*S.B[2]+(a/mu)[:,:,None]*S.B[1]
    # local part of dw/dk: (dk k1 + k dk1/mu) k1
    P+=(k1*k1)[:,:,None]*S.B[0]+(k*k1/mu)[:,:,None]*S.B[1]
    return S.band(loc-np.einsum('eqi,eqj->eij',S.wB[0],P,optimize=True))
def lenscale(s,k):
    """min over s' of 1/|k(s')|+|s-s'| ; s sorted"""
    r=1/np.maximum(abs(k),1e-3); f=np.minimum.accumulate(r-s)+s; g=np.minimum.accumulate((r+s)[::-1])[::-1]-s
    return np.minimum(f,g)
def refine(S,c,l,cc,safety):
    """dyadic split of elements with h>cc*lenscale*safety; returns new space (or same)"""
    mu=l/l0; k=S.ev(c,0)[0]; L=lenscale(S.x.ravel()*mu,k.ravel()).reshape(S.x.shape).min(1)
    bad=np.where(S.h*mu>cc*L*safety)[0]
    if len(bad)==0: return S,c
    # grade: neighbours within 2 elements at most factor 2 bigger handled by lenscale (Lipschitz)
    cf=S.full(c); t=S.kn; p=S.p
    for e in bad:
        z=(S.br[e]+S.br[e+1])/2; i=np.searchsorted(t,z)-1
        al=(z-t[i-p+1:i+1])/(t[i+1:i+p+1]-t[i-p+1:i+1])
        mid=al*cf[i-p+1:i+1]+(1-al)*cf[i-p:i]
        cf=np.r_[cf[:i-p+1],mid,cf[i:]]; t=np.r_[t[:i+1],z,t[i+1:]]
    S2=Space(t[p:len(t)-p],p); return refine(S2,cf[1:-1],l,cc,safety)
class Stepper:
    def __init__(Q,S,c,l,xt,xf): Q.S,Q.c,Q.y=S,c,np.array([l,xt,xf]); Q.it=0;Q.nst=0; Q.Zold=None; Q.new()
    def new(Q): Q.F,Q.g,Q.st=rhs(Q.S,Q.c,Q.y[0]); Q.J=jac(Q.S,Q.st,Q.y[0])
    def step(Q,h,tolN):
        S=Q.S;p=S.p; Mr=MU_REAL/h; Mc=MU_COMPLEX/h
        lr=dgbtrf(np.asfortranarray(Mr*S.M-Q.J),p,p)[:2]; lc=zgbtrf(np.asfortranarray(Mc*S.M-Q.J),p,p)[:2]; Q.lr=lr
        n=S.N; Z=np.zeros((3,n)); ZY=np.zeros((3,3)); scale=abs(Q.c).max()
        if Q.Zold is not None and Q.Zold[1].shape[1]==n:   # extrapolate collocation polynomial
            ho,Zo=Q.Zold; xs=np.r_[0,RC]; vals=np.vstack([np.zeros(n),Zo])
            for i in range(3):
                x=1+RC[i]*h/ho; L=np.array([np.prod([(x-xs[m])/(xs[j]-xs[m]) for m in range(4) if m!=j]) for j in range(4)])
                Z[i]=L@vals-Zo[2]
        ok=False; old=None; hist=[]
        for it in range(25):
            Q.it+=1
            FF=[];GG=[]
            for i in range(3):
                f,g,_=rhs(S,Q.c+Z[i],Q.y[0]+ZY[i,0]); FF.append(f); GG.append(g)
            FF=np.array(FF); ZY=h*(RA@np.array(GG))
            Wn=RTI@Z; MW=np.array([S.Mv(Wn[0]),S.Mv(Wn[1]),S.Mv(Wn[2])]); R=RTI@FF
            rr=R[0]-Mr*MW[0]; rc=R[1]+1j*R[2]-Mc*(MW[1]+1j*MW[2])
            dr=dgbtrs(lr[0],p,p,rr,lr[1])[0]; dc=zgbtrs(lc[0],p,p,rc,lc[1])[0]
            dZ=RT@np.array([dr,dc.real,dc.imag]); Z+=dZ; d=abs(dZ*Q.wt).max(); hist.append(d)
            if not np.isfinite(d) or (it>8 and d>1e3*tolN and d>0.7*old): break
            if d<tolN or (old is not None and d>0.3*old and d<1e3*tolN): ok=True; Q.stag=max(getattr(Q,'stag',0),d); break
            old=d
        Q.hist=hist
        if not ok: return None
        # final consistent evaluation for the scalars at converged stages
        GG=np.array([rhs(S,Q.c+Z[i],Q.y[0]+ZY[i,0])[1] for i in range(3)]); ZY=h*(RA@GG)
        ZE=(RE@Z)/h; e=dgbtrs(lr[0],p,p,Q.F+S.Mv(ZE),lr[1])[0]; err=abs(e*Q.wt).max()
        if err>1: pass
        return Z,ZY,err
    def weights(Q):   # local relative weight 1/max(|k|,1/lenscale) on dofs via greville
        S=Q.S; cf=abs(Q.c); s=np.array([S.kn[i+1:i+S.p+1].mean() for i in range(S.nb)])[1:-1]*Q.y[0]/l0
        Q.wt=lenscale(s,Q.c)
    def accept(Q,h,Z,ZY): Q.c=Q.c+Z[2]; Q.y=Q.y+ZY[2]; Q.Zold=(h,Z); Q.nst+=1; Q.new()
def diag(S,c,l,xt,xf):
    """turning, closure, x_far mismatch, half area by integration of the angle"""
    mu=l/l0; k=S.ev(c,0)[0]; h=S.h*mu; loc=(k@S.PI.T)*h[:,None]; tot=(k*S.w).sum(1)*mu; cum=np.r_[0,np.cumsum(tot)]
    th=cum[:-1,None]+loc   # angle from the tip direction -pi/2
    W=S.w*mu; cx=np.sin(th); cy=-np.cos(th)  # T=exp(i(-pi/2+th))
    X=(cx@S.PI.T)*h[:,None]+np.r_[0,np.cumsum((cx*W).sum(1))][:-1,None]; Y=(cy@S.PI.T)*h[:,None]+np.r_[0,np.cumsum((cy*W).sum(1))][:-1,None]
    area=((X*cy-Y*cx)*W).sum()/2*2   # full curve = 2*half (signed, orientation of the run)
    # half-curve sector from tip; closing chord lies on the axis -> no contribution (origin = tip, on axis)
    return dict(turn=float(cum[-1]),close=float((cy*W).sum()),dx=float((cx*W).sum()-(xf-xt)),area=float(area))
def initial(p,cc,h0):
    global l0
    L0,X0,b=g0.load(); l0=L0/2
    ne=int(math.ceil(l0/h0)); S=Space(np.linspace(0,l0,ne+1),p)
    def kini(S): a=np.pi-S.x.ravel()*2*np.pi/L0; return -g0.phi_k(a,L0,b)[1][0].reshape(S.x.shape)
    k=kini(S); c=S.project(k)
    for _ in range(20):
        S2,_c=refine(S,c,l0,cc,1.)
        if S2 is S: break
        S=S2; c=S.project(kini(S))
    k=kini(S); print('init elements',S.ne,'proj err',abs(S.ev(c,0)[0]-k).max(),flush=True)
    xg,wg=np.polynomial.legendre.leggauss(12); e=np.linspace(0,np.pi,1601); hh=e[1]-e[0]; a=(e[:-1,None]+hh*(xg+1)/2).ravel()
    ph=g0.phi_k(a,L0,b)[0]; dx=L0/2/np.pi*(np.tile(wg*hh/2,1600)@np.sin(ph))
    return S,c,l0,X0+dx,X0
def twosum(a,b): s=a+b; bb=s-a; return s,(a-(s-bb))+(b-bb)
def main():
    mode,tag=sys.argv[1:3]; global l0
    if mode=='run': p,cc,h0,tol,KMAX=int(sys.argv[3]),*map(float,sys.argv[4:8]); ref=None; nsub=1
    else:
        ref=np.load(SCR+sys.argv[3]+'_steps.npy'); rr=np.load(SCR+sys.argv[3]+'_rows.npy'); ref=ref*rr[:len(ref),2]**4;  # rescaled steps h*k_tip^4
        p,cc,h0,nsub,KMAX=int(sys.argv[4]),float(sys.argv[5]),float(sys.argv[6]),int(sys.argv[7]),float(sys.argv[8]); tol=1e-9
    open(SCR+tag+'.pid','w').write(str(os.getpid()))
    ck=SCR+tag+'_ck.npz'; rows=[];steps=[]
    if os.path.exists(ck):
        z=np.load(ck); l0=float(z['l0']); S=Space(z['br'],p); c=z['c']; y=z['y']; th,tl=z['t']; h=float(z['h']); rows=z['rows'].tolist(); steps=z['steps'].tolist()
    else:
        S,c,l,xt,xf=initial(p,cc,h0); y=[l,xt,xf]; th,tl=0.,0.; h=1e-5   # clock 0 at Gamma_0 (Lean F0)
    Q=Stepper(S,c,*y); Q.weights(); t0=time.time(); last=t0; i=len(steps); rej=0
    snapK=[float(v) for v in (3,5,10,29.352874545326,100,300,1000,3000,1e4,2.27e4,2.32e4,2.38e4)]
    def row():
        S=Q.S; mu=Q.y[0]/l0; e0=S.end(Q.c,0); e1=S.end(Q.c,1); 
        k0=e0[0]; k0t=-e0[4]/mu**4-k0**2*e0[2]/mu**2
        rows.append([th,tl,k0,k0t,*Q.y,e1[0],-e1[4]/mu**4-e1[0]**2*e1[2]/mu**2,abs(Q.c).max(),S.N,h,*Q.g])
    def save():
        np.savez(ck+'.tmp.npz',l0=l0,br=Q.S.br,c=Q.c,y=Q.y,t=[th,tl],h=h,rows=np.array(rows),steps=np.array(steps)); os.replace(ck+'.tmp.npz',ck)
        np.save(SCR+tag+'_steps.npy',np.array(steps)); np.save(SCR+tag+'_rows.npy',np.array(rows))
    if not rows: row()
    done=False; early=[]
    while not done:
        if ref is not None:
            if i>=len(ref): break  # (KMAX normally reached first)
            h=ref[i]/nsub/Q.S.end(Q.c,0)[0]**4
        nn=nsub
        for _ in range(nn):
            while True:
                r=Q.step(h,1e-12)
                if r is None and Q.Zold is not None:
                    print('  retry from Z=0 at step',i,'t',th,'h',h,'hold',Q.Zold[0],'k0',Q.c[0],'N',Q.S.N,'hist',['%.1e'%v for v in Q.hist[:5]],flush=True); Q.Zold=None; r=Q.step(h,1e-12)
                if r is None:
                    if ref is not None: print(i,h,th,Q.hist); raise SystemExit('newton fail in replay')
                    h*=0.5; rej+=1; Q.Zold=None
                    if h<1e-24: raise SystemExit('step underflow')
                    continue
                Z,ZY,err=r
                if ref is None and err>tol: h*=max(0.2,0.9*(tol/err)**0.25); rej+=1; continue
                break
            Q.accept(h,Z,ZY); th,e=twosum(th,h); tl+=e; Q.weights()
            row()
            if th<0.01: early.append((th,Q.c.copy(),Q.y.copy(),Q.S.br.copy()))
            elif early: import pickle; pickle.dump((p,l0,early),open(SCR+tag+'_early.pkl','wb')); early=[]
            for K in snapK:
                if rows[-2][2]<K<=rows[-1][2]:
                    for nm,cx,yx in (('',Q.c,Q.y),):
                        np.savez(SCR+tag+'_snap%g.npz'%K,br=Q.S.br,p=p,c=cx,y=yx,l0=l0,t=[th,tl])
        steps.append(h*nsub); i+=1
        if ref is None: h*=min(1.5,max(0.3,0.9*(tol/max(err,1e-300))**0.25))
        S2,c2=refine(Q.S,Q.c,Q.y[0],cc,1.)
        if S2 is not Q.S: Q.S,Q.c=S2,c2; Q.Zold=None; Q.new(); Q.weights()
        if Q.c[0]>KMAX: done=True
        if i%250==0 or done:
            d=diag(Q.S,Q.c,*Q.y); print(i,'t',repr(th),'h %.3e'%h,'k0 %.8g kmax %.6g'%(rows[-1][2],rows[-1][9]),'l',repr(float(Q.y[0])),'N',Q.S.N,'it/st %.1f'%(Q.it/Q.nst),'rej',rej,'%.0fs'%(time.time()-t0),'stag %.1e'%getattr(Q,'stag',0),{a:float('%.4g'%v) if a!='area' else v for a,v in d.items()},flush=True)
        if time.time()-last>120 or done: save(); last=time.time()
    save(); print('DONE',flush=True)
if __name__=='__main__': main()
