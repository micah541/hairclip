"""P1X gate, one slab: high precision centre + the complete finite certificate of the energy route.
[cert] parts: residual(), rates(), sups(), chain().  Float parts only produce the centre and the free parameters."""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from gam0 import *
import resource,gc
from scipy.linalg import lu_factor,lu_solve
from scipy.sparse.linalg import LinearOperator,gmres
def ub(x):
    a=fin(x); v=float(np.nextafter(float(S._ub(a)),np.inf))
    if not math.isfinite(v): raise ArithmeticError('non-finite ub')
    return v
def rss(): return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
class Col2:
    """memory-light float collocation solver (float32 preconditioner)"""
    def __init__(self,fm,h,K,U,Mf,Ms):
        self.fm,self.h,self.K,self.Mf,self.Ms=fm,h,K,Mf,Ms; self.x,self.D=S.cheb(K); M=fm.M; nn=K+1; D2=2/h*self.D
        self.fl=[fm.fields(U[i]) for i in range(nn)]
        A=np.zeros((nn*Mf,nn*Mf),np.float32,order='F')
        for i in range(nn):
            for j in range(nn): A[np.arange(Mf)+i*Mf,np.arange(Mf)+j*Mf]=D2[i,j]
        E=np.eye(M)[:Mf] if M<1500 else None
        for i in range(nn):
            fl=tuple(g[None] for g in self.fl[i]); B=np.empty((Mf,Mf))
            for a in range(0,Mf,16):
                e=np.zeros((1,min(16,Mf-a),M)); e[0,np.arange(e.shape[1]),a+np.arange(e.shape[1])]=1
                B[:,a:a+16]=fm.Japply(fl,e)[0,:,:Mf].T
            blk=np.diag(fm.lam[:Mf])-B
            if i<K: A[i*Mf:(i+1)*Mf,i*Mf:(i+1)*Mf]+=blk.astype(np.float32)
            else:
                for n in range(Mf):
                    r=K*Mf+n
                    if n<Ms: A[r,:]=0; A[r,r]=1
                    else: A[r,K*Mf:]+=blk[n].astype(np.float32)
        self.sc=1/np.abs(A).max(axis=1); A*=self.sc[:,None]
        self.lu=lu_factor(A,overwrite_a=True,check_finite=False); self.Ai=[]
        for a in range(Mf,M,256):
            b=min(M,a+256); Ah=np.broadcast_to(D2,(b-a,nn,nn)).copy(); Ah[:,np.arange(nn),np.arange(nn)]+=fm.lam[a:b,None]
            ic=np.arange(a,b)<Ms; Ah[ic,K,:]=0; Ah[ic,K,K]=1; self.Ai.append((a,b,np.linalg.inv(Ah).astype(np.float32)))
        self.its=0
    def apply(self,d):
        self.its+=1; J=np.stack([self.fm.Japply(tuple(g[None] for g in self.fl[i]),d[i][None,None])[0,0] for i in range(self.K+1)])
        o=2/self.h*(self.D@d)+self.fm.lam*d-J; o[self.K,:self.Ms]=d[self.K,:self.Ms]; return o
    def prec(self,r):
        K,Mf=self.K,self.Mf; o=np.empty_like(r); s=np.abs(r).max() or 1.
        o[:,:Mf]=lu_solve(self.lu,(r[:,:Mf].reshape(-1)/s*self.sc).astype(np.float32),check_finite=False).reshape(K+1,Mf)*s
        for a,b,Ai in self.Ai: o[:,a:b]=np.einsum('nij,jn->in',Ai,r[:,a:b])
        return o
    def solve(self,rhs,tol=1e-12):
        sh=rhs.shape;N=rhs.size
        # row scaling: work with preconditioned residual (left preconditioning, stiff rows)
        Op=LinearOperator((N,N),matvec=lambda v:self.prec(self.apply(v.reshape(sh))).ravel())
        b=self.prec(rhs).ravel(); s=np.abs(b).max()
        if s==0: return np.zeros(sh)
        x,_=gmres(Op,b/s,rtol=tol,atol=0,restart=40,maxiter=3); return x.reshape(sh)*s
def fmat(Ua): return np.array([[f(x) for x in r] for r in Ua])
def solve2(x0,h,K,M,Mf=60,npol=6,tol=0.,U0=None,log=print):
    x0=(list(x0)+[arb(0)]*M)[:M]; fm=S.FM(M); xf=np.array([f(v) for v in x0]); harb=arb(h); Ms=int(np.sum(fm.lam*h<=8.*K*K))
    lam=[arb(n)**4-arb(n)**2 for n in range(1,M+1)]; t=time.time()
    U=np.tile(xf,(K+1,1)) if U0 is None else U0
    x,D=S.cheb(K)
    for it in range(12):
        c=Col2(fm,h,K,U,Mf,Ms); F=2/h*(D@U)+fm.lam*U-np.stack([fm.N(U[i]) for i in range(K+1)]); F[K,:Ms]=U[K,:Ms]-xf[:Ms]
        d=c.solve(-F,1e-9); U=U+d; e=np.abs(d).max(); log(f'   newton {it}: |d|={e:.1e} its={c.its} t={time.time()-t:.0f}s rss={rss()}')
        if e<1e-9: break
        del c; gc.collect()
    V=S.cheb_arb(K); Dm=S.teval_arb(K,K,True)*V
    Ua=[[arb(float(v)) for v in r] for r in U]
    for n in range(Ms): Ua[K][n]=x0[n]
    pol=[]
    for it in range(npol+1):
        DU=(Dm*S.mat_from_rows(Ua)).tolist(); Ff=np.empty((K+1,M)); sc=None; Fa=[]
        for i in range(K+1):
            Ni=S.N_arb(Ua[i]); r=[(DU[i][n]*2/harb+Ua[i][n]*lam[n]-Ni[n]) for n in range(M)]
            if i==K:
                for n in range(Ms): r[n]=Ua[K][n]-x0[n]
            m=max(ub(v) for v in r); Fa.append((r,m)) if False else None
            Ff[i]=[f(v) if abs(f(v))>1e-290 else 0. for v in r]
        del DU
        pol.append(np.abs(Ff[:K]).max()); log(f'   polish {it}: |F|={pol[-1]:.1e} t={time.time()-t:.0f}s rss={rss()}')
        if it==npol or pol[-1]<tol: break
        s=pol[-1]; d=c.solve(-Ff/s,1e-13); sa=arb(float(s))
        for i in range(K+1):
            u=Ua[i]
            for n in range(M): u[n]=arb((u[n]+arb(float(d[i,n]))*sa).mid())
    del c; gc.collect()
    C=[[arb(v.mid()) for v in r] for r in (V*S.mat_from_rows(Ua)).tolist()]
    return C,pol,Ms
def residual2(C,h,ps=(0,3)):
    """[cert] sup_s |d^p rho(s)|_{L2(0,pi)}; rho is a polynomial of degree <=3K in s; nodes + Lebesgue constant 1+(2/pi)log(n+1) of
    Chebyshev-Lobatto interpolation (norm-valued version is immediate from the scalar one)"""
    fin(h)
    for row in C:
        for c in row: fin(c)
    K=len(C)-1;M=len(C[0]);n3=3*K;harb=arb(h);CM=S.mat_from_rows(C); lam=[arb(n)**4-arb(n)**2 for n in range(1,M+1)]
    T=S.teval_arb(K,n3); dT=S.teval_arb(K,n3,True); mx={p:0. for p in ps}; tail=0.
    for i in range(n3+1):
        r1=arb_mat(1,K+1,[T[i,j] for j in range(K+1)])*CM; r2=arb_mat(1,K+1,[dT[i,j] for j in range(K+1)])*CM
        u=[r1[0,n] for n in range(M)]; N=S.N_arb(u); r=[((r2[0,n]*2/harb+u[n]*lam[n]) if n<M else arb(0))-N[n] for n in range(3*M)]
        for v in r: fin(v)
        for p in ps: mx[p]=max(mx[p],l2(r,p))
        tail=max(tail,l2([arb(0)]*M+r[M:],0))
    Lb=1+2/arb.pi()*arb(n3+1).log()
    return {p:ub(Lb*arb(v)) for p,v in mx.items()},tail
def sups(C):
    """[cert] T_j >= sup |theta^(j)|, j=1..5, l1 bound"""
    for row in C:
        for c in row: fin(c)
    K=len(C)-1;M=len(C[0]); a=[sum((abs(C[k][n]) for k in range(K+1)),arb(0)) for n in range(M)]
    return a,[ub((1 if j==1 else 0)+sum((x*arb(n+1)**j for n,x in enumerate(a)),arb(0))) for j in range(1,6)]
def rates(C,h,P,Ng,ds=((.45,.03),(.7,.03),(1.1,.01),(1.1,.1),(1.8,.01),(1.8,.1),(1.8,.3),(3.,.3)),eps=1e-3):
    """[cert] mu_q, q<P: rate on the q-th time piece, cells of width pi/Ng.  Conditions checked, E=1/(1-eps),
       d(x)=da/((k/Kd)^2+db), Kd an integer:  b=E(1+d)k^4/4+w^2/2+k k2+m/2, p=mu-b>0, int E(1+1/d) w^2 kappa <=1, kappa=int_0^x (y/pi)^2 k^2/p+int_x^pi (1-y/pi)^2k^2/p"""
    old=ctx.prec; K=len(C)-1;M=len(C[0])
    nz=max(n for n in range(M) if max(ub(C[k][n]) for k in range(K+1))*(n+1)**5>1e-9)+1
    Cl=[[arb(x) for x in r[:nz]] for r in C]
    tl=1e-300+ub(sum((sum((abs(C[k][n]) for k in range(K+1)),arb(0))*arb(n+1)**5 for n in range(nz,M)),arb(0)))
    ctx.prec=80; Kc=[k for k in range(K+1) if max(ub(x) for x in Cl[k])>1e-22]; 
    N2=2*Ng; pi=float(np.pi); dl=arb(1)/P
    # T_k'' bound: sup |u_tt| (in x-variable of [-1,1]) <= sum |C_k| k^2(k^2-1)/3
    btt=[sum((abs(Cl[k][n])*arb(k*k*(k*k-1))/3 for k in range(2,K+1)),arb(0)) for n in range(nz)]
    out=[]
    B=[ub(sum((btt[n]*arb(n+1)**p for n in range(nz)),arb(0))) for p in range(1,5)]
    sl1=[ub(sum((sum((abs(Cl[k][n]) for k in range(K+1)),arb(0))*arb(n+1)**p for n in range(nz)),arb(0))) for p in range(1,6)]
    dx=np.pi/Ng*(1+1e-12)
    for q in range(P):
        xm=arb(-1)+(2*q+1)*dl; # value and derivative at xm
        T0,T1=[arb(1),xm],[arb(0),arb(1)]
        for k in range(2,K+1): T0.append(2*xm*T0[-1]-T0[-2]); T1.append(2*T0[k-1]+2*xm*T1[-1]-T1[-2])
        a=[sum((T0[k]*Cl[k][n] for k in Kc),arb(0)) for n in range(nz)]; da=[sum((T1[k]*Cl[k][n] for k in Kc),arb(0)) for n in range(nz)]
        def grid(co,p):
            X=[acb(0)]*N2
            for n,c in enumerate(co,1): X[n]=acb((1,acb(0,1),-1,acb(0,-1))[(p-1)%4]*1)*c*arb(n)**p
            # sum c n^p Re( i^(p-1) e^{inx}) = d^p of sin(nx); dft uses e^{-inx}: conj
            X=[z.conjugate() for z in X] if hasattr(acb,'conjugate') else X
            v=acb.dft(X)[:Ng+1]; return np.array([f(z.real) for z in v]),max(ub(z.real.rad()) for z in v)
        G=[grid(a,p) for p in range(1,5)]; H=[grid(da,p) for p in range(1,4)]
        def cell(p):   # enclosure of d^p on cell j=[x_j,x_{j+1}] for the whole time piece
            v,rv=G[p-1]; g,rg=G[p]; s2=sl1[p+1] if p<4 else 0
            lo=np.minimum(v[:-1],v[1:]); hi=np.maximum(v[:-1],v[1:]); e=dx*dx/8*s2+rv
            D=float(dl)*(1+1e-14); hh=np.maximum(np.abs(H[p-1][0][:-1]),np.abs(H[p-1][0][1:]))+dx*sl1tt[p]+H[p-1][1]
            r=e+D*hh+D*D/2*B[p-1]+tl; return lo-r*(1+1e-12),hi+r*(1+1e-12)
        sl1tt={}
        for p in range(1,4):
            sl1tt[p]=ub(sum((sum((abs(Cl[k][n])*k*k for k in range(K+1)),arb(0))*arb(n+1)**(p+1) for n in range(nz)),arb(0)))/2
        e=1e-11
        k1=cell(1); k1=(k1[0]+1-1e-14*(1+abs(k1[0])),k1[1]+1+1e-14*(1+abs(k1[1]))); w=cell(2); k2=cell(3)
        ka=np.maximum(abs(k1[0]),abs(k1[1])); wa=np.maximum(abs(w[0]),abs(w[1])); w2=wa*wa
        kk=np.max([k1[i]*k2[j] for i in(0,1) for j in(0,1)],axis=0)
        xl=np.pi/Ng*np.arange(Ng)*(1-1e-12); xr=np.pi/Ng*np.arange(1,Ng+1)*(1+1e-12)
        m=w2.sum()*dx/np.pi*(1+e); best=None; Kd=float(np.ceil(ka.max())); E=1/(1-eps)*(1+1e-15)
        kmin=np.where(k1[0]*k1[1]<=0,0.,np.minimum(abs(k1[0]),abs(k1[1])))
        for d in ds:
            du=d[0]/((kmin/Kd)**2*(1-e)+d[1])*(1+e); dlow=d[0]/((ka/Kd)**2*(1+e)+d[1])*(1-e)
            b=(E*(1+du)*ka**4/4+w2/2+np.maximum(kk,0)*(1+e)+np.minimum(kk,0)*(1-e)+m/2); b=b+abs(b)*e
            def ok(mu):
                p=(mu-b)*(1-e)
                if p.min()<=0: return False
                c=ka*ka/p; c1=np.cumsum(c*(xr/np.pi)**2)*dx; t=c*(1-xl/np.pi)**2; c2=np.cumsum(t[::-1])[::-1]*dx
                return E*(w2*(1+1/dlow)*(c1+c2)).sum()*dx*(1+1e-8)<=1
            lo=b.max(); hi=lo+4*ka.max()**4
            while not ok(hi): hi*=2
            for _ in range(28):
                mm=(lo+hi)/2
                if ok(mm): hi=mm
                else: lo=mm
            if best is None or hi<best[0]: best=(hi,d,Kd)
        out.append(best)
    ctx.prec=old; return out
