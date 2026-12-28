"""P1X round 2: fast centre solver.  Float parts produce the centre only; [cert] parts: residual3, sups, jumps, length (arb)."""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *
from scipy.fft import rfft as Rf,irfft as Ir,next_fast_len
from math import comb,log10
class FM2:
    """sine-class Galerkin model, fast transform length, batches over all leading axes"""
    def __init__(s,M):
        s.M=M; s.Ng=next_fast_len(4*M+8,True); s.Ng+=0 if s.Ng%2==0 else 0
        while s.Ng%2: s.Ng=next_fast_len(s.Ng+1,True)
        s.k=np.arange(s.Ng//2+1,dtype=float); s.n=np.arange(1,M+1,dtype=float); s.lam=s.n**4-s.n**2; kk=s.k.copy(); kk[0]=1; s.inv=1/(1j*kk); s.inv[0]=0
    def spec(s,U): X=np.zeros(U.shape[:-1]+(s.Ng//2+1,),complex); X[...,1:s.M+1]=-.5j*s.Ng*U; return X
    def sin_of(s,X): return -2*X[...,1:s.M+1].imag/s.Ng
    def fields(s,U):
        X=s.spec(U); v=Ir(1j*s.k*X,s.Ng); w=Ir(-(s.k**2)*X,s.Ng); Y=Rf(w*w); Y[...,0]=0; return v,w,Ir(Y*s.inv,s.Ng)
    def N(s,U): v,w,W=s.fields(U); return s.sin_of(-1j*s.k*Rf(v*v+v**3/3)+Rf((1+v)*W))
    def J(s,f,E):
        v,w,W=f; X=s.spec(E); e=Ir(1j*s.k*X,s.Ng); t=Ir(-(s.k**2)*X,s.Ng); Y=Rf(2*w*t); Y[...,0]=0; Y=Ir(Y*s.inv,s.Ng)
        return s.sin_of(-1j*s.k*Rf((2*v+v*v)*e)+Rf(e*W+(1+v)*Y))
class Col3:
    """collocation Jacobian; GMRES in the unknown (1+lam h) d, so that the residual of the stiff modes is reduced equally"""
    def __init__(s,fm,h,K,U,Mf,Ms):
        s.fm,s.h,s.K,s.Mf,s.Ms=fm,h,K,Mf,Ms; x,s.D=S.cheb(K); M=fm.M; nn=K+1; D2=2/h*s.D; s.wt=1+fm.lam*h; s.set(U)
        A=np.zeros((nn*Mf,nn*Mf),np.float32,order='F'); ar=np.arange(Mf)
        for i in range(nn):
            for j in range(nn): A[ar+i*Mf,ar+j*Mf]=D2[i,j]
        for i in range(nn):
            fl=tuple(g[i][None] for g in s.fl); B=np.empty((Mf,Mf))
            for a in range(0,Mf,16):
                b=min(16,Mf-a); e=np.zeros((b,M)); e[np.arange(b),a+np.arange(b)]=1; B[:,a:a+16]=fm.J(fl,e)[:,:Mf].T
            blk=(np.diag(fm.lam[:Mf])-B).astype(np.float32)
            if i<K: A[i*Mf:(i+1)*Mf,i*Mf:(i+1)*Mf]+=blk
            else:
                for n in range(Mf):
                    r=K*Mf+n
                    if n<Ms: A[r,:]=0; A[r,r]=1
                    else: A[r,K*Mf:]+=blk[n]
        s.sc=1/np.abs(A).max(axis=1); A*=s.sc[:,None]; s.lu=lu_factor(A,overwrite_a=True,check_finite=False); s.Ai=[]
        for a in range(Mf,M,256):
            b=min(M,a+256); H=np.broadcast_to(D2,(b-a,nn,nn)).copy(); H[:,np.arange(nn),np.arange(nn)]+=fm.lam[a:b,None]
            ic=np.arange(a,b)<Ms; H[ic,K,:]=0; H[ic,K,K]=1; s.Ai.append((a,b,np.linalg.inv(H).astype(np.float32)))
        s.its=0
    def set(s,U): s.fl=s.fm.fields(U)
    def apply(s,d):
        s.its+=1; o=2/s.h*(s.D@d)+s.fm.lam*d-s.fm.J(s.fl,d); o[s.K,:s.Ms]=d[s.K,:s.Ms]; return o
    def prec(s,r):
        K,Mf=s.K,s.Mf; o=np.empty_like(r); m=np.abs(r).max() or 1.
        o[:,:Mf]=lu_solve(s.lu,(r[:,:Mf].reshape(-1)/m*s.sc).astype(np.float32),check_finite=False).reshape(K+1,Mf)*m
        for a,b,Ai in s.Ai: o[:,a:b]=np.einsum('nij,jn->in',Ai,r[:,a:b],optimize=True)
        return o
    def solve(s,rhs,tol=1e-12):
        sh=rhs.shape;N=rhs.size; w=s.wt; Op=LinearOperator((N,N),matvec=lambda v:(w*s.prec(s.apply(v.reshape(sh)/w))).ravel())
        b=(w*s.prec(rhs)).ravel(); m=np.abs(b).max()
        if m==0: return np.zeros(sh)
        x,_=gmres(Op,b/m,rtol=tol,atol=0,restart=40,maxiter=1); return x.reshape(sh)*m/w
def refsolve(c,rhs,tol=1e-14):
    """iterative refinement: the float32 preconditioner input limits one GMRES solve to about 1e-7 relative"""
    d=c.solve(rhs,1e-10); m=np.abs(rhs).max(); last=np.inf
    for _ in range(3):
        r=rhs-c.apply(d); q=np.abs(r).max()/m
        if q<tol or q>.1*last: break
        last=q; d=d+c.solve(r,1e-10)
    return d
def bits(d): return int(3.33*d+20)
def solve3(x0,h,K,M,ftol,prec,Mf=60,U0=None,log=print,maxpol=14):
    """h exact arb; ftol: bound wanted for max over the nodes of |rho|_{L2} (float); returns C (fixed point, prec bits after the point), history"""
    setprec(prec); hf=f(h); x0=(list(x0)+[arb(0)]*M)[:M]; fm=FM2(M); xf=np.array([f(v) for v in x0]); Ms=int(np.sum(fm.lam*hf<=8.*K*K)); Mf=min(Mf,M)
    t=time.time(); U=np.tile(xf,(K+1,1)) if U0 is None else U0; x,D=S.cheb(K); wL=np.sqrt(np.pi/2); c=None; last=None
    for it in range(14):
        F=2/hf*(D@U)+fm.lam*U-fm.N(U); F[K,:Ms]=U[K,:Ms]-xf[:Ms]
        if c is None or last>1e-4: c=None; c=Col3(fm,hf,K,U,Mf,Ms)
        else: c.set(U)
        d=c.solve(-F,1e-9); U=U+d; e=np.abs(d).max(); last=e; log(f'   newton {it}: |d|={e:.1e} its={c.its} t={time.time()-t:.0f}s')
        if not np.isfinite(e) or e>1e3: raise ArithmeticError('newton diverges')
        if e<1e-9: break
    else: raise ArithmeticError('newton does not converge')
    c.set(U); V=S.cheb_arb(K); Dm=S.teval_arb(K,K,True)*V; lam=[arb(n)**4-arb(n)**2 for n in range(1,M+1)]
    Ua=[[arb(float(v)) for v in r] for r in U]; pol=[]; two=arb(2)/h
    for n in range(Ms): Ua[K][n]=x0[n]
    lF=0.
    for it in range(maxpol+1):
        p=min(prec,bits(-lF+36+max(0,log10(1/hf))/2)); ctx.prec=p            # only the size of the next correction depends on this
        DU=(Dm*S.mat_from_rows(Ua)); Ff=np.empty((K+1,M))
        for i in range(K+1):
            Ni=S.N_arb(Ua[i]); r=[(DU[i,n]*two+Ua[i][n]*lam[n]-Ni[n]) for n in range(M)]
            if i==K:
                for n in range(Ms): r[n]=Ua[K][n]-x0[n]
            Ff[i]=[f(v) if abs(f(v))>1e-290 else 0. for v in r]
        ctx.prec=prec; q=wL*np.sqrt((Ff[:K]**2).sum(axis=1)).max(); pol.append(q); log(f'   polish {it}: |F|_2={q:.1e} bits={p} its={c.its} t={time.time()-t:.0f}s rss={rss()}')
        if not np.isfinite(q): raise ArithmeticError('polish not finite')
        if q<ftol: break
        if it==maxpol or (it>2 and q>.3*pol[-2]): log('   polish stalls'); break
        lF=log10(max(q,1e-280)); s=np.abs(Ff).max(); d=refsolve(c,-Ff/s); sa=arb(float(s))
        for i in range(K+1):
            u=Ua[i]
            for n in range(M): u[n]=arb((u[n]+arb(float(d[i,n]))*sa).mid())
    del c,U,Ff; M_ua=S.mat_from_rows(Ua); del Ua; C_mat=V*M_ua; del M_ua,V,Dm; gc.collect()
    CI=[[fixp(C_mat[i,j],prec) for j in range(M)] for i in range(K+1)]
    del C_mat; gc.collect()
    return CI,pol,Ms
def fixp(v,prec):
    m,e=v.mid().man_exp(); m,e=int(m),int(e)+prec; return m<<e if e>=0 else (m+(1<<(-e-1)))>>(-e)
def toarb(CI,prec):
    """exact (call with ctx.prec large enough; asserted)"""
    C=[[arb((v,-prec)) for v in r] for r in CI]; assert all(x.rad()==0 and x.is_finite() for r in C for x in r); return C
def tails(C,ps=(0,3)):
    """[cert] list t[p][n]: sum over m>n of |d^p coefficient of T_m of rho|_{sup}; only the quadratic and cubic terms, l1 (Wiener) norms, multinomial Leibniz"""
    from flint import arb_poly
    for row in C:
        for c in row: fin(c)
    K=len(C)-1; M=len(C[0]); W=[[arb(n+1)**q for n in range(M)] for q in range(0,7)]; A=S.mat_from_rows([[abs(c) for c in r] for r in C]); 
    B=(A*arb_mat(M,7,[W[q][n] for n in range(M) for q in range(7)])).tolist(); a=[arb_poly([B[k][q] for k in range(K+1)]) for q in range(7)]   # a[q]: degree k -> sum n^q |C_kn|
    out={}
    for p in ps:
        s=arb_poly([arb(0)]); P=p+1
        for q in range(P+1): s+=comb(P,q)*a[1+q]*a[1+P-q]                                             # d^{p+1} v^2
        for q in range(P+1):
            for r in range(P-q+1): s+=arb(comb(P,q)*comb(P-q,r))/3*a[1+q]*a[1+r]*a[1+P-q-r]            # d^{p+1} v^3/3
        ww=lambda r: sum((comb(max(r-1,0),q)*a[2+q]*a[2+max(r-1,0)-q] for q in range(max(r-1,0)+1)),arb_poly([arb(0)]))   # d^r dinv(w^2-mean)
        s+=ww(p)
        for q in range(p+1): s+=comb(p,q)*a[1+q]*ww(p-q)
        c=s.coeffs(); t=[arb(0)]*(len(c)+1)
        for m in range(len(c)-1,-1,-1): t[m]=fin(t[m+1]+c[m])
        out[p]=t           # t[m]=sum_{>=m}
    return out
def residual3(C,h,want):
    """[cert] {p: sup_s |d^p rho(s)|_2}, p=0,3; n+1 Lobatto nodes, n<=3K, aliasing error 2 sqrt(pi) sum_{m>n}; want={p: absolute size that does not matter}"""
    fin(h)
    for row in C:
        for c in row: fin(c)
    K=len(C)-1;M=len(C[0]); tl=tails(C); n=K+1; pi=arb.pi(); E=lambda p,n: 2*pi.sqrt()*tl[p][n+1] if n<3*K else arb(0)
    while n<3*K and not all(ub(E(p,n))<want[p] for p in want): n+=1
    CM=S.mat_from_rows(C); lam=[arb(j)**4-arb(j)**2 for j in range(1,M+1)]; T_m=S.teval_arb(K,n); dT_m=S.teval_arb(K,n,True)
    mx={0:0.,3:0.}; tail=0.; two=arb(2)/fin(h); w3=[arb(j)**6 for j in range(1,3*M+1)]; mid=0.
    for i in range(n+1):
        u_m=arb_mat(1,K+1,[T_m[i,k] for k in range(K+1)])*CM; du_m=arb_mat(1,K+1,[dT_m[i,k] for k in range(K+1)])*CM
        u=[u_m[0,j] for j in range(M)]; N=S.N_arb(u); r=[(du_m[0,j]*two+u[j]*lam[j] if j<M else arb(0))-N[j] for j in range(3*M)]; del u_m,du_m
        for v in r: fin(v)
        r2=[fin(x*x) for x in r]
        a,b=fin(sum(r2[:M],arb(0))),fin(sum(r2[M:],arb(0))); c=fin(sum((x*y for x,y in zip(r2,w3)),arb(0))); g=lambda z: ub((pi/2*fin(z)).sqrt())
        mx[0]=max(mx[0],g(a+b)); mx[3]=max(mx[3],g(c)); tail=max(tail,g(b)); mid=max(mid,g(a))
    Lb=1+2/pi*arb(n+1).log(); return {p:ub(Lb*arb(mx[p])+E(p,n)) for p in mx},tail,mid,n
def lengthdata(C,h):
    """[cert] int over the slab of (1/pi) int theta_c''^2, and w >= sup_s |theta_c''|_2"""
    fin(h)
    for row in C:
        for c in row: fin(c)
    K=len(C)-1;M=len(C[0]); A=arb_mat(K+1,M,[C[k][n]*(n+1)**2 for k in range(K+1) for n in range(M)]); G=A*A.transpose(); I=lambda m: arb(0) if m%2 else arb(2)/(1-m*m); T=s=arb(0)
    for j in range(K+1):
        for k in range(j,K+1): g=fin(G[j,k]*(1 if j==k else 2)); T+=g*(I(j+k)+I(k-j))/2; s+=abs(g)
    return fin(T*arb(h)/4),ub((fin(s)/2*arb.pi()).sqrt())
def finite(*a): 
    for x in a:
        if not np.all(np.isfinite(np.asarray(x,float))): raise ArithmeticError('non-finite value')
