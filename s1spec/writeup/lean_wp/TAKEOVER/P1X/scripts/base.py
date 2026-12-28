"""centre for one slab at high precision (gate P1X). Reuses t3/slab.py (read only) for float Newton, polish, N_arb.
u(s)=sum_k C[k][n] T_k(2s/h-1), C exact dyadics.  Residual rho = u' + lam u - N(u) (= centre_sigma - P1RHS(centre)) enclosed exactly.
"""
import sys,os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ.setdefault(v,'1')
sys.path.insert(0,'/home/claude/s1spec/step4/t3'); sys.dont_write_bytecode=True
import json,time,math,numpy as np
import slab as S
from flint import arb,arb_mat,ctx
CK='/home/claude/s1spec/step4/t3/p1/ckpt/'
def setprec(p): ctx.prec=p; S.PREC=p; S._cache.clear()
def load(i):
    j=json.load(open(CK+f'slab_{i:05d}.json'))
    return [arb(int(m))*arb(2)**int(e) for m,e in j['xbar']],j['tau'],j
def f(x): return float(x.mid())
def fin(x):
    a=arb(x)
    if not a.is_finite(): raise ArithmeticError('non-finite ball')
    return a
def ub(x):
    a=fin(x); v=float(np.nextafter(float(S._ub(a)),np.inf))
    if not math.isfinite(v): raise ArithmeticError('non-finite ub')
    return v
def solve(x0,h,K,M,Mf=60,npol=4,tol=0.0,verbose=True):
    """x0: list of arb (exact), padded/truncated to M"""
    x0=(list(x0)+[arb(0)]*M)[:M]; fm=S.FM(M); xf=np.array([f(v) for v in x0]); harb=arb(h)
    Ms=int(np.sum(fm.lam*h<=8.0*K*K)); lam=[arb(n)**4-arb(n)**2 for n in range(1,M+1)]
    t=time.time(); U=S.base_float(fm,xf,h,K,np.tile(xf,(K+1,1)),Mf,Ms)
    V=S.cheb_arb(K); D=S.teval_arb(K,K,True)*V
    Ua=[[arb(float(v)) for v in U[i]] for i in range(K+1)]
    for n in range(Ms): Ua[K][n]=x0[n]
    col=S.Colloc(fm,h,K,U,Mf,Ms); pol=[]
    for it in range(npol):
        DU=(D*S.mat_from_rows(Ua)).tolist(); F=[]
        for i in range(K+1):
            Ni=S.N_arb(Ua[i]); F.append([DU[i][n]*2/harb+Ua[i][n]*lam[n]-Ni[n] for n in range(M)])
        for n in range(Ms): F[K][n]=Ua[K][n]-x0[n]
        Ff=np.array([[f(x) for x in r] for r in F]); pol.append(np.abs(Ff[:K]).max())
        if verbose: print(f'   polish {it}: |F|={pol[-1]:.2e}  t={time.time()-t:.0f}s',flush=True)
        if pol[-1]<tol: break
        sc=np.abs(Ff).max(); dU,info=col.solve(-Ff/sc,tol=1e-13)
        Ua=[[arb((Ua[i][n]+arb(float(dU[i,n]))*arb(float(sc))).mid()) for n in range(M)] for i in range(K+1)]
    del col
    C=[[arb(x.mid()) for x in r] for r in (V*S.mat_from_rows(Ua)).tolist()]
    return C,pol,Ms
def residual(C,h):
    """sup over the slab of |rho_n|, n<=3M (Chebyshev coefficient sum); degree 3K"""
    fin(h)
    for row in C:
        for c in row: fin(c)
    K=len(C)-1;M=len(C[0]);Kf=3*K;harb=arb(h);CM=S.mat_from_rows(C)
    lam=[arb(n)**4-arb(n)**2 for n in range(1,M+1)]
    Uf=(S.teval_arb(K,Kf)*CM).tolist(); dU=(S.teval_arb(K,Kf,True)*CM).tolist(); R=[]
    for i in range(Kf+1):
        Ni=S.N_arb(Uf[i]); ri=[(dU[i][n]*2/harb+Uf[i][n]*lam[n] if n<M else arb(0))-Ni[n] for n in range(3*M)]
        for v in ri: fin(v)
        R.append(ri)
    Rc=(S.cheb_arb(Kf)*S.mat_from_rows(R)).tolist()
    return [ub(sum((abs(fin(Rc[k][n])) for k in range(Kf+1)),arb(0))) for n in range(3*M)]
def l2(r,p):
    """L2(0,pi) norm of the p-th derivative of sum r_n sin n x"""
    for x in r: fin(x)
    return ub((arb.pi()/2*sum((x*x*arb(n+1)**(2*p) for n,x in enumerate(r)),arb(0))).sqrt())
def ends(C):
    K=len(C)-1; M=len(C[0])
    return [sum((C[k][n]*(-1)**k for k in range(K+1)),arb(0)) for n in range(M)],[sum((C[k][n] for k in range(K+1)),arb(0)) for n in range(M)]
