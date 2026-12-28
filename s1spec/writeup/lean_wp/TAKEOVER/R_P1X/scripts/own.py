"""Own arb evaluation from the Lean text (Level0.lean Ff, Sx, mm; Level5.lean Fj 3; Time.lean kj, Rj, res). No import of P1X or step4 code.
Point values on x_j = 2 pi j/N by acb.dft; squares have degree < N so the trapezoid sum is the exact integral."""
import pickle,math,sys
from flint import arb,acb,ctx
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
def two(e): return arb(2)**e
def loadC(i):
    h,C=pickle.load(open(O+f'C_{i}.pkl','rb')); return h,[[arb(a)*two(b) for a,b in r] for r in C]
def vals(co,p,N):
    """values of d^p/dx^p sum_n co[n-1] sin(n x) at 2 pi j/N"""
    X=[acb(0)]*N; ph=(acb(0,1),acb(1),acb(0,-1),acb(-1))[p%4]      # Re(ph e^{-iy}) = sin, cos, -sin, -cos
    for n,c in enumerate(co,1): X[n]=ph*(c*arb(n)**p)
    return [z.real for z in acb.dft(X)]
def cosmodes(f,N,m):
    """a_0..a_m of an even real trig polynomial from its N values"""
    v=acb.dft([acb(y) for y in f]); return [v[0].real/N]+[2*v[k].real/N for k in range(1,m+1)]
def tcheb(K,s):
    T=[arb(1),s]; U=[arb(1),2*s]
    for k in range(2,K+1): T.append(2*s*T[-1]-T[-2]); U.append(2*s*U[-1]-U[-2])
    return T[:K+1],[arb(0)]+[k*U[k-1] for k in range(1,K+1)]
def residual(C,h,s,N,third=True):
    """L2(0,pi) norms of res 0 and res 3 at s=2 sigma/h-1"""
    K=len(C)-1; M=len(C[0]); T,dT=tcheb(K,s); f=arb(2)/arb(h)
    c=[sum((T[k]*C[k][n] for k in range(K+1)),arb(0)) for n in range(M)]; cs=[f*sum((dT[k]*C[k][n] for k in range(1,K+1)),arb(0)) for n in range(M)]
    assert 6*M<N; k=[vals(c,p+1,N) for p in range(5)]; k[0]=[1+y for y in k[0]]      # kj c j, j=0..4
    a=cosmodes([y*y for y in k[1]],N,2*M); mm=a[0]; S=vals([a[m]/m for m in range(1,2*M+1)],0,N)
    csv=vals(cs,0,N); c4=vals(c,4,N)
    # Rj c 0 = -c4 + (-(k0^2 k1)+k0 S)
    r0=[csv[j]-(-c4[j]-k[0][j]**2*k[1][j]+k[0][j]*S[j]) for j in range(N)]
    nm=lambda v:(arb.pi()/N*sum((y*y for y in v),arb(0))).sqrt()
    out=[nm(r0)]
    if third:
        cs3=vals(cs,3,N); c7=vals(c,7,N)
        def F3(j):
            t0,t1,t2,t3,t4=(k[q][j] for q in range(5))
            return -(t0**2*t4)-6*t0*t1*t3-4*t0*t2**2-3*t1**2*t2-3*mm*t2+t3*S[j]
        out.append(nm([cs3[j]-(-c7[j]+F3(j)) for j in range(N)]))
    return out
def up(x): return math.nextafter(float(x.upper()),math.inf)
