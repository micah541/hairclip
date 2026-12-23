"""Own closure certificate by a different relaxation (S-procedure): all 10 quantities z=(A,B,D4,V0,V2,V4,W1,W3,V1,V3) kept as variables; the interpolation inequalities
W1^2<=AB+c1A^2, W3^2<=B D4+c1B^2, V1^2<=V0V2+cV0^2, V3^2<=V2V4+cV2^2 enter with 4 multipliers per interval.  Positivity of the 10x10 matrix: exact rational LDL^T.
Coefficients: published terms of closure43.json (sums of Q_c, reserve, LIN and NL), the NL terms additionally multiplied by K-1 to measure the room of Lemma 4c."""
import json,sys,math; import numpy as np; from fractions import Fraction as F; from scipy.optimize import minimize
S='/home/claude/s1spec/step4/p2/v43/out/'; C=json.load(open(S+'closure43.json'))['rows']; NL={r['id']:r['terms'] for r in json.load(open(S+'nl_terms43.json'))['intervals']}
V=['A','B','D4','V0','V2','V4','W1','W3','V1','V3']; ix={v:i for i,v in enumerate(V)}; c1=F('0.5804'); cw=F('0.094344'); mu=F('0.036'); e=F(1,10**5); ei=3*e
L=[F(1),e,F(0),mu,mu*ei]+[F(0)]*5
S0=[('W1','A','B','A',c1),('W3','B','D4','B',c1),('V1','V0','V2','V0',cw),('V3','V2','V4','V2',cw)]
SC=[.01,.0125/10**0,2.5e-1/10**0,.0027,.009,2.7e-1,1,1,1,1]
def mat(T,num):
    M=[[num(0)]*10 for _ in V]
    for k,a,b in T: i,j=ix[a],ix[b]; h=-num(k)/2; M[i][j]+=h; M[j][i]+=h
    return M     # z^T M z = -(sum of terms)
def mult(lam,num):
    M=[[num(0)]*10 for _ in V]     # + lam (W^2 - XY - c X^2) is subtracted: need M + lam*(W^2-XY-cX^2) >= 0
    for l,(w,x,y,s,c) in zip(lam,S0): l=num(l); M[ix[w]][ix[w]]+=l; i,j=ix[x],ix[y]; M[i][j]-=l/2; M[j][i]-=l/2; M[ix[s]][ix[s]]-=l*num(c)
    return M
def ldl(M):
    M=[r[:] for r in M]
    for k in range(10):
        if M[k][k]<=0: return False
        for i in range(k+1,10):
            f=M[i][k]/M[k][k]
            for j in range(k+1,10): M[i][j]-=f*M[k][j]
    return True
def solve(T):
    A=np.array(mat(T,float)); D=np.array([1,1e2,3e2**1,5,5,3e3,3,30,10,100.]); Ld=np.diag([float(v) for v in L])
    def g(l):   # maximal rho with A+mult-rho L>=0 by bisection on scaled min eig
        B=A+np.array(mult(np.exp(l),float)); lo,hi=-1.,1.
        for _ in range(40):
            r=(lo+hi)/2; Q=B-r*Ld; d=np.sqrt(np.maximum(np.abs(np.diag(Q)),1e-30)); ok=(np.diag(Q)>0).all() and np.linalg.eigvalsh(Q/d[:,None]/d)[0]>1e-10
            lo,hi=(r,hi) if ok else (lo,r)
        return -lo
    best=None
    for st in ([-5,-13,-6,-15],[-3,-11,-5,-13],[-7,-14,-7,-16]):
        r=minimize(g,st,method='Nelder-Mead',options=dict(maxiter=900,xatol=1e-4,fatol=1e-9)); r=minimize(g,r.x,method='Nelder-Mead',options=dict(maxiter=600,xatol=1e-5,fatol=1e-10)); best=r if best is None or r.fun<best.fun else best
    return -best.fun,best.x
if __name__=='__main__':
    for K in map(float,sys.argv[1:]):
        mn=(9,);out=[]
        for r in C:
            T=[t for t in r['terms']]+[[(K-1)*k,a,b] for k,a,b in NL[r['id']]]; rho,l=solve(T); q=F(math.floor(rho*.999*1e5),10**5) if rho>0 else F(-1)
            M=mat([(F(k),a,b) for k,a,b in T],F); N=mult([F(math.exp(v)) for v in l],F); ok=ldl([[M[i][j]+N[i][j]-(q*L[i] if i==j else 0) for j in range(10)] for i in range(10)]); out.append((r['id'],r['rho_c'],float(q),ok))
        print('K',K,'all certified',all(o[3] for o in out),'min',min(out,key=lambda o:o[2]),'own>=pinned on all',all(o[2]>=o[1] for o in out),'worst own-pinned',min(o[2]-o[1] for o in out),flush=True)
