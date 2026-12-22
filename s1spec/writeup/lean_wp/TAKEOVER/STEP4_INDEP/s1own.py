"""Own S1 profile [float from 60-digit Taylor shooting]: p'=-kq, q'=1+kp, k'=m, m'=p/4, x arclength from tip, q(0)=0,m(0)=0,p(0)=P0 (signed), k(0)=k0.
 theta' = k, theta(0)=-pi/2. Decay at X imposed (k=m=0 at X=30). Output: Taylor coefs per cell for (p,q,k,m,theta)."""
import mpmath as mp, numpy as np, sys
mp.mp.dps=60; NT=44; H=mp.mpf(1)/4; X=30
def cell(p,q,k,m,th):
    P,Q,K,M,TH=[p],[q],[k],[m],[th]
    for n in range(NT):
        kq=mp.fsum(K[i]*Q[n-i] for i in range(n+1)); kp=mp.fsum(K[i]*P[n-i] for i in range(n+1))
        P.append(-kq/(n+1)); Q.append(((1 if n==0 else 0)+kp)/(n+1)); M.append(P[n]/4/(n+1)); TH.append(K[n]/(n+1)); K.append(M[n]/(n+1))
    return P,Q,K,M,TH
def shoot(P0,k0,keep=False,X=X):
    s=(P0,mp.mpf(0),k0,mp.mpf(0),-mp.pi/2); out=[]
    for j in range(int(X/H)):
        C=cell(*s); s=tuple(mp.polyval(c[::-1],H) for c in C)
        if keep: out.append(C)
        if not keep and abs(s[2])>1e6: return s,j
    return (s,out) if keep else (s,None)
def solve(P0,k0):
    # continuation in the end point
    a=mp.mpf(P0),mp.mpf(k0)
    for Xe in (6,9,12,16,20,25,30):
        for it in range(12):
            f=shoot(*a,X=Xe)[0]; f=(f[2],f[3]); e=mp.mpf(10)**-30
            f1=shoot(a[0]+e,a[1],X=Xe)[0]; f2=shoot(a[0],a[1]+e,X=Xe)[0]
            J=mp.matrix([[(f1[2]-f[0])/e,(f2[2]-f[0])/e],[(f1[3]-f[1])/e,(f2[3]-f[1])/e]]); d=mp.lu_solve(J,mp.matrix([-f[0],-f[1]]))
            a=(a[0]+d[0],a[1]+d[1])
            if abs(d[0])+abs(d[1])<mp.mpf(10)**-28: break
        print(Xe,it,mp.nstr(a[0],20),mp.nstr(a[1],20),flush=True)
    return a
if __name__=='__main__':
    P0,k0=solve(sys.argv[1],sys.argv[2])
    s,out=shoot(P0,k0,True); print('end k,m',mp.nstr(s[2],5),mp.nstr(s[3],5)); 
    j=int(26/H); C=out[j]; stip=C[1][0]-mp.mpf(26); print('sigma_tip =q-x at 26:',mp.nstr(stip,20),' at 24',mp.nstr(out[96][1][0]-24,20)); thinf=out[j][4][0]
    print('theta_inf',mp.nstr(thinf,20),'turning/pi',mp.nstr((thinf+mp.pi/2)/mp.pi,15))
    A=np.array([[[float(v) for v in c] for c in C] for C in out[:104]])  # 26 length; beyond: straight ray
    np.savez('/home/claude/s1spec/step4_indep_scratch/s1own.npz',A=A,D=float(P0),k0=float(k0),stip=float(stip),thinf=float(thinf))
