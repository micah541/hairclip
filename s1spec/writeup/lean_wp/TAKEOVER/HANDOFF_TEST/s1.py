"""Independent S1: state (p,q,k,m), Gamma, T from  p'=-kq, q'=1+kp, k'=m, m'=p/4, theta'=k, Gamma'=e^{i theta},
Gamma(0)=-D, theta(0)=-pi/2 (Lean Shrinker: Gamma'(0)=-i, nu=iT, k''=p/4).  Shooting in 70 digits for (D,k0)."""
import mpmath as mp, numpy as np, os
mp.mp.dps=70
HERE=os.path.dirname(os.path.abspath(__file__)); OUT=HERE+'/out'
N=44; H=mp.mpf(1)/8
def step(st):
    p,q,k,m,X,Y,c,s=[[v] for v in st]                         # Gamma=X+iY, T=c+is
    for n in range(N):
        cv=lambda a,b: mp.fsum(a[j]*b[n-j] for j in range(n+1))
        p.append(-cv(k,q)/(n+1)); q.append(((1 if n==0 else 0)+cv(k,p[:n+1]))/(n+1))
        k.append(m[n]/(n+1)); m.append(p[n]/4/(n+1))
        X.append(c[n]/(n+1)); Y.append(s[n]/(n+1))
        c.append(-mp.fsum(k[j]*s[n-j] for j in range(n+1))/(n+1)); s.append(mp.fsum(k[j]*c[n-j] for j in range(n+1))/(n+1))
    return p,q,k,m,X,Y,c,s
def shoot(D,k0,Xe,keep=False):
    st=[-D,mp.mpf(0),k0,mp.mpf(0),-D,mp.mpf(0),mp.mpf(0),mp.mpf(-1)]; T=[]
    for i in range(int(round(Xe/float(H)))):
        co=step(st)
        if keep: T.append(co)
        st=[mp.polyval(a[::-1],H) for a in co]
    return st,T
def res(D,k0,Xe):
    (p,q,k,m,*_),_=shoot(D,k0,Xe); r=-mp.cbrt(q/4); return m-r*k,p/4-r*r*k
if __name__=='__main__':
    D,k0=mp.mpf('2.500806277'),mp.mpf('1.539820638')          # 10-digit published values
    for Xe in (14,22,30,38):
        for it in range(6):
            F=res(D,k0,Xe); e=mp.mpf(10)**-32
            A=res(D+e,k0,Xe); B=res(D,k0+e,Xe)
            J=mp.matrix([[(A[0]-F[0])/e,(B[0]-F[0])/e],[(A[1]-F[1])/e,(B[1]-F[1])/e]])
            d=mp.lu_solve(J,mp.matrix([-F[0],-F[1]])); D+=d[0]; k0+=d[1]
            if abs(d[0])+abs(d[1])<mp.mpf(10)**-34: break
        print(Xe,mp.nstr(D,22),mp.nstr(k0,22),mp.nstr(d[0],3),flush=True)
    st,T=shoot(D,k0,36,True)
    C=np.array([[[float(v) for v in co[j][:24]] for j in range(8)] for co in T])
    p,q,k,m,X,Y,c,s=st
    np.savez(OUT+'/s1.npz',C=C,H=float(H),D=float(D),k0=float(k0),stip=float(q-36),ray=[float(c),float(s)],Y36=float(X*c+Y*s),H36=float(-X*s+Y*c),
             turn=0.0)
    print('sigma_tip=q-x at 36:',mp.nstr(q-36,20),' ray angle',mp.nstr(mp.atan2(s,c),20),' p(36)',mp.nstr(p,5),'k(36)',mp.nstr(k,5))
