from lib import *
RR=1e-3
k0,m0,p0,q0=km([0.])[:,0]; print('tip k m p q',k0,m0,p0,q0,'stip',stip,'theta(inf)',theta([30.])); print('LAMT',LAMT,'C4 joins',[max(abs(np.diff([psi3([b-1e-9],d)[0],psi3([b],d)[0]])[0]) for b in BR[1:]) for d in range(5)])
x=np.linspace(0,60,60001); K=km(x); A=1e-3
v=np.abs(K[0])*(A*abs(psi3(x,0))+A*A*abs(h2(x,0))); i=v.argmax(); print('AlphaNum.tame: sup |k||u0| on [0,60] = %.5g at x=%.3f; on [xC0,60] = %.3g   (must be <1)'%(v[i],x[i],v[x>xC0].max()))
def fam(x):
    k,m,p,q=km(x); P=[psi3(x,d) for d in range(6)]; H=[h2(x,d) for d in range(6)]; u=lambda a,j:a*P[j]+a*a*H[j]
    Kd=(m,p/4,-k*q,1+k*p); c,s=np.cos(theta(x)),np.sin(theta(x)); cd=-s*k
    Phi=lambda a,e=0:Fgr(k+e*Kd[0],m+e*Kd[1],p+e*Kd[2],q+e*Kd[3],*[u(a,j)+e*u(a,j+1) if j<5 else 0 for j in range(5)])-LAMT*(a*(P[0]+e*P[1])+2*a*a*(H[0]+e*H[1]))
    dx=lambda g:(lambda a:(lambda N,r:sum(g(a,r*np.exp(2j*np.pi*(j+.5)/N))*np.exp(-2j*np.pi*(j+.5)/N) for j in range(N))/N/r)(8,1e-2))
    al=lambda a,e:1-(k+e*Kd[0])*(u(a,0)+e*u(a,1))
    A1=lambda a,e:-(u(a,0)+e*u(a,1))+(u(a,1)+e*u(a,2))*(q+e*Kd[3])/al(a,e); B1=lambda a,e:(u(a,1)+e*u(a,2))*(c+e*cd)/al(a,e)
    return Phi,dx(Phi),dx(A1),dx(B1)
def nrm(x,w,wt,F,lit,A,name,mult,n3=5):
    """norms of exact Taylor coefficients: order1, order2, sup_{|b|<=A}|d^3/6| (sampled b)"""
    N=np.zeros(3)
    for f in F:
        t=tay(f,2,RR); N[0]+=(w*wt*(mult*t[1])**2).sum(); N[1]+=(w*wt*(mult*t[2])**2).sum()
        M=0
        for b in np.linspace(-A,A,n3): M=np.maximum(M,abs(tay(f,3,RR,c=b)[3]))
        N[2]+=(w*wt*(mult*M)**2).sum()
    N=N**.5; print('%-5s N1 %.6g / %g (%.4f)  N2 %.6g / %g (%.4f)  N3 %.6g / %g (%.4f)'%(name,N[0],lit[0],N[0]/lit[0],N[1],lit[1],N[1]/lit[1],N[2],lit[2],N[2]/lit[2]),'***' if (N>np.array(lit)).any() else '')
x,w=gl(10.25,60,600,BR+[16.25,xC0,xC1,57]); F=fam(x)
nrm(x,w,wW(x),[F[2],F[3]],(.2675,4,1),1e-3,'nab',zeta(x)); nrm(x,w,wW(x),[F[0]],(5e-9,1e-8,.17),2.5e-4,'fnw',1.); nrm(x,w,wW(x),[F[1]],(1.4e-8,5e-8,.0013),2.5e-4,'fnwd',zeta(x))
x,w=gl(0,xC1,600,BR+[xC0]); F=fam(x); nrm(x,w,rho(x),[F[0]],(7.9e-7,4.3e-6,11.9),2.5e-4,'fn',chi(x))
