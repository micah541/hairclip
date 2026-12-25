import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g3 import *
def sol(xs,k,w,k2,m,mu,E,D,N):
    P=np.zeros((4,4));P[0,0]=-N[0];P[3,3]=-N[1]; n=(len(xs)-1)//2; mx=abs(P); loc=.5*w*w+k*k2+.5*m-mu; K=abs(k).max()
    def rhs(P,j):
        PA=np.zeros((4,4)); PA[:,0]=P[:,2]*k[j]; PA[:,1]=P[:,0]; PA[:,2]=P[:,3]; b=P[:,1].copy(); b[0]-=k[j]**2/2; b[2]-=w[j]
        R=-(PA+PA.T)-E*np.outer(b,b); R[0,0]-=loc[j]; R[range(4),range(4)]-=D[:,j]; return R
    mx=np.zeros((4,4))
    for i in range(n,0,-1):
        j=2*i; dx=xs[j]-xs[j-2]; a=rhs(P,j); b=rhs(P-dx/2*a,j-1); c=rhs(P-dx/2*b,j-1); d=rhs(P-dx*c,j-2); P=P-dx/6*(a+2*b+2*c+d)
        if xs[j]<np.pi*.98: mx=np.maximum(mx,abs(P))
        if not abs(P[0,0])<1e9*K**3: return None
    q=P[1:3,1:3]; return mx if np.linalg.eigvalsh(q).max()<0 else None
i=int(sys.argv[1]); tau,x,k,w,k2=fields(i); K=abs(k).max(); m=((w[1:]**2+w[:-1]**2)/2).sum()*x[1]/np.pi
dens=abs(k)+np.sqrt(abs(w))+K/20; cum=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2*x[1])]); n=int(cum[-1]/.03)*2; xs=np.interp(np.linspace(0,cum[-1],n+1),cum,x); k,w,k2=(np.interp(xs,x,f) for f in (k,w,k2))
print('slab',i,'K',K,'n',n,'int w2/K3',m*np.pi/K**3)
def mu(E,D,N):
    lo,hi=.05*K**4,2*K**4; b=None
    for _ in range(10):
        q=(lo+hi)/2; r=sol(xs,k,w,k2,m,q,E,D,N)
        if r is None: lo=q
        else: hi,b=q,r
    return hi/K**4,b
for E,sz,sw,cw in ((1.001,.001,.001,3*K*K),(1.001,.001,.001,100.),(1.001,.001,.001,10.),(1.001,.001,.001,1.),(1.001,.001,.001,.1),(1.001,.001,.001,0.),(1.02,.01,.001,10.),(1.02,.03,.001,10.),(1.02,.03,.01,10.),(1.02,.01,.01,1.),(1.02,.03,.003,1.),(1.02,.1,.01,10.)):
    D=np.array([.01*K**4+0*xs,.01*K**2+0*xs,sz*K**3+0*xs,sw*K**3+0*xs]); r,b=mu(E,D,(3*K**3,cw*K**3)); print((E,sz,sw,round(cw,1)),'mu/K4 %.4f'%r,'max P (K scaled)',None if b is None else np.round([b[0,0]/K**3,b[1,1]/K,b[2,2]/K**3,b[3,3]/K**3,b[2,3]/K**3,b[0,2]/K**3],3),flush=True)
