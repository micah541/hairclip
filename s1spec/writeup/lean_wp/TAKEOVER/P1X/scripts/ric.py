# [float] optimal level-0 rate by Riccati: state y=(z,z',Z,W), Z'=kz, W'=Z, v=z''
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g3 import *
def solve(x,k,w,loc,mu,eps,N,D):
    """backward RK4 from pi on the grid x (every second point); returns P at even points or None"""
    dx=x[2]; E=1/(1-eps); n=(len(x)-1)//2; P=np.zeros((4,4)); P[0,0]=-N[0]; P[3,3]=-N[1]; out=[P]
    def rhs(P,j):
        PA=np.zeros((4,4)); PA[:,1]=P[:,0]; PA[:,0]=P[:,2]*k[j]; PA[:,2]=P[:,3]   # (P A): A y=(z',v,k z,Z)
        b=P[:,1].copy(); b[0]-=k[j]**2/2; b[2]-=w[j]
        R=-(PA+PA.T)-E*np.outer(b,b)-D; R[0,0]-=loc[j]-mu; return R
    for i in range(n,0,-1):
        j=2*i; a=rhs(P,j); b=rhs(P-dx/2*a,j-1); c=rhs(P-dx/2*b,j-1); d=rhs(P-dx*c,j-2); P=P-dx/6*(a+2*b+2*c+d); out.append(P)
        if not np.isfinite(P).all() or abs(P).max()>1e12*K_: return None
    return np.array(out[::-1])
def good(P): 
    if P is None: return False
    q=P[0][1:3,1:3]; return np.linalg.eigvalsh(q).max()<=0
def rate2(x,k,w,k2,eps=1e-3,dl=1e-3,Nf=30.,it=11):
    global K_; K=K_=abs(k).max(); I=lambda f:(f[1:]+f[:-1]).sum()*x[1]/2; loc=.5*w*w+k*k2+.5*I(w*w)/np.pi
    D=dl*np.diag([K**4,K**2,K**3/np.pi,K**3/np.pi**3]); N=(Nf*K**3,Nf*K**5)
    lo,hi=.05*K**4,3*K**4
    for _ in range(it):
        m=(lo+hi)/2
        if good(solve(x,k,w,loc,m,eps,N,D)): hi=m
        else: lo=m
    return hi,loc,D,N
if __name__=='__main__':
    prev=None;G=0
    for i in [int(a) for a in sys.argv[1].split(',')]:
        tau,x,k,w,k2=fields(i); n=2*int(sys.argv[2]); xs=np.linspace(0,np.pi,n+1); k,w,k2=(np.interp(xs,x,f) for f in (k,w,k2)); K=abs(k).max(); s=''
        for dl,Nf in ((1e-3,3),(1e-2,3),(1e-3,.3)): s+=' %.4f'%(rate2(xs,k,w,k2,dl=dl,Nf=Nf)[0]/K**4)
        mu=rate2(xs,k,w,k2,Nf=3)[0]
        if prev is not None: G+=(tau-prev[0])*(mu-prev[1])/np.log(mu/prev[1])
        prev=(tau,mu); print(i,'K=%.1f'%K,'mu/K4 (dl,Nf)=(1e-3,3),(1e-2,3),(1e-3,.3):',s,'G=%.1f'%G,flush=True)
