# [float] sharper elementary bound: local sup of (1+d)k^4/4+(kw)'-w^2/2+mw/2 plus (1+1/d)hs^2
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g0 import *
prev=None;G=np.zeros(3)
for i in range(97):
    u,tau=load(i); nz=np.nonzero(np.abs(u)>1e-22)[0]; u=u[:min(len(u),nz[-1]+1)]
    M=len(u); Ng=8*M; a=2*np.pi*np.arange(Ng)/Ng; n=np.arange(1,M+1)
    X=np.zeros(Ng//2+1,complex); f=[]
    for p in (1,2,3): X[1:M+1]=-.5j*Ng*u*(1j*n)**p; f.append(irfft(X,Ng))
    h=Ng//2+1; k=1+f[0][:h]; w=f[1][:h]; k2=f[2][:h]; x=a[:h]; dx=x[1]; Km=abs(k).max()
    I=lambda f:(f[1:]+f[:-1]).sum()*dx/2
    cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])*dx/2)])
    mw=I(w*w)/np.pi
    C1=cum(k*k*x*x/np.pi**2); C2=cum(k*k*(1-x/np.pi)**2); hs2=I(w*w*(C1+(C2[-1]-C2)))
    loc=.5*w*w+k*k2+.5*mw
    r=np.array([min(((1+d)*k**4/4+loc).max()+(1+1/d)*hs2 for d in np.geomspace(.1,10,60)),hs2,(k**4/4+loc).max()])
    if prev is not None: G+=(tau-prev[0])*(r+prev[1])/2
    prev=(tau,r)
    if i%8==0: print(i,f'K={Km:.1f}',np.round(r/Km**4,3),'G',np.round(G,1),flush=True)
