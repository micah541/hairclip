# [float] growth exponents of elementary (hand provable) bounds of <Lz,z> on [0,pi]
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g0 import *
prev=None;G=np.zeros(6)
for i in range(97):
    u,tau=load(i); nz=np.nonzero(np.abs(u)>1e-22)[0]; u=u[:min(len(u),nz[-1]+1)]
    M=len(u); Ng=8*M; a=2*np.pi*np.arange(Ng)/Ng; n=np.arange(1,M+1); q=np.arange(Ng//2+1)
    X=np.zeros(Ng//2+1,complex); X[1:M+1]=-.5j*Ng*u*(1j*n); k=1+irfft(X,Ng); X[1:M+1]*=1j*n; w=irfft(X,Ng)
    h=Ng//2+1; k=k[:h]; w=w[:h]; x=a[:h]; dx=x[1]
    Km=abs(k).max(); I=lambda f:(f[1:]+f[:-1]).sum()*dx/2
    cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])*dx/2)])
    kn=np.sqrt(I(k*k)); wn=np.sqrt(I(w*w)); mw=wn**2/np.pi
    C1=cum(k*k*x*x/np.pi**2); C2=cum(k*k*(1-x/np.pi)**2); inner=C1+(C2[-1]-C2)
    hs=np.sqrt(I(w*w*inner))
    r=np.array([.25*(Km**2+2*wn*kn)**2+.5*mw, .25*(Km**2+2*hs)**2+.5*mw, .25*Km**4, .5*mw, hs/Km**2, wn*kn/Km**2])
    if prev is not None: G+= (tau-prev[0])*(r+prev[1])/2
    prev=(tau,r)
    if i%8==0: print(i,f'K={Km:.1f}',r[4:],'G',np.round(G[:4],2),flush=True)
