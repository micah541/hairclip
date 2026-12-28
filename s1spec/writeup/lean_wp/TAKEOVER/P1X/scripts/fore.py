# [float] forecast: total exponent with the certificate's Riccati slack, A profile along the run, allowed residual r0 h per slab
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g3 import *
from ricc import ricfloat
prev=None; G=[0]; idx=[0,1,2,3,4,6,8,12,16,20,24,28,32,40,48,56,64,72,80,88,92,95,96]; S=[]; dl=eval(sys.argv[1]); Nf=(3.,1.)
for i in idx:
    tau,x,k,w,k2=fields(i); K=abs(k).max(); dens=np.maximum(abs(k),np.sqrt(abs(w)))+K/40; cum=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2*np.diff(x))]); nc=int(cum[-1]/.03)
    g=np.interp(np.linspace(0,cum[-1],nc+1),cum,x); g[0]=0; g[-1]=np.pi; xx=np.empty(2*nc+1); xx[::2]=g; xx[1::2]=(g[1:]+g[:-1])/2
    from scipy.interpolate import CubicSpline
    kf,wf,qf=(CubicSpline(x,f)(xx) for f in (k,w,k2)); m=((w[1:]**2+w[:-1]**2)/2*np.diff(x)).sum()/np.pi; lo,hi=.05*K**4,1.5*K**4
    while hi-lo>.004*hi:
        mm=(lo+hi)/2
        if ricfloat(kf,wf,qf,m,mm,2**-10,dl,Nf,g) is None: lo=mm
        else: hi=mm
    if prev: G.append(G[-1]+(tau-prev[0])*(hi-prev[1])/np.log(hi/prev[1]))
    prev=(tau,hi); S.append((i,tau,K,hi/K**4,G[-1])); print(*S[-1],flush=True)
Gt=G[-1]; print('total',Gt)
for (i,tau,K,m,g) in S: print(i,'K=%.1f'%K,'mu/K4=%.3f'%m,'G so far %.1f'%g,'A allowed if A_end=5e-21: %.1e'%(5e-21*np.exp(g-Gt)))
json.dump(S,open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/fore.json','w'))
