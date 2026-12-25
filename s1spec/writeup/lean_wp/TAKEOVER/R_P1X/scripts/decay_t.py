"""[float] decay of the Chebyshev coefficients in time (digits per degree) of the solution on stored slabs, double precision, K=30 -> degree needed / r0 h reachable.
weight: |lambda h c_kn| in l2(n) = size of the term that enters r0 h."""
import sys,functools; sys.dont_write_bytecode=True
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from cert import *
sim=json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/out/rates.json')); setprec(128); K=30
al=dict(zip(range(97),[0]*97))
import numpy as np
for i,M in ((1,900),(2,800),(3,700),(4,700),(6,700),(8,700),(10,700),(13,600),(16,600),(24,500),(47,350),(64,250),(72,250),(80,450),(88,800),(90,1000),(92,1300),(94,1600),(95,1700)):
    x,tau,_=load(i); h=load(i+1)[2]['history'][i]['h']; t0=time.time()
    C,_,_=solve2(x,h*.3,K,M,60,0,1e300,log=lambda *z:None); C,_,_=solve2(ends(C)[1],h,K,M,60,0,1e300,log=lambda *z:None)
    n=np.arange(1,M+1.); v=np.array([math.log10(1e-300+h*math.sqrt(sum((float(C[k][m].mid())*n[m]**4)**2 for m in range(M)))) for k in range(K+1)])
    ks=[k for k in range(4,K+1) if v[k]>-9]; ks=ks[-12:] if len(ks)>12 else ks; p=np.polyfit(ks,v[ks],1); rho=-p[0]
    print(i,'h %.2e'%h,'digits/degree %.2f'%rho,'weighted size at degree 0 10^%.1f'%v[0],'extrapolated at degree 52: 10^%.0f, 60: 10^%.0f'%(np.polyval(p,52),np.polyval(p,60)),'t %.0f'%(time.time()-t0),flush=True)
