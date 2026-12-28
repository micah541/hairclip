"""[float centre, cert residual] graded short slab after Gamma_0: [0,a] a coarse slab, then [a,a*r].  res_grad.py a ratio K M tol"""
import sys,functools; sys.dont_write_bytecode=True
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from cert import *
print=functools.partial(print,flush=True); a,rt=float(sys.argv[1]),float(sys.argv[2]); K,M=int(sys.argv[3]),int(sys.argv[4]); tol=float(sys.argv[5]); setprec(320)
x,tau,_=load(0); t0=time.time(); y=x
for q in range(4,-1,-1):                      # start-up slabs a/16,a/8,..; only to get a state on the smooth manifold
    b=a/2**q; h=b-(a/2**(q+1) if q<4 else 0); C,pol,_=solve2(y,h,36,M,40,8,1e-26/h,log=lambda *z:None); y=ends(C)[1]; print('pre',q,h,round(time.time()-t0))
h=a*(rt-1); C,pol,_=solve2(y,h,K,M,60,14,tol/h,log=print); r,tail=residual2(C,h)
print('RES graded a',a,'ratio',rt,'K',K,'M',M,'r0h %.2e'%(r[0]*h),'r3 %.2e'%r[3],'t %.0f'%(time.time()-t0),'rss',rss())
