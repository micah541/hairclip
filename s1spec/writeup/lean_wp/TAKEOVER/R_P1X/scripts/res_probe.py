"""[float centre, cert residual by P1X's residual2] attainable r0*h on stored slabs.  res_probe.py i f K M tol [prec]:
checkpoint i -> pre-slab of length f*h_i (initial layers of the cut-off modes die out) -> slab of length h_i from there."""
import sys,functools; sys.dont_write_bytecode=True
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from cert import *
print=functools.partial(print,flush=True)
i=int(sys.argv[1]); fr=float(sys.argv[2]); K,M=int(sys.argv[3]),int(sys.argv[4]); tolr=float(sys.argv[5]); setprec(int(sys.argv[6]) if len(sys.argv)>6 else 320)
x,tau,_=load(i); h=load(i+1)[2]['history'][i]['h']; t0=time.time(); print('slab',i,'tau %.3e h %.3e'%(tau,h),'K',K,'M',M)
C,pol,_=solve2(x,h*fr,K,M,60,14,tolr/h,log=print); x=ends(C)[1]; print('--- main slab',round(time.time()-t0)); t0=time.time()
C,pol,_=solve2(x,h,K,M,60,14,tolr/h,log=print)
r,tail=residual2(C,h); print('RES slab',i,'K',K,'M',M,'r0h %.2e'%(r[0]*h),'r3 %.2e'%r[3],'tail part*h %.1e'%(tail*h),'t %.0f rss %d'%(time.time()-t0,rss()))
lg=lambda v:max(math.log10(abs(float(y.mid()))+1e-300) for y in v)
print('time decay log10 max_n|C_k|:',[round(lg(C[k])) for k in range(0,K+1,6)]+[round(lg(C[K]),1)],' n-decay deg0:',[round(lg(C[0][max(0,n-10):n])) for n in range(M//8,M+1,M//8)])
lw=lambda k:max(math.log10(abs(float(C[k][n].mid()))+1e-300)+4*math.log10(n+1)+math.log10(h) for n in range(M)); print('lam h weighted top degrees',[round(lw(k),1) for k in range(K-3,K+1)])
