import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from base import *
import resource
setprec(320); i=int(sys.argv[1]); K=int(sys.argv[2]); M=int(sys.argv[3]); fac=float(sys.argv[4]); npol=int(sys.argv[5]); warm=int(sys.argv[6])
x,tau,_=load(i); t2=load(i+1)[1]; h=(t2-tau)*fac
for w in range(warm+1):
    t=time.time(); C,pol,Ms=solve(x,h,K,M,npol=npol); print('solve',time.time()-t,'Ms',Ms)
    cm=[max(f(abs(v)) for v in r) for r in C]; print('cheb decay',['%.0e'%cm[k] for k in range(0,K+1,6)]); 
    a=[max(f(abs(C[k][n])) for k in range(K+1)) for n in range(M)]; print('mode decay',['%.0e'%a[n] for n in range(0,M,M//8)],'%.0e'%a[-1])
    x=[arb(v.mid()) for v in ends(C)[1]]
    t=time.time(); r=residual(C,h); print('resid t',time.time()-t,'r0',l2(r,0).str(3),'r3',l2(r,3).str(3),'maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,flush=True)
