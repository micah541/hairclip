"""[cert] E1: Run.r0, Run.r3 on a stored slab: e1.py i N nodes prec.  res is a polynomial of degree d=3K in sigma, L2-valued; values at the m+1
Chebyshev-Lobatto points with m>=2d give sup <= max/cos(pi d/(2m)) (Ehlich-Zeller), applied to every unit functional."""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/scripts')
from own import *; import time,resource
i,N,m,pr=map(int,sys.argv[1:5]); ctx.prec=pr; h,C=loadC(i); K=len(C)-1; t=time.time(); mx=[0.,0.]; tab=[]
some=m<0; js=range(0,m+1) if not some else [round(3*K*2*q/(-m)) for q in range(-m+1)]; mm_=m if not some else 6*K
for j in js:
    r=residual(C,h,(arb(j)/mm_).cos_pi(),N); 
    for q in (0,1):
        assert r[q].is_finite(); mx[q]=max(mx[q],up(r[q]))
    tab.append(tuple(up(y) for y in r))
    if j%40==0 or some: print(j,r[0].str(6),r[1].str(6),round(time.time()-t),flush=True)
c=1/(arb(3*K)/(2*mm_)).cos_pi()
print('slab',i,'K',K,'M',len(C[0]),'max at nodes',mx,'' if some else ('sup <= ',[up(c*y) for y in mx]),'h',h,'r0 h',mx[0]*h,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
