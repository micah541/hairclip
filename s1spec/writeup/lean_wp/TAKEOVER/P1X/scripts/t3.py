# first (graded) slab from Gamma_0 [t3.py h K M npol P Ng Mf]
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from cert import *
import functools; print=functools.partial(print,flush=True)
setprec(400); h=float(sys.argv[1]); K,M,npol,P,Ng,Mf=map(int,sys.argv[2:8])
j=json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/b2.json')); b=arb(int(j['b2'][0]))*arb(2)**j['b2'][1]; md=modes(); x=[arb(0)]*3762
for n,m,e in md: x[n-1]=arb(m)*arb(2)**e
x[1]=x[1]+b
C,pol,Ms=solve2(x,h,K,M,Mf,npol,log=print); t=time.time(); r,tail=residual2(C,h); print('Ms',Ms,'res',r,tail,'r0*h',r[0]*h,time.time()-t,rss())
st=ends(C)[0]; print('jump at start',l2([st[n]-(x[n] if n<3762 else 0) for n in range(M)],0))
print('cheb decay',['%.0e'%max(f(abs(v)) for v in C[k]) for k in range(0,K+1,8)]); e=ends(C)[1]; print('end modes',['%.0e'%f(abs(e[n])) for n in range(0,M,400)],'%.0e'%f(abs(e[-1])))
a,T=sups(C); print('T',['%.3g'%v for v in T]); t=time.time(); R=rates(C,h,P,Ng); print('rates',R,'mu h',sum(m for m,_,_ in R)*h/P,time.time()-t,rss())
