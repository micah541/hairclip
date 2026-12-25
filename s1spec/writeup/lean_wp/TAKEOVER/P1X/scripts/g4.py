# [float] as g3 with CONSTANT d per time (p = mu-loc-(1+d)k^4/4 is then a formula, no certificate functions)
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g3 import *
prev=None;G=0
for i in list(range(0,97,8)):
    tau,x,k,w,k2=fields(i); st=max(1,len(x)//4000)
    while (len(x)-1)%st: st-=1
    x,k,w,k2=(f[::st] for f in (x,k,w,k2)); dx=x[1]
    I=lambda f:(f[1:]+f[:-1]).sum()*dx/2
    cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])*dx/2)])
    loc=.5*w*w+k*k2+.5*I(w*w)/np.pi; best=9e99
    for d in np.geomspace(.03,3,16):
        b=loc+(1+d)*k**4/4; lo=b.max(); hi=best
        def D(mu):
            c=k*k/(mu-b); C1=cum(c*x*x/np.pi**2); C2=cum(c*(1-x/np.pi)**2); return (1+1/d)*I(w*w*(C1+C2[-1]-C2))
        if hi<=lo or (hi<9e98 and D(hi)>1): continue
        if hi>9e98: hi=20*abs(k).max()**4
        for _ in range(30):
            m=(lo+hi)/2
            if D(m)<=1: hi=m
            else: lo=m
        best=hi; bd=d
    K=abs(k).max()
    if prev is not None: G+=(tau-prev[0])*(best-prev[1])/np.log(best/prev[1])
    prev=(tau,best); print(i,f'K={K:.1f} mu/K4={best/K**4:.3f} d={bd:.2f} G={G:.1f}',flush=True)
