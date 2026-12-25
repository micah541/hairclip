# [float] as g4, d(x) from formulas with few constants
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g3 import *
fam={'const':lambda k,w,a,b:a+0*k,'w/k2':lambda k,w,a,b:a*np.sqrt(w*w+b*b*W**2)/(k*k+.02*K*K),'w/K2':lambda k,w,a,b:a*(np.abs(w)+b*W)/K**2,
 'inv':lambda k,w,a,b:a/(k**4/K**4+b),'inv2':lambda k,w,a,b:a/(k**2/K**2+b)}
prev={n:None for n in fam};G={n:0 for n in fam}
for i in list(range(0,97,8)):
    tau,x,k,w,k2=fields(i); st=max(1,len(x)//3000)
    while (len(x)-1)%st: st-=1
    x,k,w,k2=(f[::st] for f in (x,k,w,k2)); dx=x[1]; K=abs(k).max(); W=abs(w).max()
    I=lambda f:(f[1:]+f[:-1]).sum()*dx/2
    cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])*dx/2)])
    loc=.5*w*w+k*k2+.5*I(w*w)/np.pi; s=''
    for n,F in fam.items():
        best=9e99
        for a in np.geomspace(.01,30,18):
          for bb in ([0] if n=='const' else [.01,.03,.1,.3,1.]):
            d=F(k,w,a,bb); b=loc+(1+d)*k**4/4; lo=b.max(); hi=best
            def D(mu):
                c=k*k/(mu-b); C1=cum(c*x*x/np.pi**2); C2=cum(c*(1-x/np.pi)**2); return I((1+1/d)*w*w*(C1+C2[-1]-C2))
            if hi<=lo or (hi<9e98 and D(hi)>1): continue
            if hi>9e98: hi=20*K**4
            for _ in range(24):
                m=(lo+hi)/2
                if D(m)<=1: hi=m
                else: lo=m
            best=hi; bd=(a,bb)
        if prev[n] is not None: G[n]+=(tau-prev[n][0])*(best-prev[n][1])/np.log(best/prev[n][1])
        prev[n]=(tau,best); s+=f' {n}: {best/K**4:.3f} G={G[n]:.1f} ({bd[0]:.2f},{bd[1]:.2f});'
    print(i,s,flush=True)
