import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *; from rate2 import *
import pickle,zlib
R='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/r48/'
import glob; print(glob.glob(R+'*'))
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
setprec(213); h,C0=pickle.load(open(O+'C_48.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in C0]
for w in (0,3): print(w,[round(log10(max(abs(f(c))*(n+1.)**w for n,c in enumerate(r))+1e-300),1) for r in C])
F=fields(C,16384); su=setup(F,-31/32); mI=IV(*arbiv(meanw2(C,arb(-31/32,1/32)))); print(mI.l,mI.h,su[0],su[1]); sI=IV(np.array([-1.]),np.array([-15/16])); g,P=genP(su,1.8e6,2**-10,DLS[0],(3.,1.),6e-4)
print(len(g)); k,w,k2=cells2(F,sI,g); print([ (np.argmax(~np.isfinite(z.l)),np.isfinite(z.l).all(),np.isfinite(z.h).all()) for z in (k,w,k2)],type(mI.l),np.isfinite(P).all())
CI=[[fixp(v,213) for v in r] for r in C]; C=toarb(CI,213); print(max(C[0][n].mid().bits() for n in range(9)))
F=fields(C,16384); m=meanw2(C,arb(-31/32,1/32)); print(m)
k,w,k2=cells2(F,sI,g); print([ (np.isfinite(z.l).all(),np.isfinite(z.h).all()) for z in (k,w,k2)],F['rem'],F['sup'])
print([np.isfinite(F['A'][p][i].l).all() for p in range(1,6) for i in range(5)])
t=time.time(); print(ricverify2(k,w,k2,mI,1.8e6,2**-10,g,P)); print(rate2(C,h,8)[0][:3],time.time()-t)
