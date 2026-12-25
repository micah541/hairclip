import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *; from ricc import *
import pickle
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
i=int(sys.argv[1]); setprec(230); h,C0=pickle.load(open(O+f'C_{i}.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in C0]
for Q in eval(sys.argv[2]):
  for dl in ((.01,.015,.015,.04,.03),(.01,.02,.02,.08,.05),(.01,.03,.03,.16,.12)):
    for fine in (1.5e-4,3e-4,6e-4):
        t=time.time(); R=rate(C,h,Q=Q,Nb=16384,dl=dl,Nf=(3.,1.),fine=fine); ok=len(R)==Q and all(r[0] for r in R); print(i,'Q',Q,dl,fine,ok,len(R),'muh %.4f'%(np.mean([r[1] for r in R])*h),'t %.1f'%(time.time()-t))
