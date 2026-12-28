import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *
import pickle
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
setprec(256); h,C0=pickle.load(open(O+'C_48.pkl','rb')); C0=[[arb(a)*arb(2)**b for a,b in r] for r in C0]; st,e=ends(C0); h=arb(h)
print('F',1e-43/f(h)*.003)
CI,pol,Ms=solve3(st,h,52,1250,1e-40*1e-2,230); C=toarb(CI,230)
t=time.time(); r=residual3(C,h,{0:1e-43,3:1e-34}); print('res3',r,time.time()-t); t=time.time(); print(lengthdata(C,h),time.time()-t)
if len(sys.argv)>1: t=time.time(); print('old residual same centre',residual2(C,h),time.time()-t)
