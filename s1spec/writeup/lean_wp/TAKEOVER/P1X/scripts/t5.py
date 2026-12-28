# scan of slack choices for one slab: float mu and interval verdict for the first/last time piece
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from ricc import *
import pickle
setprec(400); i=int(sys.argv[1]); Nb=int(sys.argv[2]); fine=float(sys.argv[3]); Q=int(sys.argv[4])
h,Ci=pickle.load(open(f'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/C_{i}.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in Ci]
import ricc; F0=ricc.fields(C,Nb); ricc.fields=lambda C,Nb:F0
class Stop(Exception): pass
for dl in ((.01,.01,.01,.03,.02),(.01,.015,.015,.04,.03),(.01,.03,.03,.04,.03),(.01,.015,.015,.08,.06),(.01,.03,.03,.08,.06),(.01,.02,.02,.12,.06),(.01,.03,.03,.16,.12),(.01,.05,.05,.1,.05)):
  for Nf in ((3.,1.),(3.,3.)):
    last=[]
    def log(s): last.append(s); raise Stop
    try: rate(C,h,Q=Q,Nb=Nb,dl=dl,Nf=Nf,fine=fine,log=log)
    except Stop: pass
    print(dl,Nf,last[0],flush=True)
