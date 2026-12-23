# reads the project's own base store (read only); writes kappa jets at Gauss points used by k1b.  [float]
import sys, numpy as np, pickle
sys.path.insert(0,'/home/claude/s1spec/step4/t1'); sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2PLAN/scripts')
from polstore import load_slab
out={}
xs=np.unique(np.concatenate([np.linspace(0,20,2001),np.geomspace(20,400,1200)]))
for i in (0,2,5,10,20,40,80,120,180):
  SP,d=load_slab('/home/claude/s1spec/step4/t1/polished_v2/slab_%03d.pkl'%i)
  row=np.array([float(v.mid()) for v in SP.Yn[-1]]); n=SP.R.n
  y,ell,lnl,_,t=row[:n],*row[n:n+4]
  nd=np.r_[0,[float(v) for v in SP.nd]] if len(SP.nd)==len(SP.Yn)-1 else np.array([float(v) for v in SP.nd])
  R=np.array([[float(v.mid()) for v in r_[n:n+4]] for r_ in SP.Yn]); p=np.polyfit(nd-1,R[:,1]-R[-1,1],len(nd)-1); c=-p[-2]/d['dt']
  out[i]=dict(ell=ell,lam=np.exp(lnl),c=c,t=t,k=[SP.R.eval_at(y,ell,xs,m) for m in range(5)])
  print(i,ell,np.exp(lnl),c,t,out[i]['k'][0][0],flush=True)
pickle.dump((xs,out),open('/tmp/claude-1000/s/232534144914/scratchpad/base.pkl','wb'))
