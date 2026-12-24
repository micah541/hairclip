# [float] reads the pinned base store (read only, stored tip knots of v42) for ALL slabs; saves kappa jets at start/mid/end rows.
import sys, json, numpy as np, os
sys.path.insert(0,'/home/claude/s1spec/step4/t1')
from polstore import load_slab
SC='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2NEW/out/data/'
XT=np.array([float.fromhex(v) for v in json.load(open('/home/claude/s1spec/step4/p2/out_v42/tip_knots.json'))['xtip']])
xs=np.unique(np.concatenate([np.linspace(0,20,801),np.geomspace(20,60,300),np.geomspace(60,500,260)]))
K=[];S=[]
for i in range(181):
  SP,d=load_slab('/home/claude/s1spec/step4/t1/polished_v2/slab_%03d.pkl'%i); SP.R.mesh.xtip=XT; n=SP.R.n
  kk=[];ss=[]
  for j in (0,4,8):
    row=np.array([float(v.mid()) for v in SP.Yn[j]]); y,ell,lnl,c,t=row[:n],*row[n:n+4]
    kk.append([SP.R.eval_at(y,ell,np.minimum(xs,2*ell-xs),m)*np.where(xs>ell,(-1)**m,1) for m in range(6)]); ss.append([ell,lnl,c,t])
  K.append(kk); S.append(ss)
  if i%20==0: print(i,d['cfg'],d['dt'],d['tau0'],ss[0],ss[2],flush=True)
np.savez(SC+'base.npz',xs=xs,K=np.array(K,dtype=np.float64),S=np.array(S))
