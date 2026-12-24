# [float] kappa jets of the stored base (stored tip knots) at start/middle/end of slabs 2..180 on a uniform grid; input of the float design only
import sys, json, numpy as np, pickle
sys.dont_write_bytecode=True
sys.path.insert(0,'/home/claude/s1spec/step4/t1')
from polstore import load_slab
XT=np.array([float.fromhex(v) for v in json.load(open('/home/claude/s1spec/step4/p2/out_v42/tip_knots.json'))['xtip']])
xs=np.arange(0,40+1/80,1/40); out={}
for i in range(2,181):
  SP,d=load_slab('/home/claude/s1spec/step4/t1/polished_v2/slab_%03d.pkl'%i); SP.R.mesh.xtip=XT; n=SP.R.n
  nd=np.r_[0,[float(v) for v in SP.nd]] if len(SP.nd)==len(SP.Yn)-1 else np.array([float(v) for v in SP.nd])
  for j in (0,4,8):
    if j==0 and i>2: continue
    row=np.array([float(v.mid()) for v in SP.Yn[j]]); y,ell=row[:n],row[n]
    k=[SP.R.eval_at(y,ell,xs,m) for m in range(5)]; k0=1.5398206378719341
    out[i,j]=dict(ell=ell,c=-(k[4][0]+k[2][0]*k0**2)/k0,k=k[:4],tau=d['tau0']+d['dt']*nd[j])
pickle.dump((xs,out),open('/tmp/claude-1000/s/232534144914/scratchpad/ka_jets.pkl','wb')); print(len(out))
