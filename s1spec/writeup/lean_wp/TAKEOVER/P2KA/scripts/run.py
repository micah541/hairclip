"""[cert] driver: run.py out.jsonl rho(decimal) slab slab ... | a-b.  Interior x in [0,35], whole slab.  The mixing parameter t (integer/64) per time piece is chosen in float."""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
import design as DS, numpy as np, hashlib
from cert import *
DS.init(); f=open(sys.argv[1],'a'); rho=arb(sys.argv[2]); L=[]
for a in sys.argv[3:]: u=a.split('-'); L+=range(int(u[0]),int(u[-1])+1)
done=set(json.loads(l)['slab'] for l in open(sys.argv[1]))
TT={}
def fr(k):
  if k not in TT: K_=DS.KN[k]; TT[k]=DS.tab(K_[0],K_[1],DS.np.array(K_[2]),K_[3])
  return TT[k]
for i in L:
  if i in done: continue
  t0=time.time(); s=Slab(i); A,B=fr(s.k),fr(s.k+1); g=np.arange(0,1.001,.0625); p=[]
  for j in ((i-1,8) if i>2 else (2,0),(i,4),(i,8)):
    r=[DS.rate(DS.mix(A,B,t),j)[0] for t in g]; m=int(np.argmax(r)); p.append(g[m])
  TCM=float(2*(DS.out[i,4]['tau']-0.15*i)/0.15-1); q2=np.polyfit([-1,TCM,1],p,2)
  ts=lambda tc: int(min(64,max(0,round(64*float(np.polyval(q2,tc))))))
  ok,why,pc=s.run(rho,ts,8 if i<30 else 4 if i<60 else 1)
  rec=dict(slab=i,rho=sys.argv[2],ok=ok,fail=why,pieces=len(pc),checks=s.cnt,tables=[s.k,s.k+1],t=[min(v[2] for v in pc),max(v[2] for v in pc)] if pc else None,Q35=s.Q35.str(6) if ok else None)
  f.write(json.dumps(rec)+'\n'); f.flush(); print(rec,round(time.time()-t0,1),flush=True)
