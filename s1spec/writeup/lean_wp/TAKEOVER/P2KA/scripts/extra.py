"""[cert] (a) highest rate that the SAME tables certify on the four sample slabs; (b) reach of ONE table (no mixing) at rates .03 and .06; (c) negative tests."""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
from cert import *
import cert, copy
def go(i,rho,t,k=None,npc=1,maxs=5):
  s=Slab(i); s.k=s.k if k is None else k; return s.run(arb(rho),t,npc,maxs=maxs)[0]
IN={r['slab']:r for r in map(json.loads,open(P2+'P2KA/out/inner.jsonl'))}
for i in (2,20,80,180):
  best=None
  for rho in ('0.061','0.062','0.063','0.064','0.065','0.066','0.067','0.068','0.069','0.070','0.071'):
    lo,hi=IN[i]['t']
    if go(i,rho,lambda tc:round(lo+(hi-lo)*(tc+1)/2),npc=8 if i<30 else 1): best=rho
    else: break
  print('(a) slab',i,'highest certified rate',best or '0.06',flush=True)
for n in range(12):
  k,t=(n,0) if n<11 else (10,64); c=TB[n]['slab']; c+=(0 if TB[n]['node']==0 else 0); r=[]
  for rho in ('0.03','0.06'):
    ok=[]
    for d in (-1,1):
      j=c if d>0 else c-1
      while 2<=j<=180 and go(j,rho,lambda tc:t,k,npc=4,maxs=3): ok.append(j); j+=d
    r.append((rho,min(ok) if ok else None,max(ok) if ok else None))
  print('(b) table',n,'(slab %d)'%c,'alone covers whole slabs',r,flush=True)
print('(c) rate 0.08 on slab 180:',go(180,'0.08',lambda tc:64),'| slab 2:',go(2,'0.08',lambda tc:5,npc=8))
TB[11]['Y'][9][3]+=2**30//50; cert.CELLS.clear(); print('(c) one node value W_Va(4.5) of the last table changed by 0.02, slab 180:',go(180,'0.06',lambda tc:64)); TB[11]['Y'][9][3]-=2**30//50; cert.CELLS.clear()
o=cert.Slab.kap
def bad(s,c): return [p*(arb('1.03')) for p in o(s,c)]
cert.Slab.kap=bad; print('(c) kappa scaled by 1.03, slab 180:',go(180,'0.06',lambda tc:64)); cert.Slab.kap=o; print('(c) control, slab 180:',go(180,'0.06',lambda tc:64))
