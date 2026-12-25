"""[cert] the premise CoerCert of Hairclip/P2K/Defs.lean, for the stored step-4 base (slabs 2..180): data read from the Lean files.
 cells: N = P2.Nm > 0 on the closed cells (P2KA/scripts/cert.py, arb 128 bit; LDL^T), rate 3/50, reserve 1/20; outer: the fields of OutCert (outq.outer).  usage: cert_lean.py out.jsonl a b [neg]"""
import sys; sys.path[:0]=["/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts","/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KL/scripts"]
from outq import *
import cert, leandata as LD
cert.TB[:]=[dict(t,slab=0) for t in LD.tables()]; PC=LD.pieces(); f=open(sys.argv[1],'a'); done=set(json.loads(l)['slab'] for l in open(sys.argv[1]))
if not done: f.write(json.dumps(dict(slab=0,lean_sha256=LD.SHA))+'\n')
rho=arb(fmpq(3,50))
for i in range(int(sys.argv[2]),int(sys.argv[3])+1):
  if i in done: continue
  t0=time.time(); P=[p for p in PC if p[0]==i]; assert P[0][1]==-1024 and P[-1][2]==1024 and all(u[2]==v[1] for u,v in zip(P,P[1:]))
  s=Slab(i); O=Out(i); ok=True; mg=9; nc=n4=0; why=None; qm=0
  for _,a,b,n,t,be in P:
    s.k=n; s.cnt=0; s.maxd=7; assert 0<=t<=64 and be>0; r=s.piece(a/1024,b/1024,rho,t); n4+=s.cnt
    if not r[0]: ok=False; why=['cell',a,b,str(r[1])]; break
    qm=max(qm,float(r[1].upper())); y=(64-t)*TB[n]['Y'][70][9]+t*TB[n+1]['Y'][70][9]; g35=arb(fmpq(y,64*2**30)); assert 0<y<=8*64*2**30
    for m,NS in ((4,4),(16,8),(16,32)):
      good=True
      for j in range(m):
        tb=(arb(a)+(arb(b)-a)*(2*j+1)/(2*m)+B1*(arb(b)-a)/(2*m))/1024; o,inf,c=outer(O,tb,g35,arb(fmpq(be,2**40)),r[1],NS); nc+=c
        if not o: good=False; break
        mg=min(mg,inf)
      if good: break
    if not good: ok=False; why=['outer',a,b,inf]; break
  rec=dict(slab=i,ok=ok,why=why,pieces=len(P),matrix_tests=n4,scalar_cells=nc,outer_margin=round(mg,5),Q35=qm); f.write(json.dumps(rec)+'\n'); f.flush(); print(rec,round(time.time()-t0,1),flush=True)
