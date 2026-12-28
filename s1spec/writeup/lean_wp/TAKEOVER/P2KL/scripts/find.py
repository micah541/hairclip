"""stage A (search): time pieces (tc interval /1024), table, mixing t/64, beta/2^40.  find.py out.jsonl a b.  Interior check as P2KA/run.py; then beta from float and outer check, bisecting time if needed."""
import sys; sys.path[:0]=["/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts","/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KL/scripts"]
import design as DS
from outq import *
DS.init(); f=open(sys.argv[1],'a'); done=set(json.loads(l)['slab'] for l in open(sys.argv[1])); TT={}
def fr(k):
  if k not in TT: K_=DS.KN[k]; TT[k]=DS.tab(K_[0],K_[1],np.array(K_[2]),K_[3])
  return TT[k]
rho=arb('0.06')
def beta(O,tc,g):
  ell,J=O.boxes(arb(tc),2); X=1.9*fl(ell); r0=1/g-.125; P=np.array([(fl(a),fl(v[0])) for a,b,v in J if 35<=fl(a)<=X]); x,k=P.T; m=r0/(X**.5-35**.5)
  return min((max(x*k*k/((r0-b*(X**.5-35**.5))*35**.5+b*x)),b) for b in m*np.linspace(0,1,400)[1:-1])
for i in range(int(sys.argv[2]),int(sys.argv[3])+1):
  if i in done: continue
  t0=time.time(); CAP=60 if i==80 else 64; s=Slab(i); A,B=fr(s.k),fr(s.k+1); g=np.arange(0,1.001,.0625); p=[]
  for j in ((i-1,8) if i>2 else (2,0),(i,4),(i,8)):
    r=[DS.rate(DS.mix(A,B,t),j)[0] for t in g]; p.append(g[int(np.argmax(r))])
  TCM=float(2*(DS.out[i,4]['tau']-0.15*i)/0.15-1); q2=np.polyfit([-1,TCM,1],p,2); ts=lambda tc:int(min(CAP,max(0,round(64*float(np.polyval(q2,tc))))))
  ok,why,pc=s.run(rho,ts,8 if i<30 else 4 if i<60 else 1); assert ok,(i,why)
  O=Out(i); st=[(a,b,t,0) for a,b,t in pc][::-1]; res=[]; worst=9; nc=0
  while st:
    a,b,t,d=st.pop(); y=(64-t)*TB[s.k]['Y'][70][9]+t*TB[s.k+1]['Y'][70][9]; g35=arb(fmpq(y,64*2**30)); r,be=beta(O,(a+b)/2,fl(g35)); be=round(be*2**40)
    for n,NS in ((4,4),(16,8),(16,32)):
      good=True
      for j in range(n):
        tb=arb(a)+(arb(b)-arb(a))*(2*j+1)/(2*n)+B1*(arb(b)-arb(a))/(2*n); o,inf,c=outer(O,tb,g35,arb(fmpq(be,2**40)),arb('0.61 +/- 0.05'),NS); nc+=c
        if not o: good=False; break
        worst=min(worst,inf)
      if good: break
    if good: assert a*1024==int(a*1024) and b*1024==int(b*1024); res.append([int(a*1024),int(b*1024),s.k,t,be])
    else:
      assert d<4,(i,a,b,t,inf,r); st+=[((a+b)/2,b,t,d+1),(a,(a+b)/2,t,d+1)]
  f.write(json.dumps(dict(slab=i,pieces=res))+'\n'); f.flush(); print(i,len(res),'margin',round(worst,4),'cells',nc,round(time.time()-t0,1),flush=True)
