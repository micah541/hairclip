# [float] number of tables if each time piece must use ONE table (no interpolation): greedy cover of slabs 2..180 at a target rate
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
import design as DS; from design import *
out=init(); xs=DS.xs; EE=[(k[0][0],k[3]) for k in KN]; key=[(2,0)]+[(i,8) for i in range(2,181)]; pos={k:n for n,k in enumerate(key)}
def tabs(i):
  E=float(np.interp(i[0],*zip(*EE))); r=[]
  for rd in (.03,.045,.06):
    for m in (1,2,4,8):
      x,W=solve(out[i],rd+.002,xs,H,np.array([0,1e-2*m,1e-2*m,5e-3]),Wout(E))
      if x is None or W[0][1,1]<0: continue
      r.append((W,)+tuple(-(Nmat(W,0*W,f,rd+.002)-np.diag([0,1e-2*m,1e-2*m,5e-3])) for f in C(i)))
  return r
rho=float(sys.argv[1]); s=0; n=0; L=[]
while s<len(key)-1:
  best=None; step=1; m=s; fails=0
  while m<len(key) and fails<1:
    got=False
    for T in tabs(key[m]):
      if rate(T,key[s])[0]>=rho:
        got=True; h=m
        while h+1<len(key) and rate(T,key[h+1])[0]>=rho: h+=1
        if best is None or h>best[0]: best=(h,key[m])
    if not got: fails+=1
    if m-s>=40: m+=10
    elif m-s>=10: m+=4
    else: m+=1
  L.append((key[s][0],best[1][0],key[best[0]][0])); s=best[0]; n+=1; print(n,L[-1],flush=True)
  if n>70: break
print('rate',rho,'tables without interpolation:',n)
