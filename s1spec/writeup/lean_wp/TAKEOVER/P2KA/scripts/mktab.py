"""[float -> exact data] fits the Riccati solutions of design.KN by piecewise polynomials (cells [n/2,(n+1)/2], n=0..69; format of ThetaL.RTab with state 4):
 w(x)=(1-t)Y_n+tY_{n+1}+t(1-t)(C0+..+C4 t^4), t=2x-n.  All numbers integers / 2^30.  The node x=35 is set exactly to Wout(E).  -> out/tables.json"""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
from design import *
import design, json, hashlib
P=2**30; IJ=[(i,j) for i in range(4) for j in range(i+1)]; init(); T=[]
for k in KN:
  W=tab(k[0],k[1],np.array(k[2]),k[3])[0]; Y=[];Cf=[]; f=lambda z:int(round(float(z)*P)); W[-1]=Wout(k[3])
  for n in range(71): Y.append([f(W[50*n][e]) for e in IJ])
  t=np.arange(1,50)/50; B=np.array([t*(1-t)*t**j for j in range(5)]).T; err=0
  for n in range(70):
    row=[]
    for q_,e in enumerate(IJ):
      y=W[50*n:50*n+51,e[0],e[1]]; r=y[1:-1]-(1-t)*y[0]-t*y[-1]; c=np.linalg.lstsq(B,r,rcond=None)[0]; err=max(err,abs(B@c-r).max()); row.append([f(v) for v in c])
    Cf.append(row)
  T.append(dict(slab=k[0][0],node=k[0][1],E=f(k[3]),Y=Y,C=Cf)); print(k[0],'fit error %.1e'%err,flush=True)
s=json.dumps(dict(den='2^30',order=IJ,K=8,theta='1/20',tables=T),separators=(',',':')); open(sys.argv[1],'w').write(s); print(len(s),hashlib.sha256(s.encode()).hexdigest())
