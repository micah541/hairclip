# [float] zone constants needed by ZoneBound: uses v2num/chk1 slab data (read only).
import sys,os,json,numpy as np
sys.dont_write_bytecode=True
B=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
sys.path[:0]=[B+'/P2NEW/scripts',B+'/R_P2NEW/scripts']
from chk1 import slab,quad,cum,w3
from v2num import st
for i in [2,3,5,10,20,40,80,120,150,180]:
  f,l,sc,d=slab(i,0)
  br0=np.unique(np.r_[np.arange(0,16,.2),np.geomspace(16,l-20,160),np.linspace(l-20,l,60)]); yz=2*l-br0[br0>=.1*l]
  br=np.unique(np.r_[br0,yz,1.02*l]); br=br[br<=1.9*l+1e-9]; x,q=quad(br); inn=x<l; y=np.where(inn,x,2*l-x); zone=x>1.02*l
  k=[f(y,m)*np.where(inn,1,(-1)**m) for m in range(5)]
  w,w1,w2=w3(x); z,z1,z2=st(x/l); z1=z1/l; z2=z2/l**2
  I=lambda F:float(np.sum(q*F))
  km=abs(f(np.array([l]),0)[0]); wl=float(w3(np.array([l]))[0][0])
  ks=[np.abs(f(y,m))/km for m in range(4)]
  xx=1.9*l
  print(i,dict(l=round(float(l),1),km=km,wl=wl,eN=np.sqrt(I(w*(x*k[0]*(1-z))**2)),d1=np.abs(z1).max(),d2=np.abs(z2).max(),
   k0z=np.sqrt(I(zone*w*k[0]**2)),k0m=np.abs(k[0][zone]).max(),k1m=np.abs(k[1][zone]).max(),k3=np.sqrt(I(k[3]**2/w)),k3z=np.sqrt(I(zone*k[3]**2/w)),
   H=[np.sqrt(4*I(zone*w*kk**2)/wl) for kk in ks], xw=xx*0+np.sqrt(I(w*(x*k[0])**2)), kw=np.sqrt(I(w*k[0]**2)),k1w=np.sqrt(I(k[1]**2/w)),supk=np.abs(k[0]).max()))
