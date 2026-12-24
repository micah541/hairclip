from lib import *
from math import comb
for i in (2,3,4,90,180):
 for row in ((0,1,2,4,8) if i<5 else (0,)):
  f,l,s=slab(i,row); o=[]
  for lab,x in (('core',np.linspace(0,30,60001)),('mid',np.geomspace(30,l,60000)),('zone',np.linspace(l,1.9*l,60000)),):
    k=kref(f,l,x); S=np.sqrt(1+x*x/64); kk3=sum(comb(3,m)*k[m]*k[3-m] for m in range(4)); a=[abs(k[j])*S**(j+1) for j in range(5)]+[abs(kk3)*S**5]
    o.append((lab,['%.5g@%.4g'%(v.max(),x[v.argmax()]) for v in a]))
  print(i,row,'l=%.5g'%l,*o,sep='\n   ')
