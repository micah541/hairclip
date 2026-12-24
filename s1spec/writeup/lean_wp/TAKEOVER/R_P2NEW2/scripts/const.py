# [float] constants of C1 (1)-(4) at rows 0,4,8 of chosen slabs; slopes s'_a with the weight as WRITTEN (zeta^{2+3a/2}); u'''-u''' term
from lib import *
from math import comb
tot={}
def one(i,row):
  f,l,s=slab(i,row); br=np.unique(np.r_[np.linspace(0,20,401),np.geomspace(20,l-min(100,l/3),500),np.linspace(l-min(100,l/3),l,300)]); br=np.unique(np.r_[br,2*l-br[br>.1*l]]); x,q=quad(br)
  k=kref(f,l,x); S=np.sqrt(1+x*x/64); z,z1,z2=cutf(x,l); w,a,b=lw(x); r={}
  for j in range(5): r['K%d'%j]=(abs(k[j])*S**(j+1)).max()
  for n in range(4): r['KK%d'%n]=(abs(sum(comb(n,m)*k[m]*k[n-m] for m in range(n+1)))*S**(n+2)).max()
  sl=lambda p,m,e:(abs((a+p*(x/32)/S**2)*S*z**e+m*z1*S*z**(e-1)))
  ok=z>1e-9
  for A in (3,4,5): r['s%d'%A]=sl(A-2,2*A-4,1)[ok].max()
  for A in (1,2,3): r["s'%d"%A]=sl(A,2+1.5*A,.75)[ok].max(); r["s'in%d"%A]=sl(A,2+1.5*A,.75)[ok&(x<1.02*l)].max()
  # omega = w S^8 z^8
  L1=a+4*x/32/S**2; L2=b+2*a*4*x/32/S**2+12*(x/32/S**2)**2+4/32/S**2
  r['o1']=abs((L1*z+8*z1)*S).max(); r['o2']=abs(((L2)*z*z+16*L1*z*z1+56*z1**2+8*z*z2)*S**2).max()
  Q=cum(k[1][:,None]**2,br)[:,0]; c=tipc(f); dd=-3.5*c+3.5*k[1]**2+.5*(c*x-Q)*L1; r['d+9/50']=((dd+.18)*S**4).max(); r['maxd']=dd.max()
  # k' (and k'', k''') sup in the zone only (x>1.02 l) and on y in [.1l,l]
  m=x>.1*l; r['zK1']=(abs(k[1])*S**2)[m].max(); r['zK2']=(abs(k[2])*S**3)[m].max(); r['zK3']=(abs(k[3])*S**4)[m].max(); r['zK0']=(abs(k[0])*S)[m].max(); r['l']=l; r['c']=c
  return r
L=[int(v) for v in sys.argv[1:]]
for i in L:
  for row in (0,4,8):
    r=one(i,row)
    if i in (2,90,180) and row==0: print(i,row,{a:float('%.4g'%b) for a,b in r.items()},flush=True)
    for a,b in r.items(): 
      if a not in tot or b>tot[a][0]: tot[a]=(float(b),i,row)
print('MAX',{a:('%.5g'%b[0],b[1],b[2]) for a,b in tot.items()})
