# [float] clock of the base alone: int lam~^4 dtau over [tau_a, end of slab 180], from ln lam~ by quadrature, and the crude slab-wise sup sum
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk1 import *
from scipy.interpolate import BarycentricInterpolator
tot=up=0
for i in range(2,181):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); n=SP.R.n; r=np.array([float(v.mid()) for v in d and [row[n+1] for row in SP.Yn]]); nd=np.r_[0,[float(v) for v in SP.RD.cm]]
  a=0.; 
  if i==2: a=(1+982986695892350/2**50)/2; print('tau_a',d['tau0']+a*d['dt'])
  p=BarycentricInterpolator(nd,r); u=a+(1-a)*(gg+1)/2; s=(np.exp(4*p(u))*gw).sum()*(1-a)/2*d['dt']; tot+=s; up+=np.exp(4*p(a))*(1-a)*d['dt']
print('int lam~^4 = %.6e  slab-start upper sum = %.6e  tau_f=%r'%(tot,up,d['tau0']+d['dt']))
