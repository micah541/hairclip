# [float] K1b: one-weight coercivity on the ACTUAL base slabs, with a dissipation reserve
#   form  <Lu,u>_w + rho*|u|^2 + th*|u''|^2 <= 0 on {x kappa}^perp_w ;  prints max eigenvalue of <Lu,u>+th|u''|^2
import numpy as np, pickle, sys
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2PLAN/scripts')
import k1
from scipy.interpolate import make_interp_spline, PchipInterpolator
from scipy.linalg import eigh, null_space
from scipy.optimize import minimize
xs,out=pickle.load(open(k1.S+'base.pkl','rb'))
m0=k1.M(X=300.)
def setbase(m,b):
  f=[make_interp_spline(xs,b['k'][j],k=3) for j in range(4)]
  x=m.x; m.k,m.k1,m.k2,m.k3=[g(x) for g in f]; c=b['c']
  m.Q=m.cum(m.k1[:,None]**2,m.br,m.g,m.wg)[:,0]; m.V=m.cum(m.k3[:,None]*m.B[0],m.br,m.g,m.wg)
  m.LU=-m.B[4]-(m.k**2)[:,None]*m.B[2]+(m.Q-c*x)[:,None]*m.B[1]-(2*m.k*m.k2)[:,None]*m.B[0]+(2*m.k)[:,None]*m.V
def run(m,w,th,ng=1):
  G,A=m.forms(w); D=m.B[2].T@((w*m.wq)[:,None]*m.B[2]); C=m.con(w,m.x*m.k)[None]
  Z=null_space(C/np.linalg.norm(C)) if ng else np.eye(len(G))
  return eigh(Z.T@(A+th*D)@Z,Z.T@G@Z,eigvals_only=True,subset_by_index=[Z.shape[1]-2,Z.shape[1]-1])[::-1]
nodes=np.array([0,1.5,3,4.5,6,8,10,12,16,300.])
def wt(m,p):
  d=PchipInterpolator(nodes,np.r_[0,p[:-1],p[-2]]); 
  x=m.x; L=d.antiderivative()(np.minimum(x,12)); q=p[-1]
  return np.exp(-L)*np.where(x>12,(1+144.)**(q/2)/(1+x*x)**(q/2),1.)
if __name__=='__main__':
  p0=np.array([.37,.5,.62,.74,.7,.62,.5,.4,4.])
  TH=float(sys.argv[1]) if len(sys.argv)>1 else .1
  m=m0
  def obj(p,ss):
    if p[-1]<2.2 or min(p[:-1])<0: return 9.
    r=-9.
    for i in ss: setbase(m,out[i]); r=max(r,run(m,wt(m,p),TH)[0])
    return r
  print('start',[ (i,round(obj(p0,[i]),4)) for i in out],flush=True)
  r=minimize(obj,p0,args=([2,20,180],),method='Nelder-Mead',options=dict(maxiter=260,xatol=1e-3,fatol=1e-4))
  print('common weight',np.round(r.x,3),r.fun)
  for i in out: setbase(m,out[i]); print(i,'c=%.5f'%out[i]['c'],'th=%.2f'%TH,run(m,wt(m,r.x),TH),'th=.3',run(m,wt(m,r.x),.3)[0],flush=True)
