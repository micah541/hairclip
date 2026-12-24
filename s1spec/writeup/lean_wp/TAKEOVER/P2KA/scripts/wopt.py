# [float] choose the weight: -w'/w = piecewise linear at nodes ND, then q/x (q=7/2) for x>=12.  Form <Lu,u>_w+th|u''|_w^2 - K<xk,u>_w^2, max eigenvalue.
import sys, numpy as np, pickle, time
sys.dont_write_bytecode=True
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2PLAN/scripts')
import k1
from scipy.interpolate import make_interp_spline
from scipy.linalg import eigh
from scipy.optimize import minimize
S='/tmp/claude-1000/s/232534144914/scratchpad/'
xs,out=pickle.load(open(S+'ka_jets.pkl','rb')); q=3.5; K=8.; TH=.1
m=k1.M(X=280.,h=.4); ND=np.array([0,1.5,3,4.5,6,8,10,12.])
def wt(p,x):
  v=np.r_[0,p,q/12]; ph=lambda y:np.interp(y,ND,v); g=np.linspace(0,12,2401); L=np.r_[0,np.cumsum((ph(g[1:])+ph(g[:-1]))/2*(g[1]-g[0]))]
  return np.exp(-np.interp(x,g,L))*np.where(x>12,(np.maximum(x,12)/12)**-q,1)
F={}
def pre(i):
  if i in F: return F[i]
  b=out[i]; x=m.x; k,k_1,k2,k3=[make_interp_spline(xs,b['k'][j],k=3)(x) for j in range(4)]
  Q=m.cum(k_1[:,None]**2,m.br,m.g,m.wg)[:,0]; V=m.cum(k3[:,None]*m.B[0],m.br,m.g,m.wg)
  F[i]=(k,-m.B[4]-(k**2)[:,None]*m.B[2]+(Q-b['c']*x)[:,None]*m.B[1]-(2*k*k2)[:,None]*m.B[0]+(2*k)[:,None]*V); return F[i]
def top(i,p,th=TH,K=K):
  k,LU=pre(i); w=wt(p,m.x)*m.wq; G=m.B[0].T@(w[:,None]*m.B[0]); A=m.B[0].T@(w[:,None]*LU); D=m.B[2].T@(w[:,None]*m.B[2]); g=m.B[0].T@(w*m.x*k)
  return eigh((A+A.T)/2+th*D-K*np.outer(g,g),G,eigvals_only=True,subset_by_index=[len(G)-1]*2)[0]
if __name__=='__main__':
  p=np.array([.408,.426,.54,.706,.571,.55]); SS=[(2,0),(20,8),(80,8),(180,8)]
  def obj(p): return 9. if min(p)<0 else max(top(i,p) for i in SS)
  t=time.time(); print(obj(p),time.time()-t,flush=True)
  for r_ in range(2):
    r=minimize(obj,p,method='Nelder-Mead',options=dict(maxiter=200,xatol=1e-3,fatol=1e-4)); p=r.x; print(r.fun,np.round(p,3),flush=True)
  p=np.round(p*32)/32; print('rounded to 1/32',p*32,[ (i,round(top(i,p),4)) for i in out]); print('K=4,16',[(top(i,p,K=4),top(i,p,K=16)) for i in SS])
