# [float] K1: is the theta-linearisation at S1 coercive in ONE weight on the half line?
# L u = -u'''' - k^2 u'' + (Q - c x) u' - 2 k k'' u + 2k int_0^x k''' u   (u = delta theta, odd; kappa=k)
import numpy as np, pickle, sys
from scipy.interpolate import BSpline
from scipy.linalg import eigh, eig, null_space
from scipy.optimize import minimize
import os; c=.25; S=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','data','')   # copy of P2PLAN/scripts/k1.py, data path moved
sol=pickle.load(open(S+'s1sol.pkl','rb'))
class M:
  def __init__(s,X=80.,h=.35,deg=6):
    br=np.concatenate([np.arange(0,16,h),np.geomspace(16,X,45)])
    t=np.r_[[0]*deg,br,[X]*deg]; n=len(t)-deg-1
    g,wg=np.polynomial.legendre.leggauss(8)
    a=br[:-1,None];b=br[1:,None]
    s.x=((a+b)/2+(b-a)/2*g).ravel(); s.wq=((b-a)/2*wg).ravel()
    B=[BSpline(t,np.eye(n),deg,extrapolate=False)]
    for i in range(4): B.append(B[-1].derivative())
    s.B=[np.nan_to_num(bb(s.x)) for bb in B]
    # odd at 0: u=u''=u''''=0 ; clamp at X: u=u'=0
    C=np.array([np.nan_to_num(B[i](0.)) for i in (0,2,4)]+[np.eye(n)[-1],np.eye(n)[-2]])
    Z=null_space(C/np.linalg.norm(C,axis=1)[:,None]); s.B=[b_@Z for b_ in s.B]
    k,k1,p,q=sol(s.x); s.k,s.k1,s.k2=k,k1,c*p; s.k3=-c*k*q
    cum=lambda F: s.cum(F,br,g,wg)
    s.br,s.g,s.wg=br,g,wg
    s.Q=cum(k1[:,None]**2)[:,0]
    s.V=cum(s.k3[:,None]*s.B[0])
    s.LU=-s.B[4]-(k**2)[:,None]*s.B[2]+(s.Q-c*s.x)[:,None]*s.B[1]-(2*k*s.k2)[:,None]*s.B[0]+(2*k)[:,None]*s.V
  def cum(s,F,br,g,wg):
    m=len(g); ne=len(br)-1; V=np.polynomial.legendre.legvander(g,m-1); inv=np.linalg.inv(V)
    # integral matrix from -1 to g_i
    P=np.polynomial.legendre
    I=np.array([[P.legval(gi,P.legint(np.eye(m)[j],lbnd=-1)) for j in range(m)] for gi in g])@inv
    F=F.reshape(ne,m,-1); H=((br[1:]-br[:-1])/2)[:,None,None]
    loc=np.einsum('ij,ejk->eik',I,F)*H; tot=np.einsum('j,ejk->ek',wg,F)*H[:,0]
    c0=np.vstack([np.zeros((1,F.shape[2])),np.cumsum(tot,0)[:-1]])
    return (loc+c0[:,None]).reshape(ne*m,-1)
  def forms(s,w):
    W=(w*s.wq)[:,None]; G=s.B[0].T@(W*s.B[0]); A=s.B[0].T@(W*s.LU); return G,(A+A.T)/2
  def con(s,w,g): return s.B[0].T@(w*s.wq*g)
if __name__=='__main__':
  m=M()
  G,A=m.forms(np.ones_like(m.x)/(1+m.x**2)**2)
  Ln=np.linalg.solve(G,m.B[0].T@(((m.wq/(1+m.x**2)**2)[:,None])*m.LU))
  ev=np.linalg.eigvals(Ln); print('spectrum top',np.sort_complex(ev)[::-1][:8])
  gdir=m.x*m.k
  # check L g = g
  def run(w,cons,ret=False):
    G,A=m.forms(w); C=np.array([m.con(w,g) for g in cons]).reshape(len(cons),-1)
    Z=null_space(C/np.linalg.norm(C,axis=1)[:,None]) if len(cons) else np.eye(len(G))
    d=1/np.sqrt(np.diag(Z.T@G@Z)); 
    v=eigh(Z.T@A@Z,Z.T@G@Z,eigvals_only=True,subset_by_index=[Z.shape[1]-3,Z.shape[1]-1]); return v[::-1]
  # slow mode
  ei,vec=np.linalg.eig(Ln); j=np.argmin(abs(ei+.2562)); slow=(m.B[0]@vec[:,j]).real; j1=np.argmin(abs(ei-1)); g1=(m.B[0]@vec[:,j1]).real
  print('L g1=g1? corr with x k:',abs(np.sum(g1*gdir))/np.linalg.norm(g1)/np.linalg.norm(gdir))
  for q in (2,2.5,3,3.5,4): print('w=(1+x^2)^-q/.. q=%.1f'%q, run((1+m.x**2)**(-q/1.),[gdir]),run((1+m.x**2)**(-q/1.),[gdir,slow]))
  # optimise a weight: log w piecewise-linear phi' >=? param at nodes
  nodes=np.array([0,1,2,3,4,5,6,7,8,10,12,15,20,80.])
  from scipy.interpolate import PchipInterpolator
  def wt(p):
    # -log w derivative = spline of p; far 4/x..
    d=PchipInterpolator(nodes,np.r_[0,p]); return np.exp(-(d.antiderivative()(m.x)))
  def obj(p,cons):
    try: return run(wt(p),cons)[0]
    except Exception as e: return 10.
  p0=4*nodes[1:]/(1+nodes[1:]**2)
  for name,cons in (('g',[gdir]),('g,slow',[gdir,slow])):
    best=None
    for s0 in (p0,1.5*p0):
      r=minimize(obj,s0,args=(cons,),method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-3,fatol=1e-5))
      if best is None or r.fun<best.fun: best=r
    print(name,'opt',best.fun,run(wt(best.x),cons),'phi\' nodes',np.round(best.x,3),flush=True)
