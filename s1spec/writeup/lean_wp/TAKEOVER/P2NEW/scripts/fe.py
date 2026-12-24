# [float] finite elements for the level-0 form of FORMS.md (weight w = exp(-phi), phi' continuous piecewise linear, tail q/x).
import sys, numpy as np
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import k1
from scipy.linalg import eigh, null_space
from scipy.interpolate import make_interp_spline
SC='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2NEW/out/data/'
d=np.load(SC+'base.npz'); xs,K,S=d['xs'],d['K'],d['S']; K0=1.5398206378719341
def cc(i,j): k=K[i,j,:,0]; return -(k[4]+k[0]**2*k[2])/k[0]
class Wt:
  """nodes N (last = X0), slopes p of phi' (p[0]=0), tail phi'=q/x, q=p[-1]*X0"""
  def __init__(s,N,p): s.N=np.array(N,float); s.p=np.array(p,float); s.q=s.p[-1]*s.N[-1]; s.I=np.r_[0,np.cumsum((s.p[1:]+s.p[:-1])/2*np.diff(s.N))]
  def __call__(s,x):
    x=np.asarray(x,float); i=np.clip(np.searchsorted(s.N,x,side='right')-1,0,len(s.N)-2); t=x-s.N[i]; h=np.diff(s.N)[i]; sl=(s.p[i+1]-s.p[i])/h
    ph=s.I[i]+s.p[i]*t+sl*t*t/2; f=x>s.N[-1]; xx=np.where(f,x,1.)
    ph=np.where(f,s.I[-1]+s.q*np.log(xx/s.N[-1]),ph); p1=np.where(f,s.q/xx,s.p[i]+sl*t); p2=np.where(f,-s.q/xx**2,sl)
    w=np.exp(-ph); return w,-p1*w,(p1*p1-p2)*w     # w,w',w''
def mk(X=300.,h=.35): return k1.M(X=X,h=h)
def setbase(m,i,j):
  f=[make_interp_spline(xs,K[i,j,l],k=3) for l in range(4)]; x=m.x; m.k,m.k1,m.k2,m.k3=[g(x) for g in f]; m.c=cc(i,j)
  m.Q=m.cum(m.k1[:,None]**2,m.br,m.g,m.wg)[:,0]; m.V=m.cum(m.k3[:,None]*m.B[0],m.br,m.g,m.wg)
def mats(m,wt):
  """form exactly as in FORMS.md (weak): F(u) = -int w u''^2 - 2 w'u'u'' - w''u u'' + w k^2 u'^2 + w'k^2 u u' + 1/2 (w(cx-Q))' u^2 -(2 w k k''+... )"""
  w,w1,w2=wt(m.x); q=m.wq; U,U1,U2=m.B[0],m.B[1],m.B[2]; k,k1_,k2=m.k,m.k1,m.k2; x=m.x
  g=lambda a,A,B:(A*(a*q)[:,None]).T@B
  # -<k^2u'',u>_w = int w k^2 u'^2 + (w'k^2+2wkk')u u'
  F=-g(w,U2,U2)-2*g(w1,U1,U2)-g(w2,U,U2)+g(w*k*k,U1,U1)+g(w1*k*k+2*w*k*k1_,U,U1)+.5*g(w1*(m.c*x-m.Q)+w*(m.c-k1_**2),U,U)-2*g(w*k*k2,U,U)+2*g(w*k,U,m.V)
  G=g(w,U,U); D=g(w,U2,U2); C=U.T@(w*q*x*k); return (F+F.T)/2,G,D,C,float((w*q*(x*k)**2).sum())
def rate(m,wt,th,K):
  F,G,D,C,n=mats(m,wt); return eigh(F+th*D-K*np.outer(C,C),G,eigvals_only=True,subset_by_index=[len(G)-1]*2)[0]
