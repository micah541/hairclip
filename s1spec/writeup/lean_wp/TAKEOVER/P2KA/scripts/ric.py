"""[float] backward Riccati for the pointwise certificate.  Notation: w'/w=ph (<0), om=sqrt(w), a=om u, b=om u', c=om u'', V=om*int_0^x k''' u, G=int_0^x w y k u dy.
W_total = W + diag(-(cx-Q)/2,0,0,0), Q=int k'^2.  N = W' + A^T W + W A + Q0 - sg sg^T/Rc, sg=W[b]+Sa e_a+ph e_b."""
import sys, numpy as np, pickle
sys.dont_write_bytecode=True
from scipy.interpolate import make_interp_spline
S='/tmp/claude-1000/s/232534144914/scratchpad/'
Rc=.95; K=8.; q=2.5; X0=35.; XW=16.   # P2NEW/FORMS.md v1: theta=1/20, K=8
ND=np.array([0,2,4,6,8,10,13,16.]); PH=np.array([0,9/20,1/2,7/10,3/5,13/20,3/5,5/32])
SL=np.diff(PH)/np.diff(ND)
def phi(x,side):
  """-(ph), -(ph') and L=-log w ; side=+1/-1 one-sided at nodes"""
  j=np.clip(np.searchsorted(ND,x,side='right' if side>0 else 'left')-1,0,len(ND)-1); C=np.r_[0,np.cumsum((PH[1:]+PH[:-1])/2*np.diff(ND))]
  jj=np.minimum(j,len(SL)-1); y=x-ND[jj]
  far=j>=len(SL)
  p=np.where(far,q/np.maximum(x,1),PH[jj]+SL[jj]*y); dp=np.where(far,-q/np.maximum(x,1)**2,SL[jj]); L=np.where(far,C[-1]+q*np.log(np.maximum(x,1)/XW),C[jj]+PH[jj]*y+SL[jj]*y*y/2)
  return p,dp,L
def coef(b,H,xs):
  """coefficients on x_n=n*H/2, one sided"""
  n=int(round(X0/(H/2))); x=np.arange(n+1)*H/2; kk=[make_interp_spline(xs,b['k'][j],k=5)(x) for j in range(4)]
  f=kk[1]**2; Q=np.r_[0,np.cumsum((f[1:]+f[:-1])/2*(H/2))]; r=[]
  for s in (1,-1):
    p,dp,L=phi(x,s); ph=-p; php=-dp; k,k1,k2,k3=kk; c=b['c']
    r.append(dict(ph=ph,Sa=(ph**2+php+k*k)/2,al=-(c-k1**2)/2-ph*(c*x-Q)/2+2*k*k2,k=k,k3=k3,g=np.exp(-L/2)*x*k))
  return x,r,Q[-1]
def Nmat(W,dW,f,rho):
  """arrays: W[...,4,4]"""
  A=np.zeros(W.shape); A[...,0,0]=A[...,1,1]=A[...,2,2]=f['ph']/2; A[...,0,1]=1; A[...,2,0]=f['k3']; A[...,3,0]=f['g']
  M=W@A; M=M+np.swapaxes(M,-1,-2)+dW; M[...,0,0]+=f['al']-rho; M[...,0,2]-=f['k']; M[...,2,0]-=f['k']
  s=W[...,1,:].copy(); s[...,0]+=f['Sa']; s[...,1]+=f['ph']
  return M-s[...,:,None]*s[...,None,:]/Rc
D0=np.array([0,2e-3,2e-4,2e-3])
NU=10.
def Wout(E):
  W0=np.zeros((4,4)); W0[0,1]=W0[1,0]=.06; W0[1,1]=-.05; W0[2,2]=-NU; W0[3,3]=K-E; return W0
W0=Wout(.05)
def solve(b,rho,xs,H=1/100,D=D0,W0=W0,keep=True):
  x,(fp,fm),Q=coef(b,H,xs); n=len(x)-1; W=W0.copy(); Ws=[W]; pick=lambda f,i:{k:v[i] for k,v in f.items()}; dd=np.diag(D)
  R=lambda W,f:-(Nmat(W,0*W,f,rho)-dd)
  for i in range(n,0,-2):
    f1,f2,f3=pick(fm,i),pick(fm,i-1),pick(fp,i-2)
    k1=R(W,f1);k2=R(W-H/2*k1,f2);k3=R(W-H/2*k2,f2);k4=R(W-H*k3,f3); W=W-H/6*(k1+2*k2+2*k3+k4)
    if not abs(W).max()<1e6: return None,x[i]
    Ws.append(W)
  return x[::2],np.array(Ws[::-1])
