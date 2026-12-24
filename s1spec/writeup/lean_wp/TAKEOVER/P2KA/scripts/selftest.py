"""[float] artificial case with known answer.  u on [0,pi], u(0)=0 (u'(0) free, u''(0)=0 natural), u(pi)=0 enforced by a penalty M u(pi)^2.
 F(u) = int u''^2 - lam u^2 + 2 mu int sin(x) u(x) V(x) dx + K G^2,  V=int_0^x sin u, G=int_0^pi sin u.
 Since 2 int V'V = V(pi)^2, F = |u''|^2 - lam|u|^2 + (mu+K) <sin,u>^2: critical lam* = min(1+(mu+K) pi/2, 16) exactly (M -> infinity).
 mu tests the non-local state V, K tests the removal of the unstable mode sin x (G state, end condition W_GG(pi)=K).  Pointwise certificate exists <=> lam<lam*."""
import numpy as np
def ok(lam,mu,K,M=1e5,n=40000):
  W=np.diag([M,0.,0.,K]); h=np.pi/n
  def R(W,x):
    s=np.sin(x); A=np.zeros((4,4)); A[0,1]=1; A[2,0]=s; A[3,0]=s; Q=np.zeros((4,4)); Q[0,0]=-lam; Q[0,2]=Q[2,0]=mu*s
    return -(Q+A.T@W+W@A)+np.outer(W[1],W[1])
  x=np.pi
  for i in range(n):
    hh=h
    k1=R(W,x);k2=R(W-hh/2*k1,x-hh/2);k3=R(W-hh/2*k2,x-hh/2);k4=R(W-hh*k3,x-hh); W=W-hh/6*(k1+2*k2+2*k3+k4); x-=hh
    if not abs(W).max()<1e8: return False
  return W[1,1]>=0
for mu,K in ((0,0),(0,4),(4,0),(2,3),(0,20),(20,0),(-1,3)):
  lo,hi=0.,40.
  for _ in range(13):
    m=(lo+hi)/2
    if ok(m,mu,K,n=4000): lo=m
    else: hi=m
  print('mu=%g K=%g  critical lam from the matrix inequality %.3f   exact %.3f'%(mu,K,lo,min(1+(mu+K)*np.pi/2,16)),flush=True)
