# [float] own code: best constant C_m in  Q_m(u)+0.06 N_m^2+0.3|u_{m+2}|^2_{omega} <= C (N_0^2+B^2), as a generalised eigenvalue, with cut-off zeta_1,
# saturated sigma, moving cut-off, reflection past the far tip and the feedback. Q_m = <omega u_m, d^m(Lu - K g(u) x k)> in weak form.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk1 import *
from math import comb
from scipy.linalg import null_space
def hz(z):   # C^2 nondecreasing, z^2 up to .4, constant from .6 : z^2 cut by quintic blend of slope
  s,_,_=step(z,.4,.6); zz=np.linspace(0,2,20001); sl=2*zz*step(zz,.4,.6)[0]; H=np.r_[0,np.cumsum((sl[1:]+sl[:-1])/2*np.diff(zz))]
  return np.interp(z,zz,H), 2*z*s, 2*s+2*z*step(z,.4,.6)[1]
def lev(i,row,m,K=8.,r0=.06,th=.3,zone=True):
  f,l,sc,d=slab(i,row); dg=7
  br0=np.unique(np.r_[np.arange(0,16,.5),np.geomspace(16,.55*l,22 if l<1e3 else 60),np.linspace(.55*l,l,40)])
  t=np.r_[[0]*dg,br0,[l]*dg]; nb=len(t)-dg-1; B=[BSpline(t,np.eye(nb),dg)]; B+=[B[0].derivative(j) for j in range(1,m+3)]
  yz=np.sort(2*l-br0[br0>=.55*l*(1-1e-12)]); br=np.r_[br0,yz[1:]]; x,q=quad(br); inn=x<l; yy=np.where(inn,x,2*l-x)
  k=[f(yy,j)*np.where(inn,1,(-1)**j) for j in range(6)]; k0=f(np.array([0.]),0)[0]; c=-(f(np.array([0.]),4)[0]+k0**2*f(np.array([0.]),2)[0])/k0
  kl=f(np.array([l]),0)[0]; ul=B[0](l)
  C=[B[j](0.) for j in range(0,m+3,2)]+[B[j](l)-ul*(f(np.array([l]),j)[0]/kl) for j in range(2,min(m+2,5),2)]
  C=np.array(C); Z=null_space(C/np.linalg.norm(C,axis=1)[:,None])
  U=[]
  for j in range(m+3):
    b=B[j](yy); kj=f(yy,j) if j<6 else 0*yy
    ex=-(-1.)**j*b+2*np.outer((-1.)**j*kj/kl,ul); U.append(np.where(inn[:,None],b,ex)@Z)
  Q=cum(k[1][:,None]**2,br)[:,0]; Ql=np.interp(l,x,Q); R=2*cum(k[1][:,None]*U[2],br)
  w,w1,w2=w3(x); h,h1,h2=hz(x/l); s=1+l*l/64*h; s1=l/64*h1; s2=h2/64
  W=w*s**m; W1=w1*s**m+w*m*s**(m-1)*s1; W2=w2*s**m+2*w1*m*s**(m-1)*s1+w*(m*(m-1)*s**(m-2)*s1**2+m*s**(m-1)*s2)
  z,z1,z2=step(x/l,1.02,1.4); z1=z1/l; z2=z2/l/l; O2=W2*z*z+4*W1*z*z1+2*W*(z1*z1+z*z2); O1=W1*z*z+2*W*z*z1; O=W*z*z
  g=lambda a,A,Cc:(A*(a*q)[:,None]).T@Cc
  ld=c*l-Ql; sd=(2*l*ld*h-h1*x*ld)/64        # sigma_tau at fixed x
  # quartic part
  F=-g(O,U[m+2],U[m+2])-2*g(O1,U[m+1],U[m+2])-g(O2,U[m],U[m+2])
  k2=[sum(comb(n,p)*k[p]*k[n-p] for p in range(n+1)) for n in range(m+1)]
  P=sum(comb(m,a)*(k2[a][:,None]*U[m+1-a]) for a in range(m+1)); F+=g(O,U[m+1],P)+g(O1,U[m],P)
  # transport (Q-cx)u' : derivatives
  Qd=[Q-c*x]+[sum(comb(n,p)*k[1+p]*k[1+n-p] for p in range(n+1))-(c if n==0 else 0) for n in range(m)]
  F+=-.5*g(O1*Qd[0]+O*Qd[1],U[m],U[m])+sum(comb(m,a)*g(O*Qd[a],U[m],U[m+1-a]) for a in range(1,m+1))
  Rd=[R]+[2*sum(comb(n,p)*(k[1+p][:,None]*U[2+n-p]) for p in range(n+1)) for n in range(m)]
  F+=sum(comb(m,a)*g(O*k[a],U[m],Rd[m-a]) for a in range(m+1))
  F+=.5*g(w*m*s**(m-1)*sd*z*z+W*2*z*z1*(-x)*ld/l,U[m],U[m])
  z0,z01,_=step(x/l,1.02,1.9); G0=U[0].T@(w*z0**2*q*x*k[0]); xk=x*k[m]+m*k[m-1]; F-=K*np.outer(U[m].T@(O*q*xk),G0); F=(F+F.T)/2
  Gm=g(O,U[m],U[m]); Dm=g(O,U[m+2],U[m+2]); Z0=np.minimum(z0,1); G=g(w*Z0**2,U[0],U[0])+g(w*Z0**2,U[2],U[2])
  M=F+r0*Gm+th*Dm; sc_=1/np.sqrt(np.diag(G+Dm*1e-6)); N=lambda A:A*sc_[:,None]*sc_[None,:]
  # C = sup of M over G : solve via bisection on positivity (G badly scaled at high derivatives) -> eig of (M - C G) w.r.t. (G+Dm)
  H=N(G+Dm+Gm); lo,hi=0.,1e7
  for _ in range(40):
    C_=(lo*hi)**.5 if lo>0 else hi/2; e=eigh(N(M-C_*G),H,eigvals_only=True,subset_by_index=[len(H)-1]*2)[0]
    if e>1e-9: lo=max(C_,1e-3)
    else: hi=C_
    if lo>0 and hi/lo<1.01: break
  return hi
if __name__=='__main__':
  for i,row in ((2,0),(3,0),(20,4),(180,8)):
    for m in (3,4): print('slab',i,'m',m,'C>= (sharp) %.4g'%lev(i,row,m),flush=True)
