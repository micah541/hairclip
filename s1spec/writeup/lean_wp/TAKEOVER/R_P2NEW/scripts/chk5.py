# [float] (a) spectrum of L at the end base (close to S1); (b) N3 from N0,N4 alone by the weighted chain: can level 3 be dropped?
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk1 import *
from scipy.linalg import null_space
f,l,sc,d=slab(180,8); br=np.r_[np.arange(0,16,.4),np.geomspace(16,120,40)]; dg=6; t=np.r_[[0]*dg,br,[120]*dg]; nb=len(t)-dg-1; B=[BSpline(t,np.eye(nb),dg)]; B+=[B[0].derivative(j) for j in range(1,5)]
x,q=quad(br); Z=null_space(np.array([B[0](0.),B[2](0.)/9,B[4](0.)/500,np.eye(nb)[-1],np.eye(nb)[-2]])); U=[b(x)@Z for b in B]; k=[f(x,m) for m in range(5)]; c=.25
Q=cum(k[1][:,None]**2,br)[:,0]; V=cum(k[3][:,None]*U[0],br)
LU=-U[4]-(k[0]**2)[:,None]*U[2]+(Q-c*x)[:,None]*U[1]-(2*k[0]*k[2])[:,None]*U[0]+(2*k[0])[:,None]*V
w=1/(1+x*x)**2.5; G=U[0].T@((w*q)[:,None]*U[0]); A=U[0].T@((w*q)[:,None]*LU); ev=np.linalg.eigvals(np.linalg.solve(G,A)); print('top spectrum of L (alpha=-1.13e-4 base):',np.sort(ev.real)[::-1][:5])
X=np.r_[np.linspace(0,60,6001),np.geomspace(60.01,1e5,4000)]; sg=1+(X/8)**2; ds=2*X/64/sg
s=[np.max(np.abs(-phi1(X)+a*ds)*np.sqrt(sg)) for a in range(4)]; print('slopes',np.round(s,3))
for fac in (1,2):
  N=[7.49e-13*fac,1e-3,1e-3,1e-3,8.06e-7*fac]
  for _ in range(5000):
    for a in (1,2,3): b=s[a]*N[a-1]; N[a]=min(N[a],(b+np.sqrt(b*b+4*N[a-1]*N[a+1]))/2)
  print('factor',fac,'chain N1..N3 from N0,N4 only',['%.2e'%v for v in N])
