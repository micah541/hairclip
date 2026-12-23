# [float] S1 profile by collocation: k''=c p, p'=-k q, q'=1+k p, c=1/4, even tip
import numpy as np
from scipy.integrate import solve_bvp, solve_ivp
c=0.25; X=200.
def f(x,y): k,k1,p,q=y; return np.array([k1,c*p,-k*q,1+k*p])
def bc(a,b): return np.array([a[1],a[3],b[1]*X+2*b[0],b[2]*c*X*X-6*b[0]])
s=solve_ivp(lambda x,y:f(x,y),(0,9),[1.539820637872,0,-2.500806276620,0],rtol=1e-12,atol=1e-13,dense_output=True,method='DOP853')
x=np.concatenate([np.linspace(0,9,400),np.geomspace(9,X,400)[1:]])
y=np.zeros((4,len(x))); m=x<=9; y[:,m]=s.sol(x[m]); e=s.sol(9.)
P=e[0]*81
y[0,~m]=P/x[~m]**2; y[1,~m]=-2*P/x[~m]**3; y[2,~m]=24*P/x[~m]**4; y[3,~m]=e[3]+x[~m]-9
r=solve_bvp(f,bc,x,y,tol=1e-9,max_nodes=60000)
print(r.status,r.message,r.y[0,0],r.y[2,0],'P~',r.sol(100.)[0]*1e4,r.sol(50.)[0]*2500)
np.savez('/tmp/claude-1000/s/232534144914/scratchpad/s1.npz',x=r.x,y=r.y)
import pickle; pickle.dump(r.sol,open('/tmp/claude-1000/s/232534144914/scratchpad/s1sol.pkl','wb'))
