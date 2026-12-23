# [float] growth of the componentwise comparison recursion e' = |A| e backward from S to the tip, versus the true growth
import numpy as np
from scipy.integrate import solve_ivp
import sys
k0,p0=1.539820637871968101119,-2.500806276619851491670
f=lambda x,u:[u[1],u[2]/4,-u[0]*u[3],1+u[0]*u[2]]
sol=solve_ivp(f,[0,11.0],[k0,0,p0,0],rtol=1e-13,atol=1e-16,dense_output=True,method='DOP853')
stip=-2.24907765112
def st(sig):
    if sig<8: return np.abs(sol.sol(sig-stip))
    k=1.5346e-4*(8/sig)**(1/3)*np.exp(-.47247*(sig**(4/3)-16)); mu=(sig/4)**(1/3); return np.array([k,mu*k,4*mu*mu*k,sig])
def Aab(sig):
    k,m,p,q=st(sig); return np.array([[0,1,0,0],[0,0,.25,0],[q,0,0,k],[p,0,k,0]])
for mu in (1.5,1.625,1.75):
    S=4*mu**3; k=st(S)[0]; E=np.array([1,mu,4*mu*mu,1e-9])*k      # relative-1 error in k,m,p
    n=20000; h=(S-stip)/n; e=E.copy()
    for i in range(n): e=e+h*(Aab(S-(i+.5)*h)@(e+h/2*Aab(S-i*h)@e))
    print('mu',mu,'exact comparison: relative error 1 at S ->',e/np.array([k0,1,2.5,1]))
    for H,nu in ((.25,1),(.25,4),(.125,1),(.125,4)):
        e=E.copy(); n=int(round((S-stip)/H)); 
        for i in range(n):
            A=np.maximum(Aab(S-i*H),Aab(max(stip,S-(i+1)*H)))
            for j in range(nu): e=np.linalg.solve(np.eye(4)-H/nu*A,e)
        print('   H',H,'nu',nu,e/np.array([k0,1,2.5,1]))
