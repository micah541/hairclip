# [float] independent check of the certificate polynomials and of the exported numbers against scipy forward integration from the tip
import json,numpy as np
from scipy.integrate import solve_ivp
c=json.load(open('../out/cert.json')); b=2.0**c['B']; S=343/16; r=2.0**-c['rho']; st=-2.249077651121063614
f=lambda x,u:[u[1],u[2]/4,-u[0]*u[3],1+u[0]*u[2],u[0]]
s=solve_ivp(f,[0,9.5],[1.539820637871968101,0,-2.500806276619851492,0,0],rtol=1e-13,atol=1e-15,dense_output=True,method='DOP853')
mx=0
for i,pc in enumerate(c['Pm']):
    for t in (-.9,-.3,.4,1.):
        sg=S-(2*i+1)*r-r*t; x=sg-st
        if 0<=x<=9: mx=max(mx,max(abs(sum(z/b*t**n for n,z in enumerate(L))-s.sol(x)[j]) for j,L in enumerate(pc)))
print('max difference on x in [0,9]',mx,'turning to 8:',s.sol(8-st)[4] if 8-st<9.5 else s.sol(9.5)[4])
s=solve_ivp(f,[0,8-st],[1.539820637871968101,0,-2.500806276619851492,0,0],rtol=1e-13,atol=1e-15,method='DOP853'); print('turning(X0)',s.y[4][-1])
