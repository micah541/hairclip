"""Slot half-gap of Gamma_0 directly from the Lean series (no solver): y(s) from alpha=0 and from alpha=pi. [float]"""
import sys;sys.path.insert(0,'.')
import numpy as np,g0
L0,X0,b=g0.load(); x,w=np.polynomial.legendre.leggauss(12); e=np.linspace(0,np.pi,2001); h=e[1]-e[0]
a=(e[:-1,None]+h*(x+1)/2); ph=g0.phi_k(a.ravel(),L0,b)[0].reshape(a.shape); c=L0/2/np.pi
# gamma' = c*exp(i(-pi/2+phi)) = c*(sin phi, -cos phi)
X=X0+c*np.r_[0,np.cumsum((np.sin(ph)*w*h/2).sum(1))]; Y=-c*np.r_[0,np.cumsum((np.cos(ph)*w*h/2).sum(1))]
s=e*c; st=s[-1]-s
print('Y end',Y[-1],'min Y,max Y',Y.min(),Y.max())
m=np.where((Y[1:-1]-Y[:-2])*(Y[2:]-Y[1:-1])<=0)[0]+1
o=m[np.argsort(abs(Y[m]))][:12]
print('smallest |y| local extrema (s_from_tip,x,y):'); print(np.c_[st[o],X[o],Y[o]])
for v in (0.05,0.1,.2,.3,.5,.8,1.2,1.6,2,3,5,10,20,24,25): j=np.argmin(abs(st-v)); print(round(st[j],3),X[j].round(4),Y[j].round(6))
