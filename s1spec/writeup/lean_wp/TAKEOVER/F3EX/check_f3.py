"""F3EX: exact dyadics of the initial data, and a FLOAT check [est] of the Lean formulas (definition of F3, u3) against
the certified numbers.  python3 -I check_f3.py"""
from fractions import Fraction as Fr
import numpy as np
from scipy.integrate import solve_ivp
L=open('/home/claude/s1spec/step3/inA5.txt').read().splitlines(); i=[j for j,l in enumerate(L) if l.startswith('24 6 kk')][0]+25
names=L[10].split('var:')[1].split(';')[0].split(','); ws=[float(L[i+names.index('ws%d'%j)].split()[0]) for j in range(4)]
import math
for j,w in enumerate(ws):
    f=Fr(w); print('ws%d'%j,repr(w),f.numerator,'/ 2^%d'%int(math.log2(f.denominator)))
lam=-0.2561532224577463; print('lamt',Fr(lam)); st=-2.249077651121065; b=32-st
k0,p0=1.539820637871967,-2.500806276619851
def S(x,u): k,m,p,q=u; return [m,p/4,-k*q,1+k*p]
# S1 from the tip to x=20 (then the profile is numerically the straight arm)
s1=solve_ivp(S,[0,10.3],[k0,0,p0,0],method='DOP853',rtol=1e-13,atol=1e-14,dense_output=True)
def prof(x):
    if x<=10: return s1.sol(x)
    k,m,p,q=s1.sol(10); return np.array([0,0,0,x+st]) if x>10.0 else None
phi=lambda x:(1+x*x)**(2/3)/4
def P(x):
    E=(1+x*x)**(-1/3); return x*E/3,E/3-2*x*x*E**4/9,-2*x*E**4/3+16*x**3*E**7/27,-2*E**4/3+32*x*x*E**7/9-224*x**4*E**10/81
def G(x,y):   # y_j = e^phi W^(j)
    k,m,p,q=prof(x); P1=P(x)[0]; return [y[1]+P1*y[0],y[2]+P1*y[1],y[3]+P1*y[2],-k*k*y[2]+(k*m+q/4)*y[1]+(.5-lam)*y[0]+P1*y[3]]
so=solve_ivp(G,[b,0],ws,method='DOP853',rtol=1e-12,atol=1e-14,dense_output=True); y=so.sol
print('F(0),F1(0),F3(0)',y(0)[0],y(0)[1],y(0)[3]+y(0)[1])
def s7(u):
    # jets of S7 = u^4(35-84u+70u^2-20u^3)
    if u<=0: return [0]*5
    if u>=1: return [1,0,0,0,0]
    p=np.poly1d([-20,70,-84,35,0,0,0,0]); return [np.polyder(p,j)(u) if j else p(u) for j in range(5)]
def chi(x): j=s7((b-x)/3); return [j[n]*(-1/3)**n for n in range(5)]
psi=None
def u3(x):
    """u3 = (L^T-lamt) of rho f3 over rho for f3 = chi F (bump terms ~1e-7 are dropped): commutator form"""
    c=chi(x); y0,y1,y2,y3=y(x); k,m,p,q=prof(x)   # y_j = D^j F, D = d - P1
    return -(4*c[1]*y3+6*c[2]*y2+4*c[3]*y1+c[4]*y0)-k*k*(2*c[1]*y1+c[2]*y0)+(k*m+q/4)*c[1]*y0
Hm=1e-3; xs=b-3+Hm*(np.arange(3000)+.5)   # midpoint rule (the fourth derivative of chi jumps at both ends)
v=np.array([np.exp(-phi(x))*u3(x)**2 for x in xs]); print('||u3||_rho ramp part [est]',np.sqrt(v.sum()*Hm),'EPS1 6.6452e-5')
# --- bump part and total, <u3,g0> is not evaluated here
from numpy.polynomial import polynomial as Pn
c=(8-st)/(2884857583980813/2**48); Lb=4*c; F1=y(0)[1]; F3=y(0)[3]+y(0)[1]   # d3 = f3 - 3(P2) f1 at 0, P2(0)=1/3 => f3 = d3 + f1
aa=c*F1; bb=c**3*F3+c*F1*24/16
e1=Pn.polymul([0,4],Pn.polypow([1,0,-1],4)); e3=Pn.polymul([0,0,0,32/3],Pn.polypow([1,0,-1],4))
def uop(j,x):
    k,m,p,q=prof(x); p1,p2,p3,p4=P(x); f0,f1,f2,f3,f4=j
    d1=f1-p1*f0; d2=f2-2*p1*f1+(p1**2-p2)*f0
    d4=f4-4*p1*f3+6*(p1**2-p2)*f2+4*(-p1**3+3*p1*p2-p3)*f1+(p1**4-6*p1**2*p2+3*p2**2+4*p1*p3-p4)*f0
    return -d4-k*k*d2+(k*m+q/4)*d1+(.5-lam)*f0
xb=np.linspace(0,Lb,4001)
def jet(pp,x): return [Pn.polyval(x/Lb,Pn.polyder(pp,n) if n else pp)/Lb**n for n in range(5)]
ub=np.array([-aa*uop(jet(e1,x),x)-bb*uop(jet(e3,x),x) for x in xb])
nb=np.trapezoid(np.exp(-np.array([phi(x) for x in xb]))*ub**2,xb); nr=v.sum()*Hm
print('a,b',aa,bb,'bump part',np.sqrt(nb),'total ||u3|| [est]',np.sqrt(nb+nr),'INDEP_CHECK [cert] 4.674012e-5..4.674020e-5')
print('test of the ramp formula vs uop on chi F by jets: ', end='')
x=b-1.3; c_=chi(x); Y=y(x); p1,p2,p3,p4=P(x); k,m,p,q=prof(x)
f0=Y[0]; f1=Y[1]+p1*f0; f2=Y[2]+2*p1*f1-(p1**2-p2)*f0; f3=Y[3]+3*p1*f2-3*(p1**2-p2)*f1-(-p1**3+3*p1*p2-p3)*f0
D4=-k*k*Y[2]+(k*m+q/4)*Y[1]+(.5-lam)*Y[0]; f4=D4+4*p1*f3-6*(p1**2-p2)*f2-4*(-p1**3+3*p1*p2-p3)*f1-(p1**4-6*p1**2*p2+3*p2**2+4*p1*p3-p4)*f0
F=[f0,f1,f2,f3,f4]; J=[sum(math.comb(n,i)*c_[i]*F[n-i] for i in range(n+1)) for n in range(5)]
print(uop(J,x),u3(x))
