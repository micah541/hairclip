"""identity check for theta.py: -<Lv,v>_rho (literal Lop) = int of the pointwise form, for an even polynomial-type v vanishing to order 5 at X=xChi1 (arb quadrature)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from bx import *
X=xChi1
def v(x): return pw(1-x*x/(X*X),5)*(1+x*x/7-(x*x/9)*(x*x/9))
l=r=arb(0)
for a,b in grid(0,xChi1,1/16):
    def F(x):
        d=[D_(v,j)(x) if j else v(x) for j in range(5)]; K,M,P,Q_=k(x),m(x),p(x),q(x); h=dphi(x); c0=arb(1)/4-3*M*M-K*P; l1=5*K*M+Q_/4; w=rho(x)
        return [-w*d[0]*(-d[4]-K*K*d[2]-l1*d[1]+c0*d[0]),w*(d[2]*d[2]-2*h*d[1]*d[2]+(h*h-D_(dphi)(x)+K*K)*d[0]*d[2]+l1*d[0]*d[1]-c0*d[0]*d[0])]
    s=tint(F,a,b,10); l+=s[0]; r+=s[1]
print(l.str(15),r.str(15),(l-r).str(5)); assert (l-r).contains(0) and abs(float(l-r))<1e-9*abs(float(l)); print('identity ok')
