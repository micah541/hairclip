"""WP23b_X S0: independent check of R_L2S §1 route (a) (CrossSpec2). Exact parts in sympy, rest float sweep [float]."""
import sympy as sp, numpy as np
from scipy.integrate import simpson
t=sp.symbols('t')
P=10*t**3-15*t**4+6*t**5; P1=sp.diff(P,t)
# exact: S(t) >= 1/2 on [1/2,1]  (P-1/2 has root t=1/2 only, factor)
print('S(1/2)=',P.subs(t,sp.Rational(1,2)), ' factor(S-1/2)=',sp.factor(P-sp.Rational(1,2)))
print('roots of S-1/2 in R:',[r for r in sp.real_roots(P-sp.Rational(1,2))])
print('max S1 = ',sp.maximum(P1,t,sp.Interval(0,1)))
# exact: (14 sqrt2)^2 = 392 >= 361 = 19^2
print('392>=361',392>=361)
ab=sp.Float('2.140390000000001e-7',30); e28=sp.Rational(1,28**4)
KX2=4*ab/19; KX1=ab*(sp.Rational(1,14)+15/(19*sp.log(2)))
print('KX2',sp.N(KX2,12),' e28*Gh22',sp.N(e28*sp.Float('8.0183760873046e4',30),12))
print('KX1',sp.N(KX1,12),' G21*e28',sp.N(e28*sp.Float('118.552128707',30),12))
# float sweep
def S(x): x=np.clip(x,0,1); return 10*x**3-15*x**4+6*x**5
def S1(x): x=np.clip(x,0,1); return 30*x**2*(1-x)**2
L2=np.log(2); lo,hi,l28=np.log(14),np.log(700),np.log(28)
s=np.linspace(lo,hi,200001); tin=(s-lo)/L2; tout=(s-np.log(350))/L2
eta=S(tin)*(1-S(tout)); wA=28*np.exp(-s)*eta**2
ram=s<=l28
rng=np.random.default_rng(0); worst=0; n=0
# pointwise checks (float)
zeta=S(2*tin-1); zeta1=S1(2*tin-1)*2/L2; eo=1-S(tout)
H=28*np.exp(-2*s)*zeta*eo**2
assert np.all(H[ram]<=4/19*wA[ram]*(1+1e-12)+1e-300)
assert np.all(28*np.exp(-2*s[ram])*zeta1[ram]*eo[ram]**2<=15/(19*L2)*wA[ram]*(1+1e-12)+1e-300)
assert np.allclose(H[~ram],np.exp(-s[~ram])*wA[~ram],rtol=1e-12,atol=1e-300)
assert np.all(2*np.exp(-s[~ram])<=1/14+1e-15)
print('pointwise float checks: ok')
for trial in range(400):
    K=rng.integers(1,25); c=rng.normal(size=K)/np.arange(1,K+1)**rng.uniform(0,2); ph=rng.uniform(0,2*np.pi,K)
    fr=rng.uniform(0,40,K); off=rng.normal()*rng.choice([0,1,10])
    z1=off+sum(c[k]*np.sin(fr[k]*s+ph[k]) for k in range(K)); z2=sum(c[k]*fr[k]*np.cos(fr[k]*s+ph[k]) for k in range(K))
    if trial%4==1: # concentrate z1 near ramp
        g=np.exp(-((s-rng.uniform(lo,l28+0.3))/rng.uniform(0.02,0.5))**2); z2=z2*g+z1*g*0; z1p=np.concatenate([[0],np.cumsum((z2[1:]+z2[:-1])/2*np.diff(s))]); z1=z1p+off
    lhs=2*simpson(wA*np.exp(-s)*np.abs(z1*z2),x=s)
    rhs=simpson(wA*z2**2,x=s)/14+4/19*simpson((wA*z2**2)[ram],x=s[ram])+(1/14+15/(19*L2))*simpson((wA*z1**2)[ram],x=s[ram])
    if rhs>0: worst=max(worst,lhs/rhs); n+=1
print('float sweep cases',n,' max LHS/RHS (abar factored out)',worst)
