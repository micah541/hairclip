"""small checks for REVIEW.md [float / symbolic]. python3 -I small.py"""
import math, sympy as sp
da=7.3e-13; q=1.0246
def e(a,b,j): p=2*q-2; return 1.3056*q**j*da*math.sqrt(28*(b**(p+1)-a**(p+1))/(p+1))
print('alpha shift, sqrt(E_j) change: shell j=2 %.1e (room %.1e); shells 60..700 %.1e; top window j=3 %.1e (room %.1e)'%(e(14,60,2),1e-3**.5-1.67e-6**.5,e(60,700,2),e(253.125,379.7,3),1e-5**.5-9.71e-7**.5))
# regularity: e'' of a normal graph contains k0' * e * e'  ->  e in W^{6,inf} only, if k0^(5) is only bounded
x,s=sp.symbols('x s'); k0=sp.Function('k0')(x); E=sp.Function('e')(x); K=sp.Symbol('K')
a=1-k0*E; J2=a**2+E.diff(x)**2
E2=sp.solve(sp.Eq(a*s-E.diff(x)*a.diff(x)+k0*(a**2+E.diff(x)**2),K*J2**sp.Rational(3,2)),s)[0]
print('coefficient of k0\' in e\'\':',sp.simplify(sp.diff(E2,k0.diff(x))),' -> e^(7) contains k0^(6) times this (not a function when k0^(5) jumps)')
