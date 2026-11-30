#!/usr/bin/env python3
"""R_L2: Feps2_2 (NumForc2) independent check. (1) non-rigorous mpmath value at alpha = alpha1 and alpha -> 0;
(2) rigorous upper bound: arb, per-cell mean-value form in s (derivative of the integrand by sympy), beta = alpha^2 interval."""
import sympy as sp, mpmath as mp, sys, json
from flint import arb, ctx
ctx.prec = 128
s, be, E = sp.symbols('s beta E')
pE = sp.Rational(5123, 5000); cU = sp.Rational(816, 625)
u = cU * sp.exp(pE * s)
g = (pE**2 - pE) * u / (1 + be*u**2)**2 - 3*pE**2*be*u**3 / (1 + be*u**2)**3
r = -sp.exp(-4*s) * (sp.diff(g, s, 2) - 5*sp.diff(g, s) + 6*g)
r2 = sp.diff(r, s, 2)
integrand = 28*sp.exp(-s) * r2**2            # per alpha^2
d_int = sp.diff(integrand, s)
def ratE(e):  # -> rational in E, beta times exp(k s) factor handled by substituting exp(-s)=F
    F = sp.symbols('F')
    e = e.rewrite(sp.exp)
    e = e.subs(sp.exp(pE*s), E)
    e = sp.simplify(e)
    return e
a1 = sp.Rational(3, 20000)
f_num = sp.lambdify((s, be), integrand, 'mpmath')
mp.mp.dps = 30
lo, hi = mp.log(14), mp.log(700)
v1 = mp.quad(lambda x: f_num(x, mp.mpf(a1)**2), mp.linspace(lo, hi, 40)) * mp.mpf(a1)**2
v0 = mp.quad(lambda x: f_num(x, 0), mp.linspace(lo, hi, 40)) * mp.mpf(a1)**2
print('non-rigorous: alpha=alpha1:', mp.nstr(v1, 15), ' beta=0 (times alpha1^2):', mp.nstr(v0, 15))
LIT = arb('3.0854921048677e-16')
# rigorous: arb evaluation through lambdify with arb-friendly module
class M:
    @staticmethod
    def exp(x): return x.exp()
fi = sp.lambdify((s, be), integrand, modules=[{'exp': lambda x: x.exp()}])
fd = sp.lambdify((s, be), d_int, modules=[{'exp': lambda x: x.exp()}])
B = arb(0).union(arb(9) / arb(400000000))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
alo, ahi = arb(14).log(), arb(700).log()
tot = arb(0)
for i in range(N):
    sa = alo + (ahi - alo)*i/N; sb = alo + (ahi - alo)*(i+1)/N
    X = sa.union(sb); m = arb(X.mid()); rad = (sb - sa)/2
    # int over cell of f <= width * (f(m) + sup|f'| * rad/2)   [since int |x-m| = rad^2 = width*rad/2]
    fm = fi(m, B); dv = abs(fd(X, B))
    up = arb(fm.upper()) + arb(dv.upper()) * rad / 2
    plain = arb(fi(X, B).upper())
    if plain < up: up = plain
    tot += up * (sb - sa)
tot = tot * arb(9) / arb(400000000)
print('rigorous upper (N=%d): %s   lit 3.0854921048677e-16   PASS=%s  ratio=%s' % (N, tot.str(15), tot <= LIT, (tot/LIT).str(10)))
json.dump(dict(N=N, upper=tot.str(20), ok=bool(tot <= LIT), nonrig_alpha1=mp.nstr(v1, 15), nonrig_beta0=mp.nstr(v0, 15)), open('/home/claude/s1spec/writeup/lean_wp/R_L2/out/feps2_check.json', 'w'))
