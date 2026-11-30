"""WP-21-S: sympy check of the closed forms typed in EIS/Defs.lean against int_garding.py's construction
(c1t, D(c1t), c0t, e1, e0) and c2_t3d.py's c0', (5km+q/4)'.  Read-only.  run: python3 check_sym.py"""
import sympy as sp
P1, P2, P3, P4, P5, k, m, p, q = sp.symbols('P1 P2 P3 P4 P5 k m p q')
rules = {P1: P2, P2: P3, P3: P4, P4: P5, p: -k * q, q: 1 + k * p, k: m, m: p / 4}
def D(e): return sp.expand(sum(sp.diff(e, v) * r for v, r in rules.items()))
a2, a1, a0 = -k**2, -(7 * k * m + q / 4), -8 * m**2 - sp.Rational(5, 2) * k * p
c1t = 2 * D(a2) + a1; c0t = D(D(a2)) + 2 * D(a1) + a0
e1 = sp.expand(D(D(a1)) + 2 * D(a0)); e0 = sp.expand(D(D(a0)))
lean = dict(c1t=-11*k*m - q/4, c1tp=-11*m**2 - 3*k*p - sp.Rational(1, 4), c0t=-24*m**2 - 7*k*p - sp.Rational(1, 2),
            e1=-sp.Rational(37, 2)*m*p + 7*k**2*q, e0=-sp.Rational(13, 8)*p**2 + sp.Rational(23, 2)*k*m*q + sp.Rational(5, 2)*k**2 + sp.Rational(5, 2)*k**3*p,
            a2pp=-(2*m**2 + k*p/2))
ref = dict(c1t=c1t, c1tp=D(c1t), c0t=c0t, e1=e1, e0=e0, a2pp=D(D(a2)))
c0 = sp.Rational(1, 4) - 3*m**2 - k*p
ref['c0p'] = D(c0); lean['c0p'] = -sp.Rational(5, 2)*m*p + k**2*q
ref['l1p'] = D(5*k*m + q/4); lean['l1p'] = 5*(m**2 + k*p/4) + (1 + k*p)/4
ok = True
for n in ref:
    r = sp.expand(ref[n] - lean[n]); print(n, 'residual', r); ok &= (r == 0)
print('ALL ZERO' if ok else 'MISMATCH')
