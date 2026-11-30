#!/usr/bin/env python3
"""RC5 independent check of the three generic level-2 statements of EI2/Statement.lean with concrete functions
(not the jet-rule method of WP21c/tools): exact sympy integrals on [0,1] with W = exp(-psi), polynomial data.
T1: LHS - RHS = -1/2 int W (v4 + A v2)^2 (so the inequality holds, and with the stated mu, e1, e0 exactly);
T8: identity; energy: int W v2 q2 = int W D2v q when v2=v3=0 at the ends.  mu1Form transcribed from K6/EIStatement.lean."""
import sympy as sp
x = sp.Symbol('x')
def mu1Form(P1,P2,P3,P4,a2,a2p,a2pp,a1,a1p,a0):
    h = P1**2-P2; hp = 2*P1*P2-P3; hpp = 2*P2**2+2*P1*P3-P4
    A = 2*h-a2; Ap = 2*hp-a2p; App = 2*hpp-a2pp
    rrA = App-2*P1*Ap+h*A; rra2 = a2pp-2*P1*a2p+h*a2; rrh = hpp-2*P1*hp+h*h
    V = a0-(a1p-P1*a1)/2+rra2/2-rrh/2
    return -A**2/2-rrA/2-V
psi = x**2/3 + x/5            # W = exp(-psi)
W = sp.exp(-psi); P = [sp.diff(psi, x, j) for j in range(5)]
a2 = 1 + x - x**3/2; a1 = sp.Rational(2,3) - x**2; a0 = x**3 - sp.Rational(1,7)*x + 2
# v with v''=v'''=0 at 0 and 1 but v, v' nonzero there
v = sp.Rational(3,5) + 2*x + x**2*0 + sp.integrate(sp.integrate((x**2*(1-x)**2)*(1+3*x), x), x)
d = lambda f, j=1: sp.diff(f, x, j)
v0, v1, v2, v3, v4 = [d(v, j) if j else v for j in range(5)]
for e in (v2, v3): assert e.subs(x, 0) == 0 and e.subs(x, 1) == 0
assert v0.subs(x, 0) != 0 and v1.subs(x, 1) != 0
N = lambda e: sp.Integral(e, (x, 0, 1)).evalf(40)
D2v = v4 - 2*P[1]*v3 + (P[1]**2 - P[2])*v2
assert sp.simplify(D2v - d(W*v2, 2)/W) == 0
mu2 = mu1Form(P[1],P[2],P[3],P[4], a2, d(a2), d(a2,2), 2*d(a2)+a1, 2*d(a2,2)+d(a1), d(a2,2)+2*d(a1)+a0)
lhs = N(W*D2v*(-v4 + a2*v2 + a1*v1 + a0*v0))
rhs = -N(W*v4**2)/2 - N(W*mu2*v2**2) + N(W*v2*((d(a1,2)+2*d(a0))*v1 + d(a0,2)*v0))
A = 2*(P[1]**2-P[2]) - a2
sq = N(W*(v4 + A*v2)**2)/2
print("T1: lhs-rhs =", lhs-rhs, " -1/2 int W (v4+A v2)^2 =", -sq, " diff =", lhs-rhs+sq)
assert abs(lhs-rhs+sq) < 1e-30 and lhs <= rhs
Af = sp.cos(x) + x**2; Bf = sp.sin(2*x) - x
l8 = N(W*D2v*(Af*v1 + Bf*v0))
r8 = N(W*((sp.Rational(3,2)*d(Af) + P[1]*Af/2 + Bf)*v2**2 + (d(Af,2)+d(Bf))*v1*v2 - d(Bf)*v0*v3 + d(Bf)*P[1]*v0*v2))
print("T8: lhs =", l8, " rhs =", r8, " lhs-rhs =", l8-r8); assert abs(l8-r8) < 1e-30
qf = sp.exp(x) + x**3   # q, q' nonzero at the ends; v2=v3=0 there
lE = N(W*v2*d(qf,2)); rE = N(W*D2v*qf)
print("energy: lhs =", lE, " rhs =", rE, " diff =", lE-rE); assert abs(lE-rE) < 1e-30
# other alternative: q=q1=0 at the ends, v2, v3 nonzero
vb = x**4 + x**3 + x**2; qb = x**2*(1-x)**2*(2+x)
D2b = d(vb,4) - 2*P[1]*d(vb,3) + (P[1]**2-P[2])*d(vb,2)
lE = N(W*d(vb,2)*d(qb,2)); rE = N(W*D2b*qb)
print("energy (q=q'=0 alt):", lE-rE); assert abs(lE-rE) < 1e-30
# hair coefficients: e1, e0, a1'', a0' along the profile ODE
k,m,p,q = sp.symbols('k m p q'); R = {p: -k*q, q: 1+k*p, k: m, m: p/4}
D = lambda e: sp.expand(sum(sp.diff(e, s)*r for s, r in R.items()))
A2, A1, A0 = -k**2, -(7*k*m+q/4), -8*m**2-sp.Rational(5,2)*k*p
assert sp.expand(D(D(A1)) - (-sp.Rational(11,2)*m*p + 2*k**2*q)) == 0
assert sp.expand(D(A0) - (-sp.Rational(13,2)*m*p + sp.Rational(5,2)*k**2*q)) == 0
assert sp.expand(D(D(A1)) + 2*D(A0) - (-sp.Rational(37,2)*m*p + 7*k**2*q)) == 0
assert sp.expand(D(D(A0)) - (-sp.Rational(13,8)*p**2 + sp.Rational(23,2)*k*m*q + sp.Rational(5,2)*k**2 + sp.Rational(5,2)*k**3*p)) == 0
assert sp.expand(2*D(A2)+A1 - (-11*k*m - q/4)) == 0
print("hair e1, e0, a1'', a0', c1t: OK"); print("RESULT OK")
