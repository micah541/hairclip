#!/usr/bin/env python3
"""WP-21c: explicit flux R/W for the level-2 Garding identity (RC3 D-4 form), with named jet variables.
Variables: P1,P2,P3 (psi jets; W' = -P1 W), a2,a2p,a2pp, a1,a1p,a1pp, a0,a0p,a0pp, v0..v4."""
import sympy as sp
v = sp.symbols('v0:5'); P1,P2,P3,P4 = sp.symbols('P1 P2 P3 P4'); W = sp.Symbol('W')
a2,a2p,a2pp,a1,a1p,a1pp,a0,a0p,a0pp = sp.symbols('a2 a2p a2pp a1 a1p a1pp a0 a0p a0pp')
rules = {W: -P1*W, P1: P2, P2: P3, P3: P4, a2: a2p, a2p: a2pp, a1: a1p, a1p: a1pp, a0: a0p, a0p: a0pp,
         v[0]: v[1], v[1]: v[2], v[2]: v[3], v[3]: v[4]}
def D(e): return sp.expand(sum(sp.diff(e, s)*r for s, r in rules.items()))
z = v[2]; h = P1**2 - P2
D2v = v[4] - 2*P1*v[3] + h*v[2]
f = a2*v[2] + a1*v[1] + a0*v[0]
c2 = a2; c1 = 2*a2p + a1; c0 = a2pp + 2*a1p + a0; e1 = a1pp + 2*a0p; e0 = a0pp
RA = D(W*z)*f - W*z*D(f)
A = 2*h - c2
W1 = D(W); W2 = D(W1); W3 = D(W2)
z1 = v[3]
RB = (-W1*z1**2 - W2*z*z1 + W3*z**2/2 + W*c2*z*z1 - D(W*c2)*z**2/2 + W*c1*z**2/2 + W*A*z*z1 - D(W*A)*z**2/2)
R = sp.expand(RA + RB)
Q = sp.expand(R / W)
assert sp.expand(Q*W - R) == 0
# mu2 in mu1Form convention
hp = 2*P1*P2 - P3; hpp = 2*P2**2 + 2*P1*P3 - P4
def mu1Form(a2_, a2p_, a2pp_, a1_, a1p_, a0_):
    Aa = 2*h - a2_; Ap = 2*hp - a2p_; App = 2*hpp - a2pp_
    rrA = App - 2*P1*Ap + h*Aa
    rra2 = a2pp_ - 2*P1*a2p_ + h*a2_
    rrh = hpp - 2*P1*hp + h*h
    V = a0_ - (a1p_ - P1*a1_)/2 + rra2/2 - rrh/2
    return -Aa**2/2 - rrA/2 - V
mu2 = mu1Form(a2, a2p, a2pp, 2*a2p + a1, 2*a2pp + a1p, a2pp + 2*a1p + a0)
L1v = -v[4] + a2*v[2] + a1*v[1] + a0*v[0]
lhs = W*D2v*L1v
rhs = -W*v[4]**2/2 - W*mu2*v[2]**2 + W*v[2]*(e1*v[1] + e0*v[0]) - W*(v[4] + A*v[2])**2/2
res = sp.expand(lhs - rhs - D(R))
print('residual:', res)
print('Q terms:', len(Q.as_ordered_terms()))
Qc = sp.collect(Q, [v[0]*v[0], v[0]*v[1], v[0]*v[2], v[0]*v[3], v[1]*v[1], v[1]*v[2], v[1]*v[3], v[2]*v[2], v[2]*v[3], v[3]*v[3]])
print('Q =', Qc)
# collected by v-monomials
poly = sp.Poly(Q, *v[:4])
for mono, coef in zip(poly.monoms(), poly.coeffs()):
    print(mono, sp.factor(coef))
print('Q at v2=v3=0:', sp.expand(Q.subs({v[2]:0, v[3]:0})))
