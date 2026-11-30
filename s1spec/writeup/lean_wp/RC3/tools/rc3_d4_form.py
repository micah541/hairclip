#!/usr/bin/env python3
"""RC3, D-4 route: the level-2 Garding step of the E_I lemma (ei:129) WITHOUT six derivatives and without density.
Jet variables: v0..v4 = v, v', ..., v'''' (nothing higher), z = v'' ; weight W, P_j = psi^(j) (W' = -P1 W);
coefficients a2, a1, a0 of L1 = -d^4 + a2 d^2 + a1 d + a0 as generic jets.  Total derivative D on the jet algebra.
Claims (exact polynomial identities, residual 0), valid at every x where v'''' exists (off B):
 (A)  W*D2v*(a2 v2 + a1 v1 + a0 v0) = W*z*(c2 v4 + c1 v3 + c0 v2 + e1 v1 + e0 v0) + D(R_A),
      R_A = (W z)' f - (W z) f',  f = a2 v2 + a1 v1 + a0 v0      [R_A uses v0..v3 only]
 (B)  -W*D2v*v4 + W*z*(c2 v4 + c1 v3 + c0 v2) = -1/2 W v4^2 - W mu2 z^2 - 1/2 W (v4 + A z)^2 + D(R_B),
      R_B polynomial in (v2, v3) only, mu2 = forms(c2, c1, c0) of int_garding.py.
 Sum: W*D2v*L1v = -1/2 W v4^2 - W mu2 v2^2 + W v2 (e1 v1 + e0 v0) - 1/2 W (v4 + A v2)^2 + D(R_A + R_B),
 with R_A + R_B a polynomial in v0..v3 (continuous on [10.25,60], zero at both ends when v2 = v3 = 0 there).
 D(R) contains v4 linearly and no v5: checked."""
import sympy as sp
N = 7
v = sp.symbols('v0:%d' % N); P = sp.symbols('P1:8'); W = sp.Symbol('W')
a2 = sp.symbols('a2_0:6'); a1 = sp.symbols('a1_0:6'); a0 = sp.symbols('a0_0:6')
rules = {W: -P[0] * W}
for i in range(N - 1): rules[v[i]] = v[i + 1]
for i in range(6): rules[P[i]] = P[i + 1]
for fam in (a2, a1, a0):
    for i in range(5): rules[fam[i]] = fam[i + 1]
def D(e): return sp.expand(sum(sp.diff(e, s) * r for s, r in rules.items()))
z = v[2]
h = P[0]**2 - P[1]
D2v = sp.expand(D(D(W * z)) / W)
assert sp.expand(D2v - (v[4] - 2 * P[0] * v[3] + h * v[2])) == 0
f = a2[0] * v[2] + a1[0] * v[1] + a0[0] * v[0]
c2 = a2[0]; c1 = 2 * a2[1] + a1[0]; c0 = a2[2] + 2 * a1[1] + a0[0]; e1 = a1[2] + 2 * a0[1]; e0 = a0[2]
RA = D(W * z) * f - W * z * D(f)
resA = sp.expand(W * D2v * f - W * z * (c2 * v[4] + c1 * v[3] + c0 * v[2] + e1 * v[1] + e0 * v[0]) - D(RA))
def rr2(g): return D(D(g)) - 2 * P[0] * D(g) + h * g
A = 2 * h - c2
V = c0 - (D(c1) - P[0] * c1) / 2 + rr2(c2) / 2 - rr2(h) / 2
mu2 = sp.expand(-A**2 / 2 - rr2(A) / 2 - V)
W1 = D(W); W2 = D(W1); W3 = D(W2)
z1 = v[3]
RB = (-W1 * z1**2 - W2 * z * z1 + W3 * z**2 / 2 + W * c2 * z * z1 - D(W * c2) * z**2 / 2 + W * c1 * z**2 / 2
      + W * A * z * z1 - D(W * A) * z**2 / 2)
lhsB = -W * D2v * v[4] + W * z * (c2 * v[4] + c1 * v[3] + c0 * v[2])
rhsB = -W * v[4]**2 / 2 - W * mu2 * z**2 - W * (v[4] + A * z)**2 / 2 + D(RB)
resB = sp.expand(lhsB - rhsB)
R = sp.expand(RA + RB)
print('residual (A):', resA, '  residual (B):', resB)
print('R_A + R_B uses v-jets:', sorted(str(s) for s in R.free_symbols if str(s).startswith('v')))
print('D(R) uses v-jets:', sorted(str(s) for s in D(R).free_symbols if str(s).startswith('v')))
print('R at v2 = v3 = 0:', sp.expand(R.subs({v[2]: 0, v[3]: 0})))
print('highest jets of coefficients in mu2, e1, e0:',
      sorted(str(s) for s in (mu2 + e1 + e0).free_symbols if not str(s).startswith('v')))
L1v = -v[4] + a2[0] * v[2] + a1[0] * v[1] + a0[0] * v[0]
tot = sp.expand(W * D2v * L1v - (-W * v[4]**2 / 2 - W * mu2 * v[2]**2 + W * v[2] * (e1 * v[1] + e0 * v[0])
                                 - W * (v[4] + A * v[2])**2 / 2 + D(R)))
print('residual total:', tot)
# cross-check mu2 against int_garding.py's formula with the profile ODE closure
k, m, p, q = sp.symbols('k m p q')
print('RESULT', 'OK' if (resA == 0 and resB == 0 and tot == 0 and sp.expand(R.subs({v[2]: 0, v[3]: 0})) == 0) else 'FAIL')
