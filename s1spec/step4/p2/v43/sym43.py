"""v43 sym43.py [sym]: the identities used in P2_REPAIR.tex, sympy residual 0 (about 1 min).  usage: python3 -I sym43.py"""
import sys, time
sys.dont_write_bytecode = True; sys.path[:0] = ['/home/claude/s1spec/step4/p2/t8se']
import sympy as sp
t0 = time.time(); OK = []
def ck(name, *res):
    b = all(sp.simplify(sp.expand(r)) == 0 for r in res); OK.append(b); print('ok ' if b else 'FAIL', name, f'({time.time()-t0:.0f}s)', flush=True)
x, c, b, X0 = sp.symbols('x c b X0'); f = lambda n: sp.Function(n)(x); D = lambda g, n=1: sp.diff(g, x, n)
e, k, r, p, q, n, t1, vp, chi, W, z, S1 = map(f, ('e', 'k', 'r', 'p', 'q', 'n', 't1', 'vp', 'chi', 'W', 'z', 'S1'))
# 1. frame rules and coefficients of the linear operator; the equation of v = e'
V = -D(k, 2) + c * p + b * n + r
rul = {D(p): -k * q, D(q): 1 + k * p, D(n): -k * t1, D(t1): k * n, D(vp): k * V}
b1 = -5 * k * D(k) - c * q - b * t1 + vp; b2 = -k ** 2; b0 = c - 3 * D(k) ** 2 - 4 * k * D(k, 2)
b1p = D(b1).subs(rul); C0 = b1p + b0
ck("c0 := b1' + b0 = -8k'^2 - 10kk'' + kr", C0 - (-8 * D(k) ** 2 - 10 * k * D(k, 2) + k * r))
B1, C0f = f('B1'), f('C0f'); L = lambda g, bb=B1, b_0=f('B0'): -D(g, 4) + b2 * D(g, 2) + bb * D(g) + b_0 * g
ck("(Le)' = -v'''' + b2 v'' + (b1 + b2')v' + (b1' + b0)v + b0'e", D(L(e)) - (-D(e, 5) + b2 * D(e, 3) + (B1 + D(b2)) * D(e, 2) + (D(B1) + f('B0')) * D(e) + D(f('B0')) * e))
c1pp = D(b1p) + D(b2, 3); ck("c1'' + 2c0' = -74k'k'' - 28kk''' + 3(kr)'", c1pp + 2 * D(C0) - (-74 * D(k) * D(k, 2) - 28 * k * D(k, 3) + 3 * D(k * r)))
ck("c0'' = -26k''^2 - 36k'k''' - 10kk'''' + (kr)''", D(C0, 2) - (-26 * D(k, 2) ** 2 - 36 * D(k) * D(k, 3) - 10 * k * D(k, 4) + D(k * r, 2)))
ck("b0' = -10k'k'' - 4kk'''", D(b0) - (-10 * D(k) * D(k, 2) - 4 * k * D(k, 3)))
c1_, c0_, v = f('c1_'), f('c0_'), f('v')
ck("(c1v' + c0v)'' = c1v''' + (2c1' + c0)v'' + (c1'' + 2c0')v' + c0''v", D(c1_ * D(v) + c0_ * v, 2) - (c1_ * D(v, 3) + (2 * D(c1_) + c0_) * D(v, 2) + (D(c1_, 2) + 2 * D(c0_)) * D(v) + D(c0_, 2) * v))
# 2. strip commutator
ck('[L,chi]e', chi * L(e) - L(chi * e) - (4 * D(chi) * D(e, 3) + 6 * D(chi, 2) * D(e, 2) + (4 * D(chi, 3) - 2 * b2 * D(chi)) * D(e) + (D(chi, 4) - b2 * D(chi, 2) - B1 * D(chi)) * e))
# 3. residual pairing: r = S1'' /... with S1' = r:  W z v r' = (Wzv)'' S1 + flux';  expansion of (Wzv)''
R = D(S1); P_ = W * z * v
ck("int W z v r' = int (Wzv)'' S1 + [Wzv r - (Wzv)' S1]", P_ * D(R) - (D(P_, 2) * S1 + D(P_ * R - D(P_) * S1)))
ck("(Wzv)'' = z(Wv)'' + 2z'(Wv)' + z''Wv", D(P_, 2) - (z * D(W * v, 2) + 2 * D(z) * D(W * v) + D(z, 2) * W * v))
# 4. S2 on the ramp: S1^2 g^2 integrated by parts with S2' = S1
g, S2 = f('g'), f('S2'); ck("g^2 S2'^2 = (g^2 S2 S2')' - g^2 S2 S2'' - 2gg'S2S2'", (g * D(S2)) ** 2 - (D(g ** 2 * S2 * D(S2)) - g ** 2 * S2 * D(S2, 2) - 2 * g * D(g) * S2 * D(S2)))
# 5. Lemma H: dependence on e''' of the N3' ingredients
import n3sym as N
F = N.operator(); E, K = N.E, N.K
A3 = sp.diff(F.subs(E[4], 0), E[3]); J2 = (1 - K[0] * E[0]) ** 2 + E[1] ** 2
At = 1 - J2 ** -2; DAt = N.Dfull(At); DD = N.Dfull(DAt)
ck("A3 is affine in e'' (h3[2,2] = 0)", sp.diff(A3, E[2], 2)); ck("At, At' free of e'''; At'' affine in e'''", sp.diff(At, E[3]), sp.diff(DAt, E[3]), sp.diff(DD, E[3], 2))
A2 = F.subs({E[4]: 0, E[3]: 0}); ck("A2, d_{e''}C free of e'''", sp.diff(A2, E[3]))
ia = 1 / (1 - K[0] * E[0]); d = ia; D_ = [ia]
for m in range(4): d = N.Dfull(d); D_.append(d)
ck("(1/alpha)^(m), m <= 2, free of e'''; m = 3 affine; m = 4 with e'''' = 0 affine", *[sp.diff(D_[m], E[3]) for m in range(3)], sp.diff(D_[3], E[3], 2), sp.diff(D_[4].subs(E[4], 0), E[3], 2))
# 6. psi() and betas() of n3far.py, run on symbols: polynomials with nonnegative coefficients of degree <= 1 in the box value Z3 = sup|e'''|
import n3far as NF
NF.arb = sp.sympify; NF.ZERO = sp.Integer(0); Z = sp.symbols('Z0:4', positive=True); s = sp.symbols('s0:4', positive=True); ap = sp.symbols('a0:3', positive=True)
Es = {k_: sp.Symbol(k_, positive=True) for k_ in ('A', 'A1', 'B0', 'dCe')}; Es['A2'] = ap[0] + ap[1] * Z[3]; Es['B1'] = sp.Symbol('B10', positive=True) + sp.Symbol('B11', positive=True) * Z[3]; Es['dA3e'] = ap[2] * Z[3]
arr = {nm: sp.symbols(f'{nm}_0:{m}', positive=True) for nm, m in (('g3', 3), ('Xg3', 3), ('XXg3', 3), ('h2', 6), ('Xh2', 6), ('XXh2', 6))}
arr['h3'] = tuple(sp.Integer(0) if NF.PAIRS[i] == (2, 2) else sp.Symbol(f'h3_{i}', positive=True) for i in range(6)); l2 = sp.symbols('l2_0:3', positive=True); l0 = sp.symbols('l0_0:3', positive=True)
good = True; bad = []
for j in range(4):
    fs = list(NF.betas(j, arr, Z[:3], Z[1:4], (Z[2], Z[3], sp.Integer(0)), l2, l0)) + (list(NF.psi(j, Es, *s)) if j else [])
    if j == 0: fs += [4 * s[2] * Es['A'] + 2 * s[1] * (2 * Es['A1'] + Es['B0']), 2 * s[3] * Es['A'] + 4 * s[2] * Es['A1'] + 2 * s[1] * Es['A2']]
    for i, g_ in enumerate(fs):
        g_ = sp.expand(g_)
        if g_ == 0: continue
        P = sp.Poly(g_, Z[3]); cs = [sp.Poly(q_, *sorted(q_.free_symbols, key=str)).coeffs() if q_.free_symbols else [q_] for q_ in P.all_coeffs()]
        if P.degree() > 1 or any(v_ < 0 for q_ in cs for v_ in q_): bad.append((j, i))
OK.append(not bad); print('ok ' if not bad else 'FAIL', 'psi, betas, P02, P01: degree <= 1 in Z3, coefficients >= 0', bad)
print('ALL OK' if all(OK) else 'SOME FAIL'); sys.exit(0 if all(OK) else 1)
