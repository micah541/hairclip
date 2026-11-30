"""Cross-check: the d-coefficients of GraphOpDefs.lean (hand formulas in terms of the pkl coefficients) equal the
coefficients of the verifier's expansion (pb_nlin.py:13-19: Pw = Poly(Fpert - Lw - Fpert|w=0, w2, w3, w4)).
Also checks the text formulas c = 1 - J^-4, d110 = 10 J^-6 U1, d300 = 3 J^-6 (1 - 6 J^-2 U1^2), and Fgr(0) = 0."""
import pickle, sympy as sp
GS = pickle.load(open('/home/claude/s1spec/step3nl_v4c/graph_struct.pkl', 'rb'))
Ji, al, k, m, p, q, u0, u1 = sp.symbols('Ji al k m p q u0 u1')
U0, U1, a2, a3, a4, w2, w3, w4 = sp.symbols('U0 U1 a2 a3 a4 w2 w3 w4')
J = sp.Symbol('J', positive=True)                      # J stands for sqrt((1-k U0)^2+U1^2); kept opaque
sub = {Ji: 1 / J, al: 1 - k * U0, u0: U0, u1: U1}
C = {mon: cf.subs(sub) for mon, cf in GS.items()}
Fpert = sum(C[(i, j, l)] * (a2 + w2) ** i * (a3 + w3) ** j * (a4 + w4) ** l for (i, j, l) in C)
Fpert += (p + U0 - U1 * q / (1 - k * U0)) / 4
Lw = -w4 - k ** 2 * w2
Pw = sp.Poly(sp.expand(Fpert - Lw - Fpert.subs({w2: 0, w3: 0, w4: 0})), w2, w3, w4)
coef = {mon: c for mon, c in zip(Pw.monoms(), Pw.coeffs())}
mine = {(0, 0, 1): 1 + C[(0, 0, 1)],
        (1, 0, 0): C[(1, 0, 0)] + 2 * C[(2, 0, 0)] * a2 + C[(1, 1, 0)] * a3 + 3 * C[(3, 0, 0)] * a2 ** 2 + k ** 2,
        (0, 1, 0): C[(0, 1, 0)] + C[(1, 1, 0)] * a2,
        (2, 0, 0): C[(2, 0, 0)] + 3 * C[(3, 0, 0)] * a2,
        (1, 1, 0): C[(1, 1, 0)], (3, 0, 0): C[(3, 0, 0)]}
assert set(coef) == set(mine), (sorted(coef), sorted(mine))
for mon in coef:
    assert sp.simplify(coef[mon] - mine[mon]) == 0, mon
    print('monomial', mon, 'OK')
assert sp.simplify(mine[(0, 0, 1)] - (1 - J ** -4)) == 0
assert sp.simplify(mine[(1, 1, 0)] - 10 * J ** -6 * U1) == 0
assert sp.simplify(mine[(3, 0, 0)] - 3 * J ** -6 * (1 - 6 * J ** -2 * U1 ** 2)) == 0
F0 = sum(cf.subs({Ji: 1, al: 1, u0: 0, u1: 0}) * (0 if (i + j + l) else 1) for (i, j, l), cf in GS.items()) + p / 4
assert sp.simplify(F0) == 0
print('c = 1 - J^-4, d110, d300 text formulas OK; F(0) = 0 OK')
