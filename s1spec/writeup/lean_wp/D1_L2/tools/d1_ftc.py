"""fork D1: exact FTC data.  K*cutQ2(rho_{m,0}) = F + d(Bd2) with F = E - kappa z2^2 z3 - kappa' z2^3/3, Bd2 = Bd + kappa z2^3/3,
kappa = K rho10 (5/2 coefB(V0) - coefA1(V0)).  Symbols: cB = coefB(V0), cA = coefA1(V0), cB1 = coefB1(V0), cA2 = coefA2(V0), V1 = Vk 1."""
import json, sys
import sympy as sp
exec(open('/home/claude/s1spec/writeup/lean_wp/D1_L2/tools/d1_expr.py').read().split('# ---- linear forms')[0].replace("print(", "(lambda *a, **k: None)("))
cB, cA, cB1, cA2, V1 = sp.symbols('cB cA cB1 cA2 V1')
def d2(e):
    e = sp.expand(e); out = 0
    for s in e.free_symbols:
        if s == cB: ds = cB1 * V1
        elif s == cA: ds = cA2 * V1
        elif s in (cB1, cA2, V1): raise ValueError(s)
        else:
            out += sp.diff(e, s) * d(s); continue
        out += sp.diff(e, s) * ds
    return sp.expand(out)
kap = K * rho[(1, 0)] * (sp.Rational(5, 2) * cB - cA)
# coefficient check: z2^2 slot of E, a1_2 and a2_3
c22 = sp.expand(PE.as_expr().coeff(z[2], 2).coeff(z[0], 0).coeff(z[1], 0).coeff(z[3], 0).coeff(z[4], 0))
assert sp.expand(c22.coeff(a[(1, 2)]) - sp.Rational(5, 2) * K * rho[(1, 0)]) == 0
assert sp.expand(c22.coeff(a[(2, 3)]) + K * rho[(1, 0)]) == 0
Fexp = sp.expand(E - kap * z[2] ** 2 * z[3] - sp.Rational(1, 3) * d2(kap) * z[2] ** 3)
Bd2 = sp.expand(Bd + sp.Rational(1, 3) * kap * z[2] ** 3)
assert sp.expand(K * cut - Fexp - d2(Bd2)) == 0
print('identity ok; Bd2 monomials', len(sp.Add.make_args(Bd2)), 'F monomials', len(sp.Add.make_args(Fexp)))
json.dump(dict(Bd2=str(Bd2), F=str(Fexp), kappa=str(kap)), open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_ftc.json', 'w'), indent=1)
