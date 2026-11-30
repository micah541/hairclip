"""fork D3: exact FTC data on the outer annulus (sympy). Same algebra as d3_gen.py: K*cutQ2 = Fi + d(Bd2),
Fi = G - kappa z2^2 z3 - kappa' z2^3/3, Bd2 = F + kappa z2^3/3, kappa = K ro10 (5/2 coefB(V0) - coefA1(V0)).
Symbols p{m}{q} = BO m q (tout s); cB = coefB(V0), cA = coefA1(V0), cB1 = coefB1(V0), cA2 = coefA2(V0), V1 = Vk 1.
Also: endpoint values of Bd2 at t = 0 (ln 350) and t = 1 (ln 700) from the exact BO polynomial values."""
import json, re
import sympy as sp
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
K = sp.Symbol('K')
rho = {(m, q): sp.Symbol('p%d%d' % (m, q)) for m in (1, 2, 3) for q in range(4)}
a = {(i, r): sp.Symbol('a%d_%d' % (i, r)) for i in range(3) for r in range(6)}
z = {k: sp.Symbol('z%d' % k) for k in range(7)}
cB, cA, cB1, cA2, V1 = sp.symbols('cB cA cB1 cA2 V1')
src = open(H + 'PW2Q.lean').read()
body = re.search(r'def cutQ2 \(.*?\) : ℝ :=\n(.*?)\n\n', src, re.S).group(1)
loc = {'r1': rho[1, 0], 'r2': rho[2, 0], 'r3': rho[3, 0]}
loc.update({'a%d_%d' % k: v for k, v in a.items()}); loc.update({'z%d' % k: v for k, v in z.items()})
cut = sp.expand(sp.sympify(body.replace('^', '**'), locals=loc))
def d(e):
    e = sp.expand(e); out = 0
    for s in e.free_symbols:
        nm = s.name
        if s == K: ds = -5*K
        elif s == cB: ds = cB1*V1
        elif s == cA: ds = cA2*V1
        elif s in (cB1, cA2, V1): raise ValueError(s)
        elif nm[0] == 'p': m, q = int(nm[1]), int(nm[2]); ds = rho[m, q + 1] + s
        elif nm[0] == 'a': i, r = map(int, nm[1:].split('_')); ds = a[i, r + 1]
        elif nm[0] == 'z': ds = z[int(nm[1:]) + 1]
        out += sp.diff(e, s)*ds
    return sp.expand(out)
Pz = sp.Poly(cut, *[z[k] for k in range(5)]); coef = {}
for mon, c in Pz.terms(): coef[tuple(k for k in range(5) for _ in range(mon[k]))] = sp.expand(c)
G = {k: K*v for k, v in coef.items()}
E = sp.expand(G[0, 2]*z[0]*z[2] + G[1, 2]*z[1]*z[2] + G[2, 2]*z[2]**2 - d(G[0, 3])*z[0]*z[2] - G[0, 3]*z[1]*z[2]
              - d(G[1, 3])*z[1]*z[2] - G[1, 3]*z[2]**2 - sp.Rational(1, 2)*d(G[2, 3])*z[2]**2
              + sp.Rational(1, 2)*d(d(G[3, 3]))*z[2]**2 - G[3, 3]*z[2]*z[4])
Bd = (G[0, 3]*z[0]*z[2] + G[1, 3]*z[1]*z[2] + sp.Rational(1, 2)*G[2, 3]*z[2]**2 + G[3, 3]*z[2]*z[3]
      - sp.Rational(1, 2)*d(G[3, 3])*z[2]**2)
assert sp.expand(K*cut - E - d(Bd)) == 0
kap = K*rho[1, 0]*(sp.Rational(5, 2)*cB - cA)
c22 = sp.expand(E.coeff(z[2], 2).subs({z[0]: 0, z[1]: 0, z[3]: 0, z[4]: 0}))
assert sp.expand(c22.coeff(a[1, 2]) - sp.Rational(5, 2)*K*rho[1, 0]) == 0
assert sp.expand(c22.coeff(a[2, 3]) + K*rho[1, 0]) == 0
Fi = sp.expand(E - kap*z[2]**2*z[3] - sp.Rational(1, 3)*d(kap)*z[2]**3)
Bd2 = sp.expand(Bd + sp.Rational(1, 3)*kap*z[2]**3)
assert sp.expand(K*cut - Fi - d(Bd2)) == 0
# endpoint values: BO polynomials from NumD1L2Basis at t = 0, 1 (L symbolic)
L = sp.Symbol('L', positive=True); t = sp.Symbol('t')
bsrc = open(H + 'NumD1L2Basis.lean').read()
def BOpoly(m, q):
    mm = re.search(r'def BO_%d_%d \(t : ℝ\) : ℝ :=\n(.*?)\n\n' % (m, q), bsrc, re.S)
    return sp.sympify(mm.group(1).replace('^', '**').replace('Real.log 2', 'L'), locals={'t': t, 'L': L})
vals = {}
for side, tv in (('lo', 0), ('hi', 1)):
    sub = {rho[m, q]: BOpoly(m, q).subs(t, tv) for (m, q) in [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0)]}
    vals[side] = sp.simplify(Bd2.subs(sub))
print('Bd2(lo) =', vals['lo']); print('Bd2(hi) =', vals['hi'])
assert vals['hi'] == 0
assert sp.simplify(vals['lo'] - 120*K*a[2, 0]*z[2]**2/L**3) == 0
print('identity ok; Bd2 monomials', len(sp.Add.make_args(Bd2)), 'Fi monomials', len(sp.Add.make_args(Fi)))
json.dump(dict(Bd2=str(Bd2), F=str(Fi), kappa=str(kap), Bd2_lo=str(vals['lo']), Bd2_hi=str(vals['hi'])), open(OUT + 'd3_ftc.json', 'w'), indent=1)
