"""D1_L2 fork D1: exact symbolic form of the level-2 ramp cutoff integrand after the integrations by parts (sympy).
Parses PW2Q.cutQ2 from Lean; derivative rules d K = -5K, d rho[m,q] = rho[m,q+1] + rho[m,q], d a[i,r] = a[i,r+1], d z_k = z_{k+1}."""
import re, sys, json
import sympy as sp
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
src = open(H + 'PW2Q.lean').read()
body = src[src.index('def cutQ2'):src.index('/-- `Θ·baseQ2`')]
body = body[body.index(':=') + 2:]
names = {}
K = sp.Symbol('K')
rho = {(m, q): sp.Symbol('p%d%d' % (m, q)) for m in (1, 2, 3) for q in range(4)}
a = {(i, r): sp.Symbol('a%d_%d' % (i, r)) for i in range(3) for r in range(6)}
z = {k: sp.Symbol('z%d' % k) for k in range(7)}
loc = {'r1': rho[(1, 0)], 'r2': rho[(2, 0)], 'r3': rho[(3, 0)]}
loc.update({'a%d_%d' % k: v for k, v in a.items()}); loc.update({'z%d' % k: v for k, v in z.items()})
cut = sp.sympify(body.replace('^', '**'), locals=loc)
def d(e):
    e = sp.expand(e); out = 0
    for s in e.free_symbols:
        nm = s.name
        if s == K: ds = -5 * K
        elif nm[0] == 'p': m, q = int(nm[1]), int(nm[2]); ds = rho[(m, q + 1)] + s
        elif nm[0] == 'a': i, r = map(int, nm[1:].split('_')); ds = a[(i, r + 1)]
        elif nm[0] == 'z': ds = z[int(nm[1:]) + 1]
        else: raise ValueError(nm)
        out += sp.diff(e, s) * ds
    return sp.expand(out)
P = sp.Poly(sp.expand(cut), *[z[k] for k in range(5)])
coef = {}
for mon, c in P.terms():
    idx = tuple(k for k in range(5) for _ in range(mon[k]))
    coef[idx] = sp.expand(c)
print('cutQ2 pairs', sorted(coef))
G = {k: K * v for k, v in coef.items()}
E = (G[(0, 2)] * z[0] * z[2] + G[(1, 2)] * z[1] * z[2] + G[(2, 2)] * z[2] ** 2
     - d(G[(0, 3)]) * z[0] * z[2] - G[(0, 3)] * z[1] * z[2]
     - d(G[(1, 3)]) * z[1] * z[2] - G[(1, 3)] * z[2] ** 2
     - sp.Rational(1, 2) * d(G[(2, 3)]) * z[2] ** 2
     + sp.Rational(1, 2) * d(d(G[(3, 3)])) * z[2] ** 2 - G[(3, 3)] * z[2] * z[4])
E = sp.expand(E)
# check: E is the pointwise integrand after IBP: E - cut*K = d(boundary terms) - ... ; verify via total derivative
Bd = (G[(0, 3)] * z[0] * z[2] + G[(1, 3)] * z[1] * z[2] + sp.Rational(1, 2) * G[(2, 3)] * z[2] ** 2
      + G[(3, 3)] * z[2] * z[3] - sp.Rational(1, 2) * d(G[(3, 3)]) * z[2] ** 2)
res = sp.expand(K * cut - E - d(Bd))
print('identity K*cut = E + d(Bd):', res == 0)
PE = sp.Poly(E, *[z[k] for k in range(5)])
pairs = {}
for mon, c in PE.terms():
    idx = tuple(k for k in range(5) for _ in range(mon[k]))
    pairs[idx] = sp.expand(c / K)
for idx, c in sorted(pairs.items()):
    Pc = sp.Poly(c, *[rho[k] for k in sorted(rho)])
    print(idx, 'nterms', len(sp.Add.make_args(c)), 'rho keys', sorted(set(tuple(int(x) for x in str(s)[1:]) for s in c.free_symbols if str(s)[0] == 'p')))
json.dump({str(k): str(v) for k, v in pairs.items()}, open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_expr.json', 'w'), indent=1)
json.dump({'Bd': str(Bd), 'G': {str(k): str(v) for k, v in G.items()}}, open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_bd.json', 'w'), indent=1)
# ---- linear forms per (pair, rho key), and the a's present
LF = {}
for idx, c in sorted(pairs.items()):
    Pc = sp.Poly(c, *[rho[k] for k in sorted(rho)])
    for mon, cc in Pc.terms():
        ks = [k for k, e in zip(sorted(rho), mon) if e]
        assert len(ks) == 1 and sum(mon) == 1, (idx, mon)
        LF[(idx, ks[0])] = sp.expand(cc)
for k, v in LF.items(): print(k, v)
