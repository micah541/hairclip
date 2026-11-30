"""D1_L1: base/cut quadratic forms of the level-1 divergence form (from SAD1/DivAlg.lean CZ_1_i, parsed), sympy."""
import re, sympy as sp
src = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/DivAlg.lean').read()
e, w, om, r1, r2, r3 = sp.symbols('e w om r1 r2 r3')
X = sp.symbols('X0:4'); z = sp.symbols('z0:6')
A = {i: sp.symbols('a%d_0:4' % i) for i in range(3)}
tot_b = 0; tot_c = 0
for i in range(3):
    body = re.search(r'def CZ_1_%d \(e : ℝ\) \(X a z : ℕ → ℝ\) : ℝ :=\n  (.*)\n' % i, src).group(1)
    s = re.sub(r'\((X|a|z) (\d)\)', lambda m: '%s%s' % ({'X': 'X', 'a': 'a%d_' % i, 'z': 'z'}[m.group(1)], m.group(2)), body)
    expr = sp.sympify(s.replace('^', '**'), locals={**{'X%d' % k: X[k] for k in range(4)}, **{'a%d_%d' % (i, k): A[i][k] for k in range(4)},
                                                     **{'z%d' % k: z[k] for k in range(6)}, 'e': e})
    base = expr.subs({X[0]: w, X[1]: -w, X[2]: w, X[3]: -w})
    cut = sp.expand(expr.subs({X[0]: 0, X[1]: om * r1, X[2]: om * r2, X[3]: om * r3}))
    tot_b += base; tot_c += cut
bq = sp.expand(tot_b / (e * w)); cq = sp.expand(tot_c / (e * om))
print('baseQ1 =', sp.collect(bq, [z[k] * z[l] for k in range(4) for l in range(k, 4)]))
print('cutQ1 =', sp.collect(cq, [z[k] * z[l] for k in range(4) for l in range(k, 4)]))
