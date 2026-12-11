#!/usr/bin/env python3
"""Float sanity check (NOT a certificate): the Lean definitions c2True/c3True (LemmaU/LaunchDefs.lean), evaluated by
dense grids, against the export literals of c2_*/c3_* (u_export.json). Catches definition mismatches only."""
import json, math, sys
E = json.load(open(sys.argv[1]))['fields']
ell1 = math.log(1.5); g = 361147.0; Kb = 1e-3
W = lambda s: 1.0 / (math.exp(-4*(s+0.3)) + 1 + math.exp(4*(s-ell1-0.3)))
D = lambda s: 1 + g*math.exp(-4*s); ph = lambda s: math.exp(Kb*math.exp(-s))
worst = []
for k in E:
    if not k.startswith('c2_'): continue
    key = k[3:]; lo, hi = key[1:].split('_'); f = lambda t: eval(t.replace('o', '/'))
    a, b = f(lo), f(hi); N = 200
    ycs = [a + (b-a)*i/N for i in range(N+1)]
    c2 = max(W(math.log(y/yc))*D(math.log(y))*ph(math.log(y))*y/28 for yc in ycs for y in [28+32*i/N for i in range(N+1)])
    c3 = 0.0
    for kk in range(5):
        yk = 50*1.5**kk
        ws = max(W(math.log(y/yc)) for yc in ycs for y in [yk + 0.5*yk*i/N for i in range(N+1)])
        c3 += ws*(1.5*yk/28)*D(math.log(yk))*ph(math.log(yk))
    l2, l3 = float(E[k]['lit']), float(E['c3_'+key]['lit'])
    worst.append((key, c2/l2, c3/l3))
    print('%-16s c2 %.7g / lit %.7g = %.9f   c3 %.7g / lit %.7g = %.9f' % (key, c2, l2, c2/l2, c3, l3, c3/l3))
print('max ratio c2 %.9f c3 %.9f (must be <= 1)' % (max(w[1] for w in worst), max(w[2] for w in worst)))
