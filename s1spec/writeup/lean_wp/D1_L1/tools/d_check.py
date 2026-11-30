"""Fork D: symbolic listing of the level-1 ramp/outer comps contributions (coef, (i,R), jet X, fold) per (list, (m,q))."""
import sys, os, math
from fractions import Fraction as F
sys.argv = [sys.argv[0], 'd9']
src = open('/home/claude/s1spec/writeup/lean_wp/D1_L1/tools/pw1_base.py').read()
exec(src[:src.index('j = 1; n = 3')])
def leib(d):
    for p in range(d + 1):
        for q in range(d + 1 - p):
            u = d - p - q; yield p, q, u, math.factorial(d) // (math.factorial(p) * math.factorial(q) * math.factorial(u))
j = 1; n = 3
out = {}
for (a, b), mons in T[j].items():
    if (a, b) == (n, n): continue
    if b <= j: wts = [((a, b), 0, F(1))]
    elif a == b: wts = [((b, b), 0, F(1))]
    elif a == j: wts = [((j, j), 1, F(1, 2))]
    else: wts = [((a, j), 1, F(1)), ((a + 1, j), 0, F(1))]
    for (m, i, r), co in mons.items():
        if m == 0: continue
        if a == j and b == j + 1 and m == 3:
            out.setdefault(('m3', (a, b)), []).append((F(co), (m, 0), (i, r)))
            continue
        for pr, d, v in wts:
            for p, q, u, mult in leib(d):
                out.setdefault((pr, (a, b)), []).append((v * mult * 4 ** p * F(co), (m, q), (i, r + u)))
for k, v in out.items(): print(k, v)
print('outer:')
for (a, b), mons in T[j].items():
    if (a, b) == (n, n): continue
    print((a, b), [(co, (m, 0), (i, r)) for (m, i, r), co in mons.items() if m])
