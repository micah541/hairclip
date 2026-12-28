"""Common part of the C6 programs of WITN3.  Loads c6err.py, computes the table U with the same windows from printed m, m' (rounded down), prints it as decimals v (rounded up) and REPLACES c6err.UU by v, so that every later use is a use of the printed table.
`windows()`: for every (j, k) the window p, q, the cell range i0, i1 and the numbers m, m' of the clause `UCert.win` (P2W3/Cyl.lean).
All inputs of the base programs: P2CERT/scripts (read only)."""
import sys, os
TK = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER'; sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c6base; from c6base import *                                                      # WITN3/scripts/c6base.py (S1FINE data); later imports of c6base by P2CERT programs get this module
assert c6base.__file__.startswith(TK + '/WITN3/')
if TK + '/P2CERT/scripts' not in sys.path: sys.path.insert(0, TK + '/P2CERT/scripts')
import c6err as ER
from fractions import Fraction as Fr
from bisect import bisect_right
TT = ER.TT; NC = len(TT) - 1                                                              # cells 0 .. NC-1, n = NC - 1
nF = [arb(s) for s in ('1.1e-12', '4.14564e-11', '1.48725e-9', '4.96702e-8', '1.5e-6')]
wA = lambda x: ER.wat(float(x))                                                              # w at a float (piece to the left of a weight node; w is continuous)
WK = [wA(t) for t in TT]; SK = [1 + arb(t) ** 2 / 64 for t in TT]
def wc(a, i): return (WK[i + 1] * SK[i] ** a).lower()
WC = [[wc(a, i) for i in range(NC)] for a in range(5)]
def win(a, k):
    xa, xb = TT[k], TT[k + 1]; best = None
    for h in (.125, .25, .5, 1., 1.5, 2., 3., 5., xb / 16, xb / 8, xb / 4, xb / 2):
        if h < xb - xa: continue
        p = max(xb - h, 0.); q = h if p == 0. else xb
        if p == 0. and q < xb: continue
        if p > xa or q > 377000.: continue
        i0 = max(bisect_right(TT, p) - 1, 0); i1 = min(bisect_right(TT, q), NC)
        while i1 > 1 and TT[i1 - 1] >= q: i1 -= 1
        m, m1 = min(WC[a][i0:i1]).sqrt().lower(), min(WC[a + 1][i0:i1]).sqrt().lower(); v = ((nF[a] / m) ** 2 / (arb(q) - arb(p)) + 2 * nF[a] / m * nF[a + 1] / m1).upper()
        if best is None or v < best[0]: best = (v, p, q, m, m1, i0, i1)
    return best
WIN = []; VS = []
for a in range(4):
    r = []; vs = []
    for k in range(NC):
        v, p, q, m, m1, i0, i1 = win(a, k); ms, m1s = dn(m, 14), dn(m1, 14); M, M1 = arb(ms), arb(m1s)
        v2 = ((nF[a] / M) ** 2 / (arb(q) - arb(p)) + 2 * (nF[a] / M) * (nF[a + 1] / M1)).sqrt(); vs.append(up(v2, 12)); r.append((p, q, ms, m1s, i0, i1))
    WIN.append(r); VS.append(vs)
OLD = ER.UU; ER.UU = [[arb(s) for s in r] for r in VS]
RAT = max(float((ER.UU[a][k] / OLD[a][k]).upper()) for a in range(4) for k in range(NC))   # new / old table
W3OUT = TK + '/WITN3/out'
c6base.OUT = OUT = W3OUT; frameP.__globals__['OUT'] = W3OUT                            # c6tip.json, c6ray.json, c6cyl.json of WITN3
