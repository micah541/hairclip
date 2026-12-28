"""[cert] fields of the base family D (P2K/Base.lean SlabData): Mesh on [-1,1] (all steps > 0, first knot 0) and max l <= 20/19 min l, slabs 2..180.   usage: c0.py OUTFILE [--knot q] (negative test: one tip knot moved by q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as C
from common import *
A_ = sys.argv[1:]
if '--knot' in A_: C.XT[7] += float(A_[A_.index('--knot') + 1])
rows = []; T1 = arb(0, 1)
for i in range(2, 181):
    B = base(i); hm = None
    for e in range(B.N):
        v = fmin((B.h[e](arb(F(2 * k - 15, 16)) + arb(0, F(1, 16).mid())) .lower() for k in range(16))); hm = v if hm is None else fmin((hm, v))
    ls = [B.ell(arb(F(2 * k - 63, 64)) + arb(0, F(1, 64).mid())) for k in range(64)]; q = (fmax(v.upper() for v in ls) / fmin(v.lower() for v in ls)).upper()
    rows.append(dict(slab=i, elements=B.N, step_min=dn(hm, 6), l_ratio=up(q, 8), ok=bool(hm > 0 and q <= F(20, 19)) and XT[0] == 0.0))
o = dict(cert='Mesh, l ratio', need='step > 0, ratio <= 20/19 = 1.05263', slabs=len(rows), step_min=min((r['step_min'] for r in rows), key=float), l_ratio_max=max((r['l_ratio'] for r in rows), key=float), all=all(r['ok'] for r in rows), rows=rows)
json.dump(o, open(A_[0], 'w'), indent=0); print({k: v for k, v in o.items() if k != 'rows'}, [r['slab'] for r in rows if not r['ok']][:5])
