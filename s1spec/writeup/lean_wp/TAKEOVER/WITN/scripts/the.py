"""[cert] the clause `the` of BaseCert, directly: |-pi - bthe(tau)| <= nde for ALL tau of every slab (range of the polynomial the(s) of the slab; no sum over joints, no weighted norm).
In the programs the angle starts at -pi/2 (Lean: 0), so the test is |the + 3 pi/2| <= nde.   usage: the.py OUTFILE [--rot q] (negative test: q added to the angle)"""
import sys, os; H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, os.path.join(H, '../../P2CERT/scripts')]
from quad import *
import slabc as SC, leanconst as LC
a = sys.argv[1:]; q = arb(a[a.index('--rot') + 1]) if '--rot' in a else arb(0); nde = arb(fmpq(LC.C['nde'].numerator, LC.C['nde'].denominator)); rows = []
for i in range(2, 181):
    B = base(i); st = st0()
    for e in range(B.N): st = nxt(SC.std_element(B, e, st))
    lo = TCA if i == 2 else -1
    v = T.tsup_sub(st['the'] + 3 * arb.pi() / 2 + q, lo, 1, 64); fin(v); rows.append(dict(slab=i, sup=up(v, 4), ok=bool(v <= nde)))
o = dict(cert='BaseCert.the, direct', slabs=len(rows), nde=str(LC.C['nde']), largest=max((float(r['sup']), r['slab']) for r in rows), rows=rows, all=all(r['ok'] for r in rows) and len(rows) == 179)
json.dump(o, open(a[0], 'w'), indent=0); print({k: v for k, v in o.items() if k != 'rows'})
