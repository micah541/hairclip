"""[cert] |k(x)| <= Kmax[m] for x in [m/16, (m+1)/16], m < 640 (x <= 40, the elements with fixed knots), every slab, every time; and |k| <= Kfar for 40 <= x <= l (so, by k(x) = -+k(2l-x), up to 1.02 l).   usage: c1k.py OUTFILE"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c1 import *
KM = [None] * 640; FAR = None
for i in range(2, 181):
    a0 = TCA if i == 2 else None; B = base(i); st = st0()
    for e in range(40):
        A = SC.std_element(B, e, st); st = nxt(A); k = rec_t(A['kap'], a0).ttrunc(TD); xa, xb = arb(XT[e]), arb(XT[e + 1]); h = xb - xa
        m0, m1 = int(float(xa) * 16), min(int(float(xb) * 16) + 1, 640)
        for m in range(m0, m1):
            lo, hi = 2 * (F(m, 16) - xa) / h - 1, 2 * (F(m + 1, 16) - xa) / h - 1; lo, hi = lo.max(arb(-1)), hi.min(arb(1))
            if hi <= lo: continue
            g = arb_poly([(lo + hi) / 2, (hi - lo) / 2]); v = T.tsup(sum((p(g) * TB[n] for n, p in enumerate(k.P)), arb_poly([0]))).upper(); KM[m] = amax(KM[m], v)
    assert bool(xb == 40), xb
    for e in range(40, B.N):
        A = SC.std_element(B, e, st); st = nxt(A); k = rec_t(A['kap'], a0).ttrunc(TD)
        for q in range(8): g = arb_poly([F(2 * q - 7, 8), F(1, 8)]); FAR = amax(FAR, T.tsup(sum((p(g) * TB[n] for n, p in enumerate(k.P)), arb_poly([0]))).upper())
    if i % 30 == 0: print(i, flush=True)
json.dump(dict(cert='|k| on cells of 1/16, x <= 40', slabs=[2, 180], Kfar=up(FAR, 4), Kmax=[up(v, 7) for v in KM]), open(sys.argv[1], 'w'), indent=0); print(KM[0], KM[-1])
