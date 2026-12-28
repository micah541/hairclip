"""[cert] The clause `TimeM.dO` (P2W2/TimeM.lean) on its whole range y in [16, 1.9 l], all slabs, whole slab time, own route.   usage: dO.py OUT.json [--mult q]
Closed form for y >= 16 (phW = -5/(2y), sg = 1 + y^2/64, so y^2/16 = 4(sg - 1)):   lhs - rhs = sg^2 (7/2 k^2 - 3/4 c + 9/50) - 4 c sg - 9/20,   k = k1(y) (y <= l), k = +-k1(2l - y) (y >= l);
decreasing in c.  With C <= c, C >= 6/25 a sufficient condition is   sg (7/2 k^2 - 3/4 C + 9/50) - 4 C <= 0,   evaluated on 8 cells of each element [part y >= 16 of the element that contains 16] and on the
reflected cells up to 1.9 l.  (c1.py: `damp_out` has the elements with XT[e] >= 16 and the reflected part; `damp_in` keeps Q on [15.348, 16.525]; this program is the producer of dO.)
--mult q: |k| multiplied by q (negative test)."""
import sys, os, json
PC = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2CERT/scripts'
argv = sys.argv[1:]; sys.argv = ['x']; sys.path.insert(0, PC)
from common import *
import slabc as SC
q = arb(argv[argv.index('--mult') + 1]) if '--mult' in argv else arb(1)
NS = 8; U = arb(0, 1); TB = [arb(1)] + [U] * 60; H = arb(1) / 2
sgf = lambda y: 1 + y * y / 64
rows = []
for i in range(2, 181):
    B = base(i); st = st0(); C = fin(fmin(T.trange(B.c(arb_poly([F(2 * m + 1, 64) - 1, F(1, 64)]))).lower() for m in range(64)))
    lu = fin(T.trange(B.ell)).upper(); w = dict(knot=None, right=None, refl=None); end = None
    assert bool(C >= F(6, 25))
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A)
        xl, hh = fin(T.trange(B.x[e])), fin(T.trange(B.h[e])); xr = fin(T.trange(B.x[e] + B.h[e]))
        if bool(xr < 16): end = xr; continue
        inside = bool(xl >= 16)
        s0 = arb(-1) if inside else ((16 - xl) * 2 / hh - 1).lower()                       # part of the element with y >= 16
        for m in range(NS):
            a, b = s0 + (1 - s0) * m / NS, s0 + (1 - s0) * (m + 1) / NS; g = arb_poly([(a + b) / 2, (b - a) / 2 * 1])
            k = q * fin(T.tsup(sum((p(g) * TB[n] for n, p in enumerate(A['kx'].P)), arb_poly([0])))).upper()
            yu = (xl + hh * (1 + b) / 2).upper()
            v = fin(sgf(yu) * (F(7, 2) * k * k).upper() + 0 * k); f = lambda Y: fin((F(7, 2) * k * k - F(3, 4) * C + F(9, 50)).upper() * (sgf(Y) if bool(F(7, 2) * k * k - F(3, 4) * C + F(9, 50) > 0) else 1) - 4 * C).upper()
            n = 'right' if inside else 'knot'; r = f(yu); w[n] = r if w[n] is None else w[n].max(r)
            yl = (xl + hh * (1 + a) / 2)
            if not bool(yu < fin(T.trange(B.ell)).lower() / 10):                                                 # y' = 2l - y in [l, 1.9 l]
                Y = (2 * T.trange(B.ell) - yl).upper().min(F(19, 10) * lu); r = f(Y); w['refl'] = r if w['refl'] is None else w['refl'].max(r)
    rows.append(dict(slab=i, c_min=dn(C, 10), **{n: float(v) for n, v in w.items()}))
ok = all(r[n] <= 0 for r in rows for n in ('knot', 'right', 'refl'))
o = dict(clause='TimeM.dO', all=ok, slabs=len(rows), worst={n: max(r[n] for r in rows) for n in ('knot', 'right', 'refl')}, rows=rows)
json.dump(o, open(argv[0], 'w'), indent=0); print(json.dumps({k: o[k] for k in ('all', 'slabs', 'worst')}))
