"""[cert] Level-4 source sups of the base (fields g1, g2, g3, a2 of `Cert4`, P2/BootAt.lean, with U = 0), whole slabs, x in [0, 1.9 l] closed.  k_j = th (j+1).
 sg^(3/2) 4|k0 k1| <= G3;  sg^2 |2 k1^2 + 4 k0 k2| <= G2;  sg^2 |4 k1 k2 + 2 k0 k3| <= G1;  sg^(5/2) 2 |k1 k2| <= A2;  (g4: |k0| sg^(1/2) <= 5.61 is C1(1)).
Squares are polynomials in (s, tc) per element: adaptive boxes of c1.py.  Zone: x = 2 l - y, all four products have the same absolute value at y.
Also the smallest widths of the zone subcells of c1.py (window of `hks`).   usage: c1x.py OUTFILE first last [--shrink q]"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c1 import *
G = dict(g3=arb('143.5'), g2=arb('573'), g1=arb('40.5'), a2=arb('448'))
def slab(i, shrink=None):
    a0 = TCA if i == 2 else None; B = base(i); st = st0(); q = arb(1) if shrink is None else arb(shrink); tr = lambda P: rec_t(P, a0).ttrunc(TD)
    ell = rec_p(B.ell, a0); il = T.tpow(ell, -1, TD); lb = T.trange(ell); bad = []; top = {}; nb = 0; wmin = None
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A); k = [tr(A[n]) for n in ('kap', 'kx', 'kxx', 'kxxx')]; x = tr(A['x']); h = rec_p(B.h[e], a0); xe = rec_p(B.x[e], a0)
        zone = not bool(T.trange(xe + h) < lb * F(1, 10)); m = lambda a, b, c: k[a].mul(k[b], TD).scale(arb(c))
        if zone: v = T.trange(T.tmul(h, il, TD)).lower(); wmin = v if wmin is None or v < fin(wmin) else wmin
        P = dict(g3=(m(0, 1, 4), 3), g2=(m(1, 1, 2) + m(0, 2, 4), 4), g1=(m(1, 2, 4) + m(0, 3, 2), 4), a2=(m(1, 2, 2), 5))
        X = BP.from_tp(ell).scale(arb(2)) - x; one = BP.from_tp(T.tconst(arb(1))); rat = Box(x.tmul(il, TD)) if zone else None
        def cutz(l, a, b):
            c, r = rng(rat.on(l, a, b)); return 1 if c + r < F(1, 10) else (0 if c - r >= F(1, 10) else -1)
        for zz, Y in ((0, x), (1, X)) if zone else ((0, x),):
            sg = one + Y.mul(Y, TD).scale(F(1, 64)); sp = [None, sg]
            for _ in range(4): sp.append(sp[-1].mul(sg, TD))
            for n, (f, a) in P.items():
                ok, v, c = upper(Box(f.mul(f, TD).mul(sp[a], TD)), (G[n] * q) ** 2, cutz if zz else None); nb += c; top[n] = max(top.get(n, -1e300), v)
                if not ok: bad.append(n)
    return dict(slab=i, ok=not bad, bad=sorted(set(bad)), bounds={n: str(v.mid().str(8, radius=False)) for n, v in G.items()}, centre_max={n: '%.6g' % max(v, 0) ** .5 for n, v in top.items()}, min_zone_width_over_l=dn(wmin, 4), boxes=nb)
if __name__ == '__main__':
    a = sys.argv[1:]; q = None
    if '--shrink' in a: m = a.index('--shrink'); q = a[m + 1]; a = a[:m] + a[m + 2:]
    f = a[0]; done = set(json.loads(l)['slab'] for l in open(f)) if os.path.exists(f) else set()
    for i in range(int(a[1]), int(a[2]) + 1):
        if i in done: continue
        t0 = time.time(); r = slab(i, q); open(f, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), round(time.time() - t0, 1), 's', flush=True)
