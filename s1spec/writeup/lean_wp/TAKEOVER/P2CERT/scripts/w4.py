"""[cert] Weights and cut-off only: the fields of `WtN` (P2/Sup.lean) and `Wt4` (P2/Slab4.lean), and iw, for every l >= 444, all x in [0, 1.9 l].   usage: w4.py OUTFILE [--shrink q]
f(a,e) = ((ph sg + a x/32) z + e sg z1)/sg^(1/2).  WtN: |f(1,4)|, |f(2,6)|, |f(3,7)|/z^(1/2) <= s1, s2, s3;  -f(3/2,5), -f(5/2,7), -f(7/2,8) <= kap1..3.
Wt4: |f(4,8)| <= p1, |f(a,2a)| <= s_(a+2), |om2p|/sg <= p2.   x <= 16: z = 1, cells of each affine piece of ph.  x >= 16: x ph = -5/2, x^2(ph1+ph^2) = 35/4, e = 1/x^2;  zone: rho = x/l in [1.02, 1.9]."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
q = arb(sys.argv[3]) if '--shrink' in sys.argv else arb(1)
NEED = dict(s1='1.61', s2='2.29', s3='5.4', k1='1.95', k2='2.63', k3='2.92', p1='2.9', p2='7.3', c3='.94', c4='1.5', c5='2.2', iw='141')
AE = dict(s1=(1, 4), s2=(2, 6), p1=(4, 8), c3=(1, 2), c4=(2, 4), c5=(3, 6)); KP = dict(k1=(F(3, 2), 5), k2=(F(5, 2), 7), k3=(F(7, 2), 8)); best = {}
def rec(n, v): best[n] = amax(best.get(n), v.upper())
def hull(lo, hi): return (lo + hi) / 2 + arb(0, 1) * (hi - lo) / 2
rt = lambda b: hull(b.lower().max(arb(0)).sqrt().lower(), b.upper().sqrt().upper())                    # b >= 0
pos = lambda b: hull(b.lower().max(arb(0)), b.upper().max(arb(0)))
for j in range(7):
    a, b = arb(ND[j]), arb(ND[j + 1]); N = 4000
    for m in range(N):
        x = a + (b - a) * (F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N)); sg = sig(x); r = sg.sqrt(); ph = -dphi(x, j); ph1 = -arb(SL[j]); y = x / 32
        f = lambda A, E: (ph * sg + A * y) / r
        for n, v in AE.items(): rec(n, abs(f(*v)))
        rec('s3', abs(f(3, 7)))
        for n, v in KP.items(): rec(n, -f(*v))
        rec('p2', abs((ph1 + ph * ph) * sg + 2 * ph * 4 * y + (12 * y * y + sg / 8) / sg)); rec('iw', phi(x, j).exp() / sg ** 2)
assert F(5, 2) - 4 * (1 - 1 / sig(arb(16))) < 0                                        # 1/(w sg^2) decreasing for x >= 16
def outer(e, Z, Zh, Zr, Zrh, Zrr):
    """Zh = Z^(1/2), Zr = rho Z', Zrh = rho Z'/Z^(1/2), Zrr = rho^2 Z''"""
    t2 = F(1, 64) + e; t = t2.sqrt(); L = 2 - 2 * (64 * e / (1 + 64 * e)); p = F(5, 2); f = lambda A, E: t * ((A * L - p) * Z + E * Zr)
    for n, v in AE.items(): rec(n, abs(f(*v)))
    for n, v in KP.items(): rec(n, -f(*v))
    rec('s3', abs(t * ((3 * L - p) * Zh + 7 * Zrh)))
    rec('p2', abs(t2 * (F(35, 4) * Z * Z - 2 * p * Z * (4 * L * Z + 8 * Zr) + (12 * L * L + 4 * L) * Z * Z + 64 * L * Z * Zr + 56 * Zr * Zr + 8 * Z * Zrr)))
N = 400; o, z0 = arb(1), arb(0)
for m in range(N): outer(pos(F(1, 256) * (F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N))), o, o, z0, z0, z0)
N = 4000; e0 = 1 / (F(102, 100) * 444) ** 2; e = pos(e0 / 2 + arb(0, 1) * e0 / 2); d = F(88, 100); U1 = lambda b: hull(b.lower().max(arb(0)), b.upper().min(arb(1)))
for m in range(N):
    z = U1(F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N)); rho = F(102, 100) + d * z; u = U1(1 - z); Zm = lambda t: (1 - t) ** 3 * (1 + 3 * t + 6 * t * t)      # decreasing
    Z = U1(hull(Zm(z.upper()).lower(), Zm(z.lower()).upper())); Zh = rt(Z); uh = rt(u)
    outer(e, Z, Zh, -30 * z * z * u * u / d * rho, -30 * z * z * uh / (1 + 3 * z + 6 * z * z).sqrt() / d * rho, -60 * z * u * (1 - 2 * z) / d ** 2 * rho ** 2)
r = dict(cert='WtN, Wt4, iw', shrink=str(q) if '--shrink' in sys.argv else None, values={k: up(v, 7) for k, v in best.items()}, need=NEED, ok={k: bool(best[k] <= arb(NEED[k]) * q) for k in NEED})
r['all'] = all(r['ok'].values()); json.dump(r, open(sys.argv[1], 'w'), indent=0); print(json.dumps(r))
