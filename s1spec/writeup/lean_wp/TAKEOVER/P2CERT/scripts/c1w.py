"""[cert] C1 weights-only part: every l >= 444, all x in [0, 1.9 l].   usage: c1w.py OUTFILE [--shrink q]
x <= 16: cells of each affine piece of phi'.  x >= 16: phi' = 5/(2x), e = 1/x^2 in [0,1/256] as a variable, Z = 1 for x <= 1.02 l;  zone: rho = x/l in [1.02,1.9], e in [0, 1/(1.02*444)^2].
With t = sg^(1/2)/x = (1/64+e)^(1/2):  sg^(1/2) (ln sg)' = t (2 - 2/sg), 1/sg = 64 e/(1+64 e);  x Z' = rho dZ/drho."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
q = arb(sys.argv[3]) if '--shrink' in sys.argv else arb(1)
NEED = dict(ga3='.94', ga4='1.5', ga5='2.2', gb1='1.81', gb2='2.47', gb3='3.2', om1='2.9', om2='7.3', iw='141', Cx='6.9', q='.71')
best = {}
def rec(n, v): best[n] = amax(best.get(n), abs(v).upper())
def one(p, p1, s, rs, e, Z, Zr, Zrr, Z14):
    """quantities multiplied by powers of x: p = x phi', p1 = x^2 phi'', s = sg^(1/2)/x, rs = 1/sg, Zr = rho Z_rho, Zrr = rho^2 Z_rhorho, Z14 = Zr/Z^(1/4); Z34 = Z^(3/4)"""
    L = 2 - 2 * rs                                                                        # x (ln sg)'
    L1 = 2 * (1 - rs) * (2 * rs - 1)                                                      # x^2 (ln sg)'' = 2 rs' .. : (ln sg)' = x/(32 sg), (ln sg)'' = 1/(32 sg) - x^2/(32 sg)^2 ; x^2/(32 sg) = 2(1-rs)
    L1 = 2 * (1 - rs) - (2 * (1 - rs)) ** 2
    Z34 = Z if Z == 1 else Z.sqrt() * Z.sqrt().sqrt()
    for a in (3, 4, 5): rec(f'ga{a}', s * ((-p + (a - 2) * L) * Z + (2 * a - 4) * Zr))
    for a in (1, 2, 3): rec(f'gb{a}', s * ((-p + a * L) * Z34 + (2 + F(3 * a, 2)) * Z14))
    g = (-p + 4 * L) * Z + 8 * Zr; rec('om1', s * g)
    rec('om2', s * s * (g * g + (-p1 + 4 * L1) * Z * Z + 8 * (Zrr * Z - Zr * Zr)))
    rec('Cx', (1 - p) * Z * Z + 2 * Z * Zr)
# (i) x in (0,16]: multiply by x is singular at 0, so use the plain formulas
for j in range(7):
    a, b = arb(ND[j]), arb(ND[j + 1]); N = 4000
    for m in range(N):
        x = a + (b - a) * (F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N)); sg = sig(x); r = sg.sqrt(); d = -dphi(x, j); d1 = -arb(SL[j]); L = x / 32 / sg; L1 = 1 / (32 * sg) - L * L
        for k in (3, 4, 5): rec(f'ga{k}', r * (d + (k - 2) * L))
        for k in (1, 2, 3): rec(f'gb{k}', r * (d + k * L))
        rec('om1', r * (d + 4 * L)); rec('om2', sg * ((d + 4 * L) ** 2 + d1 + 4 * L1)); rec('iw', phi(x, j).exp() / sg ** 2); rec('Cx', 1 + x * d); rec('q', d)
# (ii) x >= 16, Z = 1
N = 400
for m in range(N):
    e = F(1, 256) * (F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N)); e = (e.lower().max(arb(0)) + e.upper()) / 2 + arb(0, 1) * (e.upper() - e.lower().max(arb(0))) / 2
    one(F(5, 2), -F(5, 2), (F(1, 64) + e).sqrt(), 64 * e / (1 + 64 * e), e, arb(1), arb(0), arb(0), arb(0))
rec('q', F(5, 32))
# (iii) zone
N = 4000; e0 = 1 / (F(102, 100) * 444) ** 2; e = e0 / 2 + arb(0, 1) * e0 / 2; d = F(88, 100)
for m in range(N):
    z = F(2 * m + 1, 2 * N) + arb(0, 1) * F(1, 2 * N); z = (z.lower().max(arb(0)) + z.upper().min(arb(1))) / 2 + arb(0, 1) * (z.upper().min(arb(1)) - z.lower().max(arb(0))) / 2
    rho = F(102, 100) + d * z; u = 1 - z; u = (u.lower().max(arb(0)) + u.upper()) / 2 + arb(0, 1) * (u.upper() - u.lower().max(arb(0))) / 2; P = 1 + 3 * z + 6 * z * z
    Zm = lambda t: (1 - t) ** 3 * (1 + 3 * t + 6 * t * t); lo, hi = Zm(z.upper().min(arb(1))).lower().max(arb(0)), Zm(z.lower().max(arb(0))).upper().min(arb(1)); Z = (lo + hi) / 2 + arb(0, 1) * (hi - lo) / 2
    Z = (Z.lower().max(arb(0)) + Z.upper()) / 2 + arb(0, 1) * (Z.upper() - Z.lower().max(arb(0))) / 2
    p34 = lambda t: arb(0) if t <= 0 else t.sqrt() * t.sqrt().sqrt()
    Zr = -30 * z * z * u * u / d * rho; Zrr = -60 * z * u * (1 - 2 * z) / d ** 2 * rho ** 2; u54 = u.upper() * u.upper().sqrt().sqrt(); l54 = arb(0) if u.lower() <= 0 else u.lower() * u.lower().sqrt().sqrt()
    U = (u54.upper() + l54.lower()) / 2 + arb(0, 1) * (u54.upper() - l54.lower()) / 2; Z14 = -30 * z * z * U / P.sqrt().sqrt() / d * rho
    s = (F(1, 64) + e).sqrt(); rs = 64 * e / (1 + 64 * e); L = 2 - 2 * rs; p = F(5, 2); p1 = -F(5, 2); L1 = 2 * (1 - rs) - (2 * (1 - rs)) ** 2
    zl, zh = p34(Z.lower()).lower(), p34(Z.upper()).upper(); Z34 = (zl + zh) / 2 + arb(0, 1) * (zh - zl) / 2
    for a in (3, 4, 5): rec(f'ga{a}', s * ((-p + (a - 2) * L) * Z + (2 * a - 4) * Zr))
    for a in (1, 2, 3): rec(f'gb{a}', s * ((-p + a * L) * Z34 + (2 + F(3 * a, 2)) * Z14))
    g = (-p + 4 * L) * Z + 8 * Zr; rec('om1', s * g); rec('om2', s * s * (g * g + (-p1 + 4 * L1) * Z * Z + 8 * (Zrr * Z - Zr * Zr))); rec('Cx', (1 - p) * Z * Z + 2 * Z * Zr)
# (iv) 1/(w sg^2) for x >= 16: d/dln x ln = 5/2 - 4(1-1/sg) <= 5/2 - 3.2 < 0, decreasing: value at 16 is covered by (i)
assert F(5, 2) - 4 * (1 - 1 / sig(arb(16))) < 0
# (v) w''/(2w) = (phi'^2 - phi'')/2, exact rationals: on an affine piece phi'^2 <= max of the end values; x >= 16: (5/2)(7/2)/(2 x^2) <= 35/8/256
kap = max(max(max(PH[j] ** 2, PH[j + 1] ** 2) - SL[j] for j in range(7)) / 2, fmpq(35, 8) / 256); okk = kap <= fmpq(27, 100)
r = dict(cert='C1w', shrink=str(q) if '--shrink' in sys.argv else None, values={k: up(v, 7) for k, v in best.items()}, need=NEED, ok={k: bool(v <= arb(NEED[k]) * q) for k, v in best.items()}, kappa=str(kap), kappa_ok=bool(okk))
r['all'] = all(r['ok'].values()) and bool(okk); json.dump(r, open(sys.argv[1], 'w'), indent=0); print(json.dumps(r))
