"""literal check of own_lib.rho and sup_res: small random centre, res 0 and res 3 from the literal Lean formulas (Ff, Fj 3, Sx, mm) with quadrature (mpmath), at random (s,x);
nm by quadrature on a fine time grid must stay below the certified sup and above it/cos-factor."""
import sys, os, random; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from own_lib import *; import mpmath as mp
mp.mp.dps = 40; random.seed(3); K, M, pr = 4, 5, 60; h = Fr(3, 64)
CI = [[int(random.uniform(-1, 1) * 2 ** pr / (n + 1) ** 2 / (k + 1) ** 2) for n in range(M)] for k in range(K + 1)]
def cn(s): return [sum(mp.mpf(CI[k][n]) / 2 ** pr * mp.chebyt(k, s) for k in range(K + 1)) for n in range(M)]
def cds(s): return [mp.diff(lambda t: cn(t)[n], s) * 2 / (mp.mpf(3) / 64) for n in range(M)]
def der(v, p, x): return sum(c * mp.mpf(n) ** p * mp.sin(n * x + p * mp.pi / 2) for n, c in enumerate(v, 1))
def lit(s, x):
    c, d = cn(s), cds(s); t = lambda j, y: (1 if j == 0 else 0) + der(c, j + 1, y)
    mm = mp.quad(lambda y: t(1, y) ** 2, mp.linspace(0, mp.pi, 7)) / mp.pi; Sx = mp.quad(lambda y: t(1, y) ** 2, mp.linspace(0, x, 7)) - x * mm; T = [t(j, x) for j in range(5)]
    F0 = -(T[0] ** 2 * T[1]) + T[0] * Sx
    F3 = -(T[0] ** 2 * T[4]) - 6 * T[0] * T[1] * T[3] - 4 * T[0] * T[2] ** 2 - 3 * T[1] ** 2 * T[2] - 3 * mm * T[2] + T[3] * Sx
    return der(d, 0, x) - (-der(c, 4, x) + F0), der(d, 3, x) - (-der(c, 7, x) + F3), mm
ctx.prec = 200; w = 0; S = Slab(CI, pr, h)
for _ in range(12):
    s, x = random.uniform(-1, 1), random.uniform(0, 3.14159); a0, a3, mm = lit(mp.mpf(s), mp.mpf(x)); sa = arb(s); T = [arb(1), sa]; D = [arb(0), arb(1)]
    for k in range(2, K + 1): T.append(2 * sa * T[-1] - T[-2]); D.append(2 * T[k - 1] + 2 * sa * D[-1] - D[-2])
    c = [sum((T[k] * S.Cm[k, n] for k in range(K + 1)), arb(0)) for n in range(M)]; cd = [sum((D[k] * S.Cm[k, n] for k in range(K + 1)), arb(0)) * 2 / A(h) for n in range(M)]
    r, m = rho(c, cd); f0 = sum((v * (n * arb(x)).sin() for n, v in enumerate(r, 1)), arb(0)); f3 = sum((-v * n ** 3 * (n * arb(x)).cos() for n, v in enumerate(r, 1)), arb(0))
    if _ < 2: print('  sample', f0.str(17), mp.nstr(a0, 17), '|', f3.str(17), mp.nstr(a3, 17), '| literal with mm term dropped:', mp.nstr(a3 - 3 * mm * der(cn(mp.mpf(s)), 3, mp.mpf(x)), 17))
    df = lambda u, v: abs(mp.mpf(u.str(30, radius=False)) - v) / (1 + abs(v)); w = max(w, df(f0, a0), df(f3, a3), df(m, mm))
print('max relative difference literal/own res0,res3,mm:', float(w), 'OK' if w < 1e-25 else 'BAD')
R = S.sup_res(); g = 0; g3 = 0
for i in range(41):
    s = mp.mpf(-1) + mp.mpf(i) / 20
    sa = arb(float(s)); T = [arb(1), sa]; D = [arb(0), arb(1)]
    for k in range(2, K + 1): T.append(2 * sa * T[-1] - T[-2]); D.append(2 * T[k - 1] + 2 * sa * D[-1] - D[-2])
    c = [sum((T[k] * S.Cm[k, n] for k in range(K + 1)), arb(0)) for n in range(M)]; cd = [sum((D[k] * S.Cm[k, n] for k in range(K + 1)), arb(0)) * 2 / A(h) for n in range(M)]
    r, _ = rho(c, cd); g = max(g, float(nmS(r, 0))); g3 = max(g3, float(nmS(r, 3)))
print('time grid max', g, g3, 'certified sup', float(R['r0']), float(R['r3']), 'OK' if g <= float(R['r0']) <= 1.4143 * 1.0001 * max(g, R['low'][0]) and g3 <= float(R['r3']) else 'BAD')
