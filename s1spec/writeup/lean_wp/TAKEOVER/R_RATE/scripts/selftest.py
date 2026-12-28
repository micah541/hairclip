"""Self-tests of rate_own.py (float/point values, no part of the certificate).
 A. the Lean `form` evaluated literally at random (sigma, x, y, v), with own evaluation of the centre and of P, dP: must be <= 0; largest value over v.
 B. mu* = largest value of the quadratic form of lin_le (eps included) on odd z, by a sine-basis Galerkin matrix: no P can exist below mu*.
usage: selftest.py RUNDIR slab q"""
import sys, os, json, zlib, pickle; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.linalg as sl; from rate_own import *; import check_rate as CR; from fractions import Fraction as Fr
d, i, q = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); eps = 1 / 1024
x = arb((3 * 2 ** 400 + 1, -400)); ctx.prec = 500; assert x.rad() == 0 and x - 3 == arb(2) ** -400; assert arb(.1) == arb((int(.1 * 2 ** 60), -60))   # constructors are exact
j = json.load(open(f'{d}/s_{i:05d}.json')); pr, CI = pickle.loads(zlib.decompress(open(f'{d}/s_{i:05d}.pkl.z', 'rb').read())); Q = j['Q']; mu = j['N'][q]['mu']
S = Slab(CI, pr); C = np.array([[float(Fr(int(v), 1 << pr)) for v in r] for r in CI]); n = np.arange(1, C.shape[1] + 1.); rng = np.random.default_rng(1)
S.timecell(Fr(2 * q, Q) - 1, Fr(2 * q + 2, Q) - 1, 4096); N = CR.grid_N(S.Kx); S.timecell(Fr(2 * q, Q) - 1, Fr(2 * q + 2, Q) - 1, N)
g, P, (D1, D2), _ = riccati(S, mu, .1); ok = certify(S, mu, g, P, (D1, D2)); print('certified', ok[0], ok[1] if not ok[0] else ok[1]['cells'])
def cen(s): return np.cos(np.arange(C.shape[0]) * np.arccos(s)) @ C
def k012(c, x):
    s, co = np.sin(np.outer(x, n)), np.cos(np.outer(x, n)); return 1 + co @ (n * c), -s @ (n ** 2 * c), -co @ (n ** 3 * c)
V = np.array([[t ** e for e in range(6)] for t in (-1, 1)] + [[e * t ** (e - 1) if e else 0 for e in range(6)] for t in (-1, 1)] + [[e * (e - 1) * t ** (e - 2) if e > 1 else 0 for e in range(6)] for t in (-1., 1.)])
H = N // 2; mx = -9e99; dgap = 0
for tr in range(4000):
    if tr % 200 == 0: s = (2 * q + 2 * rng.random()) / Q - 1; c = cen(s); mm = np.sum(n ** 4 * c ** 2) / 2
    e = rng.integers(len(g) - 1) if tr % 3 else len(g) - 2 - rng.integers(40); t = 2 * rng.random() - 1; a, b = np.pi * g[e] / H, np.pi * g[e + 1] / H; h = (b - a) / 2; X = (a + b) / 2 + h * t
    k0, k1, k2 = (f[0] for f in k012(c, np.array([X])))
    co = np.linalg.solve(V, np.array([P[e], P[e + 1], h * D1[e], h * D1[e + 1], h * h * D2[e], h * h * D2[e + 1]]).reshape(6, 16))
    Px = (np.array([t ** m for m in range(6)]) @ co).reshape(4, 4); dPx = (np.array([m * t ** (m - 1) if m else 0. for m in range(6)]) @ co).reshape(4, 4) / h
    y = rng.normal(size=4) * [1, S.Kx, 1, 1]; loc = k1 ** 2 / 2 + k0 * k2 + mm / 2
    def form(v):
        yp = [y[1], v, k0 * y[0], y[2]]
        return -(1 - eps) * v ** 2 - (k0 ** 2 * y[0] + 2 * k1 * y[2]) * v + (loc - mu) * y[0] ** 2 + sum(dPx[a][b] * y[a] * y[b] for a in range(4) for b in range(4)) + sum(Px[a][b] * (yp[a] * y[b] + y[a] * yp[b]) for a in range(4) for b in range(4))
    f0, fp, fm = form(0.), form(S.Kx ** 2), form(-S.Kx ** 2); bq = (fp - fm) / 2 / S.Kx ** 2; aq = (fp + fm - 2 * f0) / 2 / S.Kx ** 4; best = form(-bq / 2 / aq)
    mx = max(mx, best / np.sum((y / [1, S.Kx, 1, 1]) ** 2 * [S.Kx ** 4, S.Kx ** 4, S.Kx ** 3, S.Kx ** 3]))
print('A: max over 4000 samples of form/scale (must be < 0): %.3e' % mx)
nm = int(min(9 * S.Kx, 1500)); G = 4 * int(max(nm, 6 * S.Kx)); X = (np.arange(G) + .5) * np.pi / G; m = np.arange(1, nm + 1.); w = np.pi / G; cc = cen((2 * q + 1) / Q - 1); k0, k1, k2 = [], [], []
for u in np.array_split(X, 20): r = k012(cc, u); k0.append(r[0]); k1.append(r[1]); k2.append(r[2])
k0, k1, k2 = map(np.concatenate, (k0, k1, k2)); mm = np.sum(n ** 4 * cc ** 2) / 2
z = np.sin(np.outer(X, m)); z2 = -z * m ** 2; kz = k0[:, None] * z; Zc = (np.cumsum(kz, 0) - kz / 2) * w; Zc -= Zc.mean(0)      # mean zero primitive
A = (1 - eps) * z2 - 0; q1 = -(z2 * w).T @ A - w * (k0[:, None] ** 2 * z + 2 * k1[:, None] * Zc).T @ z2 + w * ((k1 ** 2 / 2 + k0 * k2 + mm / 2)[:, None] * z).T @ z
ev = sl.eigh((q1 + q1.T) / 2 / (np.pi / 2), eigvals_only=True)[-1]
print('B: mu* = %.6e (Galerkin %d modes), stored mu = %.6e, mu/mu* = %.4f' % (ev, nm, mu, mu / ev))
lo = 1.
for f in np.arange(.995, .7, -.005):
    if any((lambda r: r[0] is not None and certify(S, mu * f, *r[:3])[0])(riccati(S, mu * f, .1, z)) for z in (DEFAULT, (.003, .003, .01, .01, 5., 2., .002))): lo = f
    else: break
print('C: my P certifies this sub-piece down to %.3f x stored mu (then fails); in units of mu*: %.4f' % (lo, lo * mu / ev))
