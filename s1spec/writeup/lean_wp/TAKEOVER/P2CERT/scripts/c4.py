"""[cert] C4(3): nonlinear terms, products cell by cell.  One table for ALL slabs and times: uses only C1(1) (|k_j| <= Kc_j sg^-(j+1)/2), C1(4),(5), 444 <= l <= 371000,
and the norms n_a^2 = int_0^{1.9 l} w sg^a Z^(2+3a/2) (u^(a))^2, a = 0..4 with n_0 <= N0, n_4 <= N4.   usage: c4.py OUTFILE [--boot | --final] [--scale q] (negative test: N4 times q)
chain (ratio lemma, explicit r): n3 <= max(N4/r, (r+s3)(r+s2+s3)(r+s1+s2+s3) N0), n2 <= max(n3/r', (r'+s2)(r'+s1+s2) N0), n1 <= max(n2/r'', (r''+s1) N0).
cell Sobolev: |u_a(x)|^2 <= n_a^2/(h m_a) + 2 n_a n_{a+1}/(m_a m_{a+1})^(1/2), I of length h containing the x-cell, I in [0, 1.02 l], m_a <= w sg^a on I.
zone 1.02 l <= x <= 1.9 l, y = 2l - x: |u_a(x)| <= U_a(y) + 2 k*_a dl, k*_a = Kc_a sg(y - .002 l)^-(a+1)/2, dl = (U_0(l) + 3.5e-14)/(19/l - U_1(l))."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
from bisect import bisect_right
A = sys.argv[1:]; Q = arb(A[A.index('--scale') + 1]) if '--scale' in A else arb(1)
fnl = '--final' in A; N0, N4 = (F(1015, 10 ** 15), F(15, 10 ** 7)) if fnl else (F(2, 10 ** 12), F(3, 10 ** 6)); N4 = N4 * Q
K = [arb(v) for v in ('5.61', '10.4', '31.6', '392', '2770')]; s1, s2, s3 = arb('1.81'), arb('2.47'), arb('3.2')
def best_r(f):
    """float search for r, then the bound max(..) in arb"""
    r = min((abs(float(f(arb(j) / 64)[0] - f(arb(j) / 64)[1])), j) for j in range(16, 64 * 80))[1]; a, b = f(arb(r) / 64); return a.max(b), F(r, 64)
n3, r3 = best_r(lambda r: (N4 / r, (r + s3) * (r + s2 + s3) * (r + s1 + s2 + s3) * N0)); n2, r2 = best_r(lambda r: (n3 / r, (r + s2) * (r + s1 + s2) * N0)); n1, r1 = best_r(lambda r: (n2 / r, (r + s1) * N0))
n = [N0, n1, n2, n3, N4]
# table of lower bounds of w sg^a on cells
T_ = [i / 16 for i in range(16 * 60 + 1)]
while T_[-1] < 4e5: T_.append(T_[-1] * 1.01)
def ball(a, b): a, b = arb(a), arb(b); return (a + b) / 2 + arb(0, 1) * (b - a) / 2
def wmin(a, b):
    """w decreasing: value at b"""
    j = 7 if b > 16 else max(i for i in range(8) if float(ND[i].p) < b or i == 0); return (-phi(arb(b), j)).exp()
wl = [wmin(a, b).lower() for a, b in zip(T_, T_[1:])]
m = [[float((wl[i] * sig(arb(T_[i])) ** a).lower()) * (1 - 1e-15) for i in range(len(wl))] for a in range(5)]
def U(a, i, cap=None):
    """bound of |u_a| on table cell i"""
    xa, xb = T_[i], T_[i + 1]; b = None
    for h in (.125, .25, .5, 1., 1.5, 2., 3., 5., xb / 16, xb / 8, xb / 4, xb / 2):
        if h < xb - xa: continue
        lo = max(xb - h, 0.); hi = lo + h if lo == 0. else xb; I0 = max(bisect_right(T_, lo) - 1, 0); I1 = min(bisect_right(T_, hi), len(wl))
        if lo == 0. and hi < xb: continue
        ma, mb = arb(min(m[a][I0:I1])), arb(min(m[a + 1][I0:I1])); h = arb(h) * (1 - F(1, 10 ** 12)); v = (n[a] ** 2 / (h * ma) + 2 * n[a] * n[a + 1] / (ma * mb).sqrt()).upper()
        b = v if b is None or v < fin(b) else b
    return b.sqrt().upper()
M = len(wl); UU = [[U(a, i) for i in range(M)] for a in range(4)]
def look(a, lo, hi):
    I0 = max(bisect_right(T_, lo) - 1, 0); I1 = min(bisect_right(T_, hi), M); r = UU[a][I0]
    for v in UU[a][I0 + 1:I1]: r = r.max(v)
    return r
def hp(s, e):                                       # s^(e/2), monotone, at both ends
    lo, hi = s.lower().sqrt() ** abs(e), s.upper().sqrt() ** abs(e); return (hi if e >= 0 else 1 / lo).upper()
tot = {}
def rec(nm, v, x): 
    v = fin(v.upper())
    if nm not in tot or v > tot[nm][0]: tot[nm] = (v, x)
Smax = [None]
def terms(sg, u, z, x, S):
    """sg ball of sigma on the cell, u = [.., U1, U2, U3], z = upper bound of Z (z^(3-3b/4) used)"""
    k = lambda j, e: K[j] * hp(sg, e - (j + 1)); zz = z.sqrt().sqrt().upper() if z < 1 else arb(1); u1, u2, u3 = u[1:]
    e = {b: 4 - b for b in range(5)}; Zb = {b: zz ** (12 - 3 * b) for b in range(1, 5)}       # omega^(1/2)/(w sg^b Z^(2+3b/2))^(1/2) = sg^(2-b/2) Z^(3-3b/4)
    p = lambda b: hp(sg, 4 - b)
    # group 1: |k3||u1|u1 + (6 k2 u1 + 8 k1 u2 + 2 u2^2) u2 + (6 k1 u1 + 8 k0 u2 + 6 u1 u2) u3 + (2 k0 u1 + u1^2) v   (absolute values of all terms, no cancellation used)
    rec('g1b1', k(3, 3) * u1 * Zb[1] * n[1], x); rec('g1b2', (6 * k(2, 2) * u1 + 8 * k(1, 2) * u2 + 2 * u2 * u2 * p(2)) * Zb[2] * n[2], x)
    rec('g1b3', (6 * k(1, 1) * u1 + 8 * k(0, 1) * u2 + 6 * u1 * u2 * p(3)) * Zb[3] * n[3], x); rec('g1b4', (2 * k(0, 0) * u1 + u1 * u1) * n[4], x)
    # group 3: 6 X'' u3 + 4 X''' u2 + X'''' u1, X' = 2 k1 u2 + u2^2; the u5 part separately
    rec('g3b2', (8 * k(3, 2) * u2 + 2 * k(4, 2) * u1) * Zb[2] * n[2], x)
    rec('g3b3', (12 * k(2, 1) * u2 + 12 * k(1, 1) * u3 + 12 * u2 * u3 * p(3) + 16 * k(2, 1) * u2 + 8 * u3 * u2 * p(3) + 6 * k(3, 1) * u1) * Zb[3] * n[3], x)
    rec('g3b4', (8 * k(1, 0) * u2 + 8 * u2 * u2 + 6 * k(2, 0) * u1 + 6 * u1 * u3) * n[4], x)
    # u5: omega v (2 k1 u1 + 2 u1 u2) u5, |omega^(1/2) v| = N4 and M5^2 = int w sg^3 Z^6 u5^2: factor sg^(1/2) Z
    rec('u5', (2 * k(1, 1) * u1 + 2 * u1 * u2 * hp(sg, 1)) * z, x)
    # v^2: |4 X' - 1/2 (W X)'/W| <= (9/2)|X'| + 1/2 |W'/W| |X|, |W'/W| <= .7 + 4*(1/8)*... <= 2.9 sg^(-1/2) (C1(2): om'/om at Z = 1)
    X1 = 2 * k(1, 0) * u2 + u2 * u2; rec('X1', X1, x); rec('v2', F(9, 2) * X1 + F(29, 20) * hp(sg, -1) * Smax[0], x)
    rec('m', u1, x); rec('kN', k(0, 0) * u1 + u1 * u1 / 3, x); rec('Rp', 2 * k(1, 0) * u2 + u2 * u2, x)
# S and X = R + S:  int_0^{1.02 l} u2^2 <= 141 n2^2;  zone: |u2(x)| <= |u2(y)| + 2 k2* dl
Lg = [444 * 1.02 ** j for j in range(341)]; Lg[-1] = max(Lg[-1], 371000.); dls = []
for a, b in zip(Lg, Lg[1:]):
    l = ball(a, b); u0, u1 = look(0, a, b), look(1, a, b); u1w = look(1, a * .998, b * 1.002); dls.append(((u0 + arb('3.5e-14')) / (19 / l - u1w)).upper())
W1 = fmax(19 * d / arb(a) for a, d in zip(Lg, dls))
S0 = 141 * n[2] ** 2; zS = fmax((8 * (K[2] * hp(sig(arb(a) * F(98, 1000)), -3) * d) ** 2 * F(88, 100) * arb(b) for a, b, d in zip(Lg, Lg[1:], dls))).upper()
S = (3 * S0 + zS).upper(); zw = (zS * wmin(452.8, 452.8)).upper()                               # w <= w(1.02*444) in the zone
nu2 = (3 * n[2] ** 2 + zw).sqrt().upper(); X = (2 * 62 * nu2 + S).upper(); Smax[0] = X
for i in range(M):
    if T_[i] > 1.02 * 371000: break
    terms(sig(ball(T_[i], T_[i + 1])), [None] + [UU[a][i] for a in (1, 2, 3)], arb(1), T_[i], S)
core = dict(tot); tot.clear(); NR = 88; rel = arb(0)
Zf = lambda z: (1 - z) ** 3 * (1 + 3 * z + 6 * z * z)
for (a, b), dl in zip(zip(Lg, Lg[1:]), dls):
    rel = rel.max(dl / arb(a))
    for q in range(NR):
        r0, r1 = 1.02 + .88 * q / NR, 1.02 + .88 * (q + 1) / NR; ylo, yhi = (2 - r1) * a * (1 - 1e-12), (2 - r0) * b * (1 + 1e-12); s_ = sig(arb(ylo) - F(2, 1000) * arb(b))
        u = [None] + [look(c, ylo, yhi) + 2 * K[c] * hp(s_, -(c + 1)) * dl for c in (1, 2, 3)]
        terms(sig(ball(r0 * a * (1 - 1e-12), r1 * b * (1 + 1e-12))), u, Zf(arb(max(q - 1e-9, 0)) / NR).upper(), (a, r0), S)
zone = dict(tot)
g1 = lambda t: sum((t[k][0] for k in ('g1b1', 'g1b2', 'g1b3', 'g1b4')), arb(0)); g3 = lambda t: sum((t[k][0] for k in ('g3b2', 'g3b3', 'g3b4')), arb(0))
G1, G3 = g1(core).max(g1(zone)) + F(7, 2) * S, g3(core).max(g3(zone)); mx = lambda k: core[k][0].max(zone[k][0])
# K' = 10
xg = arb('1.9') * N0; dc = 10 * xg; brk = (dc * F(19, 10) * 371000 + X).upper(); forc = (F(175, 100) * S0 + arb('1e-4') * S).upper()
kapm = fmin(19 / arb(b) - look(1, a, b) for a, b in zip(Lg, Lg[1:]))
ksl = [fmax((2 * look(c, a * .0999, b) * arb(b) ** c for a, b in zip(Lg, Lg[1:]))) for c in (1, 2, 3)]   # change of 2 ks_m l^(m+1) from k to theta' = k + u'
out = dict(cert='C4(3)', kslack=[up(v, 4) for v in ksl], set='final' if fnl else 'bootstrap', scale=str(Q) if '--scale' in A else None, N0=up(N0, 5), N4=up(N4, 5), chain=[up(v, 6) for v in n], r=[str(r1), str(r2), str(r3)], slack_sup_u1_l_over_19=up(max((look(1, a * .998, b * 1.002) * arb(b) / 19 for a, b in zip(Lg, Lg[1:])), key=float), 4),
  G1=up(G1, 5), G3=up(G3, 5), v2=up(mx('v2') + dc * 8, 5), u5=up(mx('u5'), 5), bracket=up(brk, 5), S=up(S, 5), S_core=up(S0, 5), X=up(X, 5), forcing_over_N0=up(forc, 5), sup_u1=up(mx('m'), 5), kN=up(mx('kN'), 5), Xp=up(mx('Rp'), 5), rel_l=up(rel, 5), mu_plus_de_max=up(look(0, 0, 3.8e5), 5),
  where={k: [str(core[k][1]), str(zone[k][1]), up(core[k][0], 3), up(zone[k][0], 3)] for k in core}, cells=[M, len(dls) * NR])
need = dict(G1='1e-10', G3='1e-9', v2='1e-3', u5='1e-3', bracket='1e-4', forcing_over_N0='3.4e-15', rel_l='2e-3'); out['need'] = need; out['ok'] = {k: bool(arb(out[k]) <= arb(v)) for k, v in need.items()}; out['all'] = all(out['ok'].values())
json.dump(out, open(A[0], 'w'), indent=0); print(json.dumps(out, indent=0))
