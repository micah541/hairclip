"""[cert] pointwise and L2 bounds of u = theta - theta~ at tau_f from N0 = 1.1e-12, N4 = 1.5e-6 (CERTS C6(pos)); same table and same lemma as c4.py (cell Sobolev, ratio lemma).
U(a, lo, hi): bound of |u^(a)| on [lo, hi] (inside [0, 1.02 l]), a = 0..3;  n[a]: |u^(a)|_om;  delta(x) = N0 (int_0^x 1/w)^(1/2)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
from bisect import bisect_right
N0, N4 = F(11, 10 ** 13), F(15, 10 ** 7); s1, s2, s3 = arb('1.81'), arb('2.47'), arb('3.2')
def best_r(f):
    r = min((abs(float(f(arb(j) / 64)[0] - f(arb(j) / 64)[1])), j) for j in range(16, 64 * 80))[1]; a, b = f(arb(r) / 64); return a.max(b)
n3 = best_r(lambda r: (N4 / r, (r + s3) * (r + s2 + s3) * (r + s1 + s2 + s3) * N0)); n2 = best_r(lambda r: (n3 / r, (r + s2) * (r + s1 + s2) * N0)); n1 = best_r(lambda r: (n2 / r, (r + s1) * N0))
n_lean = [F(11, 10 ** 13), F(414564, 10 ** 16), F(148725, 10 ** 14), F(496702, 10 ** 13), F(15, 10 ** 7)]
assert bool(n1 < n_lean[1]) and bool(n2 < n_lean[2]) and bool(n3 < n_lean[3])
n = n_lean
TT = [i / 16 for i in range(16 * 60 + 1)]
while TT[-1] * 1.01 < 377000.: TT.append(TT[-1] * 1.01)
TT.append(377000.)                                                                       # = XB: all cells lie in [0, XB]
def jw(b): return 7 if b > 16 else max(i for i in range(8) if float(ND[i].p) < b or i == 0)
def wat(b): return (-phi(arb(b), jw(b))).exp()
wl = [wat(b).lower() for b in TT[1:]]
m = [[float((wl[i] * sig(arb(TT[i])) ** a).lower()) * (1 - 1e-15) for i in range(len(wl))] for a in range(5)]
def _U(a, i):
    xa, xb = TT[i], TT[i + 1]; b = None
    for h in (.125, .25, .5, 1., 1.5, 2., 3., 5., xb / 16, xb / 8, xb / 4, xb / 2):
        if h < xb - xa: continue
        lo = max(xb - h, 0.); hi = lo + h if lo == 0. else xb; I0 = max(bisect_right(TT, lo) - 1, 0); I1 = min(bisect_right(TT, hi), len(wl))
        if lo == 0. and hi < xb: continue
        ma, mb = arb(min(m[a][I0:I1])), arb(min(m[a + 1][I0:I1])); h = arb(h) * (1 - F(1, 10 ** 12)); v = (n[a] ** 2 / (h * ma) + 2 * n[a] * n[a + 1] / (ma * mb).sqrt()).upper()
        b = v if b is None or v < fin(b) else b
    return b.sqrt().upper()
UU = [[_U(a, i) for i in range(len(wl))] for a in range(4)]
def U(a, lo, hi):
    I0 = max(bisect_right(TT, lo) - 1, 0); I1 = min(bisect_right(TT, hi), len(wl)); r = UU[a][I0]
    for v in UU[a][I0 + 1:I1]: r = r.max(v)
    return r
_c = [arb(0)]
for _i in range(16 * 256): _c.append((_c[-1] + 1 / wat((_i + 1) / 256) / 256).upper())       # 1/w increasing: upper Riemann sums on [0, 16]
_w16 = 1 / wat(16.)
def delta(x):
    """upper bound at a float x >= 0 (increasing in x)"""
    if x <= 16: I = _c[min(int(x * 256) + 1, 16 * 256)]
    else: X = arb(x); I = _c[-1] + _w16 * F(2, 7) * 16 * ((X / 16).sqrt() ** 7 - 1)
    return (N0 * I.sqrt()).upper()
def wmin_om(a, lo, hi):
    """lower bound of w sg^a on [lo, hi]"""
    I0 = max(bisect_right(TT, lo) - 1, 0); I1 = min(bisect_right(TT, hi), len(wl)); return arb(min(m[a][I0:I1]))
