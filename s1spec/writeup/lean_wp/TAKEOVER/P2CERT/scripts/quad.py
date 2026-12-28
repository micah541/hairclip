"""Weighted integrals of exact element polynomials over whole time pieces.
w = e^{-phi}, phi' piecewise linear (nodes ND, values PH), phi' = 5/(2x) for x >= 16; sigma = 1 + x^2/64.
Moments M_j = int_{-1}^{1} W(x(s)) s^j ds of a weight W on an element, x = x_l + h (1+s)/2 (x_l, h balls for the time piece).
W is written as a Taylor polynomial in the local variable; the last coefficient is an interval valid pointwise (Lagrange form), all others are constants."""
from common import *
from math import comb
ND = [fmpq(v) for v in (0, 2, 4, 6, 8, 10, 13, 16)]
PH = [fmpq(0), fmpq(9, 20), fmpq(1, 2), fmpq(7, 10), fmpq(3, 5), fmpq(13, 20), fmpq(3, 5), fmpq(5, 32)]
LN = [arb(0)]
for _j in range(7): LN.append(LN[-1] + arb((PH[_j] + PH[_j + 1]) / 2 * (ND[_j + 1] - ND[_j])))
SL = [(PH[j + 1] - PH[j]) / (ND[j + 1] - ND[j]) for j in range(7)]
def phi(X, j):
    if j == 7: return (X / 16).log() * F(5, 2) + LN[7]
    y = X - arb(ND[j]); return y * y * arb(SL[j] / 2) + y * arb(PH[j]) + LN[j]
def dphi(X, j): return F(5, 2) / X if j == 7 else (X - arb(ND[j])) * arb(SL[j]) + arb(PH[j])
def sig(X): return X * X / 64 + 1
W0 = lambda X, j: (-phi(X, j)).exp()
WEIGHTS = dict(w=W0, wp2=lambda X, j: W0(X, j) * dphi(X, j) ** 2, w4=lambda X, j: W0(X, j) * sig(X) ** 4, wi=lambda X, j: phi(X, j).exp())
NT = 14
def taylor(f, m, r, j, n=NT):
    """coefficients c_0..c_{n-1} at m (constants), c_n an interval valid on |x - m| <= r"""
    ctx.cap = n + 1
    a = f(arb_series([m, 1], n + 1), j).coeffs(); b = f(arb_series([m + arb(0, 1) * r, 1], n + 1), j).coeffs()
    a = list(a) + [arb(0)] * (n + 1 - len(a)); b = list(b) + [arb(0)] * (n + 1 - len(b))
    return a[:n] + [b[n]]
def branch(lo, hi):
    """index j of the smooth piece containing [lo, hi] (floats)"""
    m = (lo + hi) / 2; return max(i for i in range(8) if float(ND[i].p) / float(ND[i].q) <= m)
def mom_piece(f, xl, h, sa, sb, j, J, neg=False):
    """int_{sa}^{sb} f(X(s)) s^k ds, k=0..J-1;   X = xl + h(1+s)/2"""
    sm, sr = (sa + sb) / 2, (sb - sa) / 2; hs = h / 2 * sr
    c = taylor(f, xl + h * (1 + sm) / 2, abs(hs).upper(), j); n = len(c) - 1
    p = []; q = arb(1)
    for v in c: p.append(v * q); q = q * hs
    rest = arb(0, p[n].rad() if hasattr(p[n], 'rad') else 0); pm = p[:n] + [arb(p[n].mid())]
    out = []; full = (sm == 0 and sr == 1)
    base_ = arb_poly([sm, sr]); L = arb_poly([1]); pp = arb_poly(pm)
    for k in range(J):
        if full:
            v = arb(0)
            for i in range(k % 2, n + 1, 2): v += pm[i] * 2 / (i + k + 1)
            v += rest * 2 / (n + k + 1)
        else:
            g = (pp * L).integral(); v = (g(arb(1)) - g(arb(-1)) + rest * 2 / (n + 1)) * sr; L = L * base_   # |s|<=1
        out.append(v)
    return out
_CT = {}
def moments(name, B, e, tb, J):
    """moments of WEIGHTS[name] on element e for time ball tb (tb=None: tip element, exact)"""
    if e < 40:
        key = (name, e)
        if key not in _CT or len(_CT[key]) < J:
            xl, xr = arb(XT[e]), arb(XT[e + 1]); h = xr - xl; f = WEIGHTS[name]
            cuts = [arb(-1)] + [2 * (arb(v) - xl) / h - 1 for v in ND if xl < arb(v) and arb(v) < xr] + [arb(1)]
            tot = [arb(0)] * J
            for a, b in zip(cuts, cuts[1:]):
                mx = float((xl + h * (2 + a + b) / 4).mid()); jj = branch(mx, mx); KK = 2
                for k in range(KK):
                    a1, b1 = a + (b - a) * k / KK, a + (b - a) * (k + 1) / KK
                    tot = [u + v for u, v in zip(tot, mom_piece(f, xl, h, a1, b1, jj, J))]
            _CT[key] = tot
        return _CT[key]
    return mom_piece(WEIGHTS[name], B.x[e](tb), B.h[e](tb), arb(-1), arb(1), 7, J)
def dot(P, M):
    """BP P (list over tc powers of polys in s) against moments -> TP"""
    out = []
    for p in P.P:
        v = arb(0)
        for c, m in zip(p.coeffs(), M): v += c * m
        out.append(v)
    return arb_poly(out)
def pieces(K, a=-1):
    """K equal time pieces of [a,1] as (ball, lo, hi)"""
    r = []; a = arb(a); L = 1 - a
    for k in range(K):
        lo, hi = a + L * F(k, K), a + L * F(k + 1, K); r.append(((lo + hi) / 2 + arb(0, 1) * (hi - lo) / 2, lo, hi))
    return r
from flint import arb_mat
_RC = {}
def rec_mat(nt, lo, hi, key):
    """matrix C: t^j -> coefficients of (tm + tr v)^j"""
    k = (nt,) + key
    if k not in _RC:
        tm, tr = (lo + hi) / 2, (hi - lo) / 2; rows = [[arb(0)] * nt for _ in range(nt)]
        for j in range(nt):
            for m in range(j + 1): rows[m][j] = tm ** (j - m) * tr ** m * comb(j, m)
        _RC[k] = arb_mat(rows)
    return _RC[k]
def bpmat(P, J=None):
    J = J or P.sdeg() + 1; rows = []
    for p in P.P: c = p.coeffs(); rows.append(c + [arb(0)] * (J - len(c)))
    return arb_mat(rows)
def loc(p, lo, hi): return p(arb_poly([(lo + hi) / 2, (hi - lo) / 2]))
def ldot(GM, mom, lo, hi, key):
    """int W G ds as polynomial in the local time v in [-1,1]; time recentred BEFORE the interval moments are used"""
    n, J = GM.nrows(), GM.ncols(); R = rec_mat(n, lo, hi, key) * GM
    return arb_poly([r[0] for r in (R * arb_mat([[m] for m in mom[:J]])).tolist()])
def lsup(p, K=4): return T.tsup_sub(p, -1, 1, K)
