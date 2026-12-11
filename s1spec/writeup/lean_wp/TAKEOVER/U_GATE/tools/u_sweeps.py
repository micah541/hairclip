"""U_GATE: the sweeps of Lemma U (Def. sweeps, LU:222-229) as explicit STEP-FUNCTION MAJORANTS in the centre position Y.

Lean shape (replaces the 54 cert5-adopted Sigma_in / Sigma_E / Sigma_rs2 rows and the 38 S_X / Sigma_X rows):
  For a profile f_k(y) >= 0 on the inner ramp y in [28, 56] put G_k(Y) := sup_{y in [28,56]} f_k(y) W(ln(y/Y)),  Y >= 56.
  A centre with launch position y_c at sweep time x has W_x(y) = W(ln(y/y_c) - x) = W(ln(y/Y)) with Y = y_c e^x, so
     int_0^inf sup_y f_k W_x dx = int_{y_c}^inf G_k(Y) dY/Y .
  Meaning fields (one list per profile, shared by ALL 19 y_c values, plus one tail field):
     (SW_k)  for every grid interval [Y_i, Y_{i+1}] and every Y in it, y in [28, 56]:  f_k(y) W(ln(y/Y)) <= G_{k,i};
     (ST_k)  for Y >= Y_N, y in [28, 56]:  f_k(y) W(ln(y/Y)) <= T_k (Y_N / Y)^4.
  Closed arithmetic (Lean norm_num, exact rationals):  for y_c a grid point Y_{i0},
     Sigma_k(y_c) <= (1/c^-) [ sum_{i >= i0} G_{k,i} (r_i - 1/r_i)/2 + T_k/4 ],   r_i = Y_{i+1}/Y_i,
  using ln r <= (r - 1/r)/2 for r >= 1 (a two-line Lean lemma) and int_{Y_N}^inf (Y_N/Y)^4 dY/Y = 1/4;  S_X(y_c) = G_X(y_c) <= G_{X,i0}.
Certification of a field value: y-cells t in [i/NY, (i+1)/NY], y = 28 * 2^t; profile enclosed on the cell; W(ln(y/Y)) <= W(ln(y_hi/Y_i))
(W increasing on sigma <= l1/2, and sigma = ln(y/Y) <= 0 there).  Tail: W(sigma) <= e^{4(sigma + a_W)}.
All arithmetic arb (outward) / fmpq; the grid points are exact rationals (6 significant digits)."""
import math
from flint import arb, fmpq, ctx
from common import Q, A, upf, lof, pcentred, pmul, pdiff, ipow

ctx.prec = 128
AW = A(Q(3, 10)); LL = (arb(3) / 2).log(); KB = A(Q(1, 1000)); LN2 = arb(2).log()
S = {(3,): Q(10), (4,): Q(-15), (5,): Q(6)}
S2 = pmul(S, S); dS2 = pdiff(S2, 0)
YC_LIST = [Q(56), Q(60), Q(64), Q(70), Q(76), Q(84), Q(92), Q(100), Q(110), Q(120), Q(130), Q(140), Q(150), Q(159), Q(16867, 100),
           Q(185), Q(200), Q(220)]


def Wf(sig):
    return 1 / ((-4 * (sig + AW)).exp() + 1 + (4 * (sig - LL - AW)).exp())


def up(x):
    return arb(x.upper())


def rnd6(x):
    """a 6-significant-digit rational near a positive float"""
    e = math.floor(math.log10(x)) - 5
    m = round(x / 10 ** e)
    return Q(m) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))


def grid(delta, Ymax_log=7.0):
    """increasing rational grid on [56, 56 e^{Ymax_log}] containing every y_c of YC_LIST, log-step <= delta (roughly)"""
    pts = set(YC_LIST)
    k = 0
    while True:
        v = 56 * math.exp(k * delta)
        if k * delta > Ymax_log: break
        pts.add(rnd6(v)); k += 1
    pts = sorted(pts)
    out = [pts[0]]
    for p in pts[1:]:
        if p > out[-1] * Q(1000001, 1000000): out.append(p)      # drop near-duplicates (keep y_c's)
        elif p in YC_LIST: out[-1] = p
    for y in YC_LIST: assert y in out, y
    return out


def profiles(g, Gh22, abar, ny):
    """per y-cell enclosures of the four profiles (inn, E, X, rs) and y_hi; Lean-shaped inputs: g, Ghat_22, abar literals"""
    cells = []
    for i in range(ny):
        tlo, thi = A(Q(i, ny)), A(Q(i + 1, ny)); t = tlo.union(thi)
        s = arb(28).log() + t * LN2; y = s.exp(); y_hi = up((arb(28).log() + thi * LN2).exp())
        e2v = pcentred(S2, [t]); de2 = pcentred(dS2, [t]) / LN2           # eta^2 and d/ds eta^2
        D = 1 + g / y ** 4; ph = (KB / y).exp(); Dp = D * ph; eps = 1 / y ** 4
        br = Gh22 * D - (1 - 4 * abar) * g
        brp = arb(0) if br.upper() <= 0 else (br if br.lower() >= 0 else arb(0).union(br))
        f = dict(inn=up(abs(de2) * Dp * y / 28), E=up((28 / y) ** 3 * Dp), X=up(Dp * y / 28), rs=up(eps * brp * e2v * ph * y / 28))
        cells.append(dict(s_hi=(y_hi).log(), y_hi=y_hi, f=f))
    return cells


def majorants(cells, G):
    """G_{k,i} for every grid interval [G[i], G[i+1]] (i < len(G)-1), tail T_k at Y_N = G[-1]"""
    keys = ('inn', 'E', 'X', 'rs')
    vals = {k: [] for k in keys}
    for i in range(len(G) - 1):
        lY = A(G[i]).log(); m = {k: arb(0) for k in keys}
        for c in cells:
            w = up(Wf(c['s_hi'] - lY))
            for k in keys:
                v = c['f'][k] * w
                if v.upper() > m[k]: m[k] = up(v)
        for k in keys: vals[k].append(m[k])
    YN = A(G[-1]); T = {}
    for k in keys:
        m = arb(0)
        for c in cells:
            v = c['f'][k] * (c['y_hi'] / YN) ** 4 * (4 * AW).exp()
            if v.upper() > m: m = up(v)
        T[k] = m
    return vals, T


def sweep_values(G, vals, T, cminus_q, lit_digits=None):
    """closed (Lean) arithmetic from the field literals (exact fmpq).  vals/T given as fmpq literals."""
    out = {}
    r = [G[i + 1] / G[i] for i in range(len(G) - 1)]
    wts = [(ri - 1 / ri) / 2 for ri in r]
    for yc in YC_LIST:
        i0 = G.index(yc); d = {}
        for k in ('inn', 'E', 'X', 'rs'):
            s = sum((vals[k][i] * wts[i] for i in range(i0, len(G) - 1)), fmpq(0)) + T[k] / 4
            d[k] = s / cminus_q
        d['S_X'] = vals['X'][i0]
        out[yc] = d
    return out
