"""LU_GATE: independent branch-and-bound for the cutoff (ramp) tables of Lemma U.

inner ramp (u2_K.py convention, LU Step 3-5): weight eps eta^2 Theta phi on y in [28, 56], eta = S(t), t = ln(y/28)/ln2, centres s_rho >= ln56,
  a_W = 3/10, g in [3e5, 6.4e5]; phi = exp(K_b e^{-s}) by exact Leibniz (beta = K_b e^{-s} per cell).
outer ramp (ramp_U.py convention, LU Step 8): weight chi^2 Theta phi on r in [253, 379.5] lambda_1, chi = 1 - S(t), t = ln(r/253 lambda_1)/ln1.5,
  centres rho <= 253 lambda_1 (sigma = t ln1.5 + w, w >= 0), a in [0, 0.3], g in [3e5, 6e5]; phi as a ball |phi^(l)/phi| <= x(1+3x+x^2),
  x = K_b/253; all values per unit eps_edge Theta (factor e^{-4 t ln1.5}).
Quantities per cell: RT_k = Theta^(k)/Theta (W exact via P_k(p,q), D via theta), RP_k = (Theta phi)^(k)/(Theta phi),
  rem_m = sum_{l=1..m} C(m,l) (c^2)^(l) RP_{m-l} (c = eta or chi), L = -4 + RP_1, rho^ = ((c^2)'' + 2 L (c^2)')/2, ceta = L c c' + c'^2 + c c''.
Branch and bound: max-heap of cells, split the widest (scaled) finite dimension; the result is the max of arb upper endpoints over a cover
(certified); a midpoint evaluation gives the lower bound used only to stop."""
import math, heapq
from flint import arb, fmpq, ctx
from common import Q, A, padd, pmul, pdiff, pcentred, peval, upf, hull, ipow
import g_weight as GW

LN2 = None
P_W = None
def init():
    global LN2, LN15, LN28, LN56, LN253, P_W, C15, E2P, EP, C2P, CP
    ctx.prec = 128
    LN2 = arb(2).log(); LN15 = (arb(3) / 2).log(); LN28 = arb(28).log(); LN56 = arb(56).log(); LN253 = arb(253).log(); C15 = LN15
    P, _ = GW.polys(4, 4); P_W = P
    S = {(3,): Q(10), (4,): Q(-15), (5,): Q(6)}                              # S(t) = 10t^3 - 15t^4 + 6t^5
    S2 = pmul(S, S); chi = padd({(0,): Q(1)}, {e: -c for e, c in S.items()}); chi2 = pmul(chi, chi)
    def ders(p, n):
        out = [p]
        for _ in range(n): out.append(pdiff(out[-1], 0))
        return out
    E2P = ders(S2, 4); EP = ders(S, 3); C2P = ders(chi2, 4); CP = ders(chi, 3)

def pq_sig(sig, a):
    e1 = (4 * (sig + a)).exp(); e2 = (8 * sig - 4 * C15).exp()
    e3 = (-8 * sig + 4 * C15).exp(); e4 = (-4 * (sig - C15 - a)).exp()
    return 1 / (1 + e1 + e2), 1 / (1 + e3 + e4)

def pq_range(slo, shi, a):
    """sigma in [slo, shi] (arb points or None for -inf / +inf), a a ball: p decreasing in sigma and a, q increasing in sigma, decreasing in a"""
    alo, ahi = arb(a.lower()), arb(a.upper())
    p_lo = pq_sig(shi, ahi)[0].lower() if shi is not None else arb(0)
    p_hi = pq_sig(slo, alo)[0].upper() if slo is not None else arb(1)
    q_lo = pq_sig(slo, ahi)[1].lower() if slo is not None else arb(0)
    q_hi = pq_sig(shi, alo)[1].upper() if shi is not None else arb(1)
    if p_hi > 1: p_hi = arb(1)
    if q_hi > 1: q_hi = arb(1)
    if p_lo < 0: p_lo = arb(0)
    if q_lo < 0: q_lo = arb(0)
    return hull(p_lo, p_hi), hull(q_lo, q_hi)

def theta_range(slo, shi, glo, ghi):
    """theta = 1/(1 + e^{4s}/g): decreasing in s, increasing in g"""
    tlo = (1 / (1 + (4 * shi).exp() / glo)).lower() if shi is not None else arb(0)
    thi = (1 / (1 + (4 * slo).exp() / ghi)).upper()
    return hull(tlo, thi)

def RT_of(p, q, th):
    R = {k: pcentred(P_W[k], [p, q]) for k in (1, 2, 3)}
    return {0: arb(1), 1: R[1] - 4 * th, 2: R[2] + th * (16 - 8 * R[1]), 3: R[3] + th * (-12 * R[2] + 48 * R[1] - 64)}, R[1]

def tpoly(P, t, lnb, l):
    return pcentred(P, [t]) / ipow(lnb, l)

# ------------------------------------------------------------------ inner ramp
def inner_geom(box, KB, point=False):
    (t0, t1), (w0, w1), a, (g0, g1) = box
    if point:
        tm = (t0 + t1) / 2; t = A(tm); slo = shi = LN28 + t * LN2
        if w1 is None: wl = A(w0); sg_hi = (t - 1) * LN2 - wl; sg_lo = None
        else: wm = A((w0 + w1) / 2); sg_lo = sg_hi = (t - 1) * LN2 - wm
        gl = gh = A((g0 + g1) / 2)
    else:
        t = A(t0).union(A(t1)); slo = LN28 + A(t0) * LN2; shi = LN28 + A(t1) * LN2
        sg_hi = (A(t1) - 1) * LN2 - A(w0)
        sg_lo = None if w1 is None else (A(t0) - 1) * LN2 - A(w1)
        gl, gh = A(g0), A(g1)
    p, q = pq_range(sg_lo, sg_hi, a)
    th = theta_range(slo, shi, gl, gh)
    RT, W1 = RT_of(p, q, th)
    be = (KB / 28) * (-t * LN2).exp()
    f1, f2, f3 = -be, be + be * be, -(be + 3 * be * be + be * be * be)
    RP = {0: arb(1), 1: RT[1] + f1, 2: RT[2] + 2 * RT[1] * f1 + f2, 3: RT[3] + 3 * RT[2] * f1 + 3 * RT[1] * f2 + f3}
    E2 = [tpoly(E2P[l], t, LN2, l) for l in range(4)]
    rem = {m: sum((math.comb(m, l) * E2[l] * RP[m - l] for l in range(1, m + 1)), arb(0)) for m in (1, 2, 3)}
    Lp = -4 + RP[1]
    rho = (E2[2] + 2 * Lp * E2[1]) / 2
    et = [tpoly(EP[l], t, LN2, l) for l in range(3)]
    ceta = Lp * et[0] * et[1] + et[1] * et[1] + et[0] * et[2]
    return dict(rem=rem, rho=rho, ceta=ceta, L=Lp, RP=RP, W1=W1, dec=arb(1))

def inner_boxes(A_W, glo, ghi):
    ts = [(Q(i, 16), Q(i + 1, 16)) for i in range(16)]
    ws = [(Q(0), Q(1, 4)), (Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1)), (Q(1), Q(2)), (Q(2), Q(4)), (Q(4), Q(8)), (Q(8), Q(16)), (Q(16), None)]
    return [(tt, ww, A_W, (glo, ghi)) for tt in ts for ww in ws]

# ------------------------------------------------------------------ outer ramp
def outer_geom(box, KB, point=False):
    (t0, t1), (w0, w1), (a0, a1), (g0, g1) = box
    if point:
        t = A((t0 + t1) / 2); slo = LN253 + t * LN15
        a = A((a0 + a1) / 2)
        if w1 is None: sg_lo = t * LN15 + A(w0); sg_hi = None
        else: sg_lo = sg_hi = t * LN15 + A((w0 + w1) / 2)
        gh = A((g0 + g1) / 2)
    else:
        t = A(t0).union(A(t1)); slo = LN253 + A(t0) * LN15
        a = A(a0).union(A(a1))
        sg_lo = A(t0) * LN15 + A(w0); sg_hi = None if w1 is None else A(t1) * LN15 + A(w1)
        gh = A(g1)
    p, q = pq_range(sg_lo, sg_hi, a)
    th = hull(0, (1 / (1 + (4 * slo).exp() / gh)).upper())
    RT, W1 = RT_of(p, q, th)
    x = KB / 253; kphi = x * (1 + 3 * x + x * x)
    RP = {0: arb(1)}
    for i in (1, 2, 3):
        rad = sum((math.comb(i, l) * abs(RT[i - l]) for l in range(1, i + 1)), arb(0)) * kphi
        RP[i] = RT[i] + hull(-rad.upper(), rad.upper())
    E = [tpoly(C2P[l], t, LN15, l) for l in range(4)]
    rem = {m: sum((math.comb(m, l) * E[l] * RP[m - l] for l in range(1, m + 1)), arb(0)) for m in (1, 2, 3)}
    L = -4 + RP[1]
    rho = (E[2] + 2 * L * E[1]) / 2
    X = [tpoly(CP[l], t, LN15, l) for l in range(3)]
    cxi = L * X[0] * X[1] + X[1] * X[1] + X[0] * X[2]
    dec = (-4 * LN15 * t).exp()
    return dict(rem=rem, rho=rho, ceta=cxi, L=L, RP=RP, W1=W1, dec=dec)

def outer_boxes(glo, ghi):
    ts = [(Q(i, 16), Q(i + 1, 16)) for i in range(16)]
    ws = [(Q(0), Q(1, 4)), (Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1)), (Q(1), Q(2)), (Q(2), Q(4)), (Q(4), Q(8)), (Q(8), Q(16)), (Q(16), None)]
    return [(tt, ww, (Q(0), Q(3, 10) + Q(1, 10**15)), (glo, ghi)) for tt in ts for ww in ws]

# ------------------------------------------------------------------ targets and branch and bound
def target(geom, KB, coef=None, Y=None, which='K'):
    def f(box, point=False):
        G = geom(box, KB, point)
        if which == 'K':
            tot = arb(0)
            for m, c in (coef or {}).items(): tot += c * abs(G['rem'][m])
            if Y is not None: tot += Y * abs(G['rho'])
            return G['dec'] * tot
        if which == 'ceta': return G['dec'] * abs(G['ceta'])
        if which == 'L': return abs(G['L'])
        raise ValueError(which)
    return f

SCALE = (1.0, 1.0, 1.0, 1e-5)
def width(box):
    out = []
    for k, d in enumerate(box):
        if isinstance(d, arb): out.append(-1.0); continue
        lo, hi = d
        if hi is None or lo == hi: out.append(-1.0); continue
        out.append(float(hi - lo) * SCALE[k])
    return out

def split_w(box):
    w = width(box); k = max(range(len(box)), key=lambda i: w[i])
    if w[k] <= 0: return None
    lo, hi = box[k]; m = (lo + hi) / 2
    b1 = list(box); b2 = list(box); b1[k] = (lo, m); b2[k] = (m, hi); return tuple(b1), tuple(b2)

def bb_sup(f, boxes, stop_at=None, tol=1e-3, maxeval=200000, smart=True):
    """returns (ub, lb, nev): ub = max of arb upper endpoints over a cover; stops when ub <= stop_at (if given) or ub <= lb (1 + tol).
    smart: split the dimension whose collapse to its midpoint lowers the enclosure most (only chooses the split; every bound is an enclosure)"""
    heap = []; lb = 0.0; nev = 0; cnt = 0
    def U(b):
        v = abs(f(b)).upper(); u = float(v)
        if u != u: return math.inf
        return u if arb(u) >= v else math.nextafter(u, math.inf)
    def split(b):
        nonlocal nev
        if not smart: return split_w(b)
        best = None
        for k, d in enumerate(b):
            if isinstance(d, arb): continue
            lo, hi = d
            if hi is None or lo == hi: continue
            m = (lo + hi) / 2; c = list(b); c[k] = (m, m); u = U(tuple(c)); nev += 1
            if best is None or u < best[0]: best = (u, k)
        if best is None: return None
        k = best[1]; lo, hi = b[k]; m = (lo + hi) / 2
        b1 = list(b); b2 = list(b); b1[k] = (lo, m); b2[k] = (m, hi); return tuple(b1), tuple(b2)
    def Lw(b):
        v = abs(f(b, True)).lower(); x = float(v); return x if x == x else 0.0
    for b in boxes:
        u = U(b); nev += 1; lb = max(lb, Lw(b)); cnt += 1; heapq.heappush(heap, (-u, cnt, b))
    done = 0.0
    while heap:
        u = -heap[0][0]; top = max(u, done)
        if (stop_at is not None and top <= stop_at) or top <= lb * (1 + tol) or nev >= maxeval:
            return top, lb, nev
        _, _, b = heapq.heappop(heap)
        ch = split(b)
        if ch is None: done = max(done, u); continue
        for c in ch:
            uc = U(c); nev += 1; lb = max(lb, Lw(c)); cnt += 1; heapq.heappush(heap, (-uc, cnt, c))
    return done, lb, nev

# ------------------------------------------------------------------ coefficient arrays from the tables (shared with g_ghat's At)
def coef_arrays(T, Ab):
    C = {}
    for j in (0, 1, 2):
        n = j + 2; C[j] = {k: {} for k in range(j + 2)}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n): continue
            for k in range(j + 2):
                w = Q(0)
                if a == k: w += Q(1) if a == b else Q(1, 2)
                elif b == k: w += Q(1, 2)
                if w == 0: continue
                for (m, i, r), co in mons.items():
                    if m == 0: continue
                    C[j][k][m] = C[j][k].get(m, arb(0)) + A(w * co) * Ab[(i, r)]
    return C

def coef_Z(T, At):
    Kz = {}
    for j in (0, 1, 2):
        n = j + 2; Kz[j] = {}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n): continue
            for (m, i, r), co in mons.items():
                if m == 0: continue
                for X, v in At[(i, r)].items():
                    if not X: continue
                    key = tuple(sorted([a, b] + list(X))); Kz[j].setdefault(key, {})
                    Kz[j][key][m] = Kz[j][key].get(m, arb(0)) + A(co) * v
    return Kz

def fold(K, KZV, SUPL):
    """fold cutoff x jet classes with the box sups of the low indices (smallest sup first), pairs into columns; returns K_aug, cubic, folded"""
    Ka = {j: {k: arb(v) for k, v in d.items()} for j, d in K.items()}; cubic = {}; folded = []
    for j in (0, 1, 2):
        for key in sorted(KZV[j]):
            v = KZV[j][key]; idx = list(key); w = arb(v)
            while len(idx) > 2 and any(x < 2 for x in idx):
                x = min([x for x in idx if x < 2], key=lambda x: float(SUPL[x].mid())); idx.remove(x); w = w * SUPL[x]
            if len(idx) > 2:
                cubic[(j, tuple(sorted(idx)))] = cubic.get((j, tuple(sorted(idx))), arb(0)) + w; continue
            a_, b_ = sorted(idx); folded.append((j, key, (a_, b_), w))
            for kk, ww in (((a_, w),) if a_ == b_ else ((a_, w / 2), (b_, w / 2))):
                Ka[j][kk] = Ka[j].get(kk, arb(0)) + ww
    return Ka, cubic, folded
