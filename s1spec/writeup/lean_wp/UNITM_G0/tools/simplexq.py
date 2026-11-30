"""UNITM_G0: exact-rational branch and bound for  max_{n in simplex} F(n),  F = sqrt(sum_f Q_f(n)^2)  (one form: F = Q),
Q_f(n) = g00 n0^2 + g01 n0 n1 + g11 n1^2 + g02 n0 n2 + g12 n1 n2 + g22 n2^2, all g >= 0 (so Q is increasing in each n_i).
Cell [lo0,hi0] x [lo1,hi1] (n2 = 1 - n0 - n1 <= 1 - lo0 - lo1): bound = value at the upper corner (exact rational, squared form
compared to L^2 to avoid square roots).  This is the Lean copositivity certificate shape:  sum_f Q_f(N)^2 <= L^2 (sum N)^4 for N >= 0,
decided cell by cell (proof mode when L is given: a cell is closed as soon as its bound is <= L^2; estimate mode otherwise:
closed when within rtol of the best point value).  Returns (proved, n_cells, certified_upper_of_max (sqrt rounded up), best_lower_witness)."""
from fractions import Fraction as Fr
from ivq import sqrt_up, sqrt_dn

KEYS = ('00', '01', '11', '02', '12', '22')


def _q(g, n0, n1, n2):
    return g['00'] * n0 * n0 + g['01'] * n0 * n1 + g['11'] * n1 * n1 + g['02'] * n0 * n2 + g['12'] * n1 * n2 + g['22'] * n2 * n2


def _F2(forms, n0, n1, n2):
    return sum(_q(g, n0, n1, n2) ** 2 for g in forms)


def simplex_max_q(forms, L=None, rtol=Fr(1, 10 ** 7), maxcells=400000):
    for g in forms:
        assert all(g[k] >= 0 for k in KEYS), 'negative coefficient'
    best = Fr(0)
    cells = [(Fr(0), Fr(1), Fr(0), Fr(1))]
    ncell = 0
    leaf_max = Fr(0)
    L2 = None if L is None else Fr(L) ** 2
    while cells:
        lo0, hi0, lo1, hi1 = cells.pop()
        ncell += 1
        if ncell > maxcells:
            return False, ncell, None, sqrt_dn(best)
        if lo0 + lo1 > 1:
            continue
        n2 = 1 - lo0 - lo1
        ub = _F2(forms, hi0, hi1, n2)
        for c0 in (lo0, hi0):
            for c1 in (lo1, hi1):
                if c0 + c1 <= 1:
                    v = _F2(forms, c0, c1, 1 - c0 - c1)
                    if v > best:
                        best = v
        if L2 is not None and best > L2:
            return False, ncell, None, sqrt_dn(best)
        thr = L2 if L2 is not None else best * (1 + rtol) ** 2      # proof mode (L given): accept every cell whose bound is <= L^2
        if ub <= thr:
            leaf_max = max(leaf_max, ub)
            continue
        m0, m1 = (lo0 + hi0) / 2, (lo1 + hi1) / 2
        cells += [(lo0, m0, lo1, m1), (m0, hi0, lo1, m1), (lo0, m0, m1, hi1), (m0, hi0, m1, hi1)]
    U = sqrt_up(leaf_max)
    ok = (L is None) or (leaf_max <= L2)
    return ok, ncell, U, sqrt_dn(best)


def copositive_le(g, L):
    """Exact 3x3 copositivity test (Hadeler 1983 / Cottle-Habetler-Lemke) of  P(N) = L (N0+N1+N2)^2 - Q_g(N)  on N >= 0.
    Matrix A_ii = L - g_ii, A_ij = L - g_ij/2.  Copositive iff  A_ii >= 0,  b_ij = A_ij + sqrt(A_ii A_jj) >= 0,  and
    sqrt(A00 A11 A22) + A01 sqrt(A22) + A02 sqrt(A11) + A12 sqrt(A00) + sqrt(2 b01 b02 b12) >= 0.
    Evaluated with outward rational sqrt bounds (a True answer is a proof; Lean: the same inequalities by norm_num)."""
    from ivq import Iv
    L = Fr(L)
    A = {(0, 0): L - g['00'], (1, 1): L - g['11'], (2, 2): L - g['22'], (0, 1): L - g['01'] / 2, (0, 2): L - g['02'] / 2, (1, 2): L - g['12'] / 2}
    if min(A[(0, 0)], A[(1, 1)], A[(2, 2)]) < 0:
        return False
    s = {i: Iv(A[(i, i)]).sqrt() for i in range(3)}
    b = {k: Iv(A[k]) + (s[k[0]] * s[k[1]]) for k in ((0, 1), (0, 2), (1, 2))}
    if any(v.lo < 0 for v in b.values()):
        return False
    t = (Iv(A[(0, 0)]) * A[(1, 1)] * A[(2, 2)]).sqrt() + A[(0, 1)] * s[2] + A[(0, 2)] * s[1] + A[(1, 2)] * s[0] + (2 * b[(0, 1)] * b[(0, 2)] * b[(1, 2)]).sqrt()
    return t.lo >= 0


def copositive_min_L(g, lo, hi, iters=60):
    """bisection: smallest L (to 2^-iters relative of [lo,hi]) with copositive_le(g, L) True; returns (L_proved, L_failed)."""
    lo, hi = Fr(lo), Fr(hi)
    assert copositive_le(g, hi)
    for _ in range(iters):
        m = (lo + hi) / 2
        if copositive_le(g, m):
            hi = m
        else:
            lo = m
    return hi, lo


def proved_room(forms, L, rhos=(Fr(1, 100), Fr(3, 1000), Fr(1, 1000), Fr(3, 10000), Fr(1, 10000), Fr(1, 100000), Fr(1, 10 ** 6), Fr(1, 10 ** 7), Fr(0)), maxcells=20000):
    """largest rho in the list with  max_simplex F <= L (1 - rho)  proved by cell B&B within maxcells; (rho, cells, lower witness)."""
    lw = Fr(0)
    for rho in rhos:
        ok, nc, Uq, lw_ = simplex_max_q(forms, L=Fr(L) * (1 - rho), maxcells=maxcells)
        lw = max(lw, lw_)
        if ok:
            return rho, nc, lw
    return None, None, lw
