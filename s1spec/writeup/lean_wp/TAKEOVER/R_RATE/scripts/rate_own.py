"""Independent certified check of the `rate` field of P1X.P1Data.  Derived from the Lean text only:
Level0.lean (structure Rate, mm, loc, qP), Time.lean (kj), Chain.lean (Run.rate), Step.lean (Nums).
No import of any P1X / step4 / R_P1X module.

Centre of a slab (length h):  th(sigma,x) = sum_n c_n(s) sin(n x),  c_n(s) = sum_k C_kn T_k(s),  s = 2 (sigma-s0)/h - 1.
k0 = 1+th', k1 = th'', k2 = th''';  mm = (1/pi) int_0^pi k1^2 = sum n^4 c_n^2 / 2.

`form` at (x, sigma), as a quadratic form in (y0..y3, v), with P symmetric:
  -(1-eps) v^2 + 2 (b.y) v + y^T [ dP + A^T P + P A + (loc-mu) e0 e0^T ] y,   b = P[1,:] - (k0^2/2, 0, k1, 0),
  A: y0'=y1, y2'=k0 y0, y3'=y2 (the v part of y1' is in b).
Since 1-eps > 0 its maximum over v is y^T [...] y + (b.y)^2/(1-eps); so `form` for all (y,v) is equivalent to
  S := -( dP + A^T P + P A + (loc-mu) e0 e0^T + b b^T/(1-eps) )  >= 0  (4x4).
S > 0 is certified on whole (time cell) x (x cell): S is a polynomial in the local x variable plus balls (time variation, remainders).
P: quintic Hermite in each x cell, coefficients exact from float nodal data shared by neighbours => continuous, polynomial in each cell.
x cells have end points pi*xi/H, xi integer, last one xi = H, i.e. the real pi."""
import math, numpy as np
from flint import arb, acb, arb_mat, arb_poly, ctx

EPS_DEN = 1024
def fin(x):
    if not x.is_finite(): raise ArithmeticError('non-finite ball')
    return x
def mag(x): return fin(arb(x.abs_upper()))
B01 = arb(0, 1)
def ball(r): return B01 * r            # r >= 0 arb; covers [-r, r]

class Slab:
    def __init__(self, CI, pr):
        """CI: (K+1) x M integers, value CI*2^-pr."""
        self.K = len(CI) - 1; self.M = len(CI[0])
        ctx.prec = 160
        assert all(len(r) == self.M for r in CI)
        self.C = arb_mat(self.K + 1, self.M, [arb((int(v), -pr)) for r in CI for v in r])     # rounded to 160 bits as balls
        # l1 numbers sum_n |C_kn| n^p, p = 0..4
        absC = arb_mat(self.K + 1, self.M, [abs(x) for x in self.C.entries()])
        pw = arb_mat(self.M, 5, [arb(n + 1) ** p for n in range(self.M) for p in range(5)])
        self.B = absC * pw

    def timecell(self, a, b, N, J=2):
        """s-cell [a, b] (Fractions, inside [-1,1]); fields at the centre time on x_j = 2 pi j / N, j <= N/2, and time variation bounds."""
        ctx.prec = 160; K, M = self.K, self.M
        assert -1 <= a < b <= 1
        sm = arb((a + b).numerator) / (2 * (a + b).denominator) if (a + b) != 0 else arb(0)
        dl = arb((b - a).numerator) / (2 * (b - a).denominator)
        # T_k(sm + dl u) as polynomials in u, exact recursion
        X = arb_poly([sm, dl]); T = [arb_poly([1]), X]
        for k in range(2, K + 1): T.append(2 * X * T[-1] - T[-2])
        W = arb_mat(J, K + 1, [T[k][j] if j <= k else arb(0) for j in range(J) for k in range(K + 1)])
        cj = W * self.C
        tail = [sum((abs(T[k][j]) for j in range(J, k + 1)), arb(0)) for k in range(K + 1)]
        R = [mag(sum((self.B[k, p] * tail[k] for k in range(K + 1)), arb(0))) for p in range(5)]   # sup |d^p (sum_{j>=J} c_j u^j)|
        ctx.prec = 110
        c = [[fin(+cj[j, n]) for n in range(M)] for j in range(J)]
        pw = [[arb(n + 1) ** p for n in range(M)] for p in range(10)]
        l1 = lambda v, p: mag(sum((abs(x) * y for x, y in zip(v, pw[p])), arb(0)))
        def vals(v, p):
            X = [acb(0)] * N; ph = (acb(0, 1), acb(1), acb(0, -1), acb(-1))[p % 4]             # Re(ph e^{-iy}) = d^p sin (y)
            for n in range(M): X[(n + 1) % N] += ph * (v[n] * pw[p][n])
            return [fin(z.real) for z in acb.dft(X)[:N // 2 + 1]]
        ctx.prec = 96
        self.F = {p: vals(c[0], p) for p in range(1, 9)}
        self.supF = {p: l1(c[0], p) for p in (7, 8, 9)}
        self.G = [{p: vals(c[j], p) for p in range(1, 5)} for j in range(1, J)]
        self.supG = [{p: l1(c[j], p) for p in (3, 4, 5)} for j in range(1, J)]
        self.R = R
        # mean of k1^2:  mm(u) = |v0 + sum u^j v_j + rho|^2 / 2,  v_j = (n^2 c_jn)_n,  |rho|_2 <= |rho|_1 <= R[2]
        dot = lambda x, y: sum((p * q * r for p, q, r in zip(x, y, pw[4])), arb(0))
        self.mm0 = fin(dot(c[0], c[0]) / 2)
        n0 = mag(dot(c[0], c[0]).sqrt()); nj = [mag(dot(c[j], c[j]).sqrt()) for j in range(1, J)]
        d = mag(dot(c[0], c[1])) if J > 1 else arb(0)
        for j in range(2, J): d += mag(dot(c[0], c[j]))
        tot = sum(nj, arb(0)); d = d + tot ** 2 / 2 + (n0 + tot) * R[2] + R[2] ** 2 / 2
        self.mm = fin(self.mm0 + ball(mag(d)))
        f = lambda v: np.array([float(y.mid()) for y in v])
        self.fk = 1 + f(self.F[1]); self.fw = f(self.F[2]); self.fd = [f(self.F[p]) for p in range(2, 7)]; self.fq = self.fd[1]; self.fm = float(self.mm0.mid()); self.N = N
        self.Kx = float(abs(self.fk).max())

DEFAULT = (.01, .01, .04, .03, 3., 1., .01)
LIP = .15
def riccati(S, mu, step, sl=DEFAULT):
    """float: backward Riccati solution with slack; returns node indices and P, dP/dx at nodes (P,dP symmetric)."""
    k, w, q, Kx = S.fk, S.fw, S.fq, S.Kx; H = S.N // 2; dx = math.pi / H
    rho = np.maximum(np.max([abs(f) ** (1 / (p + 1)) for p, f in enumerate([k] + S.fd)], axis=0), Kx / 4)
    wd = 1 / rho; X = LIP * dx * np.arange(H + 1)                           # width function made Lipschitz (only a choice of grid)
    wd = np.minimum.accumulate(wd - X) + X; wd = (np.minimum.accumulate(wd[::-1] - X) + X)[::-1]; rho = 1 / wd
    g = [0]
    while g[-1] < H:
        i = g[-1]; n = max(2, 2 * int(step / rho[i] / dx / 2)); n2 = max(2, 2 * int(step / rho[min(i + n, H)] / dx / 2))
        g.append(min(i + min(n, n2), H))
    E = 1 / (1 - 1 / EPS_DEN) * (1 + 1e-9)
    D = np.diag([sl[0] * Kx ** 4, sl[1] * Kx ** 2, sl[2] * Kx ** 3, sl[3] * Kx ** 3])
    m2 = S.fm / 2 - mu
    def rhs(P, i):
        kk = k[i]; b = P[1].copy(); b[0] -= kk * kk / 2; b[2] -= w[i]
        PA = np.zeros((4, 4)); PA[:, 1] = P[:, 0]; PA[:, 0] = P[:, 2] * kk; PA[:, 2] = P[:, 3]
        R = -(PA + PA.T) - E * np.outer(b, b) - D; R[0, 0] -= w[i] ** 2 / 2 + kk * q[i] + m2
        R[2, 2] -= sl[6] * w[i] ** 2
        return R
    k3 = S.fd[2]
    def rhs1(P, dP, i):                                                     # d/dx of rhs along the solution
        kk = k[i]; b = P[1].copy(); b[0] -= kk * kk / 2; b[2] -= w[i]; bp = dP[1].copy(); bp[0] -= kk * w[i]; bp[2] -= q[i]
        PA = np.zeros((4, 4)); PA[:, 1] = dP[:, 0]; PA[:, 0] = dP[:, 2] * kk + P[:, 2] * w[i]; PA[:, 2] = dP[:, 3]
        o = np.outer(b, bp); R = -(PA + PA.T) - E * (o + o.T); R[0, 0] -= 2 * w[i] * q[i] + kk * k3[i]; R[2, 2] -= 2 * sl[6] * w[i] * q[i]
        return (R + R.T) / 2
    n = len(g) - 1; Ps = np.empty((n + 1, 4, 4)); Ds = np.empty((n + 1, 4, 4)); D2 = np.empty((n + 1, 4, 4))
    P = np.zeros((4, 4)); P[0, 0] = -sl[4] * Kx ** 3; P[3, 3] = -sl[5] * Kx ** 3
    r1 = rhs(P, H); Ps[n] = P; Ds[n] = r1; D2[n] = rhs1(P, r1, H)
    for j in range(n, 0, -1):
        a, b = g[j - 1], g[j]; m = (a + b) // 2; d = (b - a) * dx
        r2 = rhs(P - d / 2 * r1, m); r3 = rhs(P - d / 2 * r2, m); r4 = rhs(P - d * r3, a)
        P = P - d / 6 * (r1 + 2 * r2 + 2 * r3 + r4); P = (P + P.T) / 2
        if not abs(P).max() < 1e7 * Kx ** 3: return None, None, None, a * dx
        r1 = rhs(P, a); r1 = (r1 + r1.T) / 2; Ps[j - 1] = P; Ds[j - 1] = r1; D2[j - 1] = rhs1(P, r1, a)
    return g, Ps, (Ds, D2), None

HALF = arb(1) / 2
FACT = [math.factorial(e) for e in range(10)]
IJ = [(i, j) for i in range(4) for j in range(i, 4)]
def certify(S, mu, g, Ps, Ds):
    """arb.  Returns (ok, info).  mu: float (exact double, the stored N.mu)."""
    Ds, D2 = Ds; ctx.prec = 64; H = S.N // 2; pi = arb.pi(); Kx = S.Kx; F, G = S.F, S.G
    E = arb(EPS_DEN) / (EPS_DEN - 1); mua = arb(mu); mmh = S.mm / 2
    # grid clauses t0, tn, mono; the cells are [pi g_c/H, pi g_{c+1}/H]
    if not (g[0] == 0 and g[-1] == H and all(b > a and (b - a) % 2 == 0 for a, b in zip(g, g[1:]))): return False, 'grid'
    if not (np.isfinite(Ps).all() and np.isfinite(Ds).all() and np.isfinite(D2).all()): return False, 'P not finite'
    # right: P(pi) on y0=y3=0;  left: -P(0) >= 0 there
    def blk(P, sg):
        a, b, c = (sg * arb(float(P[i][j])) for i, j in ((1, 1), (1, 2), (2, 2)))
        return bool((a > 0 and a * c - b * b > 0) or (a == 0 and b == 0 and c == 0))
    if not blk(Ps[-1], 1): return False, 'right'
    if not blk(Ps[0], -1): return False, 'left'
    sc = [1 / (Kx ** 2), 1 / Kx ** 4, 1 / Kx ** 3, 1 / Kx ** 3]; worst = (9e9, None); cache = {}
    for c in range(len(g) - 1):
        r = (g[c] + g[c + 1]) // 2; m = (g[c + 1] - g[c]) // 2
        if m not in cache: hh = pi * m / H; cache[m] = (hh, 1 / hh, [hh ** e / FACT[e] for e in range(8)])
        hh, ih, hp = cache[m]                                  # x = x_r + hh t, t in [-1,1]
        # Taylor polynomials of k0, k1, k2 (centre time) in t, degree 5, remainder in the constant term
        pol = []; dlt = []
        for p in (1, 2, 3):
            co = [F[p + e][r] * hp[e] for e in range(6)]; co[0] = co[0] + ball(S.supF[p + 6] * hp[6])
            if p == 1: co[0] = co[0] + 1
            pol.append(arb_poly(co))
            d = S.R[p]
            for Gj, sG in zip(G, S.supG): d = d + mag(Gj[p][r]) + hh * mag(Gj[p + 1][r]) + hp[2] * sG[p + 2]
            dlt.append(d)
        k, w, q = pol; d0, d1, d2 = dlt
        # P on the cell
        P = [[None] * 4 for _ in range(4)]; dP = [[None] * 4 for _ in range(4)]
        h2 = hh * hh; Pa, Pb, Da, Db = Ps[c], Ps[c + 1], Ds[c], Ds[c + 1]
        for i, j in IJ:
            a, b = arb(float(Pa[i][j])), arb(float(Pb[i][j])); u, v = hh * float(Da[i][j]), hh * float(Db[i][j])
            # quintic Hermite on [-1,1]: value a,b; t-derivative u,v; second t-derivative e,f
            e, f = h2 * float(D2[c][i][j]), h2 * float(D2[c + 1][i][j])
            c4 = (e + f - v + u) / 16; c2 = (v - u) / 4 - 2 * c4; c0 = (a + b) / 2 - c2 - c4
            z = (u + v - b + a) / 2; c5 = ((f - e) / 2 - 3 * z) / 8; c3 = z / 2 - 2 * c5; c1 = (b - a) / 2 - c3 - c5
            P[i][j] = P[j][i] = arb_poly([c0, c1, c2, c3, c4, c5]); dP[i][j] = arb_poly([c1 * ih, 2 * c2 * ih, 3 * c3 * ih, 4 * c4 * ih, 5 * c5 * ih])
        b = [P[1][0] - k * k * HALF, P[1][1], P[1][2] - w, P[1][3]]
        rng = lambda f: _rng(f)
        kr, wr, qr = mag(rng(k)), mag(rng(w)), mag(rng(q)); br = [mag(rng(f)) for f in b]; P2 = [mag(rng(P[2][j])) for j in range(4)]
        db = [d0 * (2 * kr + d0) / 2, arb(0), d1, arb(0)]
        Z = [[None] * 4 for _ in range(4)]; ZE = [0] * 4
        for i, j in IJ:
            s = dP[i][j] + E * (b[i] * b[j])
            # A^T P + P A:  (PA)_{i1} = P_i0, (PA)_{i0} = k P_i2, (PA)_{i2} = P_i3
            for x, y in ((i, j), (j, i)):
                if y == 1: s = s + P[x][0]
                elif y == 0: s = s + k * P[x][2]
                elif y == 2: s = s + P[x][3]
            e = E * (db[i] * br[j] + br[i] * db[j] + db[i] * db[j])
            if i == 0: e = e + P2[j] * d0 * (2 if j == 0 else 1)
            if i == j == 0:
                s = s + (w * w * HALF + k * q + (mmh - mua)); e = e + d1 * (wr + d1 / 2) + kr * d2 + qr * d0 + d0 * d2
            Z[i][j] = Z[j][i] = -(_rng(s) + ball(e))
            if i == j: ZE[i] = e.mid()
        left = [1, 0, 2, 3]
        while left:
            e = left.pop(0); p = Z[e][e]
            if not (p.is_finite() and p > 0): return False, ('pivot', e, c, r * math.pi / H, str(p), 'time part %.1e' % float(ZE[e]))
            z = float(p.lower()) * sc[(1, 0, 2, 3).index(e)]
            if z < worst[0]: worst = (z, (e, r * math.pi / H))
            for i in left:
                for j in left:
                    if j >= i: Z[i][j] = Z[j][i] = Z[i][j] - (Z[i][e] ** 2 if i == j else Z[i][e] * Z[e][j]) / p
    return True, dict(cells=len(g) - 1, worst=worst)
def _rng(f):
    co = f.coeffs()
    if not co: return arb(0)
    s = arb(0)
    for x in co[1:]: s += abs(x)
    return co[0] + B01 * s
