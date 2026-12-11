"""LU_GATE: independent certified weight constants of Theta = W(sigma) D(s) (rows V21-V23 and the Gamma(Theta phi) inputs).

W = 1/(e^{-mu(sigma+a)} + 1 + e^{nu(sigma - ln1.5 - a)}), (mu, nu) = (4, 4), a in [0, 3/10]; D = 1 + g e^{-4s}, theta = g e^{-4s}/D.
Own derivation (checked here, not imported): with p = A/S, q = B/S, W^(k)/W = P_k(p, q), P_1 = mu p - nu q,
  p' = -p (mu (1-p) + nu q), q' = q (nu (1-q) + mu p), P_{k+1} = P_k' + P_k P_1  (exact fmpq polynomials);
  D^(j)/D = (-4)^j theta (j >= 1), so Theta^(m)/Theta = P_m + theta sum_{k<m} C(m,k) (-4)^{m-k} P_k  (affine in theta);
  L := (ln eps Theta)' = -4 + P_1 - 4 theta;  L^2 + L' = (P_1 - 4)^2 + P_1' + theta (16 - 8 (P_1 - 4))  (theta' = -4 theta (1 - theta): theta^2 cancels).
Geometry: s >= ln 28, s_rho >= ln yL (yL = 56)  =>  theta in [0, theta_max(sigma)], theta_max = g/(max(28, yL e^sigma)^4 + g), any g with
  g/(28^4 + g) <= 3/5 (bounds monotone in theta_max).  Cells: sigma x a, (p, q) from the monotone corner values (p decreasing in sigma and a,
  q increasing in sigma, decreasing in a), polynomial values by centred form; tails |sigma| >= 16 by monotonicity."""
import math
from flint import arb, fmpq, ctx
from common import Q, A, padd, pscale, pmul, pdiff, pcentred, peval, upf, hull

def polys(mu, nu, kmax=3):
    p1 = {(1, 0): Q(mu), (0, 1): Q(-nu)}
    dp = padd({(1, 0): Q(-mu)}, {(2, 0): Q(mu)}, {(1, 1): Q(-nu)})         # -p (mu (1-p) + nu q)
    dq = padd({(0, 1): Q(nu)}, {(0, 2): Q(-nu)}, {(1, 1): Q(mu)})          #  q (nu (1-q) + mu p)
    def d(P): return padd(pmul(pdiff(P, 0), dp), pmul(pdiff(P, 1), dq))
    P = {1: p1}
    for k in range(1, kmax): P[k + 1] = padd(d(P[k]), pmul(P[k], p1))
    return P, d(p1)

def pq_corner(sig, a, c, mu=4, nu=4):
    e1 = (mu * (sig + a)).exp(); e2 = ((mu + nu) * sig + (mu - nu) * a - nu * c).exp()
    e3 = (-(mu + nu) * sig - (mu - nu) * a + nu * c).exp(); e4 = (-nu * (sig - c - a)).exp()
    return 1 / (1 + e1 + e2), 1 / (1 + e3 + e4)

def certify(g_q=None, yL=56, alo=Q(0), ahi=Q(3, 10), SL=-16, SR=16, h=Q(1, 20), na=6, depth=12, tol=1e-12, mu=4, nu=4):
    ctx.prec = 160
    if g_q is None: g_q = Q(3, 5) * 28**4 / (1 - Q(3, 5))                # theta(28) = 3/5
    g = A(g_q); c = (arb(3) / 2).log()
    P, P1p = polys(mu, nu)
    lim = dict(G1=arb(max(mu, nu)), G2=arb(max(mu, nu)**2), G3=arb(max(mu, nu)**3), kap=arb(max(nu + 4, abs(mu - 4))), kap2=arb(max(nu + 4, abs(mu - 4))**2))
    names = list(lim)
    def quant(p, q, thmax):
        w = {0: arb(1)}
        for k in (1, 2, 3): w[k] = pcentred(P[k], [p, q])
        P1p_ = pcentred(P1p, [p, q]); out = {k: arb(0) for k in names}
        for th in (arb(0), thmax):
            G = []
            for m in (1, 2, 3):
                cth = arb(0)
                for k in range(m): cth += math.comb(m, k) * w[k] * arb(-4)**(m - k)
                G.append(w[m] + th * cth)
            c0 = w[1] - 4; L = c0 - 4 * th; K2 = c0 * c0 + P1p_ + th * (16 - 8 * c0)
            for k, x in (('G1', abs(G[0]).upper()), ('G2', abs(G[1]).upper()), ('G3', abs(G[2]).upper()), ('kap', abs(L).upper()),
                         ('kap2', max(arb(0), K2.upper()))):
                if x > out[k]: out[k] = x
        return out
    def thmax_at(sig_lo):
        y = arb(yL) * arb(sig_lo).exp(); ylow = arb(28) if y.lower() < 28 else arb(y.lower())
        return arb((g / (ylow**4 + g)).upper())
    best = {k: arb(0) for k in names}; nleaf = 0; unresolved = 0
    def upd(v):
        for k in names:
            if v[k] > best[k]: best[k] = v[k]
    aL, aH = A(alo), A(ahi)
    # inner tail sigma <= SL
    pL, _ = pq_corner(arb(SL), aH, c); _, qL = pq_corner(arb(SL), aL, c)
    upd(quant(hull(pL.lower(), 1), hull(0, qL.upper()), arb((g / (arb(28)**4 + g)).upper())))
    # outer tail sigma >= SR
    pR, _ = pq_corner(arb(SR), aL, c); _, qR = pq_corner(arb(SR), aH, c)
    upd(quant(hull(0, pR.upper()), hull(qR.lower(), 1), thmax_at(arb(SR))))
    N = int((Q(SR) - Q(SL)) / h); da = (ahi - alo) / na
    stack = [(Q(SL) + h * i, Q(SL) + h * (i + 1), alo + da * k, alo + da * (k + 1), 0) for i in range(N) for k in range(na)]
    while stack:
        s0, s1, a0, a1, dep = stack.pop()
        S0, S1, A0, A1 = A(s0), A(s1), A(a0), A(a1)
        p_lo, _ = pq_corner(S1, A1, c); p_hi, _ = pq_corner(S0, A0, c)
        _, q_lo = pq_corner(S0, A1, c); _, q_hi = pq_corner(S1, A0, c)
        p = hull(p_lo.lower(), p_hi.upper()); q = hull(q_lo.lower(), q_hi.upper())
        v = quant(p, q, thmax_at(S0))
        over = [k for k in names if v[k] > (lim[k] * (1 + arb(tol))).upper()]
        if over and dep < depth:
            if (a1 - a0) > 4 * (s1 - s0):
                m = (a0 + a1) / 2; stack.append((s0, s1, a0, m, dep + 1)); stack.append((s0, s1, m, a1, dep + 1))
            else:
                m = (s0 + s1) / 2; stack.append((s0, m, a0, a1, dep + 1)); stack.append((m, s1, a0, a1, dep + 1))
            continue
        if over: unresolved += 1
        nleaf += 1; upd(v)
    return dict(bound=best, leaves=nleaf, unresolved=unresolved, g=g_q)

def theta_phi(b, KBq=Q(1, 1000)):
    """Leibniz/triangle transfer to Theta*phi, phi = exp(K_b e^{-s}), beta <= K_b/28 on s >= ln 28"""
    bm = A(KBq) / 28
    G = {0: arb(1), 1: b['G1'], 2: b['G2'], 3: b['G3']}
    ph = {0: arb(1), 1: bm, 2: bm + bm * bm, 3: bm + 3 * bm * bm + bm * bm * bm}
    GP = {m: sum((math.comb(m, k) * G[k] * ph[m - k] for k in range(m + 1)), arb(0)) for m in (1, 2, 3)}
    return dict(G1=GP[1], G2=GP[2], G3=GP[3], kap=b['kap'] + bm, kap2=b['kap2'] + 2 * b['kap'] * bm + bm * bm + bm, beta_max=bm)
