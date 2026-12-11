"""u_export_outer: the outer-ramp cutoff kernels of Lemma U Step 8 stated as FUNCTIONS (no phi ball, no theta hull).

Frozen base: s1spec/step3nl_v4c_uexport/tools/base/g_K.py (pq_range, theta_range, RT_of, tpoly, C2P, CP).  Differences to g_K.outer_geom:
  * phi = exp(K_b e^{-s}) by exact Leibniz (as g_K.inner_geom): beta = K_b e^{-s}, phi'/phi = -beta, phi''/phi = beta + beta^2,
    phi'''/phi = -(beta + 3 beta^2 + beta^3);  g_K.outer_geom used the ball |phi^(l)/phi| <= x(1+3x+x^2), x = K_b/253, for every s.
  * theta = g e^{-4s}/(1 + g e^{-4s}) as a function of (s, g)  (g_K.outer_geom: theta in hull(0, theta(ln253 + t ln1.5, g_hi))).
  * the rescaled position is a variable: s = ln 253 + t ln1.5 + v, v = ln(lambda_1/lambda(tau)) >= 0 (lambda <= lambda_1 for tau >= tau_1,
    eq. (eedge) of lemmaU_v44.tex Step 8).  The ball/hull of g_K.outer_geom covered exactly this dependence on tau; here it is a domain
    coordinate.  chi = 1 - S(t) and the eps factor eps/eps_e = e^{-4 t ln1.5} depend on t only (physical r = 253 lambda_1 1.5^t);
    sigma = s - s_rho = t ln1.5 + w, w = ln(253 lambda_1/rho) >= 0 (scale invariant).
Kernel (per unit eps_e Theta phi; s-derivatives at fixed tau, d/ds = (1/ln1.5) d/dt on chi):
  K[comps, Y](t, w, a, g, v) = e^{-4 t ln1.5} ( sum_{(m, c) in comps} c |rem_m| + Y |rho^| ),
  rem_m = sum_{l=1..m} C(m,l) (chi^2)^{(l)} RP_{m-l},  RP_k = (Theta phi)^{(k)}/(Theta phi),  Theta = W(sigma; a) D(s; g),
  rho^ = ((chi^2)'' + 2 L (chi^2)')/2,  L = -4 + RP_1;
  C_xi(t, w, a, g, v) = e^{-4 t ln1.5} |L chi chi' + chi'^2 + chi chi''|.
Domain: t in [0,1], w >= 0, a in [0, 3/10 + 1e-15], g in [3e5, 6e5], v >= 0  (contains the production point a = 3/10, g = gU = 361147).
Every value is an arb enclosure over a box (certified); the B&B result is the max of upper endpoints over a cover."""
import math
from flint import arb
from common import Q, A, hull
import g_K as GK

def outer_geom_fn(box, KB, point=False):
    (t0, t1), (w0, w1), (a0, a1), (g0, g1), (v0, v1) = box
    L15, L253 = GK.LN15, GK.LN253
    if point:
        t = A((t0 + t1) / 2); a = A((a0 + a1) / 2); gl = gh = A((g0 + g1) / 2)
        if w1 is None: sg_lo = t * L15 + A(w0); sg_hi = None
        else: sg_lo = sg_hi = t * L15 + A((w0 + w1) / 2)
        if v1 is None: slo = L253 + t * L15 + A(v0); shi = None
        else: slo = shi = L253 + t * L15 + A((v0 + v1) / 2)
    else:
        t = A(t0).union(A(t1)); a = A(a0).union(A(a1)); gl, gh = A(g0), A(g1)
        sg_lo = A(t0) * L15 + A(w0); sg_hi = None if w1 is None else A(t1) * L15 + A(w1)
        slo = L253 + A(t0) * L15 + A(v0); shi = None if v1 is None else L253 + A(t1) * L15 + A(v1)
    p, q = GK.pq_range(sg_lo, sg_hi, a)
    th = GK.theta_range(slo, shi, gl, gh)                       # theta decreasing in s, increasing in g
    RT, W1 = GK.RT_of(p, q, th)
    b_hi = (KB * (-slo).exp()).upper(); b_lo = (KB * (-shi).exp()).lower() if shi is not None else arb(0)
    if b_lo < 0: b_lo = arb(0)
    be = hull(b_lo, b_hi)                                       # beta = K_b e^{-s}, decreasing in s
    f1, f2, f3 = -be, be + be * be, -(be + 3 * be * be + be * be * be)
    RP = {0: arb(1), 1: RT[1] + f1, 2: RT[2] + 2 * RT[1] * f1 + f2, 3: RT[3] + 3 * RT[2] * f1 + 3 * RT[1] * f2 + f3}
    E = [GK.tpoly(GK.C2P[l], t, L15, l) for l in range(4)]
    rem = {m: sum((math.comb(m, l) * E[l] * RP[m - l] for l in range(1, m + 1)), arb(0)) for m in (1, 2, 3)}
    L = -4 + RP[1]
    rho = (E[2] + 2 * L * E[1]) / 2
    X = [GK.tpoly(GK.CP[l], t, L15, l) for l in range(3)]
    cxi = L * X[0] * X[1] + X[1] * X[1] + X[0] * X[2]
    dec = (-4 * L15 * t).exp()
    return dict(rem=rem, rho=rho, ceta=cxi, L=L, RP=RP, W1=W1, dec=dec)

def outer_boxes_fn(glo, ghi):
    ts = [(Q(i, 16), Q(i + 1, 16)) for i in range(16)]
    ws = [(Q(0), Q(1, 4)), (Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1)), (Q(1), Q(2)), (Q(2), Q(4)), (Q(4), Q(8)), (Q(8), Q(16)), (Q(16), None)]
    vs = [(Q(0), Q(1, 2)), (Q(1, 2), Q(2)), (Q(2), None)]
    return [(tt, ww, (Q(0), Q(3, 10) + Q(1, 10**15)), (glo, ghi), vv) for tt in ts for ww in ws for vv in vs]
