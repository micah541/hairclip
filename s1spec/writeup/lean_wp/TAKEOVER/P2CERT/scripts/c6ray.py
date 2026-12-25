"""[cert] RayCert of P2T/Cert.lean, clause by clause (after c6tip.py).   usage: c6ray.py OUTFILE [--dal q] (negative test: alpha of q0 shifted by q)
Base cells [x_i, x_{i+1}] (inside base elements), Y_i = y(x_i) in the frame q0 (dyadic 2^-60).  For admissible (x, g) and q in B': y in [Y_i, Y_{i+1}] => x in [x_i - EPS, x_{i+1} + EPS]
(y~ increases at rate >= cos(phi)/L, and |y - y~| <= dg/L + frame change).  MR_j(s) = constant on (ln Y_i, ln Y_{i+1}) >= 28/y (|v_j| + J_j)^2,  v_j = D^j(f - U) of the base at the same y, J_j = change.
j = 3: with the pointwise bound of a_3 the clause h3 FAILS (h3_3_pointwise, reported).  Amended clause (needs a change of RayCert):  M3 is certified for tuples with a_3 = ft_3(x), and
(sqrt(int M3 ds) + c3 n_3)^2 <= H3thr 3  on every window, c3^2 >= sup 28 y^4 q^10 L^5 / W_3 on the window (rayZ 3 is linear in a_3 with factor y^3 q^5 L^3;  ds = cos(phi)/(L y) dx;  int W_3 (phi_3 - ft_3)^2 <= n_3^2)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6base import *
from c6base import _int
import c6err as ER, time
from fractions import Fraction
A_ = sys.argv[1:]; N = 9; CU, PE = F(816, 625), F(5123, 5000); EPS = arb('1e-6'); z1 = arb(0, 1)
def cells(E, x0, x1):
    out = []
    for e in range(len(E.el)):
        xl, h = E.el[e][:2]; a, b = float(xl), float(xl + h)
        if b < x0 or a > x1: continue
        k = max(1, int((b - a) / (a / 160.)) + 1)
        for i in range(k):
            u, v = xl + h * F(i, k), xl + h * F(i + 1, k)
            if float(v) >= x0 and float(u) <= x1: out.append((u, v, e))
    return out
def Df(y):
    """rayZ without the U-term as functions of (t, K0, K1, K2)  (Hpoly)"""
    def f(t, K0, K1, K2):
        q2 = 1 + t * t; q = q2.sqrt(); h2 = q2 * q * K0; h3 = q2 * q2 * (K1 + 3 * K0 * K0 * t); h4 = q2 * q2 * q * (K2 + 10 * K0 * K1 * t + 12 * K0 * K0 * K0 * t * t + 3 * K0 * K0 * K0 * q2)
        return [t, h2 * y, h2 * y + h3 * y * y, h2 * y + h3 * (3 * y * y) + h4 * (y * y * y)]
    return f
if __name__ == '__main__':
    t0 = time.time(); E = End(900); P, PB, R = frameP()
    if '--dal' in A_: PB[2] = PB[2] + arb(A_[A_.index('--dal') + 1])
    xc, L, al = PB; Lh, Ll = L.upper(), L.lower(); be = S1P.thinf - arb.pi() / 2; er = e_i(-be); rows = []; cosm = arb(1); fr = lambda v: Fraction(arb(v.mid()).str(50, radius=False))
    yat = lambda e, x, q0, q1: ((E.g(e, x) - acb(q0, 0)) * er / q1).real
    C = cells(E, 16.0, 712.); bd = [c[0] for c in C] + [C[-1][1]]; eb = [c[2] for c in C] + [C[-1][2]]; YI = [int(round(fr(yat(e, x, P[0], P[1])) * 2 ** 60)) for e, x in zip(eb, bd)]; Y = [arb(v) / arb(2) ** 60 for v in YI]; yB = [yat(e, x, xc, L) for e, x in zip(eb, bd)]; dgx = [(ER.delta(float(x) + 1e-3) / Ll).upper() for x in bd]
    for i, (a, b, e) in enumerate(C):
        a1, b1 = a - EPS, b + EPS; I = ball(a1, b1); m = arb(I.mid()); r = arb(I.rad()).upper(); Z = z1 * r; o = []; gm = E.g(e, m)
        for x0, n in ((m, N), (I, N + 1)):
            xs = arb_series([x0, 1], n); ph = E.th(e, xs) - be; c, s = ph.cos(), ph.sin(); g0 = gm if n == N else gm + e_i(E.th(e, I)) * (arb(0, 1) * r); y = _int(c / L, ((g0 - acb(xc, 0)) * er / L).real, n); f = s / c; d = [f]; dy = c / L
            for j in range(3): k = d[-1].prec - 1; w = d[-1]; d.append(arb_series([w[v + 1] * (v + 1) for v in range(k)], k) * arb_series([y[v] for v in range(k)], k) / arb_series([dy[v] for v in range(k)], k))
            U_ = (y.log() * PE).exp() * CU * al; o.append(([q - arb_series([U_[v] for v in range(q.prec)], q.prec) * PE ** j for j, q in enumerate(d)], ph))
        (vp, _), (vI, pb) = o; v_ = [(sum((abs(p[k]).upper() * r ** k for k in range(p.prec)), abs(q[p.prec]).upper() * r ** p.prec)).upper() for p, q in zip(vp, vI)]
        X, Xl = float(b1), float(a1); dg = ER.delta(X); t = pb[0].tan(); ta = abs(t).upper(); cm = (1 - pb[0] * pb[0] / 2).lower(); kb = lambda j: kbd(j, Xl - 1e-3)
        # y increasing and the cell inclusion: admissible y at x < x_i - EPS is below Y_i
        rate = (cm / Lh).lower(); unc = fmax((abs(yB[k] - Y[k]).upper() + dgx[k]).upper() for k in (i, i + 1)); assert rate * EPS > unc, ('EPS', i, unc)
        dx = (F(1001, 1000) * dg / cm).upper(); jp = (kbd(4, Xl) * 2 * (2 * EPS) ** 2).upper()                         # jp: neighbour element beyond a joint (C4 base): kappa'' differs by <= 2 sup|kappa''''| x^2/2
        D = [ER.U(0, Xl, X) + kb(0) * dx + jp, ER.U(1, Xl, X) + kb(1) * dx + jp, ER.U(2, Xl, X) + kb(2) * dx + jp, ER.U(3, Xl, X) + kb(3) * dx + jp]
        cosm = cosm.min(1 - (abs(pb[0]).upper() + D[0]) ** 2 / 2); dt = ((1 + (ta + 2 * D[0]) ** 2) * D[0] * F(1001, 1000)).upper(); D = [dt] + [(Lh ** j * D[j]).upper() for j in (1, 2, 3)]
        yc = ball(Y[i], Y[i + 1]); K = [L ** (j + 1) * E.kap(e, I, j) for j in range(3)]; G = part(Df(yc), [t + z1 * D[0], K[0] + z1 * D[1], K[1] + z1 * D[2], K[2] + z1 * D[3]]); J3b = (abs(G[3][0]) * D[0] + abs(G[3][1]) * D[1] + abs(G[3][2]) * D[2] + abs(G[3][3]) * Lh ** 3 * (kb(3) * dx + jp)).upper(); c3 = (28 * Y[i + 1] ** 4 * ((1 + (ta + dt) ** 2) ** 5) * Lh ** 5 / ER.wmin_om(3, Xl, X)).upper(); J = [sum((abs(g) * w for g, w in zip(rw, D)), arb(0)).upper() for rw in G]
        rows.append([arb(up(28 / Y[i] * (p + q) ** 2, 6)) for p, q in zip(v_, J)] + [v_, J, arb(up(28 / Y[i] * (v_[3] + J3b) ** 2, 6)), c3])
    n = len(rows); ln = [(Y[i + 1] / Y[i]).log().upper() for i in range(n)]
    def S(j, y0, y1): return sum((rows[i][j] * ln[i] for i in range(n) if not Y[i + 1] <= y0 and not Y[i] >= y1), arb(0)).upper()
    out = {}
    def cl(nm, v, th, **k): out[nm] = dict(total=up(v, 6), need=th, room='%.3f' % (float(th) / float(v)), ok=bool(v <= arb(th)), **k)
    for j, th in enumerate(('1e-8', '1e-6', '1e-3')): cl(f'h2_{j}', S(j, 14, 60), th)
    for j, th in enumerate(('1e-6', '5e-6', '1e-5')): cl(f'h2f_{j}', S(j, 60, 700), th)
    for j, th in enumerate(('2e-7', '1e-5', '1e-5', '1e-5')):
        w = max(((fin(S(j, Y[i], Y[i + 1] * F(3, 2))), i) for i in range(n) if not Y[i + 1] <= 50 and not Y[i] >= F(2025, 8)), key=lambda q: float(q[0])); i = w[1]; cl(f'h3_{j}', w[0], th, yw=round(float(Y[i]), 2), base_part=up(max(rows[k][4][j] for k in range(n) if Y[k] >= Y[i] and Y[k] <= Y[i] * 1.5), 3), change=up(max(rows[k][5][j] for k in range(n) if Y[k] >= Y[i] and Y[k] <= Y[i] * 1.5), 3))
    out['h3_3_pointwise'] = out.pop('h3_3'); best = None
    for i in range(n):
        if Y[i + 1] <= 50 or Y[i] >= F(2025, 8): continue
        ks = [k for k in range(n) if not Y[k + 1] <= Y[i] and not Y[k] >= Y[i + 1] * F(3, 2)]; b3 = sum((rows[k][6] * ln[k] for k in ks), arb(0)).upper().sqrt(); c_ = (fmax(rows[k][7] for k in ks).sqrt() * ER.n[3]).upper(); v = fin(((b3 + c_) ** 2).upper())
        if best is None or v > best[0]: best = (v, i, b3, c_)
    cl('h3_3', best[0], '1e-5', yw=round(float(Y[best[1]]), 2), sqrt_base=up(best[2], 4), c3_n3=up(best[3], 4))
    hi = lambda k: (yB[k] + dgx[k]).upper(); lo = lambda k: (yB[k] - dgx[k]).lower()
    k0 = max(k for k in range(n + 1) if hi(k) <= 14); kL = min(k for k in range(n + 1) if lo(k) >= 14); k1 = min(k for k in range(n + 1) if lo(k) >= 700); XL_ = arb(json.load(open(os.path.join(OUT, 'c6tip.json')))['XL_limit'])
    ok = dict(clauses_as_in_Cert_lean=all(v['ok'] for k, v in out.items() if k != 'h3_3'), clauses_amended=all(v['ok'] for k, v in out.items() if k != 'h3_3_pointwise'), cos_pos=bool(cosm > 0), y0=True, yL=True, y1=True, tipL=bool(bd[kL] <= XL_), order=bool(bd[k0] < bd[kL] < bd[k1]), covers=bool(Y[0] < 14 and Y[n] > 700), Yinc=all(bool(p < q) for p, q in zip(Y, Y[1:])))
    o = dict(cert='RayCert', cells=n, X0=up(bd[k0], 12), XL=up(bd[kL], 12), X1=up(bd[k1], 12), y_at_X0_max=up(hi(k0), 8), y_at_XL_min=dn(lo(kL), 8), y_at_X1_min=dn(lo(k1), 9), cos_min=dn(cosm, 5), clauses=out, ok=ok, all_amended=all(v for k, v in ok.items() if k != 'clauses_as_in_Cert_lean'))
    print(json.dumps(o, indent=0), round(time.time() - t0, 1), 's'); o['Y_times_2_60'] = [str(v) for v in YI]; o['x_nodes'] = [x.str(25, radius=False) for x in bd]; o['MR'] = [[v.str(8, radius=False) for v in r[:4]] for r in rows]; o['M3_amended'] = [r[6].str(8, radius=False) for r in rows]; json.dump(o, open(A_[0], 'w'), separators=(',', ':'))
