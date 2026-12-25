"""[cert] TipCert (with FrameNum) of lean/CWFlow/Hairclip/P2T/Cert.lean, clause by clause; b = base at tc = 1 with the errors U, dg of c6err.py (NormCert).
usage: c6tip.py OUTFILE [--dal q] (negative test: third coordinate of q0 shifted by q)
q0 (dyadic 2^-80), R = 2^-32.  r = piecewise linear, nodes j/16, values r_j in 2^-40 Z, r_0 = 0, odd.  Cells of sigma (cut at 1/16, kinks, preimages of the base joints);
on each cell: d0, d1, wc = polynomials of degree 7 in (sigma - m) with coefficients in 2^-120 Z;  delta, eta, e, we, M0..M3 = constants.
Admissible (x, g, a) with <z - Gamma, T> = 0, |x - r| <= 2 delta q1: |x - x~| <= dg/cos(eta), x~ = foot of the base in the same frame q;  U = <z - Gamma, nu>: |U - u~| <= (dg + dx sup|sin d|)/L.
Base joints: for q in B' the joint is passed up to 1e-7 inside a neighbouring cell; the C^4 base differs there from the continued polynomial by < 1e-15 in kappa, kappa' (|jump of kappa''''| <= 2*2770): PAD."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6base import *
import c6err as ER, time
from math import perm
A_ = sys.argv[1:]; R = arb(2) ** -32; N = 8; PAD = arb('1e-15'); z1 = arb(0, 1)
rsin = lambda D: D.sin() / D.cos()
def cut(f, k): return arb_series([f[i] for i in range(min(k, f.prec))], min(k, f.prec))
def newton(E):
    P = [arb(v.mid()) for v in REF]; rf3, LF = f3obj()
    for it in range(3):
        T = Tip(E, P[0], P[1]); al = P[2]; G = [arb(0)] * 3; J = [[arb(0)] * 3 for _ in range(3)]
        for a, b, e, x0 in Cells(T, 0, sb.xChi1, 1 / 16, [LF, sb.xChi0]):
            m, r, (x, u, d), _ = T.cell(a, b, e, x0, N); s_ = arb_series([m, 1], N); ch = sb.chi(s_); rho = sb.rho(s_); th = S1P.theta(s_); p, q = sb.p(s_), sb.q(s_); W = [rho * ch * ch * p, rho * ch * ch * th.cos(), ch * ch * rf3(s_)]
            t = rsin(d); w = u - sb.psi3(s_) * al - sb.h2(s_) * (al * al); g = [(t * th.sin() - th.cos()) / T.L, (t * q - (p + u)) / T.L, -(sb.psi3(s_) + sb.h2(s_) * (2 * al))]; I = lambda f: taylor_int([f[j] for j in range(N)], arb(0), a - m, b - m)
            for i in range(3): G[i] += I(W[i] * w); J[i] = [J[i][k] + I(W[i] * g[k]) for k in range(3)]
        Ji = arb_mat(J).inv(); dl = Ji * arb_mat([[g] for g in G]); P = [arb((p - dl[i, 0]).mid()) for i, p in enumerate(P)]; print(it, [float(dl[i, 0]) for i in range(3)], flush=True)
    return P, Ji
fr = lambda v: __import__('fractions').Fraction(arb(v.mid()).str(60, radius=False))
def dyad(v, k): return int((fr(v) * 2 ** k + __import__('fractions').Fraction(1, 2)) // 1)
if __name__ == '__main__':
    t0 = time.time(); E = End(75); P, Ji = newton(E); Aq = [[int(round(float(Ji[i, j]) * 2 ** 20)) for j in range(3)] for i in range(3)]; A = [[arb(v) / 2 ** 20 for v in r] for r in Aq]
    QI = [dyad(p, 80) for p in P]; Q0 = [arb(v) / arb(2) ** 80 for v in QI]
    if '--dal' in A_: Q0[2] = Q0[2] + arb(A_[A_.index('--dal') + 1])
    QB = [p + z1 * R for p in Q0]; Tc, TB = Tip(E, Q0[0], Q0[1]), Tip(E, QB[0], QB[1]); al0, al = Q0[2], QB[2]; Lh, Ll = QB[1].upper(), QB[1].lower(); rf3, LF = f3obj()
    rn = [0] + [dyad(Tc.foot(arb(j) / 16, E.idx(j / 16), j / 16)[0], 40) for j in range(1, 961)]; rv = lambda j: arb(rn[j]) / arb(2) ** 40
    I_ = [[arb(0)] * 4 for _ in range(3)]; Er = [[arb(0)] * 2 for _ in range(3)]; LM = [arb(0)] * 4; W_ = {k: arb(0) for k in ('eta', '3kdel', 'du', 'e', 'we', 'del', 'ku', 'u1')}; tab = []; ch1 = float(sb.xChi1)
    for a, b, e, x0 in Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, sb.xChi1]):
        m, r, (xc, uc, dc), _ = Tc.cell(a, b, e, x0, N); m2, _r, (xb, ub, db), (xI, uI, dI) = TB.cell(a, b, e, x0, N); I = ball(a, b); h0, h1 = a - m, b - m; Z = z1 * r; ln = (b - a).upper(); inE = float(m) < ch1; assert m == m2
        sm, sI = arb_series([m, 1], N), arb_series([I, 1], N + 1); xh = float(xI[0].abs_upper()) + 1e-5; xl = max(0., float(xI[0].lower()) - 1e-5); k, mm, pp, q = sb.k(I), sb.m(I), sb.p(I), sb.q(I); kab = abs(k).upper(); th = S1P.theta(I)
        # ---- tip: r, delta, eta
        j = min(int(float(m) * 16), 959); sl = (rv(j + 1) - rv(j)) * 16; Dx = (abs(xb[0] - rv(j) - sl * (m - F(j, 16))) + abs(xI[1] - sl) * r).upper(); dg = ER.delta(xh + .01)
        de = arb(up(((abs(uI[0]).upper() + (Dx + dg) / Ll) * F(1001, 1000)).upper(), 6)); win = (2 * de * Lh).upper(); K0b = kbd(0, max(0., xl - float(win) - .01)); xW = float(win) + float(Dx) + .001
        eta = arb(up(abs(dI[0]).upper() + K0b * (win + Dx) + ER.U(0, max(0., xl - xW), xh + xW), 5)); q3 = (3 * kab * de).upper()
        W_['eta'] = W_['eta'].max(eta); W_['3kdel'] = W_['3kdel'].max(q3); W_['du'] = W_['du'].max(((1 + q3) * eta.tan()).upper()); W_['del'] = W_['del'].max(de)
        # ---- admissible tuples against the base foot
        dx = (dg / eta.cos()).upper(); t = rsin(dI[0]); ta = abs(t).upper(); du = ((dg + dx * (ta + K0b * dx * 2)) / Ll).upper(); sup = lambda i: ER.U(i, xl, xh)
        dd = (sup(0) + kbd(0, xl) * dx + PAD).upper(); D1 = ((sup(1) + kbd(1, xl) * dx + PAD) * Lh).upper(); D2 = ((sup(2) + kbd(2, xl) * dx + PAD) * Lh * Lh).upper(); dt = ((1 + (ta + 2 * dd) ** 2) * dd * F(1001, 1000)).upper()
        # ---- frame: polynomials d0, d1, wc and errors
        row = []
        if inE:
            def fns(s_, x, u, d, L_, a_): t_ = rsin(d); S_ = S1P.theta(s_); return [(t_ * S_.sin() - S_.cos()) / L_, (t_ * sb.q(s_) - (sb.p(s_) + u)) / L_, u - sb.psi3(s_) * a_ - sb.h2(s_) * (a_ * a_)]
            fc = fns(sm, xc, uc, dc, Q0[1], al0); fB = fns(sm, xb, ub, db, QB[1], al); fI = fns(sI, xI, uI, dI, QB[1], al)
            cf = [[dyad(f[i], 120) for i in range(N)] for f in fc]; pol = [[arb(v) / arb(2) ** 120 for v in c] for c in cf]
            er = [sum((abs(g[i] - c[i]).upper() * r ** i for i in range(N)), abs(gi[N]).upper() * r ** N).upper() for g, gi, c in zip((fB[0], fB[1], fc[2]), fI, pol)]
            e_ = arb(up(er[0] + er[1] + (dt * abs(th.sin()) + dt * abs(q) + du) / Ll, 5)); we = arb(up(er[2] + du, 5)); W_['e'] = W_['e'].max(e_); W_['we'] = W_['we'].max(we); h2s = abs(sb.h2(I)).upper()
            for (s_, n_) in ((sm, N), (sI, N + 1)):
                c2 = sb.chi(s_); c2 = c2 * c2; rh = sb.rho(s_); w3 = [rh * c2 * sb.p(s_), rh * c2 * S1P.theta(s_).cos(), c2 * rf3(s_)]; FA = [w3[0] * A[i][0] + w3[1] * A[i][1] + w3[2] * A[i][2] for i in range(3)]
                zs = arb_series([arb(0) if n_ == N else Z, 1], n_); ps = []
                for c in pol:
                    v = arb_series([c[-1]], n_)
                    for u_ in reversed(c[:-1]): v = v * zs + u_
                    ps.append(v)
                pr = [[f * ps[0], f * ps[1], f * (-(sb.psi3(s_) + sb.h2(s_) * (2 * al0))), f * ps[2]] for f in FA]
                if n_ == N: pp_ = pr
                else: FI = [abs(f[0]).upper() for f in FA]; pb_ = pr
            for i in range(3):
                for c in range(4): I_[i][c] += taylor_int([pp_[i][c][v] for v in range(N)], pb_[i][c][N], h0, h1)
                Er[i][0] += (FI[i] * (e_ + 2 * R * h2s) * ln).upper(); Er[i][1] += (FI[i] * we * ln).upper()
            row = [cf, up(e_, 5), up(we, 5)]
        # ---- Lam: jets of w over the cell and all q in B', then the change
        wB = ub - sb.psi3(sm) * al - sb.h2(sm) * (al * al); wI = uI - sb.psi3(sI) * al - sb.h2(sI) * (al * al); jets = []
        for v in range(4):
            y = wI[N] * perm(N, v) * zpow(r, N - v)
            for i in range(N - 1, v - 1, -1): y += wB[i] * perm(i, v) * (zpow(r, i - v) if i > v else 1)
            jets.append(y)
        K0, K1 = QB[1] * E.kap(e, xI[0]), QB[1] ** 2 * E.kap(e, xI[0], 1); G = part(ujet(k, mm, pp), [t + z1 * dt, K0 + z1 * D1, K1 + z1 * D2, uI[0] + z1 * du]); D = [dt, D1, D2, du]; J = [sum((abs(g) * v for g, v in zip(rw, D)), arb(0)).upper() for rw in G]
        w = [(abs(y).upper() + v).upper() for y, v in zip(jets, J)]; M = [arb(0)] * 4
        if inE: c_ = sb.chi(arb_series([I, 1], 3)); rh = sb.rho(I); M[0] = rh * (abs(c_[0]).upper() * w[0]).upper() ** 2; M[1] = rh * (abs(c_[2]) * 2 * w[0] + 2 * abs(c_[1]) * w[1] + abs(c_[0]) * w[2]).upper() ** 2
        if float(m) > 10.25: c_ = sb.zeta(arb_series([I, 1], 3)); ww = sb.wW(I); M[2] = ww * (abs(c_[0]).upper() * w[1]).upper() ** 2; M[3] = ww * (abs(c_[2]) * 2 * w[1] + 2 * abs(c_[1]) * w[2] + abs(c_[0]) * w[3]).upper() ** 2
        Ms = [up(v, 5) if not (v.is_exact() and v == 0) else '0' for v in M]; LM = [x_ + arb(v) * ln for x_, v in zip(LM, Ms)]
        W_['ku'] = W_['ku'].max((kab * (abs(uI[0]).upper() + du)).upper()); W_['u1'] = W_['u1'].max((abs(uI[1]).upper() + J[1]).upper()); tab.append([a.mid().str(25, radius=False), b.mid().str(25, radius=False), m.str(25, radius=False), up(de, 6), up(eta, 5), Ms, row])
    con = [sum(((abs((1 if i == c else 0) - I_[i][c])).upper() for c in range(3)), Er[i][0]).upper() for i in range(3)]; st = [(abs(I_[i][3]).upper() + Er[i][1]).upper() for i in range(3)]; mx = lambda v: fmax(v)
    lam = (LM[0] + arb('1e-5') * LM[1] + F(2, 25) * (LM[2] + arb('3e-5') * LM[3])).upper(); lm = (E.B.lnlam(arb(1)).exp() * (1 + arb('1e-8'))).upper(); lp = (lm * Lh).upper(); det = arb_mat(A).det()
    r60 = rv(960) - 2 * arb(tab[-1][3]) * Lh
    ok = dict(contr=bool(mx(con) <= F(1, 2)), start=bool(mx(st) <= R / 2), det=not det.contains(0), eta=bool(W_['eta'] <= F(9, 10)), ku=bool(W_['3kdel'] <= F(1, 2)), du=bool(W_['du'] <= 1), alpha=bool(abs(al).upper() <= arb('1.5e-4')), lam=bool(lam <= arb('2.5e-15')), lmax=bool(lp <= arb('6.75e-5')), L_pos=bool(Ll > 0), cover=bool(abs(arb(tab[-1][1]) - 60) < arb('1e-15')))
    o = dict(cert='TipCert, FrameNum', q0_times_2_80=[str(v) for v in QI], q0=[p.str(20, radius=False) for p in Q0], R='2^-32', A_times_2_20=Aq, cells=len(tab), contr=[up(v, 5) for v in con], contr_need='0.5', start=[up(v, 5) for v in st], start_need=dn(R / 2, 6), det=dn(abs(det), 5),
      eta_max=up(W_['eta'], 5), three_k_delta=up(W_['3kdel'], 5), du_max=up(W_['du'], 5), delta_max=up(W_['del'], 5), e_max=up(W_['e'], 5), we_max=up(W_['we'], 5), alpha_abs=up(abs(al), 8), lam_total=up(lam, 6), sqrt_lam=up(lam.sqrt(), 6), lam_parts=[up(v, 5) for v in LM], lmax=up(lm, 12), lmax_times_L=up(lp, 10), sup_ku=up(W_['ku'], 5), sup_u1=up(W_['u1'], 5), XL_limit=dn(r60, 8), ok=ok, all=all(ok.values()))
    print(json.dumps(o, indent=0), round(time.time() - t0, 1), 's'); o['r_nodes_times_2_40'] = rn; o['table'] = tab; json.dump(o, open(A_[0], 'w'), separators=(',', ':'))
