"""[cert] The structure `TipE` (P2W4/TipE.lean), clause by clause, on the table that is READ from the file (tab.py).
usage: c6tip3.py make TABLE | check TABLE RESULT      (derived from c6tip2.py by gentip3.py)
Against c6tip2.py: the numbers of `RowE` and `LamE` (e0 e1 ta dt s1 s2 ew sx tb dd P W0 G W) are printed, read back and compared one by one, so that `TipD` follows by the Lean theorem `TipE.toD` and no longer by hand.
 - crossing of base joints: a cell end inside the ball, the printed foot X(s) and the frames q of B' let the base argument pass a joint by less than 1e-6; there the program uses the polynomial of the neighbouring element.
   kappa~ is C^3 across the joints (`jumps`, checked below), so theta~ and the position change by < 5e-29 and kappa~, kappa~' by < 2.4e-22, 9.3e-16;  JT = 1e-28 is added to all bounds that contain theta~ or the position
   (`jt` of `Tay`), PJ = 1e-14 to (t, K0, K1, U) at the exact foot point (W0, tb and the box of G).
By hand: W0 is computed as a bound of the derivatives (w~)^(j), j <= 3, of the graph function w~ of the base in the frame q (power series of the equations x' = L (1 - k u)/cos d, u' = (1 - k u) tan d); `LamE.foot` states it for the
formulas UJ of these derivatives (chain rule, the computation of P2T.uJ_deriv).  G: derivatives of the formulas by automatic differentiation (`part`)."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; MODE, TPATH = A_[0], os.path.abspath(A_[1]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab2 import *
from tab import Tab, Chk, fr, dys, exs, A as AQ
import time
from c6base import _int
from math import perm
z1 = arb(0, 1); N = 8; PJ, JT = arb('1e-14'), arb('1e-28'); t0 = time.time(); tan = lambda D: D.sin() / D.cos(); tb_ = Tab(MODE, TPATH); ck = Chk(); cc = -1
def le(n, a, b, strict=False): ck.le(n, a, b, strict, cc)
frm = lambda v: Fr(int(v.man_exp()[0])) * Fr(2) ** int(v.man_exp()[1])
def dy(v, k): return int((frm(arb(v.mid())) * 2 ** k + Fr(1, 2)) // 1)
J0 = json.load(open(os.path.join(OUT, 'c6tip.json'))) if MODE == 'make' else None; R = arb(2) ** -32; E = End(75); Q0 = [tb_.a('q0.%d' % i, lambda: '%d/2^80' % int(J0['q0_times_2_80'][i])) for i in range(3)]; QB = [p + z1 * R for p in Q0]; al0, al = Q0[2], QB[2]
A = [[tb_.a('A.%d.%d' % (i, j), lambda: '%d/2^20' % int(J0['A_times_2_20'][i][j])) for j in range(3)] for i in range(3)]; rnq = [tb_.q('rn.%d' % j, lambda: '%d/2^40' % int(J0['r_nodes_times_2_40'][j])) for j in range(961)]; rv = lambda j: AQ(rnq[j]); ck.ok('rn0', rnq[0] == 0); Lp, Lm = Q0[1] + R, Q0[1] - R
Tc, TB = Tip(E, Q0[0], Q0[1]), Tip(E, QB[0], QB[1]); rf3, LF = f3obj(); X1c = sb.xChi1; det = arb_mat(A).det()
ck.ok('det', not det.contains(0))
le('alp', abs(al0) + R, '1.5e-4'); le('Rq', R, Q0[1], True); le('lmax', arb('6.49201905343e-5') * Lp, '6.75e-5')
def poly(cs, zs, n):
    v = arb_series([cs[-1]], n)
    for u_ in reversed(cs[:-1]): v = v * zs + u_
    return v
def supr(pt, bl, r): return sum((abs(pt[i]).upper() * r ** i for i in range(N)), abs(bl[N]).upper() * r ** N).upper()
jm = [arb(0)] * 5                                                                        # jumps of theta~, kappa~ .. kappa~''' at the joints
for e_ in range(1, len(E.el)):
    x_ = E.el[e_][0]; jm = [u_.max(abs(v_).upper()) for u_, v_ in zip(jm, [E.th(e_ - 1, x_) - E.th(e_, x_)] + [E.kap(e_ - 1, x_, j_) - E.kap(e_, x_, j_) for j_ in range(4)])]
for u_, l_ in zip(jm, ('1e-30', '1e-30', '1e-28', '1e-26', '1e-24')): le('jumps', u_, arb(l_))
kE = kI = None; SI = [[arb(0)] * 4 for _ in range(3)]; Sr = [[arb(0)] * 4 for _ in range(3)]; SF = [[arb(0)] * 2 for _ in range(3)]; LM = [arb(0)] * 4; mx = {}; pv = None; nc = 0
def num(k, x):
    """integral value: printed centre (2^-130) and radius"""
    mq = tb_.a(k + '.c', lambda: '%d/2^130' % dy(x, 130)); r_ = tb_.a(k + '.r', lambda: up(abs(x - mq).upper() + arb('1e-60'), 5)); le('int', abs(x - mq), r_); return mq, r_
def pUp(k, v, d, nm=None):
    """upper bound of v: printed (d digits, rounded up), read back, compared"""
    r_ = tb_.a('%d.%s' % (cc, k), lambda: up(v, d)); le(nm or k.split('.')[0], v, r_); return r_
def pU0(k, v, d, nm): return pUp(k, v.max(arb('1e-60')), d, nm)
def pDn(k, v, d, nm=None): r_ = tb_.a('%d.%s' % (cc, k), lambda: dn(v, d)); le(nm or k.split('.')[0], r_, v); return r_
def knot(v, c):
    if v.is_exact(): e_ = exs(v)
    elif (v - X1c).contains(0) and float(v.rad()) < 1e-15: s_ = tb_.s('t.%d' % c, lambda: 'xChi1'); ck.ok('knot', s_ == 'xChi1'); return v, 'xChi1'
    else: e_ = dys(v, 80)
    w_ = tb_.q('t.%d' % c, lambda: e_); ck.ok('knot', v.contains(AQ(w_)) if not v.is_exact() else frm(v) == w_); return AQ(w_), w_
CE = list(Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, X1c]))
for a0_, b0_, e, x0 in CE:
    cc += 1; a, aq = knot(a0_, cc) if pv is None else pv; b, bq = knot(b0_, cc + 1); pv = (b, bq); I = ball(a, b); m, r, (xc, uc, dc), _ = Tc.cell(a, b, e, x0, N); m2, _r, (xb, ub, db), (xI, uI, dI) = TB.cell(a, b, e, x0, N); assert m == m2; mq = tb_.q('%d.m' % cc, lambda: exs(m)); ck.ok('m', frm(m) == mq and bool(a <= m) and bool(m <= b), cc); h0, h1 = a - m, b - m; Z = z1 * r; ln = (b - a).upper(); mf = float(m); inE = mf < float(X1c); le('smono', a, b, True)
    if not inE and kE is None: kE = cc; ck.ok('kE', aq == 'xChi1')
    if kI is None and mf > 10.25: kI = cc; ck.ok('kI', aq == Fr(41, 4))
    row_ = inE or cc == kE; sm, sI = arb_series([m, 1], N), arb_series([I, 1], N + 1); zm, zI = arb_series([arb(0), 1], N), arb_series([Z, 1], N + 1)
    k, mm, pp, qq = sb.k(I), sb.m(I), sb.p(I), sb.q(I); kab = abs(k).upper(); th = S1P.theta(I)
    Xp, Vp = [[tb_.a('%d.%s.%d' % (cc, n_, i), lambda: '%d/2^120' % dy(c_[i], 120)) for i in range(N)] for n_, c_ in (('X', xc), ('V', uc))]
    # ---- series of X, V, d = ft0(X) - thS and of footF, footV for the frame q0 and for all frames of B'
    Xm, XI = poly(Xp, zm, N), poly(Xp, zI, N + 1); Vm, VI = poly(Vp, zm, N), poly(Vp, zI, N + 1); gm = E.g(e, Xp[0]); D_m, D_I = [E.th(e, x) + arb.pi() / 2 - S1P.theta(s_) for x, s_ in ((Xm, sm), (XI, sI))]; Tm = []
    def foot(x, s_, n, g0, q0, L):
        """footF, footV:  T-frame components of (gt(X s) - q0)/L minus (q, p);  derivative of gt(X) : e^{i ft0} X'"""
        ph = E.th(e, x) + arb.pi() / 2; dX = arb_series([x[i + 1] * (i + 1) for i in range(n - 1)], n - 1); re = _int(ph.sin() * dX, g0.real, n); im = _int(-ph.cos() * dX, g0.imag, n); th_ = S1P.theta(s_); sn, cs = th_.sin(), th_.cos()   # e^{i ft0} = sin ph - i cos ph
        return ((re - q0) * sn - im * cs) / L - sb.q(s_), ((re - q0) * cs + im * sn) / L - sb.p(s_)                   # T = sin - i cos, nu = cos + i sin
    gI = gm + e_i(E.th(e, XI[0])) * (XI[0] - Xp[0]); res = []
    for q0_, L_ in ((Q0[0], Q0[1]), (QB[0], QB[1])):
        (Fm, Gm), (FI_, GI_) = foot(Xm, sm, N, gm, q0_, L_), foot(XI, sI, N + 1, gI, q0_, L_); res.append((supr(Fm, FI_, r), supr(Gm - Vm, GI_ - VI, r)))
    ep0, ep0_, ep, ep_ = [pUp(n_, v * (1 + arb('1e-9')) + JT, 6, 'res') for n_, v in (('eps0', res[0][0]), ('eps0_', res[0][1]), ('eps', res[1][0]), ('eps_', res[1][1]))]
    # ---- geometry
    j = min(int(mf * 16), 959); sl = (rv(j + 1) - rv(j)) * 16; assert bool(a >= F(j, 16)) and bool(b <= F(j + 1, 16)); rm = rv(j) + sl * (m - F(j, 16)); rlo, rhi = (rv(j) + sl * (a - F(j, 16))).lower(), (rv(j) + sl * (b - F(j, 16))).upper(); assert bool(rlo >= 0)
    Dr = (abs(Xm[0] - rm) + abs(XI[1] - sl) * r).upper(); xh0 = float(rhi) + 1.; dgg = ER.delta(xh0); nrm = (JT + arb(ep) + arb(ep_) + supr(Vm, VI, r) + Dr / Lm).upper(); de = tb_.a('%d.del' % cc, lambda: up((nrm + dgg / Lm) * (1 + arb('1e-6')), 6)); le('del', 0, de, True)
    w = pUp('w', 2 * de * Lp, 8); xl = (rlo - w - 1e-6).lower(); xh = (rhi + w + 1e-6).upper(); xl = tb_.a('%d.xl' % cc, lambda: dn(xl, 14) if bool(xl > 0) else '-' + up(-xl, 14)); xh = tb_.a('%d.xh' % cc, lambda: up(xh, 14)); ck.ok('win', bool(xh < xh0) and bool(rlo >= 0), cc)
    ck.ok('win', bool(xl + w <= rlo) and bool(rhi + w <= xh), cc); XX = Xm[0] + z1 * abs(XI[1]).upper() * r; ck.ok('win', bool(XX >= xl) and bool(XX <= xh), cc); le('win', xh, 377000)
    dg = pUp('dg', ER.delta(float(xh) + 1e-9), 8, 'dgb'); le('dist', nrm + dg / Lm, de); xf, xg = max(0., float(xl) - 1e-9), float(xh) + 1e-9
    K = []
    for i in range(3):
        v = kbd(i, xf)
        if bool(xl < 0): v = v.max(abs(E.kap(0, ball(xl, 0), i)).upper())
        K.append(pUp('K.%d' % i, v, 6))
    K0 = arb(K[0]); u = [pUp('u.%d' % i, ER.U(i, xf, xg), 6) for i in range(3)]; dsup = supr(D_m, D_I, r) + JT
    eta_v = (dsup + K0 * (w + Dr) + arb(u[0])).upper()
    if bool(rlo < w): eta_v = eta_v.max((abs(E.th(0, arb(0)) + arb.pi() / 2) + K0 * (w - rlo) + abs(th) + arb(u[0])).upper())
    eta = pUp('eta', eta_v, 6, 'ang'); le('eta', eta, '0.9'); q3 = (3 * kab * de).upper(); le('ku', q3, .5); le('du', (1 + q3) * tan(eta), 1)
    phs = (dsup + K0 * (w + Dr + abs(sl) * ln + arb('2e-6'))).upper(); assert bool(phs < arb.pi() / 2); mc, ms = pDn('mc', phs.cos(), 6), pUp('ms', phs.sin(), 6)
    Dxs = [tb_.a('%d.%s' % (cc, n_), lambda: up((dg + arb(v) * Lp) / mc, 8)) for n_, v in (('Dx', ep), ('Dx0', ep0))]; Dus = [tb_.a('%d.%s' % (cc, n_), lambda: up(arb(v) + (dg + ms * arb(d)) / Lm, 8)) for n_, v, d in (('Du', ep_, Dxs[0]), ('Du0', ep0_, Dxs[1]))]
    for v, d in ((ep, Dxs[0]), (ep0, Dxs[1])): le('hDx', dg + arb(v) * Lp, mc * arb(d))
    for v, d, d2 in ((ep_, Dxs[0], Dus[0]), (ep0_, Dxs[1], Dus[1])): le('hDu', arb(v) + (dg + ms * arb(d)) / Lm, d2)
    Dx, Du, Du0 = arb(Dxs[0]), arb(Dus[0]), arb(Dus[1]); Ds = [tb_.a('%d.D.%d' % (cc, i), lambda: up(arb(u[i]) + arb(K[i]) * Dx, 7)) for i in range(3)]
    for i in range(3): le('jet', arb(u[i]) + arb(K[i]) * Dx, Ds[i])
    D = [arb(v) for v in Ds]; t = tan(D_I[0]); dT = lambda ta, d: ((1 + (ta + 2 * d) ** 2) * d * F(1001, 1000)).upper()
    if row_:
        def fns(s_, d, V, L_, a_): t_ = tan(d); S_ = S1P.theta(s_); return [(t_ * S_.sin() - S_.cos()) / L_, (t_ * sb.q(s_) - (sb.p(s_) + V)) / L_, V - sb.psi3(s_) * a_ - sb.h2(s_) * (a_ * a_)]
        fc = fns(sm, D_m, Vm, Q0[1], al0); fB = fns(sm, D_m, Vm, QB[1], al0); fI = fns(sI, D_I, VI, QB[1], al0); pol = [[tb_.a('%d.c%d.%d' % (cc, j_, i), lambda: '%d/2^120' % dy(f[i], 120)) for i in range(N)] for j_, f in enumerate(fc)]
        pm, pI = [poly(c, zm, N) for c in pol], [poly(c, zI, N + 1) for c in pol]; er = [supr(g - c, gi - ci, r) for g, gi, c, ci in zip((fB[0], fB[1], fc[2]), fI, pm, pI)]
        ta = pU0('ta', abs(t) + JT, 6, 'tan'); le('tan', ta, F(3, 2)); le('tan', D[0], F(1, 1000)); dt = pUp('dt', dT(ta, D[0]), 6, 'tan'); s1_, s2_ = pU0('s1', abs(th.sin()), 6, 's12'), pU0('s2', abs(qq), 6, 's12')
        e0, e1, ew = [pUp(n_, v + JT, 6, n_) for n_, v in zip(('e0', 'e1', 'ew'), er)]; es, wes = pUp('e', e0 + e1 + (dt * s1_ + dt * s2_ + Du) / Lm, 6, 'dq'), pUp('we', ew + Du0, 6, 'w0')
    if inE:
        FA_ = []
        for s_, n_ in ((sm, N), (sI, N + 1)): c2 = sb.chi(s_); c2 = c2 * c2; rh = sb.rho(s_); w3 = [rh * c2 * sb.p(s_), rh * c2 * S1P.theta(s_).cos(), c2 * rf3(s_)]; FA_.append([w3[0] * A[i][0] + w3[1] * A[i][1] + w3[2] * A[i][2] for i in range(3)])
        c3 = [-(sb.psi3(s_) + sb.h2(s_) * (2 * al0)) for s_ in (sm, sI)]; mh = pUp('mh', abs(sb.h2(I)).upper() + arb('1e-40'), 6)
        for i in range(3):
            cols = [(pm[0], pI[0]), (pm[1], pI[1]), c3, (pm[2], pI[2])]; mF = pUp('mF.%d' % i, abs(FA_[1][i][0]).upper() + arb('1e-60'), 6)
            for c_, (p1, p2) in enumerate(cols): v1, v2 = FA_[0][i] * p1, FA_[1][i] * p2; q_ = taylor_int([v1[v] for v in range(N)], v2[N], h0, h1); mI, rI = num('%d.I.%d.%d' % (cc, i, c_), q_); SI[i][c_] += mI; Sr[i][c_] += rI
            SF[i][0] += (mF * (arb(es) + 2 * R * mh) * ln).upper(); SF[i][1] += (mF * arb(wes) * ln).upper()
    # ---- Lam
    sx = tb_.a('%d.sx' % cc, lambda: up(arb(ep) * Lp / mc, 8)); le('sx', arb(ep) * Lp, mc * sx); ck.ok('sx', bool(XX - sx >= xl) and bool(XX + sx <= xh), cc)
    dd = [pUp('dd.%d' % i, D[i] + arb(K[i]) * sx, 8) for i in range(3)]; tb = pU0('tb', abs(tan(dI[0])) + PJ, 6, 'P0'); le('P0', tb, F(3, 2)); le('P0', dd[0], F(1, 1000))
    P_ = [pUp('P.%d' % i, v, 8) for i, v in enumerate((dT(tb, dd[0]), dd[1] * Lp, dd[2] * Lp * Lp, Du + (arb(ep_) + ms * sx / Lm)))]
    wB = ub - sb.psi3(sm) * al - sb.h2(sm) * (al * al); wI = uI - sb.psi3(sI) * al - sb.h2(sI) * (al * al); jets = []
    for v in range(4):
        y = wI[N] * perm(N, v) * zpow(r, N - v)
        for i in range(N - 1, v - 1, -1): y += wB[i] * perm(i, v) * (zpow(r, i - v) if i > v else 1)
        jets.append(y)
    K_0, K_1 = QB[1] * E.kap(e, xI[0]), QB[1] ** 2 * E.kap(e, xI[0], 1); BX = [z1 * (v + PJ) for v in P_]; G = part(ujet(k, mm, pp), [tan(dI[0]) + BX[0], K_0 + BX[1], K_1 + BX[2], uI[0] + BX[3]])
    G = [[pU0('G.%d.%d' % (j_, i), abs(g).upper(), 6, 'G') for i, g in enumerate(rr)] for j_, rr in enumerate(G)]; W0 = [pUp('W0.%d' % j_, abs(y).upper() + sum(G[j_]) * PJ, 6) for j_, y in enumerate(jets)]
    ww = [pUp('W.%d' % j_, W0[j_] + sum(g * v for g, v in zip(G[j_], P_)), 6) for j_ in range(4)]; M = [arb(0)] * 4
    if inE: c_ = sb.chi(arb_series([I, 1], 3)); rh = sb.rho(I); M[0] = rh * (abs(c_[0]).upper() * ww[0]).upper() ** 2; M[1] = rh * (abs(c_[2]) * 2 * ww[0] + 2 * abs(c_[1]) * ww[1] + abs(c_[0]) * ww[2]).upper() ** 2
    if mf > 10.25: c_ = sb.zeta(arb_series([I, 1], 3)); wW_ = sb.wW(I); M[2] = wW_ * (abs(c_[0]).upper() * ww[1]).upper() ** 2; M[3] = wW_ * (abs(c_[2]) * 2 * ww[1] + 2 * abs(c_[1]) * ww[2] + abs(c_[0]) * ww[3]).upper() ** 2
    Ms = []
    for j_, v in enumerate(M): z_ = v.is_exact() and v == 0; q_ = tb_.a('%d.M.%d' % (cc, j_), lambda: '0' if z_ else up(v, 6)); le('lamv', v, q_); Ms.append(q_)
    LM = [x_ + v * ln for x_, v in zip(LM, Ms)]
    for k_, v_ in (('eps', ep), ('eps0', arb(ep0)), ('Dx', Dx), ('Du', Du), ('Du0', Du0), ('delta', de), ('eta', eta), ('ph', phs)): mx[k_] = mx.get(k_, arb(0)).max(v_)
assert bq == 60 and fr(tb_.d['t.0']) == 0 and kE is not None and kI is not None and cc + 1 == len(CE); n_ = tb_.s('sizes', lambda: '%d %d %d' % (cc, kE, kI)); ck.ok('sizes', n_ == '%d %d %d' % (cc, kE, kI)); lastdel = de; cc = None
for i in range(3):
    con = sum((abs((1 if i == c else 0) - SI[i][c]).upper() + Sr[i][c] for c in range(3)), SF[i][0]).upper(); st = (abs(SI[i][3]).upper() + Sr[i][3] + SF[i][1]).upper(); le('contr_%d' % i, con, .5); le('start_%d' % i, st, R / 2)
lam = (LM[0] + arb('1e-5') * LM[1] + F(2, 25) * (LM[2] + arb('3e-5') * LM[3])).upper(); le('lam', lam, '2.5e-15')
tb_.done(); kw = dict(s1=S1SHA, cert='TipE (P2W4/TipE.lean)', U_table_sha256=USHA, cells=len(CE), kE=kE, kI=kI, lam=up(lam, 6), r60_minus=dn(rv(960) - 2 * lastdel * Lp, 10), max={k: up(v, 5) for k, v in mx.items()})
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, {k: v[:3] for k, v in ck.bad.items()}, kw)
print(round(time.time() - t0, 1), 's')
