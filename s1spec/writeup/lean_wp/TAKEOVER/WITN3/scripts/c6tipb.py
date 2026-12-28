"""[cert] The structure `TipD` (P2W3/Tip.lean), clause by clause in the Lean form, for printed data (q0, A, r-nodes of out/c6tip.json).   usage: c6tipb.py OUT.json [--dal q | --dx q] (negative tests: alpha of q0 shifted; foot polynomials X shifted by q)
Cells as in P2CERT/scripts/c6tip.py (knots: exact points 0, j/16, xChi0, xChi1, the f3 break and the preimages of the base joints, known here as balls).  In cell c:
X, V = polynomials of degree 7 in (s - m_c), coefficients in 2^-120 Z: Taylor polynomials of the foot point and of the normal value of the base in the frame q0.
Every clause is evaluated for the printed X, V.  Only step by hand: in `lamv` the values uA(V, ft(X)) are compared with the exact foot (x~, u~) of the base in the frame q, where uA gives the s-derivatives
of u~:  |X - x~| <= eps q1/mc, |V - u~| <= eps' + ms |X - x~|/q1, added to the perturbations D_j, Du."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab import *
import time
from c6base import _int
from math import perm
z1 = arb(0, 1); N = 8; PAD = arb('1e-15'); t0 = time.time(); bad = []; room = {}; tan = lambda D: D.sin() / D.cos()
def le(n, a, b, strict=False):
    a, b = arb(a), arb(b)
    if not ((a < b) if strict else (a <= b)): bad.append(n)
    if bool(b > 0) and bool(a > 0): room[n] = min(room.get(n, 9e99), float((b / a).lower()))
fr = lambda v: Fr(arb(v.mid()).str(60, radius=False))
def dy(v, k): return int((fr(v) * 2 ** k + Fr(1, 2)) // 1)
def opt(k): return arb(A_[A_.index(k) + 1]) if k in A_ else arb(0)
J0 = json.load(open(os.path.join(OUT, 'c6tip.json'))); R = arb(2) ** -32; E = End(75); Q0 = [arb(int(v)) / arb(2) ** 80 for v in J0['q0_times_2_80']]; Q0[2] = Q0[2] + opt('--dal'); DXS = opt('--dx'); QB = [p + z1 * R for p in Q0]; al0, al = Q0[2], QB[2]
Aq = J0['A_times_2_20']; A = [[arb(v) / 2 ** 20 for v in r] for r in Aq]; rn = J0['r_nodes_times_2_40']; rv = lambda j: arb(rn[j]) / arb(2) ** 40; Lp, Lm = Q0[1] + R, Q0[1] - R
Tc, TB = Tip(E, Q0[0], Q0[1]), Tip(E, QB[0], QB[1]); rf3, LF = f3obj(); X1c = sb.xChi1; det = arb_mat(A).det()
if det.contains(0): bad.append('det')
le('alp', abs(al0) + R, '1.5e-4'); le('Rq', R, Q0[1], True); le('lmax', arb('6.49201905343e-5') * Lp, '6.75e-5')
def poly(cs, zs, n):
    v = arb_series([cs[-1]], n)
    for u_ in reversed(cs[:-1]): v = v * zs + u_
    return v
def supr(pt, bl, r): return sum((abs(pt[i]).upper() * r ** i for i in range(N)), abs(bl[N]).upper() * r ** N).upper()
rows = []; kE = kI = None; SI = [[arb(0)] * 4 for _ in range(3)]; Sr = [[arb(0)] * 4 for _ in range(3)]; SF = [[arb(0)] * 2 for _ in range(3)]; LM = [arb(0)] * 4; mx = {}; cc = -1; kn = []
def num(x): m_ = arb(dy(x, 130)) / arb(2) ** 130; return m_, arb(up(abs(x - m_).upper() + arb('1e-60'), 5))
for a, b, e, x0 in Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, X1c]):
    cc += 1; I = ball(a, b); m, r, (xc, uc, dc), _ = Tc.cell(a, b, e, x0, N); m2, _r, (xb, ub, db), (xI, uI, dI) = TB.cell(a, b, e, x0, N); assert m == m2; h0, h1 = a - m, b - m; Z = z1 * r; ln = (b - a).upper(); mf = float(m); inE = mf < float(X1c); assert bool(a < b); kn.append(a)
    if not inE and kE is None: kE = cc; assert (a - X1c).contains(0) and float((a - X1c).rad()) < 1e-15
    if kI is None and mf > 10.25: kI = cc; assert bool(a == F(41, 4))
    row_ = inE or cc == kE; sm, sI = arb_series([m, 1], N), arb_series([I, 1], N + 1); zm, zI = arb_series([arb(0), 1], N), arb_series([Z, 1], N + 1)
    k, mm, pp, qq = sb.k(I), sb.m(I), sb.p(I), sb.q(I); kab = abs(k).upper(); th = S1P.theta(I)
    Xq = [dy(xc[i], 120) for i in range(N)]; Xq[0] += dy(DXS, 120); Vq = [dy(uc[i], 120) for i in range(N)]; Xp, Vp = [[arb(v) / arb(2) ** 120 for v in c] for c in (Xq, Vq)]
    # ---- series of X, V, d = ft0(X) - thS and of footF, footV for the frame q0 and for all frames of B'
    Xm, XI = poly(Xp, zm, N), poly(Xp, zI, N + 1); Vm, VI = poly(Vp, zm, N), poly(Vp, zI, N + 1); gm = E.g(e, Xp[0]); D_m, D_I = [E.th(e, x) + arb.pi() / 2 - S1P.theta(s_) for x, s_ in ((Xm, sm), (XI, sI))]; Tm = []
    def foot(x, s_, n, g0, q0, L):
        """footF, footV:  T-frame components of (gt(X s) - q0)/L minus (q, p);  derivative of gt(X) : e^{i ft0} X'"""
        ph = E.th(e, x) + arb.pi() / 2; dX = arb_series([x[i + 1] * (i + 1) for i in range(n - 1)], n - 1); re = _int(ph.sin() * dX, g0.real, n); im = _int(-ph.cos() * dX, g0.imag, n); th_ = S1P.theta(s_); sn, cs = th_.sin(), th_.cos()   # e^{i ft0} = sin ph - i cos ph
        return ((re - q0) * sn - im * cs) / L - sb.q(s_), ((re - q0) * cs + im * sn) / L - sb.p(s_)                   # T = sin - i cos, nu = cos + i sin
    gI = gm + e_i(E.th(e, XI[0])) * (XI[0] - Xp[0]); res = []
    for q0_, L_ in ((Q0[0], Q0[1]), (QB[0], QB[1])):
        (Fm, Gm), (FI_, GI_) = foot(Xm, sm, N, gm, q0_, L_), foot(XI, sI, N + 1, gI, q0_, L_); res.append((supr(Fm, FI_, r), supr(Gm - Vm, GI_ - VI, r)))
    ep0, ep0_, ep, ep_ = [up(v * (1 + arb('1e-9')) + arb('1e-40'), 6) for v in (res[0][0], res[0][1], res[1][0], res[1][1])]
    # ---- geometry
    j = min(int(mf * 16), 959); sl = (rv(j + 1) - rv(j)) * 16; assert bool(a >= F(j, 16)) and bool(b <= F(j + 1, 16)); rm = rv(j) + sl * (m - F(j, 16)); rlo, rhi = (rv(j) + sl * (a - F(j, 16))).lower(), (rv(j) + sl * (b - F(j, 16))).upper(); assert bool(rlo >= 0)
    Dr = (abs(Xm[0] - rm) + abs(XI[1] - sl) * r).upper(); xh0 = float(rhi) + 1.; dgg = ER.delta(xh0); nrm = (arb(ep) + arb(ep_) + supr(Vm, VI, r) + Dr / Lm).upper(); des = up((nrm + dgg / Lm) * (1 + arb('1e-6')), 6); de = arb(des)
    ws = up(2 * de * Lp, 8); w = arb(ws); xl = (rlo - w - 1e-6).lower(); xh = (rhi + w + 1e-6).upper(); xls, xhs = dn(xl, 14) if bool(xl > 0) else '-' + up(-xl, 14), up(xh, 14); xl, xh = arb(xls), arb(xhs); assert bool(xh < xh0) and bool(Dr < w)
    le('win', xl, (rlo - w).lower()) if bool(xl > 0) else None; assert bool(xl <= rlo - w) and bool(rhi + w <= xh) and bool(XI[0] >= xl - 1e-3); assert bool((xl - rlo + Dr) <= 0) and bool(rhi + Dr <= xh)
    dgs = up(ER.delta(float(xh) + 1e-9), 8); dg = arb(dgs); le('dgb', ER.delta(float(xh) + 1e-9), dg); le('dist', nrm + dg / Lm, de); xf, xg = max(0., float(xl) - 1e-9), float(xh) + 1e-9
    K = []
    for i in range(3):
        v = kbd(i, xf)
        if bool(xl < 0): v = v.max(abs(E.kap(0, ball(xl, 0), i)).upper())
        K.append(up(v, 6))
    K0 = arb(K[0]); u = [up(ER.U(i, xf, xg), 6) for i in range(3)]; dsup = supr(D_m, D_I, r)
    eta_v = (dsup + K0 * (w + Dr) + arb(u[0])).upper()
    if bool(rlo < w): eta_v = eta_v.max((abs(E.th(0, arb(0)) + arb.pi() / 2) + K0 * (w - rlo) + abs(th) + arb(u[0])).upper())
    etas = up(eta_v, 6); eta = arb(etas); le('eta', eta, '0.9'); q3 = (3 * kab * de).upper(); le('ku', q3, .5); le('du', (1 + q3) * tan(eta), 1)
    phs = (dsup + K0 * (w + Dr + abs(sl) * ln + arb('2e-6'))).upper(); assert bool(phs < arb.pi() / 2); mcs, mss = dn(phs.cos(), 6), up(phs.sin(), 6); mc, ms = arb(mcs), arb(mss)
    Dxs = [up((dg + arb(v) * Lp) / mc, 8) for v in (ep, ep0)]; Dus = [up(arb(v) + (dg + ms * arb(d)) / Lm, 8) for v, d in ((ep_, Dxs[0]), (ep0_, Dxs[1]))]
    for v, d in ((ep, Dxs[0]), (ep0, Dxs[1])): le('hDx', dg + arb(v) * Lp, mc * arb(d))
    for v, d, d2 in ((ep_, Dxs[0], Dus[0]), (ep0_, Dxs[1], Dus[1])): le('hDu', arb(v) + (dg + ms * arb(d)) / Lm, d2)
    Dx, Du, Du0 = arb(Dxs[0]), arb(Dus[0]), arb(Dus[1]); Ds = [up(arb(u[i]) + arb(K[i]) * Dx, 7) for i in range(3)]
    for i in range(3): le('jet', arb(u[i]) + arb(K[i]) * Dx, Ds[i])
    D = [arb(v) for v in Ds]; t = tan(D_I[0]); ta = abs(t).upper(); dT = lambda d: ((1 + (ta + 2 * d) ** 2) * d * F(1001, 1000)).upper(); assert bool(D[0] * (1 + (ta + 1) ** 2) < 1)
    rw = dict(s=[a.str(30, radius=False), b.str(30, radius=False)], m=m.str(40, radius=False), X=[str(v) for v in Xq], V=[str(v) for v in Vq], de=des, eta=etas, w=ws, xl=xls, xh=xhs, dg=dgs, mc=mcs, ms=mss, eps=[ep, ep_, ep0, ep0_], Dx=Dxs, Du=Dus, K=K, u=u, D=Ds)
    if row_:
        def fns(s_, d, V, L_, a_): t_ = tan(d); S_ = S1P.theta(s_); return [(t_ * S_.sin() - S_.cos()) / L_, (t_ * sb.q(s_) - (sb.p(s_) + V)) / L_, V - sb.psi3(s_) * a_ - sb.h2(s_) * (a_ * a_)]
        fc = fns(sm, D_m, Vm, Q0[1], al0); fB = fns(sm, D_m, Vm, QB[1], al0); fI = fns(sI, D_I, VI, QB[1], al0); cf = [[dy(f[i], 120) for i in range(N)] for f in fc]; pol = [[arb(v) / arb(2) ** 120 for v in c] for c in cf]
        pm, pI = [poly(c, zm, N) for c in pol], [poly(c, zI, N + 1) for c in pol]; er = [supr(g - c, gi - ci, r) for g, gi, c, ci in zip((fB[0], fB[1], fc[2]), fI, pm, pI)]
        dt = dT(D[0]); ev = (er[0] + er[1] + (dt * abs(th.sin()) + dt * abs(qq) + Du) / Lm).upper(); es, wes = up(ev, 6), up(er[2] + Du0, 6); le('dq', ev, es); le('w0', er[2] + Du0, wes); rw.update(c=[[str(v) for v in c] for c in cf], e=es, we=wes)
    if inE:
        FA_ = []
        for s_, n_ in ((sm, N), (sI, N + 1)): c2 = sb.chi(s_); c2 = c2 * c2; rh = sb.rho(s_); w3 = [rh * c2 * sb.p(s_), rh * c2 * S1P.theta(s_).cos(), c2 * rf3(s_)]; FA_.append([w3[0] * A[i][0] + w3[1] * A[i][1] + w3[2] * A[i][2] for i in range(3)])
        c3 = [-(sb.psi3(s_) + sb.h2(s_) * (2 * al0)) for s_ in (sm, sI)]; mh = arb(up(abs(sb.h2(I)).upper() + arb('1e-40'), 6)); Ir = []
        for i in range(3):
            cols = [(pm[0], pI[0]), (pm[1], pI[1]), c3, (pm[2], pI[2])]; mF = arb(up(abs(FA_[1][i][0]).upper() + arb('1e-60'), 6)); r_ = []
            for c_, (p1, p2) in enumerate(cols): v1, v2 = FA_[0][i] * p1, FA_[1][i] * p2; q_ = taylor_int([v1[v] for v in range(N)], v2[N], h0, h1); mI, rI = num(q_); SI[i][c_] += mI; Sr[i][c_] += rI; r_.append([str(dy(mI, 130)), rI.str(5, radius=False)])
            SF[i][0] += (mF * (arb(es) + 2 * R * mh) * ln).upper(); SF[i][1] += (mF * arb(wes) * ln).upper(); Ir.append([r_, mF.str(6, radius=False)])
        rw.update(I=Ir, mh=mh.str(6, radius=False))
    # ---- Lam
    sx = (arb(ep) * Lp / mc).upper(); dd = [(D[i] + arb(K[i]) * sx + PAD).upper() for i in range(3)]; dv = (Du + arb(ep_) + ms * sx / Lm).upper(); tb = abs(tan(dI[0])).upper(); dt = ((1 + (tb + 2 * dd[0]) ** 2) * dd[0] * F(1001, 1000)).upper()
    wB = ub - sb.psi3(sm) * al - sb.h2(sm) * (al * al); wI = uI - sb.psi3(sI) * al - sb.h2(sI) * (al * al); jets = []
    for v in range(4):
        y = wI[N] * perm(N, v) * zpow(r, N - v)
        for i in range(N - 1, v - 1, -1): y += wB[i] * perm(i, v) * (zpow(r, i - v) if i > v else 1)
        jets.append(y)
    P_ = [dt, dd[1] * Lp, dd[2] * Lp * Lp, dv]; K_0, K_1 = QB[1] * E.kap(e, xI[0]), QB[1] ** 2 * E.kap(e, xI[0], 1); G = part(ujet(k, mm, pp), [tan(dI[0]) + z1 * dt, K_0 + z1 * P_[1], K_1 + z1 * P_[2], uI[0] + z1 * dv]); J = [sum((abs(g) * v for g, v in zip(rr, P_)), arb(0)).upper() for rr in G]
    ww = [(abs(y).upper() + v).upper() for y, v in zip(jets, J)]; M = [arb(0)] * 4
    if inE: c_ = sb.chi(arb_series([I, 1], 3)); rh = sb.rho(I); M[0] = rh * (abs(c_[0]).upper() * ww[0]).upper() ** 2; M[1] = rh * (abs(c_[2]) * 2 * ww[0] + 2 * abs(c_[1]) * ww[1] + abs(c_[0]) * ww[2]).upper() ** 2
    if mf > 10.25: c_ = sb.zeta(arb_series([I, 1], 3)); wW_ = sb.wW(I); M[2] = wW_ * (abs(c_[0]).upper() * ww[1]).upper() ** 2; M[3] = wW_ * (abs(c_[2]) * 2 * ww[1] + 2 * abs(c_[1]) * ww[2] + abs(c_[0]) * ww[3]).upper() ** 2
    Ms = [up(v, 6) if not (v.is_exact() and v == 0) else '0' for v in M]; LM = [x_ + arb(v) * ln for x_, v in zip(LM, Ms)]; rw['M'] = Ms; rows.append(rw)
    for k_, v_ in (('eps', arb(ep)), ('eps0', arb(ep0)), ('Dx', Dx), ('Du', Du), ('Du0', Du0), ('delta', de), ('eta', eta), ('ph', phs)): mx[k_] = mx.get(k_, arb(0)).max(v_)
assert abs(kn[0]) < arb('1e-30') and bool(b == 60) and kE is not None and kI is not None
for i in range(3):
    con = sum((abs((1 if i == c else 0) - SI[i][c]).upper() + Sr[i][c] for c in range(3)), SF[i][0]).upper(); st = (abs(SI[i][3]).upper() + Sr[i][3] + SF[i][1]).upper(); le('contr_%d' % i, con, .5); le('start_%d' % i, st, R / 2)
lam = (LM[0] + arb('1e-5') * LM[1] + F(2, 25) * (LM[2] + arb('3e-5') * LM[3])).upper(); le('lam', lam, '2.5e-15'); r60 = rv(960) - 2 * arb(rows[-1]['de']) * Lp
ray = json.load(open(os.path.join(OUT, 'c6ray.json'))); le('tipL', ray['XL'], r60)
o = dict(s1=S1SHA, cert='TipD (P2W3/Tip.lean)', all=not bad, bad=sorted(set(bad)), room={k: '%.6g' % v for k, v in room.items()}, cells=len(rows), kE=kE, kI=kI, lam=up(lam, 6), max={k: up(v, 5) for k, v in mx.items()}, r60_minus=dn(r60, 10))
print(json.dumps(o), round(time.time() - t0, 1), 's'); o.update(q0_times_2_80=J0['q0_times_2_80'], A_times_2_20=Aq, r_nodes_times_2_40=rn, table=rows); json.dump(o, open(A_[0], 'w'), separators=(',', ':'))
