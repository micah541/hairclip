"""[cert] The structure `RayD` (P2W3/Ray.lean), clause by clause in the Lean form, for printed data (after c6tipb.py / c6tip.json).   usage: c6rayb.py OUT.json [--dal q] (negative test: alpha of q0 shifted by q)
Cells: base elements cut as in P2CERT/scripts/c6ray.py; Y_i dyadic 2^-60; xl_i = x_i - EPS, xh_i = x_(i+1) + EPS (floats).  Values at base points x of the cell in all frames of B' (Taylor in x) plus the change
under perturbations |p_j| <= d_ij of the angle jets (first derivatives of Hpoly).  JP: a base point up to EPS beyond a joint belongs to the neighbouring C4 element: kappa'' differs by <= JP from the continued polynomial."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab import *
import time
from c6ray import cells, Df, CU, PE, N
from c6base import _int, up, dn
import math
EPS = 1e-6; z1 = arb(0, 1); t0 = time.time(); bad = []; room = {}
def le(n, a, b, strict=False):
    a, b = arb(a), arb(b)
    if not ((a < b) if strict else (a <= b)): bad.append(n)
    if bool(b > 0) and bool(a > 0): room[n] = min(room.get(n, 9e99), float((b / a).lower()))
fr = lambda v: Fr(arb(v.mid()).str(50, radius=False))
E = End(900); P, PB, R = frameP()
if '--dal' in A_: P[2] = P[2] + arb(A_[A_.index('--dal') + 1]); PB[2] = P[2] + z1 * R
q0, L0, _al = P; xc, L, al = PB; Lh, Ll = L0 + R, L0 - R; be = S1P.thinf - arb.pi() / 2; er = e_i(-be); C = cells(E, 16.0, 712.); ray = json.load(open(os.path.join(OUT, 'c6ray.json')))
yBt = lambda e, x: ((E.g(e, x) - acb(q0, 0)) * er).real                                      # yB(x)
def yB(x): x = arb(x); e = E.idx(float(x)); return yBt(e, x)
bd = [c[0] for c in C] + [C[-1][1]]; eb = [c[2] for c in C] + [C[-1][2]]; YI = [int(round(fr(yBt(e, x) / L0) * 2 ** 60)) for e, x in zip(eb, bd)]; Y = [arb(v) / arb(2) ** 60 for v in YI]; n1 = len(C)   # n1 = n + 1
xl = [math.nextafter(float(c[0]) - EPS, -9e9) for c in C]; xh = [math.nextafter(float(c[1]) + EPS, 9e9) for c in C]; Xa, Xb = xl[0], xh[-1]; X0, XL, X1 = [arb(ray[k]) for k in ('X0', 'XL', 'X1')]
if not (0 < Xa <= X0 and X0 <= XL and XL <= X1 and X1 <= Xb and Xb < 377000): bad.append('ord')
# --- psi: |theta~ - pi/2 - beta| on [Xa, Xb] cell by cell, plus U_0
psi = arb(0); PH = []
for i, (a, b, e) in enumerate(C):
    I = ball(xl[i], xh[i]); v = arb(0)
    for ee in {E.idx(xl[i]), e, E.idx(xh[i])}: v = v.max(abs(E.th(ee, I) - be).upper())
    PH.append(v); psi = psi.max((v + ER.U(0, xl[i], xh[i])).upper())
psis = up(psi, 8); psi = arb(psis); mcs = dn(1 - psi ** 2 / 2, 8); mc = arb(mcs); assert mc > 0; dgms = up(ER.delta(Xb), 8); dgm = arb(dgms)
le('y0', yB(ray['X0']) + ER.delta(float(X0) + 1e-9) + R, 14 * (L0 - R)); le('yL', 14 * (L0 + R), yB(ray['XL']) - ER.delta(float(XL) + 1e-9) - R); le('y1', 700 * (L0 + R), yB(ray['X1']) - ER.delta(float(X1) + 1e-9) - R)
tip = json.load(open(os.path.join(OUT, 'c6tip.json'))); r60 = arb(tip['r_nodes_times_2_40'][960]) / arb(2) ** 40; d60 = arb(tip['table'][-1][3]); le('tipL', XL + 2 * d60 * (L0 + R), r60)
le('Y0', Y[0], 14); le('Yn', 700, Y[n1])
for i in range(n1): le('Ym', Y[i], Y[i + 1])
MR = [[], [], [], []]; DX = []; D_ = []; KS = []; US = []; CC = []
for i, (a, b, e) in enumerate(C):
    le('lo', yB(xl[i]) + dgm + R, Y[i] * (L0 - R), True); le('hi', Y[i + 1] * (L0 + R), yB(xh[i]) - dgm - R, True)
    JP = (kbd(4, xl[i] - 1e-3) * 2 * (3 * arb(EPS)) ** 2).upper(); I = ball(xl[i], xh[i]); m = arb(I.mid()); r = arb(I.rad()).upper(); Z = z1 * r; o = []; gm = E.g(e, m)
    for x0, n in ((m, N), (I, N + 1)):
        xs = arb_series([x0, 1], n); ph = E.th(e, xs) - be; c, s = ph.cos(), ph.sin(); g0 = gm if n == N else gm + e_i(E.th(e, I)) * (arb(0, 1) * r); y = _int(c / L, ((g0 - acb(xc, 0)) * er / L).real, n); f = s / c; d = [f]; dy = c / L
        for j in range(3): k = d[-1].prec - 1; w = d[-1]; d.append(arb_series([w[v + 1] * (v + 1) for v in range(k)], k) * arb_series([y[v] for v in range(k)], k) / arb_series([dy[v] for v in range(k)], k))
        U_ = (y.log() * PE).exp() * CU * al; o.append(([q - arb_series([U_[v] for v in range(q.prec)], q.prec) * PE ** j for j, q in enumerate(d)], ph))
    (vp, _), (vI, pb) = o; v_ = [(sum((abs(p[k]).upper() * r ** k for k in range(p.prec)), abs(q[p.prec]).upper() * r ** p.prec)).upper() for p, q in zip(vp, vI)]
    t = pb[0].tan(); ta = abs(t).upper(); K = [up(kbd(j, xl[i]), 6) for j in range(4)]; u = [up(ER.U(j, xl[i], xh[i]), 6) for j in range(3)]; dg = ER.delta(xh[i]); dxs = up(dg / mc, 8); dx = arb(dxs); le('dx', dg, mc * dx)
    d = [up(arb(u[j]) + arb(K[j]) * dx, 6) for j in range(3)] + [up(arb(K[3]) * dx, 6)]
    for j in range(3): le('hd', arb(u[j]) + arb(K[j]) * dx, d[j])
    le('hd3', arb(K[3]) * dx, d[3]); p0 = arb(d[0]); dt = ((1 + (ta + 2 * p0) ** 2) * p0 * F(1001, 1000)).upper(); W = [dt] + [((Lh + R) ** (j) * (arb(d[j]) + JP)).upper() for j in (1, 2, 3)]
    yc = ball(Y[i], Y[i + 1]); K_ = [L ** (j + 1) * E.kap(e, I, j) for j in range(3)]; G = part(Df(yc), [t + z1 * W[0], K_[0] + z1 * W[1], K_[1] + z1 * W[2], K_[2] + z1 * W[3]]); J = [sum((abs(g) * w for g, w in zip(rw, W)), arb(0)).upper() for rw in G]
    for j in range(4):
        q = (28 / Y[i] * (v_[j] + J[j]) ** 2).upper(); s = up(q, 8); le('val', q, s); MR[j].append(s)
    CC.append((28 * Y[i + 1] ** 4 / mc ** 10 * (L0 + R) ** 5 / (ER.wat(xh[i]).lower() * ER.sig(arb(xl[i])) ** 3)).upper()); DX.append(dxs); D_.append(d); KS.append(K); US.append(u)
Mv = [[arb(s) for s in r] for r in MR]; q_ = [((Y[m + 1] - Y[m]) / Y[m]).upper() for m in range(n1)]
def S(j, p, k): return sum((Mv[j][m] * q_[m] for m in range(p, k)), arb(0)).upper()
pr = lambda x: max(i for i in range(n1 + 1) if bool(Y[i] <= x)); su = lambda x: min(i for i in range(n1 + 1) if bool(Y[i] >= x)); w2 = (pr(14), su(60)); w2f = (pr(60), su(700)); w3 = (pr(50), su(F(2025, 8)))
H2, H2f, H3 = ('1e-8', '1e-6', '1e-3'), ('1e-6', '5e-6', '1e-5'), ('2e-7', '1e-5', '1e-5')
for j in range(3): le('h2_%d' % j, S(j, *w2), H2[j]); le('h2f_%d' % j, S(j, *w2f), H2f[j])
W3 = []
for i in range(*w3):
    k = next((k for k in range(i + 1, n1 + 1) if bool(F(3, 2) * Y[i + 1] < Y[k])), None)
    if k is None: bad.append('h3k'); continue
    for j in range(3): le('h3_%d' % j, S(j, i, k), H3[j])
    ss = up(S(3, i, k).sqrt(), 8); cs = up(fmax(CC[i:k]).sqrt(), 8); le('h3_3', (arb(ss) + arb(cs) * nF[3]) ** 2, '1e-5'); le('h3_s', S(3, i, k), arb(ss) ** 2); W3.append([i, k, cs, ss])
    for m in range(i, k): le('h3_C', CC[m], arb(cs) ** 2)
if not w3[0] < w3[1]: bad.append('w3')
o = dict(s1=S1SHA, cert='RayD (P2W3/Ray.lean)', all=not bad, bad=sorted(set(bad)), room={k: '%.6g' % v for k, v in room.items()}, n=n1 - 1, X0=ray['X0'], XL=ray['XL'], X1=ray['X1'], Xa=Xa.hex(), Xb=Xb.hex(), psi=psis, mc=mcs, dgm=dgms, windows=dict(h2=w2, h2f=w2f, h3=w3))
print(json.dumps(o), round(time.time() - t0, 1), 's'); o.update(Y_times_2_60=[str(v) for v in YI], xl=[x.hex() for x in xl], xh=[x.hex() for x in xh], dx=DX, d=D_, K=KS, u=US, mr=MR, h3=W3); json.dump(o, open(A_[0], 'w'), separators=(',', ':'))
