"""[cert] The structure `RayG` (P2W5/EndG.lean), clause by clause, on the table READ from the file (tab.py).   usage: c6ray4.py make TABLE | check TABLE RESULT   (after c6tip5.py; c6ray3.py with the exact base D (exbase.py), the padded table U c6UH_table.json and the tip table c6tipH_table.json)
Against c6ray2.py: the position chain (posch.py: `PosD`, 3 derivatives; ray cell i = chain cell i + o) is part of the table; y0 yL y1 lo hi from the explicit position (YUp, YLo); psi and val with the polynomial thP of the cell and
its errors eps_j; in val the coordinate y is free within eg/(L - R) (ye = 2 eg/(L - R): the arc with angle thP, used for the series, is itself within eg of gP).  No JT, JP."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; MODE, TPATH = A_[0], os.path.abspath(A_[1]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exbase; os.environ.setdefault('C6U', exbase._c.HERE + '/../../WITN3/out/c6UH_table.json')
from utab2 import *
from tab import Tab, Chk, fr, dys, exs, A as AQ
import time
from c6ray import cells, Df, CU, PE, N
from c6base import _int, up, dn
import math
from posch import Chain, PADF, ChkR
EPS = 1e-6; z1 = arb(0, 1); t0 = time.time()
tb_ = Tab(MODE, TPATH); ck = ChkR(); at = [None]
def le(n, a, b, strict=False): ck.le(n, a, b, strict, at[0])
def pUp(k, v, d, nm):
    """upper bound of v: printed once (d digits, rounded up), read back, compared"""
    r_ = tb_.a(k, lambda: up(v * PADF, d)); le(nm, v, r_); return r_
def pDn(k, v, d, nm): r_ = tb_.a(k, lambda: dn(v / PADF, d)); le(nm, r_, v); return r_
TIP = Tab('check', os.path.join(OUT, 'c6tipH_table.json')); P = [AQ(fr(TIP.d['q0.%d' % i])) for i in range(3)]; R = arb(2) ** -32; PB = [p + arb(0, 1) * R for p in P]   # frame q0 of the tip table
def dsf(x): n, d = float(x).as_integer_ratio(); return '%d/2^%d' % (n, d.bit_length() - 1)
E = End(900)
q0, L0, _al = P; xc, L, al = PB; Lh, Ll = L0 + R, L0 - R; be = S1P.thinf - arb.pi() / 2; er = e_i(-be); C = cells(E, 16.0, 712.); ray = json.load(open(os.path.join(OUT, 'c6ray.json'))) if MODE == 'make' else None
yBt = lambda e, x: ((E.g(e, x) - acb(q0, 0)) * er).real                                      # only for the choice of the table numbers Y
plan = None
if MODE == 'make':
    st_ = []; x_ = 0.
    while x_ < float(C[0][0]) - 1e-9: e_ = E.idx(x_ + 1e-9); st_.append((x_, e_)); x_ = min(x_ + .125, E.xl[e_ + 1], float(C[0][0]))
    pt_ = [a_ for a_, _ in st_[1:]] + [float(C[0][0])]; o_ = 1e-3; plan = [(arb(b_), arb(a_) - o_, arb(b_) + o_, e_) for (a_, e_), b_ in zip(st_, pt_)] + [(arb(float(b_)), arb(float(a_)) - 2 * EPS, arb(float(b_)) + 2 * EPS, e_) for a_, b_, e_ in C]
CH = Chain(E, tb_, ck, 3, plan); of = int(tb_.s('o', lambda: str(len(plan) - len(C)))); ck.ok('oN', len(C) - 1 + of <= CH.N)
def yb(x, s, k=None):
    """YUp (s = 1), YLo (s = -1): bound of yB(x) from cell k (default: the first chain cell that contains x)"""
    x = arb(x); k = CH.cells_of(x)[0] if k is None else k; assert CH.inJ(k, x); return ((CH.g(k, x) - acb(q0, 0)) * er).real + s * CH.c[k]['eg']
bd = [c[0] for c in C] + [C[-1][1]]; eb = [c[2] for c in C] + [C[-1][2]]; Y = [tb_.a('Y.%d' % i, lambda: dys(yBt(e, x) / L0, 60)) for i, (e, x) in enumerate(zip(eb, bd))]; n1 = len(C)   # n1 = n + 1
xl = [float(tb_.q('%d.xl' % i, lambda: dsf(math.nextafter(float(c[0]) - EPS, -9e9)))) for i, c in enumerate(C)]; xh = [float(tb_.q('%d.xh' % i, lambda: dsf(math.nextafter(float(c[1]) + EPS, 9e9)))) for i, c in enumerate(C)]; Xa, Xb = xl[0], xh[-1]; X0, XL, X1 = [tb_.a(k, lambda: ray[k]) for k in ('X0', 'XL', 'X1')]
for i, c in enumerate(C): at[0] = i; ck.ok('xr', bool(xl[i] <= c[0] - EPS / 2) and bool(c[1] + EPS / 2 <= xh[i]) and Xa <= xl[i] <= xh[i] <= Xb and bool(xl[i] >= c[0] - 2 * EPS) and bool(xh[i] <= c[1] + 2 * EPS), i)
at[0] = None
ck.ok('ord', 0 < Xa and bool(Xa <= X0) and bool(X0 <= XL) and bool(XL <= X1) and bool(X1 <= Xb) and Xb < 377000 and all(fr(tb_.d['%d.xl' % i]) == Fr(xl[i]) and fr(tb_.d['%d.xh' % i]) == Fr(xh[i]) for i in range(len(C))))
# --- psi: |theta~ - pi/2 - beta| on [Xa, Xb] cell by cell, plus U_0
psi = arb(0); PH = []
for i, (a, b, e) in enumerate(C):
    I = ball(xl[i], xh[i]); ck.ok('xJ', CH.inJ(i + of, arb(xl[i])) and CH.inJ(i + of, arb(xh[i])), i); v = (abs(CH.th(i + of, I) - be) + CH.c[i + of]['eps'][0]).upper()
    PH.append(v); psi = psi.max((v + ER.U(0, xl[i], xh[i])).upper())
psi = pUp('psi', psi, 8, 'psi'); mc = pDn('mc', 1 - psi ** 2 / 2, 8, 'hmc'); assert mc > 0; dgm = pUp('dgm', ER.delta(Xb), 8, 'hdgm')
le('y0', yb(X0, 1) + ER.delta(float(X0) + 1e-9) + R, 14 * (L0 - R)); le('yL', 14 * (L0 + R), yb(XL, -1) - ER.delta(float(XL) + 1e-9) - R); le('y1', 700 * (L0 + R), yb(X1, -1) - ER.delta(float(X1) + 1e-9) - R)
r60, d60 = AQ(fr(TIP.d['rn.960'])), AQ(fr(TIP.d['%d.del' % int(TIP.d['sizes'].split()[0])])); le('tipL', XL + 2 * d60 * (L0 + R), r60)
le('Y0', Y[0], 14); le('Yn', 700, Y[n1])
for i in range(n1): le('Ym', Y[i], Y[i + 1])
MR = [[], [], [], []]; CC = []
for i, (a, b, e) in enumerate(C):
    at[0] = i; le('lo', yb(xl[i], 1, i + of) + dgm + R, Y[i] * (L0 - R), True); le('hi', Y[i + 1] * (L0 + R), yb(xh[i], -1, i + of) - dgm - R, True)
    zc = CH.c[i + of]; ej = zc['eps']; eg = zc['eg']; ge = acb(z1 * eg, z1 * eg); I = ball(xl[i], xh[i]); m = arb(I.mid()); r = arb(I.rad()).upper(); Z = z1 * r; o = []; gm = CH.g(i + of, m) + ge
    for x0, n in ((m, N), (I, N + 1)):
        xs = arb_series([x0, 1], n); ph = CH.th(i + of, xs) - be; c, s = ph.cos(), ph.sin(); g0 = gm if n == N else gm + e_i(CH.th(i + of, I)) * (arb(0, 1) * r); y = _int(c / L, ((g0 - acb(xc, 0)) * er / L).real, n); f = s / c; d = [f]; dy = c / L
        for j in range(3): k = d[-1].prec - 1; w = d[-1]; d.append(arb_series([w[v + 1] * (v + 1) for v in range(k)], k) * arb_series([y[v] for v in range(k)], k) / arb_series([dy[v] for v in range(k)], k))
        U_ = (y.log() * PE).exp() * CU * al; o.append(([q - arb_series([U_[v] for v in range(q.prec)], q.prec) * PE ** j for j, q in enumerate(d)], ph))
    (vp, _), (vI, pb) = o; v_ = [(sum((abs(p[k]).upper() * r ** k for k in range(p.prec)), abs(q[p.prec]).upper() * r ** p.prec)).upper() for p, q in zip(vp, vI)]
    t = pb[0].tan(); ta = abs(t).upper(); K = [pUp('%d.K.%d' % (i, j), kbd(j, xl[i]), 6, 'hK') for j in range(4)]; u = [pUp('%d.u.%d' % (i, j), ER.U(j, xl[i], xh[i]), 6, 'hu') for j in range(3)]; dg = ER.delta(xh[i]); dx = tb_.a('%d.dx' % i, lambda: up(dg / mc, 8)); le('dx', dg, mc * dx)
    d = [tb_.a('%d.d.%d' % (i, j), lambda: up((arb(u[j]) if j < 3 else 0) + arb(K[j]) * dx, 6)) for j in range(4)]
    for j in range(3): le('hd', arb(u[j]) + arb(K[j]) * dx, d[j])
    le('hd3', arb(K[3]) * dx, d[3]); p0 = arb(d[0]) + ej[0]; dt = ((1 + (ta + 2 * p0) ** 2) * p0 * F(1001, 1000)).upper(); W = [dt] + [((Lh + R) ** (j) * (arb(d[j]) + ej[j])).upper() for j in (1, 2, 3)]
    ye = (2 * eg / Ll).upper(); yc = ball(Y[i] - ye, Y[i + 1] + ye); K_ = [L ** (j + 1) * CH.th(i + of, I, j + 1) for j in range(3)]; G = part(Df(yc), [t + z1 * W[0], K_[0] + z1 * W[1], K_[1] + z1 * W[2], K_[2] + z1 * W[3]]); J = [sum((abs(g) * w for g, w in zip(rw, W)), arb(0)).upper() for rw in G]
    q2_ = 1 + t * t; qq = q2_.sqrt(); h2 = q2_ * qq * K_[0]; h3 = q2_ ** 2 * (K_[1] + 3 * K_[0] ** 2 * t); h4 = q2_ ** 2 * qq * (K_[2] + 10 * K_[0] * K_[1] * t + 12 * K_[0] ** 3 * t * t + 3 * K_[0] ** 3 * q2_); Uy = (yc.log() * PE).exp() * CU * al / yc
    dy_ = [abs(w - PE ** (j + 1) * Uy).upper() for j, w in enumerate((arb(0), h2, h2 + 2 * h3 * yc, h2 + 6 * h3 * yc + 3 * h4 * yc ** 2))]                                   # d rayZ / dy at the jets of thP
    v_ = [(v + w * ye).upper() for v, w in zip(v_, dy_)]
    for j in range(4):
        MR[j].append(pUp('%d.mr.%d' % (i, j), (28 / Y[i] * (v_[j] + J[j]) ** 2).upper(), 8, 'val'))
    CC.append((28 * Y[i + 1] ** 4 / mc ** 10 * (L0 + R) ** 5 / (ER.wat(xh[i]).lower() * ER.sig(arb(xl[i])) ** 3)).upper())
at[0] = None; Mv = MR; q_ = [((Y[m + 1] - Y[m]) / Y[m]).upper() for m in range(n1)]
def S(j, p, k): return sum((Mv[j][m] * q_[m] for m in range(p, k)), arb(0)).upper()
pr = lambda x: max(i for i in range(n1 + 1) if bool(Y[i] <= x)); su = lambda x: min(i for i in range(n1 + 1) if bool(Y[i] >= x)); w2, w2f, w3 = [tuple(map(int, tb_.s('win.' + n_, lambda: '%d %d' % f_()).split())) for n_, f_ in (('h2', lambda: (pr(14), su(60))), ('h2f', lambda: (pr(60), su(700))), ('h3', lambda: (pr(50), su(F(2025, 8)))))]
for (p_, k_), a_, b_ in ((w2, 14, 60), (w2f, 60, 700), (w3, 50, F(2025, 8))): ck.ok('win', 0 <= p_ < k_ <= n1); le('win', Y[p_], a_); le('win', b_, Y[k_])
H2, H2f, H3 = ('1e-8', '1e-6', '1e-3'), ('1e-6', '5e-6', '1e-5'), ('2e-7', '1e-5', '1e-5')
for j in range(3): le('h2_%d' % j, S(j, *w2), H2[j]); le('h2f_%d' % j, S(j, *w2f), H2f[j])
for i in range(*w3):
    at[0] = i; k = int(tb_.s('h3.%d.k' % i, lambda: str(next(k for k in range(i + 1, n1 + 1) if bool(F(3, 2) * Y[i + 1] < Y[k]))))); ck.ok('h3k', i < k <= n1); le('h3k', F(3, 2) * Y[i + 1], Y[k], True)
    for j in range(3): le('h3_%d' % j, S(j, i, k), H3[j])
    ss = tb_.a('h3.%d.s' % i, lambda: up(S(3, i, k).sqrt(), 8)); cs = tb_.a('h3.%d.C' % i, lambda: up(fmax(CC[i:k]).sqrt(), 8)); le('h3_3', (arb(ss) + arb(cs) * nF[3]) ** 2, '1e-5'); le('h3_s', S(3, i, k), arb(ss) ** 2)
    for m in range(i, k): le('h3_C', CC[m], arb(cs) ** 2)
tb_.s('n', lambda: str(n1 - 1)); ck.ok('n', tb_.d['n'] == str(n1 - 1)); tb_.done(); kw = dict(base=exbase.TAG, s1=S1SHA, cert='RayG (P2W5/EndG.lean)', U_table_sha256=USHA, tip_table_sha256=TIP.sha(), n=n1 - 1, windows=[w2, w2f, w3])
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
print(round(time.time() - t0, 1), 's')
