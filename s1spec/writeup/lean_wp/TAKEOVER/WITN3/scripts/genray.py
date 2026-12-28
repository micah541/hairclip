# builds c6ray2.py from c6rayb.py and c6cyl2.py from c6cylb.py by exact replacements
def load(f):
    global s
    s = open(f, encoding='utf-8').read()
def R(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a); s = s.replace(a, b)
def cut(a, b, t):
    global s
    assert s.count(a) == 1, a; i = s.index(a); j = s.index(b, i); s = s[:i] + t + s[j:]
HD = '''A_ = sys.argv[1:]; sys.argv = ['x']; MODE, TPATH = A_[0], os.path.abspath(A_[1]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab2 import *
from tab import Tab, Chk, fr, dys, exs, A as AQ
'''
CK = '''tb_ = Tab(MODE, TPATH); ck = Chk(); at = [None]
def le(n, a, b, strict=False): ck.le(n, a, b, strict, at[0])
def pUp(k, v, d, nm):
    """upper bound of v: printed once (d digits, rounded up), read back, compared"""
    r_ = tb_.a(k, lambda: up(v, d)); le(nm, v, r_); return r_
def pDn(k, v, d, nm): r_ = tb_.a(k, lambda: dn(v, d)); le(nm, r_, v); return r_
TIP = Tab('check', os.path.join(OUT, 'c6tipE_table.json')); P = [AQ(fr(TIP.d['q0.%d' % i])) for i in range(3)]; R = arb(2) ** -32; PB = [p + arb(0, 1) * R for p in P]   # frame q0 of the tip table
def dsf(x): n, d = float(x).as_integer_ratio(); return '%d/2^%d' % (n, d.bit_length() - 1)
'''
# ---- ray
load('c6rayb.py'); s = '''"""[cert] The structure `RayD` (P2W3/Ray.lean), clause by clause, on the table READ from the file (tab.py).   usage: c6ray2.py make TABLE | check TABLE RESULT   (after c6tip3.py; derived from c6rayb.py by genray.py)
Changes (R_WITN3 M-1, M-2): q0, r(60) and the last delta come from out/c6tipE_table.json; all printed numbers are read back and compared (also K, u, psi, mc, dgm); JT = 1e-28 added to the angle and position terms
(a base point up to 1e-6 beyond a joint belongs to the neighbouring element, theta~ differs by < 5e-29)."""
import sys, os
''' + s[s.index("A_ = sys.argv[1:]"):]
cut("A_ = sys.argv[1:]", "import time", HD)
cut("EPS = 1e-6;", "E = End(900)", "EPS = 1e-6; JT = arb('1e-28'); z1 = arb(0, 1); t0 = time.time()\n" + CK)
R("E = End(900); P, PB, R = frameP()", "E = End(900)")
cut("if '--dal' in A_", "q0, L0, _al", "")
R("ray = json.load(open(os.path.join(OUT, 'c6ray.json')))", "ray = json.load(open(os.path.join(OUT, 'c6ray.json'))) if MODE == 'make' else None")
R("YI = [int(round(fr(yBt(e, x) / L0) * 2 ** 60)) for e, x in zip(eb, bd)]; Y = [arb(v) / arb(2) ** 60 for v in YI];", "Y = [tb_.a('Y.%d' % i, lambda: dys(yBt(e, x) / L0, 60)) for i, (e, x) in enumerate(zip(eb, bd))];")
R("xl = [math.nextafter(float(c[0]) - EPS, -9e9) for c in C]; xh = [math.nextafter(float(c[1]) + EPS, 9e9) for c in C];",
  "xl = [float(tb_.q('%d.xl' % i, lambda: dsf(math.nextafter(float(c[0]) - EPS, -9e9)))) for i, c in enumerate(C)]; xh = [float(tb_.q('%d.xh' % i, lambda: dsf(math.nextafter(float(c[1]) + EPS, 9e9)))) for i, c in enumerate(C)];")
R("[arb(ray[k]) for k in ('X0', 'XL', 'X1')]", "[tb_.a(k, lambda: ray[k]) for k in ('X0', 'XL', 'X1')]\nfor i, c in enumerate(C): at[0] = i; ck.ok('xr', bool(xl[i] <= c[0] - EPS / 2) and bool(c[1] + EPS / 2 <= xh[i]) and Xa <= xl[i] <= xh[i] <= Xb and bool(xl[i] >= c[0] - 2 * EPS) and bool(xh[i] <= c[1] + 2 * EPS), i)\nat[0] = None")
cut("if not (0 < Xa <= X0", "# --- psi", "ck.ok('ord', 0 < Xa and bool(Xa <= X0) and bool(X0 <= XL) and bool(XL <= X1) and bool(X1 <= Xb) and Xb < 377000 and all(fr(tb_.d['%d.xl' % i]) == Fr(xl[i]) and fr(tb_.d['%d.xh' % i]) == Fr(xh[i]) for i in range(len(C))))\n")
R("psi = psi.max((v + ER.U(0, xl[i], xh[i])).upper())", "psi = psi.max((v + ER.U(0, xl[i], xh[i]) + JT).upper())")
R("psis = up(psi, 8); psi = arb(psis); mcs = dn(1 - psi ** 2 / 2, 8); mc = arb(mcs); assert mc > 0; dgms = up(ER.delta(Xb), 8); dgm = arb(dgms)", "psi = pUp('psi', psi, 8, 'psi'); mc = pDn('mc', 1 - psi ** 2 / 2, 8, 'hmc'); assert mc > 0; dgm = pUp('dgm', ER.delta(Xb), 8, 'hdgm')")
s = s.replace("ray['X0']", "X0").replace("ray['XL']", "XL").replace("ray['X1']", "X1")
R("le('y0', yB(X0) + ", "le('y0', JT + yB(X0) + "); R("yB(XL) - ER", "yB(XL) - JT - ER"); R("yB(X1) - ER", "yB(X1) - JT - ER")
cut("tip = json.load", "le('tipL'", "r60, d60 = AQ(fr(TIP.d['rn.960'])), AQ(fr(TIP.d['%d.del' % int(TIP.d['sizes'].split()[0])])); ")
R("MR = [[], [], [], []]; DX = []; D_ = []; KS = []; US = []; CC = []", "MR = [[], [], [], []]; CC = []")
R("for i, (a, b, e) in enumerate(C):\n    le('lo', yB(xl[i]) + dgm", "for i, (a, b, e) in enumerate(C):\n    at[0] = i; le('lo', yB(xl[i]) + JT + dgm"); R("yB(xh[i]) - dgm", "yB(xh[i]) - JT - dgm")
R("v_ = [(sum(", "v_ = [(JT + sum(")
R("K = [up(kbd(j, xl[i]), 6) for j in range(4)]; u = [up(ER.U(j, xl[i], xh[i]), 6) for j in range(3)]; dg = ER.delta(xh[i]); dxs = up(dg / mc, 8); dx = arb(dxs);", "K = [pUp('%d.K.%d' % (i, j), kbd(j, xl[i]), 6, 'hK') for j in range(4)]; u = [pUp('%d.u.%d' % (i, j), ER.U(j, xl[i], xh[i]), 6, 'hu') for j in range(3)]; dg = ER.delta(xh[i]); dx = tb_.a('%d.dx' % i, lambda: up(dg / mc, 8));")
R("d = [up(arb(u[j]) + arb(K[j]) * dx, 6) for j in range(3)] + [up(arb(K[3]) * dx, 6)]", "d = [tb_.a('%d.d.%d' % (i, j), lambda: up((arb(u[j]) if j < 3 else 0) + arb(K[j]) * dx, 6)) for j in range(4)]")
R("p0 = arb(d[0]);", "p0 = arb(d[0]) + JT;")
R("q = (28 / Y[i] * (v_[j] + J[j]) ** 2).upper(); s = up(q, 8); le('val', q, s); MR[j].append(s)", "MR[j].append(pUp('%d.mr.%d' % (i, j), (28 / Y[i] * (v_[j] + J[j]) ** 2).upper(), 8, 'val'))")
R("; DX.append(dxs); D_.append(d); KS.append(K); US.append(u)", ""); R("Mv = [[arb(s) for s in r] for r in MR]", "at[0] = None; Mv = MR")
R("w2 = (pr(14), su(60)); w2f = (pr(60), su(700)); w3 = (pr(50), su(F(2025, 8)))", "w2, w2f, w3 = [tuple(map(int, tb_.s('win.' + n_, lambda: '%d %d' % f_()).split())) for n_, f_ in (('h2', lambda: (pr(14), su(60))), ('h2f', lambda: (pr(60), su(700))), ('h3', lambda: (pr(50), su(F(2025, 8)))))]\nfor (p_, k_), a_, b_ in ((w2, 14, 60), (w2f, 60, 700), (w3, 50, F(2025, 8))): ck.ok('win', 0 <= p_ < k_ <= n1); le('win', Y[p_], a_); le('win', b_, Y[k_])")
R("W3 = []\n", "")
cut("    k = next((k for k", "    for j in range(3): le('h3_%d' % j", "    at[0] = i; k = int(tb_.s('h3.%d.k' % i, lambda: str(next(k for k in range(i + 1, n1 + 1) if bool(F(3, 2) * Y[i + 1] < Y[k]))))); ck.ok('h3k', i < k <= n1); le('h3k', F(3, 2) * Y[i + 1], Y[k], True)\n")
R("ss = up(S(3, i, k).sqrt(), 8); cs = up(fmax(CC[i:k]).sqrt(), 8);", "ss = tb_.a('h3.%d.s' % i, lambda: up(S(3, i, k).sqrt(), 8)); cs = tb_.a('h3.%d.C' % i, lambda: up(fmax(CC[i:k]).sqrt(), 8));"); R("; W3.append([i, k, cs, ss])", "")
i = s.index("if not w3[0] < w3[1]"); s = s[:i] + '''tb_.s('n', lambda: str(n1 - 1)); ck.ok('n', tb_.d['n'] == str(n1 - 1)); tb_.done(); kw = dict(s1=S1SHA, cert='RayD (P2W3/Ray.lean)', U_table_sha256=USHA, tip_table_sha256=TIP.sha(), n=n1 - 1, windows=[w2, w2f, w3])
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
print(round(time.time() - t0, 1), 's')
'''
open('c6ray2.py', 'w', encoding='utf-8').write(s)
# ---- cylinders
load('c6cylb.py'); s = '''"""[cert] The structures `UCert` and `CylD` (P2W3/Cyl.lean), clause by clause, on the tables READ from the files c6U_table.json (utab2.py) and TABLE (tab.py).   usage: c6cyl2.py make TABLE | check TABLE RESULT   (after c6tip3.py, c6ray2.py;
derived from c6cylb.py by genray.py).  Change (R_WITN3 F-2): every number is rounded once; k0, k1, k2 of the clauses are the printed ones."""
import sys, os
''' + s[s.index("A_ = sys.argv[1:]"):]
cut("A_ = sys.argv[1:]", "import time", HD)
cut("KQ = arb(", "# --- UCert", "t0 = time.time()\n" + CK)
R("; W = []", "")
R("p, q, ms, m1s, i0, i1 = WIN[j][k]; M, M1 = arb(ms), arb(m1s)", "p, q, ms, m1s, i0, i1 = WIN[j][k]; at[0] = (j, k); M, M1 = AQ(fr(ms)), AQ(fr(m1s))")
R("if not (p < q and TT[i0] <= p <= TT[k] and TT[k + 1] <= q <= TT[i1] and i0 < i1 <= NC): bad.append(('win', j, k))", "ck.ok('win', p < q and TT[i0] <= p <= TT[k] and TT[k + 1] <= q <= TT[i1] and i0 < i1 <= NC and bool(M > 0) and bool(M1 > 0), (j, k))")
R("V = arb(VS[j][k]) * UQ;", "V = ER.UU[j][k];"); R("(arb(q) - arb(p))", "AQ(q - p)"); R("; W.append([p.hex(), q.hex(), ms, m1s, i0, i1])", "")
R("print('UCert', bad[:3], room, round(time.time() - t0, 1), flush=True)\n", "at[0] = None\n")
R("E = End(); P, PB, R = frameP();", "E = End();")
R("d0 = json.load(open(os.path.join(OUT, 'c6cyl.json'))); ray = json.load(open(os.path.join(OUT, 'c6ray.json'))); X0, X1 = arb(ray['X0']), arb(ray['X1']);", "d0 = json.load(open(os.path.join(OUT, 'c6cyl.json'))) if MODE == 'make' else None; RAY = Tab('check', os.path.join(OUT, 'c6ray_table.json')); X0, X1 = [AQ(fr(RAY.d[k])) for k in ('X0', 'X1')];")
R("(r[0] * KQ).upper()", "r[0]")
R("a, b, G = q_(d0['families'][nm]['a']), q_(d0['families'][nm]['b']), {'cF': Fr('226.6')}.get(nm, Fr('150.3'));", "at[0] = nm; a, b, G = tb_.q(nm + '.a', lambda: d0['families'][nm]['a']), tb_.q(nm + '.b', lambda: d0['families'][nm]['b']), tb_.q(nm + '.G', lambda: {'cF': '226.6'}.get(nm, '150.3'));")
R("if not (lo >= 0 and hi <= 377000 and a <= b): bad.append((nm, 'rng'))", "ck.ok('rng', lo >= 0 and hi <= 377000 and a <= b, nm)")
R("i0 = bisect_right(TT, float(lo) - 1e-9) - 1; i1 = bisect_right(TT, float(hi) + 1e-9)", "i0, i1 = map(int, tb_.s(nm + '.cells', lambda: '%d %d' % (bisect_right(TT, float(lo) - 1e-9) - 1, bisect_right(TT, float(hi) + 1e-9))).split())")
R("if not (Fr(TT[i0]) <= lo and hi < Fr(TT[i1]) and i0 < i1 <= NC): bad.append((nm, 'cells'))", "ck.ok('cells', Fr(TT[i0]) <= lo and hi < Fr(TT[i1]) and i0 < i1 <= NC, nm)")
cut("kb = [up(v, 8)", "    for j in range(3):\n        for v in u[j]", "K = [pUp('%s.kb.%d' % (nm, j), v, 8, nm + '.kb') for j, v in enumerate(sups(ar(lo), ar(hi)))]; u = [ER.UU[j][i0:i1] for j in (1, 2, 3)]; k = [tb_.a('%s.k%d' % (nm, j), lambda: up(K[j] + fmax(u[j]), 5)) for j in range(3)]\n")
R("ms = dn(fmin(WC[4][i0:i1]).sqrt(), 10); m = arb(ms); GG = ar(G); ss = up(K[3] * (2 * GG).sqrt(), 8); s = arb(ss); e3s = up((s + nF[4] / m) ** 2, 5); e3 = arb(e3s)", "m = tb_.a(nm + '.m', lambda: dn(fmin(WC[4][i0:i1]).sqrt(), 10)); GG = ar(G); s = tb_.a(nm + '.s', lambda: up(K[3] * (2 * GG).sqrt(), 8)); e3 = tb_.a(nm + '.e3', lambda: up((s + nF[4] / m) ** 2, 5)); ck.ok('pos', bool(m > 0) and bool(s >= 0), nm)")
R("r0s, r1s = dn(1 / (Lr * L), 10), up(1 / (Lr * L), 10); r0, r1 = arb(r0s), arb(r1s);", "r0, r1 = tb_.a(nm + '.r0', lambda: dn(1 / (Lr * L), 10)), tb_.a(nm + '.r1', lambda: up(1 / (Lr * L), 10));")
R("Qs = up(1 / c, 8); Q = arb(Qs); kp = [up(k[j] / r0 ** (j + 1), 6) for j in range(3)]; K0, K1, K2 = [arb(v) for v in kp]", "Q = tb_.a(nm + '.Q', lambda: up(1 / c, 8)); kp = [tb_.a('%s.kappa%d' % (nm, j), lambda: up(k[j] / r0 ** (j + 1), 6)) for j in range(3)]; K0, K1, K2 = kp")
R("if not (arb(X) < r0 * GG * c): bad.append((nm, 'reach'))", "le(nm + '.reach', X, r0 * GG * c, True)"); R("arb(kp[j]) * r0", "kp[j] * r0")
R("yB(float(a)) + ER", "yB(ar(a)) + arb('1e-28') + ER"); R("ER.delta(float(a))", "ER.delta(float(a) + 1e-9)")
cut("    fam[nm] = ", "le('XmF'", ""); R("le('XmF', 370100, ar(q_(d0['families']['cF']['b'])))", "at[0] = None; le('XmF', 370100, ar(tb_.q('cF.b', None) if 0 else fr(tb_.d['cF.b']))); le('X1l', X1, (1 - arb('5e-5')) * E.l)")
i = s.index("sha = {p:"); s = s[:i] + '''tb_.done(); kw = dict(s1=S1SHA, cert='UCert, CylD (P2W3/Cyl.lean), XmF <= cF.b, X1 <= (1 - nW) l', U_table_sha256=USHA, tip_table_sha256=TIP.sha(), ray_table_sha256=RAY.sha(), n=NC - 1)
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
print(round(time.time() - t0, 1), 's')
'''
open('c6cyl2.py', 'w', encoding='utf-8').write(s)
