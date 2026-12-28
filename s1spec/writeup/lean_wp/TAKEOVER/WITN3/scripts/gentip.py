# builds c6tip2.py from c6tipb.py by exact replacements (each must occur once); keeps the reviewed formulas
s = open('c6tipb.py', encoding='utf-8').read()
def R(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a); s = s.replace(a, b)
i = s.index('import sys, os'); s = '''"""[cert] The structure `TipD` (P2W3/Tip.lean), clause by clause, on the table that is READ from the file (tab.py).
usage: c6tip2.py make TABLE | check TABLE RESULT      (derived from c6tipb.py by gentip.py; formulas unchanged)
Changes against c6tipb.py (R_WITN3 F-1, M-2):
 - cell ends: 0, j/16 exact; for xChi0, the f3 break and the preimages of the base joints (known as balls) a dyadic number with 2^-80 INSIDE the ball is chosen, used and printed; the end t(kE) = xChi1 = 32 - sigma_tip is printed as
   the symbol `xChi1` and used as the ball of the program;
 - every number is printed exactly or rounded outward once, and every clause is evaluated with the numbers read from the file; midpoints m and polynomial coefficients are dyadic and printed exactly;
 - crossing of base joints: a cell end inside the ball, the printed foot X(s) and the frames q of B' let the base argument pass a joint by less than 1e-6; there the program uses the polynomial of the neighbouring element.
   kappa~ is C^3 across the joints (`jumps`, checked below), so theta~ and the position change by at most 2 * 2770 * (1e-6)^5/120 < 5e-29 and kappa~, kappa~' by at most 2.4e-22, 9.3e-16;  JT = 1e-28 is added to all bounds
   that contain theta~ or the position, PAD = 1e-15 to the jets of `lamv`.
Step by hand (stated and proved in P2W4 as far as LOG.md says): in `lamv` the values uA(V, ft(X)) are compared with the exact foot (x~, u~) of the base in the frame q."""
''' + s[i:]
R("A_ = sys.argv[1:]; sys.argv = ['x']", "A_ = sys.argv[1:]; sys.argv = ['x']; MODE, TPATH = A_[0], os.path.abspath(A_[1])")
R("from utab import *", "from utab2 import *\nfrom tab import Tab, Chk, fr, dys, exs, A as AQ")
a = s.index("z1 = arb(0, 1); N = 8;"); b = s.index("fr = lambda v:"); s = s[:a] + '''z1 = arb(0, 1); N = 8; PAD, JT = arb('1e-15'), arb('1e-28'); t0 = time.time(); tan = lambda D: D.sin() / D.cos(); tb_ = Tab(MODE, TPATH); ck = Chk(); cc = -1
def le(n, a, b, strict=False): ck.le(n, a, b, strict, cc)
frm = lambda v: Fr(int(v.man_exp()[0])) * Fr(2) ** int(v.man_exp()[1])
''' + s[s.index("def dy(v, k):"):]
R("return int((fr(v) * 2 ** k + Fr(1, 2)) // 1)", "return int((frm(arb(v.mid())) * 2 ** k + Fr(1, 2)) // 1)")
a = s.index("def opt(k):"); b = s.index("al0, al = Q0[2]"); s = s[:a] + '''J0 = json.load(open(os.path.join(OUT, 'c6tip.json'))) if MODE == 'make' else None; R = arb(2) ** -32; E = End(75); Q0 = [tb_.a('q0.%d' % i, lambda: '%d/2^80' % int(J0['q0_times_2_80'][i])) for i in range(3)]; QB = [p + z1 * R for p in Q0]; ''' + s[b:]
R("Aq = J0['A_times_2_20']; A = [[arb(v) / 2 ** 20 for v in r] for r in Aq]; rn = J0['r_nodes_times_2_40']; rv = lambda j: arb(rn[j]) / arb(2) ** 40;",
  "A = [[tb_.a('A.%d.%d' % (i, j), lambda: '%d/2^20' % int(J0['A_times_2_20'][i][j])) for j in range(3)] for i in range(3)]; rnq = [tb_.q('rn.%d' % j, lambda: '%d/2^40' % int(J0['r_nodes_times_2_40'][j])) for j in range(961)]; rv = lambda j: AQ(rnq[j]); ck.ok('rn0', rnq[0] == 0);")
R("if det.contains(0): bad.append('det')", "ck.ok('det', not det.contains(0))")
R("rows = []; kE = kI", '''jm = [arb(0)] * 5                                                                        # jumps of theta~, kappa~ .. kappa~''' + "'''" + ''' at the joints
for e_ in range(1, len(E.el)):
    x_ = E.el[e_][0]; jm = [u_.max(abs(v_).upper()) for u_, v_ in zip(jm, [E.th(e_ - 1, x_) - E.th(e_, x_)] + [E.kap(e_ - 1, x_, j_) - E.kap(e_, x_, j_) for j_ in range(4)])]
for u_, l_ in zip(jm, ('1e-30', '1e-30', '1e-28', '1e-26', '1e-24')): le('jumps', u_, arb(l_))
kE = kI''')
R("; cc = -1; kn = []", "; pv = None; nc = 0")
R("def num(x): m_ = arb(dy(x, 130)) / arb(2) ** 130; return m_, arb(up(abs(x - m_).upper() + arb('1e-60'), 5))\n", '''def num(k, x):
    """integral value: printed centre (2^-130) and radius"""
    mq = tb_.a(k + '.c', lambda: '%d/2^130' % dy(x, 130)); r_ = tb_.a(k + '.r', lambda: up(abs(x - mq).upper() + arb('1e-60'), 5)); le('int', abs(x - mq), r_); return mq, r_
def pUp(k, v, d, nm=None):
    """upper bound of v: printed (d digits, rounded up), read back, compared"""
    r_ = tb_.a('%d.%s' % (cc, k), lambda: up(v, d)); le(nm or k.split('.')[0], v, r_); return r_
def pDn(k, v, d, nm=None): r_ = tb_.a('%d.%s' % (cc, k), lambda: dn(v, d)); le(nm or k.split('.')[0], r_, v); return r_
def knot(v, c):
    if v.is_exact(): e_ = exs(v)
    elif (v - X1c).contains(0) and float(v.rad()) < 1e-15: s_ = tb_.s('t.%d' % c, lambda: 'xChi1'); ck.ok('knot', s_ == 'xChi1'); return v, 'xChi1'
    else: e_ = dys(v, 80)
    w_ = tb_.q('t.%d' % c, lambda: e_); ck.ok('knot', v.contains(AQ(w_)) if not v.is_exact() else frm(v) == w_); return AQ(w_), w_
CE = list(Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, X1c]))
''')
R("for a, b, e, x0 in Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, X1c]):\n    cc += 1; I = ball(a, b);", '''for a0_, b0_, e, x0 in CE:
    cc += 1; a, aq = knot(a0_, cc) if pv is None else pv; b, bq = knot(b0_, cc + 1); pv = (b, bq); I = ball(a, b);''')
R("assert m == m2; h0", "assert m == m2; mq = tb_.q('%d.m' % cc, lambda: exs(m)); ck.ok('m', frm(m) == mq, cc); h0")
R("assert bool(a < b); kn.append(a)", "le('smono', a, b, True)")
R("kE = cc; assert (a - X1c).contains(0) and float((a - X1c).rad()) < 1e-15", "kE = cc; ck.ok('kE', aq == 'xChi1')")
R("kI = cc; assert bool(a == F(41, 4))", "kI = cc; ck.ok('kI', aq == Fr(41, 4))")
R("    Xq = [dy(xc[i], 120) for i in range(N)]; Xq[0] += dy(DXS, 120); Vq = [dy(uc[i], 120) for i in range(N)]; Xp, Vp = [[arb(v) / arb(2) ** 120 for v in c] for c in (Xq, Vq)]",
  "    Xp, Vp = [[tb_.a('%d.%s.%d' % (cc, n_, i), lambda: '%d/2^120' % dy(c_[i], 120)) for i in range(N)] for n_, c_ in (('X', xc), ('V', uc))]")
R("ep0, ep0_, ep, ep_ = [up(v * (1 + arb('1e-9')) + arb('1e-40'), 6) for v in (res[0][0], res[0][1], res[1][0], res[1][1])]",
  "ep0, ep0_, ep, ep_ = [pUp(n_, v * (1 + arb('1e-9')) + JT, 6, 'res') for n_, v in (('eps0', res[0][0]), ('eps0_', res[0][1]), ('eps', res[1][0]), ('eps_', res[1][1]))]")
R("nrm = (arb(ep) + arb(ep_) + supr", "nrm = (JT + arb(ep) + arb(ep_) + supr")
R("des = up((nrm + dgg / Lm) * (1 + arb('1e-6')), 6); de = arb(des)", "de = tb_.a('%d.del' % cc, lambda: up((nrm + dgg / Lm) * (1 + arb('1e-6')), 6)); le('del', 0, de, True)")
R("ws = up(2 * de * Lp, 8); w = arb(ws);", "w = pUp('w', 2 * de * Lp, 8);")
a = s.index("xls, xhs = dn(xl, 14)"); b = s.index("dgs = up(ER.delta(float(xh) + 1e-9), 8)"); s = s[:a] + '''xl = tb_.a('%d.xl' % cc, lambda: dn(xl, 14) if bool(xl > 0) else '-' + up(-xl, 14)); xh = tb_.a('%d.xh' % cc, lambda: up(xh, 14)); ck.ok('win', bool(xh < xh0) and bool(rlo >= 0), cc)
    ck.ok('win', bool(xl + w <= rlo) and bool(rhi + w <= xh), cc); XX = Xm[0] + z1 * abs(XI[1]).upper() * r; ck.ok('win', bool(XX >= xl) and bool(XX <= xh), cc); le('win', xh, 377000)
    ''' + s[b:]
R("dgs = up(ER.delta(float(xh) + 1e-9), 8); dg = arb(dgs); le('dgb', ER.delta(float(xh) + 1e-9), dg);", "dg = pUp('dg', ER.delta(float(xh) + 1e-9), 8, 'dgb');")
R("        K.append(up(v, 6))\n    K0 = arb(K[0]); u = [up(ER.U(i, xf, xg), 6) for i in range(3)]; dsup = supr(D_m, D_I, r)", "        K.append(pUp('K.%d' % i, v, 6))\n    K0 = arb(K[0]); u = [pUp('u.%d' % i, ER.U(i, xf, xg), 6) for i in range(3)]; dsup = supr(D_m, D_I, r) + JT")
R("etas = up(eta_v, 6); eta = arb(etas);", "eta = pUp('eta', eta_v, 6, 'ang');")
R("mcs, mss = dn(phs.cos(), 6), up(phs.sin(), 6); mc, ms = arb(mcs), arb(mss)", "mc, ms = pDn('mc', phs.cos(), 6), pUp('ms', phs.sin(), 6)")
R("Dxs = [up((dg + arb(v) * Lp) / mc, 8) for v in (ep, ep0)]; Dus = [up(arb(v) + (dg + ms * arb(d)) / Lm, 8) for v, d in ((ep_, Dxs[0]), (ep0_, Dxs[1]))]",
  "Dxs = [tb_.a('%d.%s' % (cc, n_), lambda: up((dg + arb(v) * Lp) / mc, 8)) for n_, v in (('Dx', ep), ('Dx0', ep0))]; Dus = [tb_.a('%d.%s' % (cc, n_), lambda: up(arb(v) + (dg + ms * arb(d)) / Lm, 8)) for n_, v, d in (('Du', ep_, Dxs[0]), ('Du0', ep0_, Dxs[1]))]")
R("Ds = [up(arb(u[i]) + arb(K[i]) * Dx, 7) for i in range(3)]", "Ds = [tb_.a('%d.D.%d' % (cc, i), lambda: up(arb(u[i]) + arb(K[i]) * Dx, 7)) for i in range(3)]")
a = s.index("    rw = dict(s="); b = s.index("    if row_:\n"); s = s[:a] + s[b:]
R("cf = [[dy(f[i], 120) for i in range(N)] for f in fc]; pol = [[arb(v) / arb(2) ** 120 for v in c] for c in cf]", "pol = [[tb_.a('%d.c%d.%d' % (cc, j_, i), lambda: '%d/2^120' % dy(f[i], 120)) for i in range(N)] for j_, f in enumerate(fc)]")
R("es, wes = up(ev, 6), up(er[2] + Du0, 6); le('dq', ev, es); le('w0', er[2] + Du0, wes); rw.update(c=[[str(v) for v in c] for c in cf], e=es, we=wes)", "es, wes = pUp('e', ev + JT, 6, 'dq'), pUp('we', er[2] + Du0 + JT, 6, 'w0')")
R("mh = arb(up(abs(sb.h2(I)).upper() + arb('1e-40'), 6)); Ir = []", "mh = pUp('mh', abs(sb.h2(I)).upper() + arb('1e-40'), 6)")
R("mF = arb(up(abs(FA_[1][i][0]).upper() + arb('1e-60'), 6)); r_ = []", "mF = pUp('mF.%d' % i, abs(FA_[1][i][0]).upper() + arb('1e-60'), 6)")
R("mI, rI = num(q_); SI[i][c_] += mI; Sr[i][c_] += rI; r_.append([str(dy(mI, 130)), rI.str(5, radius=False)])", "mI, rI = num('%d.I.%d.%d' % (cc, i, c_), q_); SI[i][c_] += mI; Sr[i][c_] += rI")
R("SF[i][1] += (mF * arb(wes) * ln).upper(); Ir.append([r_, mF.str(6, radius=False)])", "SF[i][1] += (mF * arb(wes) * ln).upper()")
R("        rw.update(I=Ir, mh=mh.str(6, radius=False))\n", "")
R("Ms = [up(v, 6) if not (v.is_exact() and v == 0) else '0' for v in M]; LM = [x_ + arb(v) * ln for x_, v in zip(LM, Ms)]; rw['M'] = Ms; rows.append(rw)", '''Ms = []
    for j_, v in enumerate(M): z_ = v.is_exact() and v == 0; q_ = tb_.a('%d.M.%d' % (cc, j_), lambda: '0' if z_ else up(v, 6)); le('lamv', v, q_); Ms.append(q_)
    LM = [x_ + v * ln for x_, v in zip(LM, Ms)]''')
R("(('eps', arb(ep))", "(('eps', ep)")
R("assert abs(kn[0]) < arb('1e-30') and bool(b == 60) and kE is not None and kI is not None", "assert bq == 60 and fr(tb_.d['t.0']) == 0 and kE is not None and kI is not None and cc + 1 == len(CE); n_ = tb_.s('sizes', lambda: '%d %d %d' % (cc, kE, kI)); ck.ok('sizes', n_ == '%d %d %d' % (cc, kE, kI)); lastdel = de; cc = None")
a = s.index("; r60 = rv(960)"); s = s[:a] + '''
tb_.done(); kw = dict(s1=S1SHA, cert='TipD (P2W3/Tip.lean)', U_table_sha256=USHA, cells=len(CE), kE=kE, kI=kI, lam=up(lam, 6), r60_minus=dn(rv(960) - 2 * lastdel * Lp, 10), max={k: up(v, 5) for k, v in mx.items()})
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, {k: v[:3] for k, v in ck.bad.items()}, kw)
print(round(time.time() - t0, 1), 's')
'''
open('c6tip2.py', 'w', encoding='utf-8').write(s)
