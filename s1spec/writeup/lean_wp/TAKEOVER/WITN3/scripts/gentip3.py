# builds c6tip3.py from c6tip2.py: the clauses of P2W4.TipE (all intermediate numbers printed and compared)
s = open('c6tip2.py', encoding='utf-8').read()
def R(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a); s = s.replace(a, b)
i = s.index('import sys, os'); s = '''"""[cert] The structure `TipE` (P2W4/TipE.lean), clause by clause, on the table that is READ from the file (tab.py).
usage: c6tip3.py make TABLE | check TABLE RESULT      (derived from c6tip2.py by gentip3.py)
Against c6tip2.py: the numbers of `RowE` and `LamE` (e0 e1 ta dt s1 s2 ew sx tb dd P W0 G W) are printed, read back and compared one by one, so that `TipD` follows by the Lean theorem `TipE.toD` and no longer by hand.
 - crossing of base joints: a cell end inside the ball, the printed foot X(s) and the frames q of B' let the base argument pass a joint by less than 1e-6; there the program uses the polynomial of the neighbouring element.
   kappa~ is C^3 across the joints (`jumps`, checked below), so theta~ and the position change by < 5e-29 and kappa~, kappa~' by < 2.4e-22, 9.3e-16;  JT = 1e-28 is added to all bounds that contain theta~ or the position
   (`jt` of `Tay`), PJ = 1e-14 to (t, K0, K1, U) at the exact foot point (W0, tb and the box of G).
By hand: W0 is computed as a bound of the derivatives (w~)^(j), j <= 3, of the graph function w~ of the base in the frame q (power series of the equations x' = L (1 - k u)/cos d, u' = (1 - k u) tan d); `LamE.foot` states it for the
formulas UJ of these derivatives (chain rule, the computation of P2T.uJ_deriv).  G: derivatives of the formulas by automatic differentiation (`part`)."""
''' + s[i:]
R("def pDn(k, v, d", '''def pU0(k, v, d, nm): return pUp(k, v.max(arb('1e-60')), d, nm)
def pDn(k, v, d''')
R("PAD, JT = arb('1e-15'), arb('1e-28')", "PJ, JT = arb('1e-14'), arb('1e-28')")
R("ck.ok('m', frm(m) == mq, cc);", "ck.ok('m', frm(m) == mq and bool(a <= m) and bool(m <= b), cc);")
R("ta = abs(t).upper(); dT = lambda d: ((1 + (ta + 2 * d) ** 2) * d * F(1001, 1000)).upper(); assert bool(D[0] * (1 + (ta + 1) ** 2) < 1)",
  "dT = lambda ta, d: ((1 + (ta + 2 * d) ** 2) * d * F(1001, 1000)).upper()")
i = s.index("        dt = dT(D[0]); ev = "); j = s.index("    if inE:\n        FA_ = []"); s = s[:i] + '''        ta = pU0('ta', abs(t) + JT, 6, 'tan'); le('tan', ta, F(3, 2)); le('tan', D[0], F(1, 1000)); dt = pUp('dt', dT(ta, D[0]), 6, 'tan'); s1_, s2_ = pU0('s1', abs(th.sin()), 6, 's12'), pU0('s2', abs(qq), 6, 's12')
        e0, e1, ew = [pUp(n_, v + JT, 6, n_) for n_, v in zip(('e0', 'e1', 'ew'), er)]; es, wes = pUp('e', e0 + e1 + (dt * s1_ + dt * s2_ + Du) / Lm, 6, 'dq'), pUp('we', ew + Du0, 6, 'w0')
''' + s[j:]
i = s.index("    sx = (arb(ep) * Lp / mc).upper(); dd = "); j = s.index("    wB = ub - "); s = s[:i] + '''    sx = tb_.a('%d.sx' % cc, lambda: up(arb(ep) * Lp / mc, 8)); le('sx', arb(ep) * Lp, mc * sx); ck.ok('sx', bool(XX - sx >= xl) and bool(XX + sx <= xh), cc)
    dd = [pUp('dd.%d' % i, D[i] + arb(K[i]) * sx, 8) for i in range(3)]; tb = pU0('tb', abs(tan(dI[0])) + PJ, 6, 'P0'); le('P0', tb, F(3, 2)); le('P0', dd[0], F(1, 1000))
    P_ = [pUp('P.%d' % i, v, 8) for i, v in enumerate((dT(tb, dd[0]), dd[1] * Lp, dd[2] * Lp * Lp, Du + (arb(ep_) + ms * sx / Lm)))]
''' + s[j:]
i = s.index("    P_ = [dt, dd[1] * Lp"); j = s.index("    if inE: c_ = sb.chi("); s = s[:i] + '''    K_0, K_1 = QB[1] * E.kap(e, xI[0]), QB[1] ** 2 * E.kap(e, xI[0], 1); BX = [z1 * (v + PJ) for v in P_]; G = part(ujet(k, mm, pp), [tan(dI[0]) + BX[0], K_0 + BX[1], K_1 + BX[2], uI[0] + BX[3]])
    G = [[pU0('G.%d.%d' % (j_, i), abs(g).upper(), 6, 'G') for i, g in enumerate(rr)] for j_, rr in enumerate(G)]; W0 = [pUp('W0.%d' % j_, abs(y).upper() + sum(G[j_]) * PJ, 6) for j_, y in enumerate(jets)]
    ww = [pUp('W.%d' % j_, W0[j_] + sum(g * v for g, v in zip(G[j_], P_)), 6) for j_ in range(4)]; M = [arb(0)] * 4
''' + s[j:]
s = s.replace("cert='TipD (P2W3/Tip.lean)'", "cert='TipE (P2W4/TipE.lean)'")
open('c6tip3.py', 'w', encoding='utf-8').write(s)
