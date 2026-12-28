# builds c7c.py from c7b.py by exact replacements
s = open('c7b.py', encoding='utf-8').read()
def R(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a); s = s.replace(a, b)
i = s.index('import sys, os, json'); s = '''"""[cert] C7: every clause of `P2W3.StartCert` (P2W3/Start.lean) on the table READ from the file (tab.py).   usage: c7c.py make TABLE | check TABLE RESULT   (derived from c7b.py by genc7.py)
Cell ends: x_0 = 0; x_j = dyadic number with 2^-100 nearest to the element end (known as a ball of radius < 1e-25); x_n = the symbol 19/10*l.  A cell so chosen passes a base joint by < 1e-24; theta~ and kappa~''' + "'''" + ''' change by less than
1e-20 (2770 * 1e-24): the pad 1e-20 is added to S0 and 1e-16 to S4.  V0, V4 are evaluated at the printed ends.  Sums: exact rationals, l enclosed by the ball of the program.
L = L96_lo_q (Lean constant); the shift to L96_hi_q is a Lean lemma."""
''' + s[i:]
R("from fractions import Fraction as Fr\n", "from fractions import Fraction as Fr\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nfrom tab import Tab, Chk, fr, dys, exs, A as AQ\n")
R("def main(out, mode=None):", "def main(MODE, TPATH, out=None):\n    tb_ = Tab(MODE, TPATH); ck = Chk()")
R("    if mode: U[mode[0]] += mode[1]\n", "")
R("def cell(xc, d, bp, a, b, C):", "def cell(j_, xc, d, bp, a, b, C):")
R("            S.append((T.tsup_sub(p - q0, -1, 1, 16) + rem + chg).upper())", "            S.append((T.tsup_sub(p - q0, -1, 1, 16) + rem + chg + (arb('1e-20') if j == 0 else arb('1e-16'))).upper())")
i = s.index("        wa, za = w(a), z(a)"); s = s[:i] + '''        a = AQ(X_[j_]); b = AQ(X_[j_ + 1]) if j_ + 1 < NN else XE; wa, za = w(a), z(a)
        for n_, v in (('S0', S[0]), ('S4', S[1]), ('V0', wa * za ** 2), ('V4', wa * sig(b) ** 4 * za ** 8)): r_ = tb_.q('%d.%s' % (j_, n_), lambda: q_up(v)); ck.le({'S0': 'd0', 'S4': 'd4', 'V0': 'w0', 'V4': 'w4'}[n_], v, r_, at=j_); G[n_].append(r_)
    # ends: ball of the program (a of cell j, b of cell j-1) against the printed number
    NN = len(todo); X_ = [tb_.q('x.%d' % j, lambda: '0' if j == 0 else dys(t[3], 100)) for j, t in enumerate(todo)]; s_ = tb_.s('x.%d' % NN, lambda: '19/10*l'); ck.ok('xn', s_ == '19/10*l' and bool(abs(todo[-1][4] - XE) < arb('1e-25'))); ck.ok('x0', X_[0] == 0)
    G = dict(S0=[], S4=[], V0=[], V4=[])
    for j, t in enumerate(todo):
        ck.ok('end', bool(abs(t[3] - AQ(X_[j])) < arb('1e-25')), j)
        if j: ck.ok('end', bool(abs(todo[j - 1][4] - AQ(X_[j])) < arb('1e-25')), j)
        ck.le('mono', X_[j], X_[j + 1] if j + 1 < NN else XE, at=j)
    for i in range(0, NN, 64):
        for q, (t, C) in enumerate(zip(todo[i:i + 64], centre([t[0] for t in todo[i:i + 64]]))): cell(i + q, *t, C)
    # sums: the last cell apart (its end is 1.9 l)
    D = [X_[j + 1] - X_[j] for j in range(NN - 1)]; e0, e4 = Fr('1e-16'), Fr('1e-13'); dl = XE - AQ(X_[-1]); xl_ = XE; j = NN - 1
    ck.le('c0', AQ(sum(G['V0'][i] * (G['S0'][i] + e0 * X_[i + 1]) ** 2 * D[i] for i in range(j))) + AQ(G['V0'][j]) * (AQ(G['S0'][j]) + AQ(e0) * XE) ** 2 * dl, Fr('7e-16') ** 2)
    ck.le('t0', AQ(sum(G['V0'][i] * D[i] for i in range(j))) + AQ(G['V0'][j]) * dl, Fr('1.75') ** 2)
    ck.le('c4', AQ(sum(G['V4'][i] * (G['S4'][i] + e4) ** 2 * D[i] for i in range(j))) + AQ(G['V4'][j]) * (AQ(G['S4'][j]) + AQ(e4)) ** 2 * dl, Fr('5e-9') ** 2)
    ck.le('t4', AQ(sum(G['V4'][i] * D[i] for i in range(j))) + AQ(G['V4'][j]) * dl, Fr(48000) ** 2)
    Lh = arb(32096425903865910166179164049169174075) / arb(664613997892457936451903530140172288); ck.le('lam', 0, lam, True); ck.le('lam', lam, Fr(5246, 100000)); ck.le('l1', ell, 461)
    for L_ in (L, Lh): ck.le('len', abs(L_ / (2 * lam) - ell), ell * AQ(Fr('5e-5')))
    tb_.done(); kw = dict(cert='StartCert (P2W3/Start.lean)', cells=NN, sha_ckpt=sha(CK), sha_slab2=sha(polfile(2)))
    if MODE == 'check': ck.result(out, tb_, **kw)
    else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
if __name__ == '__main__': a = sys.argv[1:]; main(a[0], os.path.abspath(a[1]), *a[2:3])
'''
open('c7c.py', 'w', encoding='utf-8').write(s)
