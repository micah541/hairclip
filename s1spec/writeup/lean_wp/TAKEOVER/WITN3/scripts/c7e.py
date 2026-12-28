"""[cert] C7: every clause of `P2W3.StartCert` (P2W3/Start.lean) on the table READ from the file (tab.py).   usage: c7e.py make TABLE | check TABLE RESULT   (c7d.py with V0, V4 padded by 1e-6, R_WITN5 L-2, and with the exact base D, exbase.py; lam not padded)
Cell ends: x_0 = 0; x_j = dyadic number with 2^-100 nearest to the element end (known as a ball of radius < 1e-25); x_n = the symbol 19/10*l.  A cell so chosen passes a base joint by < 1e-24; theta~ and kappa~''' (continuous across joints) differ from the value at the joint by less than
1e-20 (2770 * 1e-24): the pad 1e-20 is added to S0 and 1e-16 to S4.  V0, V4 are evaluated at the printed ends.  Sums: exact rationals, l enclosed by the ball of the program.
L = L96_lo_q (Lean constant); the shift to L96_hi_q is a Lean lemma."""
import sys, os, json; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../../P2CERT/scripts')
sys.path.insert(0, HERE); import exbase
from quad import *
import slabc as SC
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tab import Tab, Chk, fr, dys, exs, A as AQ
PADF = 1 + arb('1e-3')
CK = S4 + '/t3/p1/ckpt/slab_00096.json'
K, DX = 36, F(1, 16)
E0, E4 = Fr('4.5754046918e-15'), Fr('2.9634409772e-6')
j2 = lambda v: arb(int(v[0])) * arb(2) ** int(v[1])
def q_up(v, d=12):
    """decimal string >= v"""
    u = v.upper(); assert u.is_finite()
    if not u > 0: return '1e-60'
    s = up(u, d); assert bool(arb(s) >= v), (s, v); return s
def main(MODE, TPATH, out=None):
    tb_ = Tab(MODE, TPATH); ck = Chk()
    r = json.load(open(CK)); U = [arb(0)] + [j2(v) for v in r['xbar']]
    L = arb(32096425903865908224917557402882526779) / arb(664613997892457936451903530140172288)
    B = base(2); st = st0(); ELS = []
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A)
        ELS.append((B.x[e](TCA), B.h[e](TCA), [sum((q * TCA ** m for m, q in enumerate(A[n].P)), arb_poly([0])) for n in ('th', 'kxxx')]))
    lam = B.lnlam(TCA).exp(); ell = B.ell(TCA); the = st['the'](TCA); ctx.prec = 192
    s0 = 2 * arb.pi() * lam / L; sm = arb(s0.mid()); ds = abs(s0 - sm).upper(); XE = ell * 19 / 10
    NZ = [n for n, c in enumerate(U) if n and not c.is_zero()]
    MS = [arb_mat([[U[n] * (arb(n) * sm) ** m if m % 2 == q else arb(0) for n in NZ] for m in range(K + 1)]) for q in (0, 1)]
    def centre(xs):
        al = [arb.pi() - sm * x for x in xs]; Sn, Cs = arb_mat([[(a * n).sin() for a in al] for n in NZ]), arb_mat([[(a * n).cos() for a in al] for n in NZ])
        Ev, Od = MS[0] * Sn, MS[1] * Cs; o = []
        for i, a in enumerate(al):
            C = [(Ev[m, i] if m % 2 == 0 else Od[m, i]) * (1, -1, -1, 1)[m % 4] for m in range(K + 1)]
            C[0] += a - 3 * arb.pi() / 2; C[1] -= sm; o.append(C)
        return o
    T0 = sum((abs(c) * (arb(n) * s0.upper()) ** (K + 1) for n, c in enumerate(U)), arb(0)).upper()
    def z(X):
        t = (X / ell - F(51, 50)) / F(22, 25)
        if t.upper() < 0: return arb(1)
        t = t.max(arb(0)).min(arb(1)); return (1 - t ** 3 * (10 - 15 * t + 6 * t * t)).max(arb(0))
    def w(X):
        b = arb(0); lo, hi = float(X.lower()), float(X.upper())
        for q in range(8):
            a_ = float(ND[q].p); b_ = float(ND[q + 1].p) if q < 7 else 1e99
            if hi >= a_ - 1e-9 and lo <= b_ + 1e-9: b = b.max((-phi(X.max(arb(1)) if q == 7 else X, q)).exp().upper())
        return b
    todo = []; cells = []
    for zone in (False, True):
        for (xl, h, P) in (ELS if not zone else ELS[::-1]):
            nc = max(1, int(float((h / 2 / DX).upper())) + 1)
            for m in (range(nc) if not zone else range(nc - 1, -1, -1)):
                sc, sr = arb(-1) + F(2 * m + 1, nc), F(1, nc); xc = xl + h * (1 + sc) / 2; d = h * sr / 2; a, b = xl + h * F(m, nc), xl + h * F(m + 1, nc)
                if not zone: bp = [p(arb_poly([sc, sr])) for p in P]
                else:
                    if (2 * ell - b - XE) > 0: continue
                    q = [p(arb_poly([sc, -sr])) for p in P]; xc = 2 * ell - xc; bp = [2 * the - q[0], -q[1]]; a, b = 2 * ell - b, 2 * ell - a
                    if not (b - XE) < 0: b = XE
                todo.append((xc, d, bp, a, b))
    def cell(j_, xc, d, bp, a, b, C):
        S = []
        for j, q0 in ((0, bp[0]), (4, bp[1])):
            c = [C[j + m] / arb(m + 1).gamma() * d ** m for m in range(K + 1 - j)]; p = arb_poly(c); rem = (T0 * d ** (K + 1 - j) / arb(K + 2 - j).gamma()).upper()
            s1 = T.tsup(p.derivative()) / d + rem * (K + 1) / d; s2 = T.tsup(p) + rem
            chg = (ds / sm * F(101, 100) * ((xc + d) * s1 + j * s2)).upper()
            S.append((T.tsup_sub(p - q0, -1, 1, 16) + rem + chg + (arb('1e-20') if j == 0 else arb('1e-16'))).upper())
        a = AQ(X_[j_]); b = AQ(X_[j_ + 1]) if j_ + 1 < NN else XE; wa, za = w(a), z(a)
        for n_, v in (('S0', S[0]), ('S4', S[1]), ('V0', wa * za ** 2), ('V4', wa * sig(b) ** 4 * za ** 8)): r_ = tb_.q('%d.%s' % (j_, n_), lambda: q_up(v * PADF if n_ in ('S0', 'S4') else v * (1 + arb('1e-6')))); ck.le({'S0': 'd0', 'S4': 'd4', 'V0': 'w0', 'V4': 'w4'}[n_], v, r_, at=j_); G[n_].append(r_)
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
    tb_.done(); kw = dict(base=exbase.TAG, cert='StartCert (P2W3/Start.lean)', cells=NN, sha_ckpt=sha(CK), sha_slab2=sha(polfile(2)))
    if MODE == 'check': ck.result(out, tb_, **kw)
    else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
if __name__ == '__main__': a = sys.argv[1:]; main(a[0], os.path.abspath(a[1]), *a[2:3])
