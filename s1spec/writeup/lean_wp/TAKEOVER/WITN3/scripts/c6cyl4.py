"""[cert] The structures `UCert` (P2W3/Cyl.lean) and `CylG` (P2W5/EndG.lean), clause by clause, on the tables READ from the files c6UH_table.json (padU.py) and TABLE (tab.py).   usage: c6cyl4.py make TABLE | check TABLE RESULT
(after c6tip5.py, c6ray4.py; c6cyl3.py with the exact base D (exbase.py) and k_j, m padded by 1e-6).  Against c6cyl2.py: yK, yC, yF from the explicit position of the chain of the ray table (YUp)."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; MODE, TPATH = A_[0], os.path.abspath(A_[1]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exbase; os.environ.setdefault('C6U', exbase._c.HERE + '/../../WITN3/out/c6UH_table.json')
from utab2 import *
from tab import Tab, Chk, fr, dys, exs, A as AQ
import time, hashlib
from c6cyl import Hp, Rp
from posch import Chain, PADF, ChkR
t0 = time.time()
tb_ = Tab(MODE, TPATH); ck = ChkR(); at = [None]
def le(n, a, b, strict=False): ck.le(n, a, b, strict, at[0])
def pUp(k, v, d, nm):
    """upper bound of v: printed once (d digits, rounded up), read back, compared"""
    r_ = tb_.a(k, lambda: up(v * PADF, d)); le(nm, v, r_); return r_
def pDn(k, v, d, nm): r_ = tb_.a(k, lambda: dn(v / PADF, d)); le(nm, r_, v); return r_
TIP = Tab('check', os.path.join(OUT, 'c6tipH_table.json')); P = [AQ(fr(TIP.d['q0.%d' % i])) for i in range(3)]; R = arb(2) ** -32; PB = [p + arb(0, 1) * R for p in P]   # frame q0 of the tip table
def dsf(x): n, d = float(x).as_integer_ratio(); return '%d/2^%d' % (n, d.bit_length() - 1)
# --- UCert
assert TT[0] == 0. and TT[-1] == 377000. and all(TT[i] < TT[i + 1] for i in range(NC))
for j in range(4):
    for k in range(NC):
        p, q, ms, m1s, i0, i1 = WIN[j][k]; at[0] = (j, k); M, M1 = AQ(fr(ms)), AQ(fr(m1s))
        ck.ok('win', p < q and TT[i0] <= p <= TT[k] and TT[k + 1] <= q <= TT[i1] and i0 < i1 <= NC and bool(M > 0) and bool(M1 > 0), (j, k))
        for i in range(i0, i1): le('win.m', M * M, WC[j][i]); le("win.m'", M1 * M1, WC[j + 1][i])
        V = ER.UU[j][k]; le('win.v', (nF[j] / M) ** 2 / AQ(q - p) + 2 * (nF[j] / M) * (nF[j + 1] / M1), V * V)
at[0] = None
# --- cylinders
E = End(); xc, L, Lq = P[0], PB[1], P[1]; be = S1P.thinf - arb.pi() / 2; er = e_i(-be); d0 = json.load(open(os.path.join(OUT, 'c6cyl.json'))) if MODE == 'make' else None; RAY = Tab('check', os.path.join(OUT, 'c6rayH_table.json')); X0, X1 = [AQ(fr(RAY.d[k])) for k in ('X0', 'X1')]; z1 = arb(0, 1); hull = []
for e, (xl, h, th, k0) in enumerate(E.el):
    ps = [k0]
    for _ in range(3): ps.append(ps[-1].derivative() * (2 / h))
    for i in range(8): s = ball(arb(-1) + F(i, 4), arb(-1) + F(i + 1, 4)); hull.append(((xl + h * F(i, 8)), (xl + h * F(i + 1, 8)), [fin(abs(p(arb_poly([arb(s.mid()), 1]))(z1 * arb(s.rad())))).upper() for p in ps]))
def sups(a, b):
    """sup of |kappa^(j)| on [a, b], b beyond l: reflected"""
    r = [arb(0)] * 4; hi = b if bool(arb(b) < E.l) else E.l.upper(); assert bool(2 * E.l - arb(b) >= arb(a))
    for u, v, k in hull:
        if not (bool(v < a) or bool(u > hi)): r = [x.max(y) for x, y in zip(r, k)]
    return [r[0]] + r[1:]
CH = Chain(E, RAY, ck, 3); q0c = P[0]                                                          # the chain of the ray table, all clauses of `PosD` evaluated again
def yb(x): k = CH.cells_of(x)[0]; return ((CH.g(k, x) - acb(q0c, 0)) * er).real + CH.c[k]['eg']
fam = {}
def q_(s): return Fr(s)
def ar(f): return arb(f.numerator) / f.denominator
for nm, Lr, X, thr, Y in (('cK', 50, 3, 'K4', 200), ('cC', 50, 3, ((8, 100), (3, 100), (4, 1000), (12, 100)), 300), ('cF', 113, 2, ((8, 100), (4, 100), (4, 1000), (15, 100)), 490)):
    at[0] = nm; a, b, G = tb_.q(nm + '.a', lambda: d0['families'][nm]['a']), tb_.q(nm + '.b', lambda: d0['families'][nm]['b']), tb_.q(nm + '.G', lambda: {'cF': '226.6'}.get(nm, '150.3')); lo, hi = a - G, b + G
    ck.ok('rng', lo >= 0 and hi <= 377000 and a <= b, nm)
    i0, i1 = map(int, tb_.s(nm + '.cells', lambda: '%d %d' % (bisect_right(TT, float(lo) - 1e-9) - 1, bisect_right(TT, float(hi) + 1e-9))).split())
    ck.ok('cells', Fr(TT[i0]) <= lo and hi < Fr(TT[i1]) and i0 < i1 <= NC, nm)
    K = [pUp('%s.kb.%d' % (nm, j), v, 8, nm + '.kb') for j, v in enumerate(sups(ar(lo), ar(hi)))]; u = [ER.UU[j][i0:i1] for j in (1, 2, 3)]; k = [tb_.a('%s.k%d' % (nm, j), lambda: up((K[j] + fmax(u[j])) * (1 + arb('1e-6')), 5)) for j in range(3)]
    for j in range(3):
        for v in u[j]: le(nm + '.k%d' % j, K[j] + v, k[j])
    m = tb_.a(nm + '.m', lambda: dn(fmin(WC[4][i0:i1]).sqrt() * (1 - arb('1e-6')), 10)); GG = ar(G); s = tb_.a(nm + '.s', lambda: up(K[3] * (2 * GG).sqrt(), 8)); e3 = tb_.a(nm + '.e3', lambda: up((s + nF[4] / m) ** 2, 5)); ck.ok('pos', bool(m > 0) and bool(s >= 0), nm)
    for i in range(i0, i1): le(nm + '.m', m * m, WC[4][i])
    le(nm + '.s', K[3] ** 2 * 2 * GG, s * s); le(nm + '.e3', (s + nF[4] / m) ** 2, e3)
    r0, r1 = tb_.a(nm + '.r0', lambda: dn(1 / (Lr * L), 10)), tb_.a(nm + '.r1', lambda: up(1 / (Lr * L), 10)); le(nm + '.r0', r0 * Lr * (Lq + R), 1); le(nm + '.r1', 1, r1 * Lr * (Lq - R))
    c = 1 - (k[0] * GG) ** 2 / 2; Q = tb_.a(nm + '.Q', lambda: up(1 / c, 8)); kp = [tb_.a('%s.kappa%d' % (nm, j), lambda: up(k[j] / r0 ** (j + 1), 6)) for j in range(3)]; K0, K1, K2 = kp
    le(nm + '.Q', 1, Q * c); 
    le(nm + '.reach', X, r0 * GG * c, True)
    for j in range(3): le(nm + '.kappa%d' % j, k[j], kp[j] * r0 ** (j + 1))
    T_ = Q * k[0] * GG; B = {j: Hp(T_, Q, K0, K1, K2, j) for j in (1, 2, 3, 4)}
    if thr == 'K4': le('cK.nK4', B[4], F(6, 100))
    else:
        s0, m2, n3, M = [F(*v) for v in thr]; le(nm + '.s0', B[1], s0); le(nm + '.m2', B[2], m2); le(nm + '.n3', 2 * X * B[3] ** 2, n3 ** 2); le(nm + '.M5', 2 * Q ** 11 * (e3 / r0 ** 7 + 2 * GG * r1 * Rp(T_, Q, K0, K1, K2) ** 2), M ** 2)
        for j in B: le(nm + '.M', B[j], M)
    le(nm + '.y', yb(ar(a)) + ER.delta(float(a) + 1e-9) + R, Y * (Lq - R)); le(nm + '.inX', X0, ar(a)); le(nm + '.inX', ar(a), X1)
    if nm != 'cF': le(nm + '.top', X1, ar(b))
at[0] = None; le('XmF', 370100, ar(tb_.q('cF.b', None) if 0 else fr(tb_.d['cF.b']))); le('X1l', X1, (1 - arb('5e-5')) * E.l)
tb_.done(); kw = dict(base=exbase.TAG, s1=S1SHA, cert='UCert (P2W3/Cyl.lean), CylG (P2W5/EndG.lean), XmF <= cF.b, X1 <= (1 - nW) l', U_table_sha256=USHA, tip_table_sha256=TIP.sha(), ray_table_sha256=RAY.sha(), n=NC - 1)
if MODE == 'check': ck.result(A_[2], tb_, **kw)
else: print('table written; in-memory verdict (not a result):', not ck.bad, ck.bad)
print(round(time.time() - t0, 1), 's')
