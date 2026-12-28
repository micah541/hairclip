"""[cert] The structure `WtCert` (P2W2/Wt.lean), field by field as stated there: interval arithmetic (arb) on cells.   usage: wt2.py OUT.json
inside: x in [0,16), phW = -Hw, ph1W = -Hw1 (constant on [node, node')); outside: rho = 1 (zP = 1, zP1 = zP2 = 0), e in [0,1/256]; zone: rho in [1.02,1.9], e in [0, 1/(1.02*444)^2].
zP = u^3 (1 + 3z + 6z^2), zP1 = -30 z^2 u^2 / d, zP2 = -60 z u (1-2z) / d^2, z = (rho-1.02)/d, u = 1-z, d = .88."""
import sys, json; from fractions import Fraction as F; from flint import arb, ctx; ctx.prec = 100
A = lambda q: arb(F(q).numerator) / F(q).denominator; I = arb(0, 1); best = {}; bad = []; count = 0
def chk(n, lhs, rhs):
    """lhs <= rhs on the cell; records the largest ratio (when rhs > 0)"""
    global count; count += 1
    if not (lhs <= rhs): bad.append(n)
    if rhs > 0: v = float((lhs / rhs).upper()); best[n] = max(best.get(n, -9), v)
def cell(a, b, m, N): a, b = F(a), F(b); h = (b - a) / (2 * N); return A(a + (2 * m + 1) * h) + I * A(h)
KN = [0, 2, 4, 6, 8, 10, 13, 16]; HG = [(0, F(9, 40)), (2, F(-1, 5)), (4, F(3, 40)), (6, F(-3, 20)), (8, F(3, 40)), (10, F(-1, 24)), (13, F(-21, 160))]
S = dict(i1=(1, 4, '1.61'), i2=(2, 6, '2.29')); K = dict(k1=(F(3, 2), 5, '1.95'), k2=(F(5, 2), 7, '2.63'), k3=(F(7, 2), 8, '2.92')); P = dict(p1=(4, 8, '2.9'), c3=(1, 2, '.94'), c4=(2, 4, '1.5'), c5=(3, 6, '2.2'))
for j in range(7):
    act = [(a, s) for a, s in HG if a <= KN[j]]; H1 = sum(s for _, s in act); N = 2000 * (KN[j + 1] - KN[j])
    for m in range(N):
        x = cell(KN[j], KN[j + 1], m, N); ph = -sum((A(s) * (x - a) for a, s in act), arb(0)); ph1 = -A(H1); sg = 1 + x * x / 64; r = sg.sqrt(); FI = lambda a: ph * sg + A(a) * (x / 32)
        for n, (a, _, b) in S.items(): chk(n, abs(FI(a)), arb(b) * r)
        chk('i3', abs(FI(3)), arb('5.4') * r)
        for n, (a, _, b) in K.items(): chk(n, -FI(a), arb(b) * r)
        for n, (a, _, b) in P.items(): chk(n, abs(FI(a)), arb(b) * r)
        chk('p2', abs((ph1 + ph * ph) * sg * sg + 8 * ph * sg * (x / 32) + (12 * (x / 32) ** 2 + sg / 8)), arb('7.3') * sg); chk('Cx', abs(1 + x * ph), arb('6.9'))
def outer(e, Zp, z1r, z2rr, w=None):
    t = A(F(1, 64)) + e; r = t.sqrt(); FO = lambda a, b: (A(F(a) / 32) - A(F(5, 2)) * t) * Zp + b * t * z1r
    for n, (a, b, c) in S.items(): chk('o' + n, abs(FO(a, b)), arb(c) * r)
    for n, (a, b, c) in K.items(): chk('o' + n, -FO(a, b), arb(c) * r)
    for n, (a, b, c) in P.items(): chk('o' + n, abs(FO(a, b)), arb(c) * r)
    chk('op2', abs(A(F(35, 4)) * t * t * Zp * Zp - 5 * t * Zp * (Zp / 8 + 8 * t * z1r) + (A(F(12, 1024)) + t / 8) * Zp * Zp + 2 * t * Zp * z1r + 56 * t * t * z1r * z1r + 8 * t * t * Zp * z2rr), arb('7.3') * t)
    if w is None: chk('oi3', FO(3, 7) ** 2, arb('5.4') ** 2 * t * Zp)
    else:                                                                                        # divided by u^3 >= 0
        u, g, z1u = w; v = (A(F(3, 32)) - A(F(5, 2)) * t) * u * g + 7 * t * z1u; chk('oi3', u * v * v, arb('5.4') ** 2 * t * g)
for m in range(400): outer(cell(0, F(1, 256), m, 400), arb(1), arb(0), arb(0))
d = A(F(22, 25)); N = 8000; e0 = 1 / (F(51, 50) * 444) ** 2; e = A(e0 / 2) + I * A(e0 / 2)
for m in range(N):
    z = cell(0, 1, m, N); u = 1 - z; rho = A(F(51, 50)) + d * z; g = 1 + 3 * z + 6 * z * z; Zp = u ** 3 * g; Z1 = -30 * z * z * u * u / d; Z2 = -60 * z * u * (1 - 2 * z) / d ** 2
    outer(e, Zp, rho * Z1, rho ** 2 * Z2, (u, g, rho * (-30 * z * z / d)))
    chk('zCx', abs(-A(F(3, 2)) * Zp * Zp + 2 * Zp * rho * Z1), arb('6.9')); chk('za1', abs(4 * Z1 * (Z1 - A(F(5, 2)) / rho * Zp)), arb('26.8'))
    chk('za3', abs(4 * Z1 * Z2 - 5 / rho * (Zp * Z2 + 2 * Z1 * Z1) + A(F(35, 2)) / rho ** 2 * Zp * Z1), arb(66)); chk('za4', abs(Z2 * Z2 + A(F(35, 4)) / rho ** 2 * Zp * Z2 - 5 / rho * Z1 * Z2), arb(1200))
fields = 'i1 i2 i3 k1 k2 k3 p1 p2 c3 c4 c5 Cx oi1 oi2 oi3 ok1 ok2 ok3 op1 op2 oc3 oc4 oc5 zCx za1 za3 za4'.split(); assert set(best) == set(fields)
r = dict(cert='WtCert (P2W2/Wt.lean)', all=not bad, failed=sorted(set(bad)), cells=count, max_ratio={k: '%.6f' % best[k] for k in fields}); json.dump(r, open(sys.argv[1], 'w'), indent=0); print(json.dumps(r))
