"""[exact rationals] level-4 ledger with the C1 bounds of CERTS_v3: quadratic form of Lemma 6.3 with D^2 share dd, total constant, chain n1..n3.
usage: lvl4_exact.py"""
from fractions import Fraction as Q
q = lambda s: Q(s)
K = [q('5.61'), q('10.4'), q('31.6'), Q(392), Q(2770)]; KK = [q('31.5'), q('71.3'), Q(262), Q(4340)]
s3, s4, s5 = q('0.94'), q('1.5'), q('2.2'); o1, o2, Dd, qR, dk = q('2.9'), q('7.3'), q('0.45'), q('3.55'), Q(62); r5, r4, r3 = Q(12), Q(17), Q(37)
P = lambda a, b: (Q(a), Q(b)); add = lambda *v: (sum(x[0] for x in v), sum(x[1] for x in v)); mul = lambda c, v: (c * v[0], c * v[1])
D, M2 = P(1, 0), P(0, 1)
M5 = P(1 / r5, (r5 + s3 + s4 + s5) * (r5 + s4 + s5) * (r5 + s5)); M4 = add(mul(1 / r4, M5), P(0, (r4 + s3 + s4) * (r4 + s4))); M3 = add(mul(1 / r3, M4), P(0, r3 + s3))
E = add(D, mul(2 * o1, M5), mul(o2, M4))
Pl = add(mul(KK[0], M4), mul(3 * KK[1] + 2 * K[0] * K[1], M3), mul(3 * KK[2] + 4 * K[1] ** 2 + 2 * K[0] * K[2] + 4 * qR * dk + KK[3], M2))
T = [Q(0)] * 3                                        # D^2, D M2, M2^2
def acc(c, a, b): T[0] += c * a[0] * b[0]; T[1] += c * (a[0] * b[1] + a[1] * b[0]); T[2] += c * a[1] * b[1]
acc(o2, M5, M5); acc(o2, M4, D); acc(1, E, Pl); acc(Dd, M4, M4); acc(12 * K[1] * K[2], M4, M3); acc(8 * (K[2] ** 2 + K[1] * K[3]), M4, M2); acc(6 * K[2] * K[3] + 2 * K[1] * K[4], M4, M2)
print('D^2 used by the form: %.5f' % T[0])
for dd in (Q(3, 4), Q(7, 10), q('0.65')):             # -D^2 + form <= -(1-dd) D^2 + C M2^2
    C = T[2] + T[1] ** 2 / 4 / (dd - T[0]); tot = 3 * C + Q(3, 2) * E[1] ** 2 + 150000
    print('share', dd, 'C %.4e' % C, 'total %.4e' % tot, 'ok <= 2e10:', tot <= Q(2 * 10 ** 10), 'E = %.4f D + %.4e M2' % E)
import math
def chain(N0, N4, s=(1.81, 2.47, 3.2)):
    n = [N0] + [N4] * 4
    for _ in range(4000):
        for a in (1, 2, 3): b = s[a - 1] * n[a - 1]; n[a] = min(n[a], (b + math.sqrt(b * b + 4 * n[a - 1] * n[a + 1])) / 2)
    return n
print('[float] chain final', ['%.4g' % v for v in chain(1.1e-12, 1.5e-6)], 'bootstrap', ['%.4g' % v for v in chain(2e-12, 3e-6)])
