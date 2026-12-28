"""Position chain `PosD` (P2W5/Pos.lean) in a table: numbers x m h c G r Rr eps tau eg n; clauses h0 jc rem x0 start step eg, checked with the numbers READ from the table.
theta: b.ft 0 = E.th, b.ft j = E.kap(j - 1).  thP k: polynomial of degree 11 in t = (x - m)/h; gP k: G k + e^{i c0} h (Q(t) - Q(t_k)), Q = sum E_i t^(i+1)/(i+1), E = expC (recursion of Pos.lean)."""
from c6base import *
from c6base import _int, up, dn
from tab import A as AQ, dys, exs, Chk
from fractions import Fraction as Fr
from math import factorial, perm
PADF = 1 + arb('1e-3')                                                                     # printed sups are padded by 1e-3 (R_WITN4 L-1): a checker with a coarser enclosure still passes
class ChkR(Chk):
    """Chk with room = lower(b)/upper(a) from the ends of the balls (R_WITN4 L-2)"""
    def le(s, n, a, b, strict=False, at=None):
        a, b = [v if isinstance(v, arb) else AQ(v) for v in (a, b)]; s.n[n] = s.n.get(n, 0) + 1
        if not ((a < b) if strict else (a <= b)): s.bad.setdefault(n, []).append(at)
        lo, hi = arb(b.lower()), arb(a.upper())
        if bool(lo > 0) and bool(hi > 0): s.room[n] = min(s.room.get(n, 9e99), float((lo / hi).lower()))
NT, DP = 24, 120; I_ = acb(0, 1); T12 = {12: 2048, 10: -6144, 8: 6912, 6: -3584, 4: 840, 2: -72, 0: 1}
def adn(v, k=DP): return dys(arb(v.mid()), k)
class Chain:
    """nodes: exact dyadic strings x_0 = 0 .. x_{N+1} (mode make), el: element of the cells, lo, hi: the interval that J_k must contain"""
    def __init__(s, E, tb, ck, jm, plan=None, pre='P'):
        s.E, s.tb, s.ck, s.jm = E, tb, ck, jm; s.N = int(tb.s(pre + '.N', lambda: str(len(plan) - 1))); ck.ok('pos.n', int(tb.s(pre + '.n', lambda: str(NT))) == NT); s.c = []; r_ = tb.a(pre + '.0.r', lambda: '0'); G = s.G(pre + '.0', acb(0)); x = tb.q(pre + '.0.x', lambda: '0'); ck.ok('pos.x0', x == 0); ck.le('pos.start', abs(G).upper(), r_)
        for k in range(s.N + 1):
            p = '%s.%d' % (pre, k); pl = plan[k] if plan else None; at = 'P%d' % k
            x1 = tb.q('%s.%d.x' % (pre, k + 1), lambda: dys(arb(pl[0].mid()), 60)); m = tb.q(p + '.m', lambda: dys((arb(pl[1]) + arb(pl[2])) / 2, 40)); h = tb.q(p + '.h', lambda: dys((arb(pl[2]) - arb(pl[1])) / 2 + arb(2) ** -39, 40))
            ck.ok('pos.h0', h > 0 and x <= x1 and m - h <= x and x1 <= m + h, at); mA, hA = AQ(m), AQ(h); e = int(tb.s(p + '.e', lambda: str(pl[3])))
            def coef():
                q = E.th(e, arb_series([mA, hA], 13)); q = [q[i] for i in range(13)]
                return [adn(q[i] - q[12] * F(T12.get(i, 0), 2048)) for i in range(12)]
            co = None
            if tb.mode == 'make': co = coef()
            c = [tb.a('%s.c.%d' % (p, i), lambda: co[i]) for i in range(12)]
            # jc: every element that meets J
            jv = [arb(0)] * (jm + 1); lo, hi = m - h, m + h; elA = 0
            for ee in range(max(0, e - 3), min(len(E.el), e + 4)):
                xl, hh = E.el[ee][:2]; a, b_ = xl, xl + hh
                if ee == 0: a = arb(-1)                                                    # the polynomial of element 0 continues to x < 0 (J of the first cell; b.ft there: the same polynomial)
                if bool(b_ < AQ(lo)) or bool(a > AQ(hi)): continue
                elA += 1
                if ee == e: y, rho = mA, hA
                elif ee > e: y, rho = E.el[ee][0], (AQ(hi) - E.el[ee][0]).upper()
                else: y, rho = b_, (b_ - AQ(lo)).upper()
                q = E.th(ee, arb_series([y, hA], 13)); t = arb_series([(y - mA) / hA, 1], 13); w = arb_series([c[-1]], 13)
                for v in reversed(c[:-1]): w = w * t + v
                D_ = [abs(q[i] - w[i]).upper() for i in range(13)]; z = arb(rho).upper().max(arb(0)) / hA
                for j in range(jm + 1): jv[j] = jv[j].max(sum((D_[i] * perm(i, j) * z ** (i - j) for i in range(j, 13)), arb(0)).upper() / hA ** j)
            ck.ok('pos.jc_cover', bool(E.el[max(0, e - 3)][0] <= AQ(lo) if e > 3 else True) and bool(AQ(hi) <= E.el[min(len(E.el) - 1, e + 3)][0] + E.el[min(len(E.el) - 1, e + 3)][1]), at)
            ep = [tb.a('%s.eps.%d' % (p, j), lambda: up(PADF * (jv[j] + arb('1e-60')), 4)) for j in range(jm + 1)]
            for j in range(jm + 1): ck.le('pos.jc_%d' % j, jv[j], ep[j], at=at)
            M = lambda R: sum((abs(c[i]) * arb(R) ** i for i in range(1, 12)), arb(0)).exp()
            Rr = tb.a(p + '.Rr', lambda: str(min((2, 3, 4, 6, 8, 12, 16, 24, 32), key=lambda R: float((2 * M(R) / arb(R) ** NT).log())))); tv = 2 * M(Rr) / Rr ** NT; tau = tb.a(p + '.tau', lambda: up(PADF * (tv), 4)); ck.le('pos.rem', 2, Rr, at=at); ck.le('pos.rem', tv, tau, at=at)
            Ec = [acb(1)]
            for n in range(NT - 1): Ec.append(I_ / (n + 1) * sum((c[i + 1] * (i + 1) * Ec[n - i] for i in range(min(n, 10) + 1)), acb(0)))
            z = dict(m=mA, h=hA, c=c, G=G, r=r_, eps=ep, tau=tau, E=Ec, u=e_i(c[0]), x=AQ(x), x1=AQ(x1), J=(lo, hi)); z['Q0'] = s.Q(z, AQ(x)); s.c.append(z); lam = (ep[0] + tau)
            eg = tb.a(p + '.eg', lambda: up(PADF * (r_ + lam * 2 * hA + arb('1e-60')), 4)); ck.le('pos.eg', r_ + lam * 2 * hA, eg, at=at); z['eg'] = eg
            if k < s.N:
                gn = s.g(k, AQ(x1)); G1 = s.G('%s.%d' % (pre, k + 1), gn); st = (abs(gn - G1) + r_ + lam * (AQ(x1) - AQ(x))).upper(); r1 = tb.a('%s.%d.r' % (pre, k + 1), lambda: up(PADF * (st), 4)); ck.le('pos.step', st, r1, at=at); r_, G = r1, G1
            x = x1
    def G(s, p, v): return acb(s.tb.a(p + '.Gx', lambda: adn(arb(v.real))), s.tb.a(p + '.Gy', lambda: adn(arb(v.imag))))
    def Q(s, z, x):
        t = (x - z['m']) / z['h']; v = acb(0)
        for i in range(NT - 1, -1, -1): v = v * t + z['E'][i] / (i + 1)
        return v * t * z['u'] * z['h']
    def g(s, k, x): z = s.c[k]; return z['G'] + (s.Q(z, x) - z['Q0'])
    def inJ(s, k, x): lo, hi = s.c[k]['J']; return bool(arb(x) >= AQ(lo)) and bool(arb(x) <= AQ(hi))
    def cells_of(s, x): return [k for k in range(s.N + 1) if s.inJ(k, x)]
    def th(s, k, x, j=0):
        """thP k j at an arb or a series"""
        z = s.c[k]; t = (x - z['m']) / z['h']; w = [z['c'][i] * perm(i, j) for i in range(j, 12)]
        if isinstance(x, arb_series):
            v = arb_series([w[-1]], x.prec)
            for u in reversed(w[:-1]): v = v * t + u
        else:
            v = w[-1]
            for u in reversed(w[:-1]): v = v * t + u
        return v / z['h'] ** j
    def dg(s, k, x, n):
        """re, im of the derivative of gP at the series x (length n): e^{i c0} sum E_i t^i"""
        z = s.c[k]; t = (x - z['m']) / z['h']; E = [z['u'] * e for e in z['E']]; re, im = [arb_series([f(E[-1])], n) for f in (lambda e: e.real, lambda e: e.imag)]
        for e in reversed(E[:-1]): re, im = re * t + e.real, im * t + e.imag
        return re, im
class Face:
    """the arc of cell k in the form of `End` for class Tip: th = thP k, g = gP k + error box (|components| <= 1.5 eg), kap = thP k (j + 1)"""
    def __init__(s, C): s.C = C; s.k = 0
    def th(s, e, x): return s.C.th(s.k, x)
    def kap(s, e, x, j=0): return s.C.th(s.k, x, j + 1)
    def g(s, e, x):
        z = s.C.c[s.k]; w = arb(0, 1) * z['eg'] * F(3, 2); m = arb(x.mid()); r = x - m; v = s.C.g(s.k, m)
        if not r == 0: P = acb(0); t = (x - z['m']) / z['h']; P = _h(z, t); v += P * r
        return v + acb(w, w)
def _h(z, t):
    v = acb(0)
    for e in reversed(z['E']): v = v * t + e
    return v * z['u']
