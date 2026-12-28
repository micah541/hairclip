"""[cert] CylCert and NormCert (jets, pos, L2) of P2T/Cert.lean, P2T/Norms.lean (after c6tip.py, c6ray.py).   usage: c6cyl.py OUTFILE [--k0 q] (negative test: hull of kappa multiplied by q)
W a = w sg^a, n a = c6err.n;  U j, dg = the step functions U(j, .), delta(.) of c6err.py (cell Sobolev; cells p, q as listed there).  Hulls: polynomial range on 8 parts of every element at tc = 1, reflected beyond l.
All numbers of CylData are printed decimals; the inequalities are tested for these decimals."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6base import *
import c6err as ER, time
A_ = sys.argv[1:]; z1 = arb(0, 1); KQ = arb(A_[A_.index('--k0') + 1]) if '--k0' in A_ else arb(1); XB, Xm = arb(377000), arb(370100)
def Hp(t, q, K0, K1, K2, j): return {1: t, 2: q ** 3 * K0, 3: q ** 4 * (K1 + 3 * K0 ** 2 * t), 4: q ** 5 * (K2 + 10 * K0 * K1 * t + 12 * K0 ** 3 * t ** 2 + 3 * K0 ** 3 * q ** 2)}[j]
def Rp(t, q, K0, K1, K2): return 15 * K0 * K2 * t + 10 * K1 ** 2 * t + 19 * K0 ** 2 * K1 * q ** 2 + 86 * K0 ** 2 * K1 * t ** 2 + 60 * K0 ** 4 * t ** 3 + 45 * K0 ** 4 * t * q ** 2
if __name__ == '__main__':
    t0 = time.time(); E = End(); P, PB, R = frameP(); xc, L = PB[0], PB[1]; be = S1P.thinf - arb.pi() / 2; er = e_i(-be); ray = json.load(open(os.path.join(OUT, 'c6ray.json'))); X1 = arb(ray['X1']); X0 = arb(ray['X0'])
    hull = []
    for e, (xl, h, th, k0) in enumerate(E.el):
        ps = [k0]
        for _ in range(3): ps.append(ps[-1].derivative() * (2 / h))
        for i in range(8): s = ball(arb(-1) + F(i, 4), arb(-1) + F(i + 1, 4)); hull.append((float((xl + h * F(i, 8)).lower()), float((xl + h * F(i + 1, 8)).upper()), [abs(p(arb_poly([arb(s.mid()), 1]))(arb(0, 1) * arb(s.rad()))).upper() for p in ps]))
    def sups(a, b):
        r = [arb(0)] * 4
        for u, v, k in hull:
            if v >= a - 1e-3 and u <= b + 1e-3: r = [x.max(y) for x, y in zip(r, k)]
        return [(r[0] * KQ).upper()] + r[1:]
    def yhi(x): e = E.idx(x); return (((E.g(e, arb(x)) - acb(xc, 0)) * er / L).real + ER.delta(x) / L.lower()).upper()
    def below(y):                                                                   # largest integer x with admissible y(x) <= y (stated for this x only)
        x = int(y) + 30
        while not yhi(float(x)) <= y: x -= 1
        return x
    out = {}; ok = {}
    def fam(nm, a, b, Lr, X, G, thr):
        k = sups(a - float(G), min(b + float(G), float(E.l))); lo, hi = a - float(G), b + float(G); k0, k1, k2 = [arb(up(k[j] + ER.U(j + 1, lo, hi), 5)) for j in range(3)]
        s = (k[3] * (2 * G).sqrt()).upper(); m = ER.wmin_om(4, lo, hi).sqrt().lower(); e3 = arb(up((s + ER.n[4] / m) ** 2, 5)); r0, r1 = arb(dn(1 / (Lr * L), 10)), arb(up(1 / (Lr * L), 10))
        c = 1 - (k0 * G) ** 2 / 2; Q = arb(up(1 / c, 8)); K0, K1, K2 = arb(up(k0 / r0, 6)), arb(up(k1 / r0 ** 2, 6)), arb(up(k2 / r0 ** 3, 6)); T_ = Q * k0 * G; B = {j: Hp(T_, Q, K0, K1, K2, j) for j in (1, 2, 3, 4)}
        t = dict(rng=lo >= 0 and bool(b + G <= XB), Q=bool(Q * c >= 1), reach=bool(X < r0 * G * c), kap=bool(k0 <= K0 * r0 and k1 <= K1 * r0 ** 2 and k2 <= K2 * r0 ** 3), speed=bool(r0 <= (1 / (Lr * L)).lower() and (1 / (Lr * L)).upper() <= r1)); rm = {}
        def le(n_, v, w): t[n_] = bool(v <= w); rm[n_] = [up(v, 5), w.str(5, radius=False), '%.3f' % float(w / v)]
        if thr == 'K4': le('nK4', B[4], F(6, 100))
        else:
            s0, m2, n3, M = [F(*v) for v in thr]; B5 = 2 * Q ** 11 * (e3 / r0 ** 7 + 2 * G * r1 * Rp(T_, Q, K0, K1, K2) ** 2); le('s0', B[1], s0); le('m2', B[2], m2); le('n3', 2 * X * B[3] ** 2, n3 ** 2); le('M5', B5, M ** 2)
            for j in B: le(f'M{j}', B[j], M)
        ok[nm] = all(t.values()); out[nm] = dict(a=str(a), b=str(b), k0=up(k0, 5), k1=up(k1, 5), k2=up(k2, 5), e3=up(e3, 5), G=G.str(6, radius=False), r0=r0.str(12, radius=False), r1=r1.str(12, radius=False), Q=Q.str(10, radius=False), kap0=K0.str(8, radius=False), kap1=K1.str(8, radius=False), kap2=K2.str(8, radius=False), tests=t, rooms=rm,
          parts=dict(base=[up(v, 4) for v in k], change=[up(ER.U(j, lo, hi), 4) for j in (1, 2, 3)], s=up(s, 4), n4_over_m=up(ER.n[4] / m, 4)))
    bX = int(float(X1)) + 1; aK, aC, aF = below(200), below(300), below(490); y_at = {n_: up(yhi(float(x)), 7) for n_, x in (('K', aK), ('C', aC), ('F', aF))}
    fam('cK', aK, bX, 50, 3, arb('150.3'), 'K4'); fam('cC', aC, bX, 50, 3, arb('150.3'), ((8, 100), (3, 100), (4, 1000), (12, 100))); fam('cF', aF, 370100, 113, 2, arb('226.6'), ((8, 100), (4, 100), (4, 1000), (15, 100)))
    ok.update(inX=bool(X0 <= aK and aF <= X1), top=bool(X1 <= bX), Xm=bool(E.l * (1 + F(5, 10 ** 5)) <= Xm), X1_le_l=bool(X1 <= E.l * (1 - F(5, 10 ** 5))), XB=bool(XB <= F(102, 100) * E.l * (1 - F(5, 10 ** 5))), U_table=len(ER.UU) == 4 and ER.TT[-1] >= 377000.)
    o = dict(cert='CylCert, NormCert', XB='377000', Xm='370100', l=E.l.str(15, radius=False), n=[up(v, 6) for v in ER.n], nF_exact=['1.1e-12', '4.14564e-11', '1.48725e-9', '4.96702e-8', '1.5e-6'], y_at_a=y_at, families=out, ok=ok, all=all(ok.values())); json.dump(o, open(A_[0], 'w'), indent=0); print(json.dumps(o), round(time.time() - t0, 1), 's')
