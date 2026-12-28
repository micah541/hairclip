"""(a) thin rows: other free choices of (grid, slack); (b) `form` of P1X.Rate sampled in floating point from first principles; (c) negative tests, own program and rate_f.certify"""
from base import *
import numpy as np, rate as rt, random, sys
res = {}; k, q = int(sys.argv[1]), int(sys.argv[2])
j, _ = rec(k); pr, C = cen(k, j); Qn = j['Q']; mu = j['N'][q]['mu']; S = rt.Fl(C, pr); K = S.K; M = S.M; Cf = np.array([[float(Q(v, 2 ** pr)) for v in r] for r in C]); n = np.arange(1, M + 1)
def run(sp, step, sl, r=0, mu=mu, H_=None):
    dl = Q(2, Qn) / (2 * sp); sm = Q(2 * q, Qn) - 1 + (2 * r + 1) * dl; S.time(sm, dl, H_ or rt.grid(60.) * (1 if step >= .1 else 2) // 2); k_ = S.Kx; st = dict(w=(9e9,), rel=0., pd=9e9, cells=0, dg=[sl[0] * k_ ** 4, sl[1] * k_ ** 2, sl[2] * k_ ** 3, sl[3] * k_ ** 3]); p = rt.propose(S, mu, step, sl)
    qq = [1 / math.sqrt(x) for x in st['dg']]; return (rt.RDok(S, mu, *p, qq, st) if p else 'blowup'), st, p, qq, sm, dl
for lv in range(0, 9):
    sp, step, sl = rt.LAD[lv]; w = [run(sp, step, sl, r) for r in range(sp)]; print('ladder', lv, 'sp', sp, 'ok', all(x[0] is None for x in w), 'min pivot/slack', min(x[1]['w'][0] for x in w), 'min pivot/diag', min(x[1]['pd'] for x in w), 'rel rad', max(x[1]['rel'] for x in w), [x[0] for x in w if x[0]][:1], flush=True)
    if all(x[0] is None for x in w): good = (sp, step, sl)
sp, step, sl = good; e, st, p, qq, sm, dl = run(sp, step, sl); assert e is None; xi, V, V1, V2 = p; H_ = S.H
# (b)
rng = np.random.default_rng(4); worst = -9; eps = 1 / 1024
for _ in range(4000):
    c = rng.integers(len(xi) - 1); t = rng.uniform(-1, 1); u = rng.uniform(-1, 1); s = float(sm) + float(dl) * u; x = math.pi * (xi[c] + xi[c + 1]) / (2 * H_); hw = math.pi * (xi[c + 1] - xi[c]) / (2 * H_); X = x + hw * t
    a = np.cos(np.arange(K + 1) * math.acos(s)) @ Cf; k0 = 1 + (a * n * np.cos(n * X)).sum(); k1 = -(a * n ** 2 * np.sin(n * X)).sum(); k2 = -(a * n ** 3 * np.cos(n * X)).sum(); mm = (a ** 2 * n.astype(float) ** 4).sum() / 2
    P = np.zeros((4, 4)); dP = np.zeros((4, 4))
    for i in range(4):
        for m in range(4):
            i_, m_ = min(i, m), max(i, m); A_ = np.array([[(-1) ** e for e in range(6)], [1] * 6, [e * (-1) ** (e - 1) if e else 0 for e in range(6)], range(6), [e * (e - 1) * (-1) ** e for e in range(6)], [e * (e - 1) for e in range(6)]], float)
            co = np.linalg.solve(A_, [V[c][i_, m_], V[c + 1][i_, m_], hw * V1[c][i_, m_], hw * V1[c + 1][i_, m_], hw ** 2 * V2[c][i_, m_], hw ** 2 * V2[c + 1][i_, m_]]); P[i, m] = sum(co[e] * t ** e for e in range(6)); dP[i, m] = sum(e * co[e] * t ** (e - 1) for e in range(1, 6)) / hw
    # quadratic form in (y0..y3, v), Level0.lean Rate.form literally: y' = (y1, v, k0 y0, y2)
    D = np.zeros((4, 5)); D[0, 1] = 1; D[1, 4] = 1; D[2, 0] = k0; D[3, 2] = 1; E = np.eye(4, 5); B = E.T @ dP @ E + D.T @ P @ E + E.T @ P @ D; B[4, 4] -= 1 - eps; B[0, 4] -= k0 ** 2 / 2; B[4, 0] -= k0 ** 2 / 2; B[2, 4] -= k1; B[4, 2] -= k1; B[0, 0] += k1 ** 2 / 2 + k0 * k2 + mm / 2 - mu
    B = (B + B.T) / 2; g = np.array([S.Kx ** -2, S.Kx ** -1, S.Kx ** -1.5, S.Kx ** -1.5, 1.]); worst = max(worst, np.linalg.eigvalsh(B * np.outer(g, g))[-1])
print('form sampled: largest scaled eigenvalue', worst, '(must be <= 0)', flush=True)
# (c)
N0 = lambda: dict(w=(9e9,), rel=0., pd=9e9, cells=0, dg=st['dg'])
def t(nm, f):
    try: r = f()
    except Exception as ex: r = 'raised ' + type(ex).__name__ + ' ' + str(ex)[:40]
    print('neg', nm, '->', r, flush=True); assert r is not None
c = len(xi) // 3
def pert(A, f): B = A.copy(); f(B); return B
sys.path.insert(0, T + 'P1FIN/scripts'); import rate_f as rf
s2 = rf.Slab(C, pr); s2.cell(sm, dl, 2 * H_)
def au(xi_=xi, V_=V, V1_=V1, V2_=V2, mu_=mu, s_=s2): r = rf.certify(s_, mu_, xi_, V_, (V1_, V2_), sl); return None if r[0] else r[1]
print('author on the same data ->', au(), 'positive', flush=True); assert au() is None
def bump(B): B[c][0, 0] += 3e-3 * S.Kx ** 3
def nanv(B): B[c][2, 3] = float('nan')
def sgn(B): B[0][1, 1] = abs(B[0][1, 1]) + 1
def flip(B): B[:] = -B
for nm, a in (('mu -1%', dict(mu_=mu - abs(mu) * .01 - .02 * S.Kx ** 4)), ('mu nan', dict(mu_=float('nan'))), ('V bump', dict(V_=pert(V, bump))), ('V nan', dict(V_=pert(V, nanv))), ('V left sign', dict(V_=pert(V, sgn))), ('V1 flipped', dict(V1_=pert(V1, flip))), ('grid first', dict(xi_=[2] + xi[1:])), ('grid end', dict(xi_=xi[:-1] + [xi[-1] - 2])), ('grid order', dict(xi_=xi[:c] + [xi[c + 1], xi[c]] + xi[c + 2:]))):
    f = lambda xi_=xi, V_=V, V1_=V1, V2_=V2, mu_=mu: rt.RDok(S, mu_, xi_, V_, V1_, V2_, qq, N0()); t('own ' + nm, lambda: f(**a)); t('author ' + nm, lambda: au(**a))
x = arb(0, 1) ** 2; print('python-flint (0 +- 1)**2 =', x, 'finite', x.is_finite())
rc = (xi[c] + xi[c + 1]) // 2          # a cell centre (index 5, used in try 1, is not read by any cell)
for nm, attr, own, p in (('k0', 'F', 'u', 1), ('k1 jet', 'F', 'u', 7), ('a1', 'G', 'd', 2)):
    o1 = getattr(s2, attr)[p][rc]; o2 = getattr(S, own)[p][rc]; getattr(s2, attr)[p][rc] = arb('nan'); getattr(S, own)[p][rc] = arb('nan')
    t('author nan ' + nm, lambda: au()); t('own nan ' + nm, lambda: rt.RDok(S, mu, xi, V, V1, V2, qq, N0())); getattr(s2, attr)[p][rc] = o1; getattr(S, own)[p][rc] = o2
o = s2.me; s2.me = arb('nan'); t('author nan me', lambda: au()); s2.me = o; o = s2.mv; s2.mv = arb('nan'); t('author nan mv', lambda: au()); s2.mv = o
o = s2.lr[2]; s2.lr[2] = arb('nan'); t('author nan lr', lambda: au()); s2.lr[2] = o; assert au() is None; print('extra done')
import fcore as fc
for nm, f in (('le nan', lambda: fc.le(arb('nan'), arb(1))), ('lt nan', lambda: fc.lt(arb(0), arb('nan'))), ('sq nan', lambda: fc.sq(arb('nan')))):
    try: f(); print('NOT rejected', nm)
    except ArithmeticError: print('fcore', nm, 'raises')
print('fcore.sq(0 +- 1) =', fc.sq(arb(0, 1)), ' own S2 =', S2(arb(0, 1)))
