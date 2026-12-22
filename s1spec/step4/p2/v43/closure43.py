"""v43 closure43.py: the closure of t7/closure_cert.py --nl with the omitted linear terms, everything in arb.
Q(z) - Ds - NL(z) - LIN(z) >= rho_c L(z); LIN = the terms of lin43.json:
  (E2)  eps G1 sqrt(Lam) (D4 + 2 Phi1 W3 + Phi2 B)
  (M)   |x_strip| <= mbar 3^(1/2) 1.001 (q0 sqrt(Lam) + q1 V0 + q2 V1 + q3 V2), coupled as every |x|: 3^(1/2) A + eps g2E B + mu g0 V0 + mu eps_I g2 Theta
  (I0)  mu G3 sqrt(Lam) V0                       (I2)  mu eps_I (G3 sqrt(Lam) Theta + cc V1 V2 + c0pp V0 V2)
  (E0)  0.083 sA0 A^2                            Theta = V4 + 2 Psi1 V3 + 2 c1W V2
sqrt(Lam) X <= (t/2) Lam + X^2/(2t).  Constants read from t7 are inflated (sups) / deflated (infs) by 1e-12: they come out of tip7/merge as
round-to-nearest sums and products of < 4000 nonnegative doubles (relative error < 4000 * 2^-53 < 1e-12).
usage: python3 -I closure43.py [--off]  (--off: no new terms, no inflation: reproduces the pinned rho_c) -> out/closure43[_off].json"""
import os, sys, json, math, hashlib
V43 = '/home/claude/s1spec/step4/p2/v43'; S4 = '/home/claude/s1spec/step4'
sys.dont_write_bytecode = True; sys.path[:0] = [S4 + '/t7']
import numpy as np
from scipy.optimize import minimize
from flint import arb, ctx
import closure_cert as CC
ctx.prec = 128
OFF = '--off' in sys.argv
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def up(v): return math.nextafter(float(arb(v).upper()), math.inf)
def dn(v): return math.nextafter(float(arb(v).lower()), -math.inf)
T7C = S4 + '/t7/constants.json'; NLP = S4 + '/t7/run_v2se/nl_terms.json' if OFF else V43 + '/out/nl_terms43.json'; LINP = V43 + '/out/lin43.json'
C = json.load(open(T7C)); NL = {r['id']: r for r in json.load(open(NLP))['intervals']}; LIN = json.load(open(LINP))['per_slab']
MU = C['meta']['closure']['mu_e']
EPS, EPSI, PHI1, PHI2 = arb('1e-5'), arb('3e-5'), arb('1.083'), arb('1.3')
SUPS = ('strip', 'sA0', 'G22', 'G12', 'G02', 'd3', 'd2', 'd1', 'a_f', 'b_f', 'c3', 'c2', 'c1', 'c0', 'Psi1', 'c1W', 'Cg0', 'Cg2', 'Gx'); INFS = ('om', 'th0', 'mu1', 'mu2')
def consts(cc):
    c = CC.interval_constants(C, cc)
    if OFF: return c
    for k in SUPS: c[k] = up(arb(c[k]) * (1 + arb('1e-12')))
    for k in INFS: c[k] = dn(arb(c[k]) * (1 - arb('1e-12')))
    c['C1'] = arb('0.5804')
    return c
CAP = dict(A=.01, B=.0125, V0=.0027, V2=.009, D4=2.5e-6, V4=2.7e-7)
CAP.update(W1=(CAP['A'] * CAP['B']) ** .5, W3=(CAP['B'] * CAP['D4']) ** .5, V1=(CAP['V0'] * CAP['V2']) ** .5, V3=(CAP['V2'] * CAP['V4']) ** .5)
def terms(c, cc):
    """[(coef arb >= 0 or the exact negative square, a, b)]: closure_cert.terms in arb, NL, LIN"""
    a_ = {k: arb(v) for k, v in c.items()}; mu = arb(repr(MU)); T = []
    add = lambda k, a, b: T.append((k, a, b))
    add(-a_['om'], 'A', 'A'); add(-a_['th0'], 'B', 'B'); add(a_['strip'], 'V0', 'V0'); add(a_['sA0'], 'A', 'A'); add(2 * a_['sA0'], 'A', 'W1')
    e = EPS
    add(-e / 2, 'D4', 'D4'); add(e * a_['G22'], 'B', 'B'); add(e * a_['G12'], 'W1', 'B'); add(e * (a_['G02'] + a_['Gx']), 'A', 'B')
    DEL = ((arb(1), 'D4'), (2 * PHI1, 'W3'), (PHI2, 'B')); TH = ((arb(1), 'V4'), (2 * a_['Psi1'], 'V3'), (2 * a_['c1W'], 'V2'))
    for dk, v in ((a_['d3'], 'V2'), (a_['d2'], 'V1'), (a_['d1'], 'V0')):
        for fk, w in DEL: add(e * dk * fk, v, w)
    add(-mu * a_['mu1'], 'V0', 'V0'); add(-mu / 2, 'V2', 'V2'); add(mu * a_['a_f'], 'W1', 'W1'); add(mu * a_['b_f'], 'B', 'B'); add(mu * a_['Cg0'], 'A', 'V0')
    m2 = mu * EPSI
    add(-m2 / 2, 'V4', 'V4'); add(-m2 * a_['mu2'], 'V2', 'V2')
    for lk, a in ((a_['c3'], 'D4'), (a_['c2'], 'W3'), (a_['c1'], 'B'), (a_['c0'], 'W1'), (a_['Cg2'], 'A')):
        for rk, b in TH: add(m2 * lk * rk, a, b)
    add(a_['th0'] / 4 if OFF else arb('0.025') / 4, 'B', 'B'); add(e / 8, 'D4', 'D4'); add(mu / 8, 'V2', 'V2'); add(m2 / 8, 'V4', 'V4')
    for k, a, b in NL[cc['id']]['terms']: add(arb(float(k)), a, b)
    if OFF: return T
    sl = [s for s in range(cc['slabs'][0], cc['slabs'][1] + 1) if s >= 2]; mx = lambda f: arb(max(f(s) for s in sl))
    def SL(k, X):                                                  # k sqrt(Lam) X
        t = arb(math.sqrt(.01 / CAP[X])); h = k * t / 2
        add(h, 'A', 'A'); add(h * EPS, 'B', 'B'); add(h * mu, 'V0', 'V0'); add(h * m2, 'V2', 'V2'); add(k / (2 * t), X, X)
    g1 = mx(lambda s: LIN[str(s)]['G1']); g3 = mx(lambda s: LIN[str(s)]['G3'])
    for fk, w in DEL: SL(e * g1 * fk, w)
    SL(mu * g3, 'V0')
    for rk, b in TH: SL(m2 * g3 * rk, b)
    add(m2 * mx(lambda s: LIN[str(s)]['cc']), 'V1', 'V2'); add(m2 * mx(lambda s: LIN[str(s)]['c0pp']), 'V0', 'V2')
    mb = mx(lambda s: C['slabs'][str(s)]['C3']['mbar']) * arb(3).sqrt() * arb('1.001'); q = [mb * mx(lambda s: LIN[str(s)]['q'][j]) for j in range(4)]
    F = lambda k: mx(lambda s: C['slabs'][str(s)]['farg'][k])
    for Y, k in [('A', arb(3).sqrt()), ('B', e * F('sqrt_lmax_G2E')), ('V0', mu * F('sqrt_lmax_G0'))] + [(b, m2 * F('sqrt_lmax_G2') * rk) for rk, b in TH]:
        SL(q[0] * k, Y)
        for a, qq in (('V0', q[1]), ('V1', q[2]), ('V2', q[3])): add(qq * k, a, Y)
    add(arb('0.083') * a_['sA0'], 'A', 'A')
    return T
def merge_terms(T):
    """add up equal pairs (keeps the negative squares first): fewer AM-GM parameters"""
    if OFF: return T
    d = {}; o = []
    for k, a, b in T:
        key = (a, b) if (b, a) not in d else (b, a)
        if key not in d: d[key] = arb(0); o.append(key)
        d[key] += k
    return [(d[k], *k) for k in o]
def optimise(T, c, x0=None):
    Tf = [(float(k.mid()), a, b) for k, a, b in T]; idx = CC.amgm_list(Tf); cf = {k: float(v) if not isinstance(v, arb) else float(v.mid()) for k, v in c.items()}
    f = lambda lt: -CC.rho_max(CC.build(Tf, cf, {i: math.exp(v) for i, v in zip(idx, lt)}), MU)
    best = None
    caps = np.array([math.log(CAP[Tf[i][2]] / CAP[Tf[i][1]]) / 2 for i in idx])
    for st in ([np.zeros(len(idx)) if x0 is None else x0, np.full(len(idx), -2.0), np.full(len(idx), 2.0)] if OFF else [-caps] + ([x0] if x0 is not None and len(x0) == len(idx) else [])):
        r = minimize(f, st, method='Nelder-Mead' if OFF else 'Powell', options=dict(maxiter=4000, xatol=1e-3, fatol=1e-7) if OFF else dict(maxiter=6, xtol=1e-3, ftol=1e-6))
        if best is None or r.fun < best.fun: best = r
    return -best.fun, best.x, idx
def certify(T, c, lt, idx, rho):
    tp = {i: float(math.exp(v)) for i, v in zip(idx, lt)}; ca = {k: arb(v) for k, v in c.items()}
    M = CC.build(T, ca, tp, R=arb); mu = arb(repr(MU)); L = [arb(1), EPS, arb(0), mu, mu * EPSI, arb(0)]
    return CC.ldl_pd([[-M[i][j] - (arb(rho) * L[i] if i == j else arb(0)) for j in range(6)] for i in range(6)]), tp
rows = []; x0 = None
for cc in C['certificates']:
    if cc['id'] not in NL: continue
    c = consts(cc); T = merge_terms(terms(c, cc)); r, lt, idx = optimise(T, c, x0 if not OFF else None); x0 = lt
    rc = math.floor(r * 0.995 * 1e5) / 1e5; ok, tp = certify(T, c, lt, idx, rc); assert ok, cc['id']
    rows.append(dict(id=cc['id'], slabs=cc['slabs'], rho_pinned=C['meta']['closure']['rho_c'][str(cc['id'])], rho_c=rc, rho_float=r, certified=ok, amgm_t=[tp[i] for i in idx], pairs=[[T[i][1], T[i][2]] for i in idx],
                     terms=[[up(k), a, b] for k, a, b in T]))
    print(cc['id'], cc['slabs'], 'rho', rows[-1]['rho_pinned'], '->', rc, ok, flush=True)
out = dict(args=dict(argv=sys.argv[1:], inputs={p: sha(p) for p in (T7C, NLP, LINP)}, code={p: sha(p) for p in (V43 + '/closure43.py', S4 + '/t7/closure_cert.py')}), mu_e=MU,
           rho_c_min=min(r['rho_c'] for r in rows), rho_c={str(r['id']): r['rho_c'] for r in rows}, all_certified=all(r['certified'] for r in rows), reproduces=(all(r['rho_c'] == r['rho_pinned'] for r in rows) if OFF else None), rows=rows)
json.dump(out, open(V43 + f"/out/closure43{'_off' if OFF else ''}.json", 'w'), indent=1); print('min rho_c', out['rho_c_min'], 'all certified', out['all_certified'], 'reproduces', out['reproduces'])
