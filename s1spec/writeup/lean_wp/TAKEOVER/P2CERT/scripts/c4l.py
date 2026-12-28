"""[cert] Level 4, bootstrap, and BaseCert scalar/interface clauses in the exact form of Lean (P2/Boot.lean, P2/BootAt.lean, P2/Arith4.lean, P2A/BaseCert.lean, P2A/Run.lean, P2A/Assembly.lean),
as frozen in P2L1/LOG.md (Dec 25, 2026): `Maj.OK`, `SupCert`, `Cert0N` (including gk <= 19/10, m <= 1), `Cert4`, `FullNum`, `Arith4` (per-slab Young tuple Q : P2.C4, moved-derivative gx'),
`Arith0`, `JointCert` (with nD0 = 1e-27, nD4 = 2e-15), `jointX`, `jointLam`, `the`, `size`, `fin`, `finL`, `finLam`, `finWt`, `SwitchCert`, and the closing inequalities of `p2_bounds` and `final_norms`.
Input (certified): w4.json, c0.json, c1_run1.jsonl, c1x_run1.jsonl, c1k.json, c3_run1.jsonl, c1j_run1.jsonl, c5.json, c6tip.json, c6ray.json, c6cyl.json, c7_run1.json, and base(2..180) headers.
usage: c4l.py OUTFILE [--A4 q] (negative test: box number A4 multiplied by q)"""
import sys, os, re; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
_a = sys.argv; OUTF = _a[1]; NEG = _a[_a.index('--A4') + 1] if '--A4' in _a else None; sys.argv = [_a[0]]
from quad import *
from fractions import Fraction as Q
from bisect import bisect_right
import c4a, math
from scipy.optimize import minimize

qs = lambda s: Q(str(s)); ar = lambda q: arb(fmpq(q.numerator, q.denominator)); J = lambda f: json.load(open(os.path.join(OUT, f))); JL = lambda f: [json.loads(l) for l in open(os.path.join(OUT, f))]
w4 = J('w4.json'); assert w4['all'] and w4['shrink'] is None; V = {k: qs(v) for k, v in w4['need'].items()}; Vf = {k: float(v) for k, v in V.items()}
A0, A4, W, de, Kp = Q('1.1e-12'), Q('1.4e-6') * (qs(NEG) if NEG else 1), Q('5e-5'), Q('3.5e-14'), Q(10)
al, be, PHI = Q(8, 100), Q(5, 100), Q('4.12e-26'); m, n = Q(17, 100), Q(9, 20); nf = float(n)
Cc, PHI4, eta4 = Q(48 * 10 ** 9), Q('7e-15'), Q(1, 10)
nY0, nD0, nD4 = Q('1.0302e-24'), Q('1e-27'), Q('2e-15')
N4_END = Q('1.35e-6')
NF = [Q('1.1e-12'), Q('4.14564e-11'), Q('1.48725e-9'), Q('4.96702e-8'), Q('1.5e-6')]
LMAXF, XMF, XBF = Q('6.49201905343e-5'), Q(370100), Q(377000)

def ru(x, d=6):
    """float -> rational a little above, d digits"""
    return Q('%.*e' % (d - 1, x * (1 + 10. ** -(d - 1))))

# (1) chain: strict supersolution
a = [float(A0) ** (1 - t) * float(A4) ** t for t in (0, .25, .5, .75, 1)]; s = [None] + [1.0002 * float(V[f's{j}']) for j in (1, 2, 3)]
for _ in range(20000):
    for j in (1, 2, 3): a[j] = (s[j] * a[j - 1] + math.sqrt((s[j] * a[j - 1]) ** 2 + 4 * a[j - 1] * a[j + 1])) / 2
A1, A2, A3 = (ru(a[j], 7) for j in (1, 2, 3)); AA = [A0, A1, A2, A3, A4]
okS = all(AA[j] > 0 for j in range(5)) and (0 < W <= Q(1, 100)) and (de >= 0) and all(V[f'k{j}'] >= 0 for j in (1, 2, 3)) and all(AA[j - 1] * AA[j + 1] + V[f's{j}'] * AA[j - 1] * AA[j] < AA[j] ** 2 for j in (1, 2, 3))
CU = [None] + [V[f'k{j}'] * AA[j] ** 2 + 2 * AA[j] * AA[j + 1] for j in (1, 2, 3)]

# (2) table of U_a on cells (piecewise-constant majorants => interval integrable iU, iU2 on [0, 1.9 l])
Tn = [i / 16 for i in range(16 * 60 + 1)]
while Tn[-1] < 7.2e5: Tn.append(Tn[-1] * 1.01)
br = lambda b: 7 if b > 16 else max([i for i in range(8) if float(ND[i].p) < b] or [0])
wv = lambda x: (-phi(arb(x), br(x))).exp(); M = len(Tn) - 1; wlo = [fin(wv(Tn[i + 1]).lower()) for i in range(M)]; wup = [fin(wv(x).upper()) for x in Tn[:-1]]
slo = [sig(arb(x)).lower() for x in Tn[:-1]]; sup_ = [sig(arb(x)).upper() for x in Tn[1:]]
UT = [None] + [[fin((ar(CU[j]) / (wlo[i] * slo[i] ** j * slo[i].sqrt())).sqrt().upper()) for i in range(M)] for j in (1, 2, 3)]
def look(t, lo, hi):
    i0, i1 = max(bisect_right(Tn, lo) - 1, 0), min(bisect_right(Tn, hi), M); assert Tn[i0] <= lo and hi <= Tn[i1]; return fmax(t[i0:i1])
KX = [arb(v) for v in J('c1k.json')['Kmax']]; KFAR = arb(J('c1k.json')['Kfar']); assert len(KX) == 640 and J('c1k.json')['slabs'] == [2, 180]
K = [arb(v) for v in ('5.61', '10.4', '31.6', '392', '2770')]; hs = lambda s_, e: s_.sqrt() ** e if e >= 0 else 1 / s_.sqrt() ** (-e)
kb = lambda j, slow: (K[j] * hs(slow, -(j + 1))).upper()
class Acc:
    def __init__(s): s.d = {}
    def r(s, nm, v): s.d[nm] = amax(s.d.get(nm), fin(v.upper()))
def terms(R, sl, su, u):
    k = lambda j, e: (K[j] * (hs(su, e - (j + 1)) if e >= j + 1 else hs(sl, e - (j + 1)))).upper(); _, u1, u2, u3 = u; p = lambda e: hs(su, e)
    R.r('d4', p(1) * u1); R.r('d3', 4 * k(0, 3) * u2 + 6 * u1 * k(1, 3) + 6 * p(3) * u1 * u2); R.r('d2', 4 * k(1, 4) * u2 + 2 * p(4) * u2 * u2 + 6 * u1 * k(2, 4))
    R.r('d1', 2 * k(1, 4) * u3 + 2 * u2 * k(2, 4) + 2 * p(4) * u2 * u3 + u1 * k(3, 4)); R.r('da', 2 * (k(1, 5) * u3 + u2 * k(2, 5) + p(5) * u2 * u3)); R.r('X', 2 * k(1, 0) * u2 + u2 * u2); R.r('m', u1)
core = [Acc() for _ in range(M)]; cum = [dict(rm=arb(0), iq=arb(0), w1=arb(0), u2=arb(0), f=arb(0))]
for i in range(M):
    u = [None] + [UT[j][i] for j in (1, 2, 3)]; terms(core[i], slo[i], sup_[i], u); h = arb(Tn[i + 1]) - arb(Tn[i]); c = cum[-1]
    cum.append(dict(rm=c['rm'] + core[i].d['X'] * h, iq=c['iq'] + u[2] ** 2 / wlo[i] * h, w1=c['w1'] + wup[i] * h, u2=c['u2'] + u[2] ** 2 * h, f=c['f'] + wup[i] * (c['u2'] + u[2] ** 2 * h) ** 2 * (KX[i] if i < 640 else KFAR) ** 2 * h))
pre = []
for i in range(M): pre.append({k: (v if i == 0 else fmax([v, pre[-1][k]])) for k, v in core[i].d.items()})
C1 = {d['slab']: d for d in JL('c1_run1.jsonl')}; CX = {d['slab']: d for d in JL('c1x_run1.jsonl')}; C3 = {d['slab']: d for d in JL('c3_run1.jsonl')}; CJ = {d['joint']: d for d in JL('c1j_run1.jsonl')}
IDS = list(range(2, 181)) if '--partial' not in _a else [i for i in range(2, 181) if i in CX]
for D in (C1, CX, C3): assert all(D[i]['ok'] is True or (isinstance(D[i]['ok'], dict) and all(D[i]['ok'].values())) for i in IDS)
assert set(CJ) == set(range(2, 180)) and all(d['ok'] for d in CJ.values())
NR = 88; de3 = ar(1000 * de)

# |ph + x/(8 sg)| <= 1.21 and x |..| <= 20 (for `damp`)
okP = True
for j_ in range(7):
    for q_ in range(400):
        x_ = arb(ND[j_]) + (arb(ND[j_ + 1]) - arb(ND[j_])) * (F(2 * q_ + 1, 800) + arb(0, 1) * F(1, 800)); v_ = abs(-dphi(x_, j_) + x_ / (8 * sig(x_))); okP &= bool(v_ < arb('1.21')) and bool(x_ * v_ < 20)

def kfks_gen(r, G, Vd, nv):
    r3, r4, r5, h1, h2, h3 = r; p1, p2, s3, s4, s5 = Vd['p1'], Vd['p2'], Vd['c3'], Vd['c4'], Vd['c5']; g1, g2, g3, g4, a2 = (G[k] for k in ('g1', 'g2', 'g3', 'g4', 'a2'))
    e5 = 1 / r5; f5 = (r5 + s3 + s4 + s5) * (r5 + s4 + s5) * (r5 + s5); e4 = e5 / r4; f4 = f5 / r4 + (r4 + s3 + s4) * (r4 + s4); e3 = e4 / r3; f3 = f4 / r3 + (r3 + s3)
    uD = 1 + 2 * p1 * e5 + p2 * e4; uF = 2 * p1 * f5 + p2 * f4; hD = g4 * e4 + g3 * e3; hF = g4 * f4 + g3 * f3 + (g2 + G['kk2'] * G['qJ']) + g1
    cDD = p2 * e5 ** 2 + p2 * e4 + uD * hD + 3 * a2 * (e4 * e3) + nv * e4 ** 2
    cDF = 2 * p2 * e5 * f5 + p2 * f4 + uD * hF + uF * hD + 2 * a2 * (e5 + p1 * e4) + 3 * a2 * (e4 * f3 + f4 * e3) + 2 * nv * e4 * f4
    cFF = p2 * f5 ** 2 + uF * hF + 2 * a2 * (f5 + p1 * f4) + 3 * a2 * (f4 * f3) + nv * f4 ** 2
    return cDF ** 2 / (4 * h1) + cFF + h3 * uF ** 2, uD ** 2 / (4 * h2) + 1 / (4 * h3), cDD + h1 + h2

def opt_slab(G):
    """deterministic float search for per-slab Young parameters (r3, r4, r5, eta1, eta2, eta3), verified in exact rationals"""
    Gf = {k: float(v) for k, v in G.items()}; phi4_f = float(PHI4)
    def val(p):
        Kf, Ks, cd = kfks_gen([math.exp(t) for t in p], Gf, Vf, nf)
        ph = Kf * Gf['dF'] + 2 * Ks * Gf['R2'] ** 2
        return math.log(Kf) + 1e4 * max(0.0, cd - 0.9995) + 1e4 * max(0.0, ph / (0.98 * phi4_f) - 1.0)
    p = [math.log(x) for x in (28.0, 15.0, 10.0, 0.75, 0.15, 0.03)]
    for _ in range(4):
        p = minimize(val, p, method='Nelder-Mead', options=dict(maxiter=4000, maxfev=6000, xatol=1e-7, fatol=1e-8)).x
    rq = [Q('%.5g' % math.exp(t)) for t in p]
    return rq, kfks_gen(rq, G, V, n)

def slab(i):
    d = C1[i]; l0, l1 = qs(d['l'][0]), qs(d['l'][1]); L0, L1 = ar(l0), ar(l1); f0, f1 = float(L0.lower()) * (1 - 1e-14), float(L1.upper()) * (1 + 1e-14); ok = {}; nm = {k: qs(v) for k, v in d['norms'].items()}; z = {k: qs(v) for k, v in d['zone'].items()}
    wl0, wl1 = (-phi(L0, 7)).exp(), (-phi(L1, 7)).exp()
    mub = ru(float(((2 / L0 * ar(A0 ** 2) + 2 * ar(A0 * A1)) / wl1).sqrt().upper()), 5); ok['mu'] = bool(2 / L0 * ar(A0 ** 2) + 2 * ar(A0 * A1) <= wl1 * ar(mub ** 2))
    km = Q(189, 10) / l1; Lbr = (ar(mub) + de3) * (wl0 / wl1).sqrt()
    ok['pos'] = de + mub < km * W / 2 * l0; ok['kap'] = bool(look(UT[1], f0 * (1 - float(W) * 1.01), f1 * (1 + float(W) * 1.01)) <= ar(Q(1, 10) / l1))
    R = Acc(); e = bisect_right(Tn, 1.02 * f1 * (1 + 1e-14)); assert e < M
    for k_, v in pre[e].items(): R.r(k_, v)
    rm, iq, z2 = cum[e + 1]['rm'], cum[e + 1]['iq'], arb(0); win = 2 * float(W) * f1 * 1.01; kk = Kp * nm['xk']
    for q in range(NR):
        r0, r1 = 1.02 + .88 * q / NR - 1e-13, 1.02 + .88 * (q + 1) / NR + 1e-13; ylo, yhi = (2 - r1) * f0, (2 - r0) * f1; sw = sig(arb(ylo - win)).lower(); u = [None]
        for a_ in (1, 2): u.append((look(UT[a_], ylo, yhi) + 2 * (kb(a_, sw) + look(UT[a_ + 1], ylo - win, yhi + win)) / ar(km) * Lbr).upper())
        u.append(look(UT[3], r0 * f0, r1 * f1)); sl, su = sig(arb(r0 * f0)).lower(), sig(arb(r1 * f1)).upper(); Rz = Acc(); terms(Rz, sl, su, u)
        for k_, v in Rz.d.items(): R.r(k_, v)
        ln = (arb(r1) - arb(r0)) * L1; rm += Rz.d['X'] * ln; z2 += u[2] ** 2 * ln; iq += u[2] ** 2 * phi(arb(r1 * f1), 7).exp() * ln
    sl_ = [(2 * look(UT[j], .1 * f0 - win, .98 * f1 + win) * L0 ** j).upper() for j in (1, 2, 3)]
    ok['slack'] = all(bool(v <= arb(b)) for v, b in zip(sl_, ('.0022', '5', '14000'))); ok['window'] = float(CX[i]['min_zone_width_over_l']) / d['grid'][1] > 2.02 * float(W) * f1 / f0
    D = {k_: qs(up(v, 6)) for k_, v in R.d.items()}; rmq = qs(up(rm, 6)); q2 = qs(up(iq.sqrt(), 6)); Gm = kk * A0; fq = qs(up(cum[e + 1]['f'].sqrt() + ar(nm['kz']) * (cum[e + 1]['u2'] + z2), 6))
    G = dict(g4=(Q('5.61') + D['d4']) ** 2, g3=Q('143.5') + D['d3'], g2=Q(573) + D['d2'], g1=Q('40.5') + D['d1'], a2=Q(448) + D['da'], qJ=2 * nm['dk'] + q2)
    ok['damp'] = Q(7, 2) * (D['X'] + Gm) + (Q(121, 100) * rmq + 20 * Gm) / 2 <= Q(18, 100) - m; ok['cut'] = rmq + Gm * Q(19, 10) * l1 <= Q(1, 100)
    ok['gk'] = nm['xk'] <= Q(19, 10); ok['m1'] = D['m'] <= Q(1); ok['size'] = (l1 <= Q(371000)) and (qs(d['sup_k0']) <= Q(9)) and bool(K[0] <= arb(9))
    C = dict(nm); C.update(z); C.update(km=Q('5.61'), l=l0, Cx=Q(c4a.W['values']['Cx']), q=Q(c4a.W['values']['q']) + 2 * z['d1'], Nb=A0, m=D['m'], rm=rmq, sm=fq, kw=Q(1), s1=qs(C3[i]['n1']), s2=qs(C3[i]['n2']))
    Y, (v, y0, y1, q1) = c4a.search(C); chk = c4a.check(C, Y, y0, y1, q1); ok['Arith0'] = (y0 > 0 and y1 > 0 and q1 > 0) and all(x <= y for x, y in chk.values()); s_, s5_, t = Y
    H1, H2 = C['H1'] ** 2, C['H2'] ** 2; lam0, lam1 = Q(101, 100) * (2 / l0 + t), Q(101, 100) / t; kap = Q(27, 100); dl = 101 * Q('8e-8') * (1000 * de) ** 2
    kF = max((3 + 2 * H1 * lam1) / 2, (3 + 2 * H1 * lam1) * (Q(1, 2) + kap) + 2 * H1 * lam0, 3 + H2 * lam1, 2 * H2 * (lam0 + lam1 * (Q(1, 2) + kap))); dF = max(2 * H1 * dl, 2 * H2 * dl)
    G.update(kk2=nm['qR'], gx=nm['qF'], R2=qs(C3[i]['n3']), gk=nm['xk'], kF=kF, dF=dF)
    return ok, G, chk, dict(Y=[str(x) for x in (*Y, y0, y1, q1)], mub=str(mub), rm=up(rm, 4), f=float(fq), m=up(R.d['m'], 4), q2=up(iq.sqrt(), 4), slack=[up(v, 4) for v in sl_], d={k_: up(v, 3) for k_, v in R.d.items()}, wl=dn(wl1, 4))

if __name__ == '__main__':
    rows = {i: slab(i) for i in IDS}; Gx = {k: max(r[1][k] for r in rows.values()) for k in rows[2][1]}
    out_rows = []; allok = True; g0 = lambda G: Kp * G['gk']; mg = {}
    for i in IDS:
        ok, G, chk, inf = rows[i]
        rq, (Kf, Ks, cd) = opt_slab(G)
        qpos = all(x > 0 for x in rq) and Kf > 0 and Ks > 0 and G['kF'] > 0 and G['dF'] > 0 and m > 0 and n > 0 and eta4 > 0
        ok.update(QPos=qpos, hD=cd <= 1, hm=al / 2 + eta4 / 2 <= m, hC=Kf * G['kF'] + (g0(G) * G['gx']) ** 2 / (2 * eta4) <= Cc / 2, hB=Kf * G['kF'] <= Cc / 2, hPhi=Kf * G['dF'] + 2 * Ks * G['R2'] ** 2 <= PHI4)
        ok = {k: bool(v) for k, v in ok.items()}; allok &= all(ok.values()); rm_ = {k: float(y / x) for k, (x, y) in chk.items()}
        rm_['hC'] = float(Cc / 2 / (Kf * G['kF'] + (g0(G) * G['gx']) ** 2 / (2 * eta4))); rm_['hPhi'] = float(PHI4 / (Kf * G['dF'] + 2 * Ks * G['R2'] ** 2))
        for k, v in rm_.items(): mg[k] = min(mg.get(k, (9e9, 0)), (v, i))
        out_rows.append(dict(slab=i, ok=ok, young=[str(x) for x in rq], Kf='%.6g' % Kf, Ks='%.6g' % Ks, G={k: '%.8g' % float(v) for k, v in G.items()}, room={k: '%.4f' % v for k, v in rm_.items()}, **inf))

    # joints and closing (both actual c1j sums and Lean BaseCert nD0, nD4 sums)
    w1 = cum[-1]['w1'].sqrt().upper(); K0_ = Q(10 ** 4); K4_ = Q(10 ** 4)
    ok_jnorms = bool(392 * w1 <= 10 ** 4) and bool(w1 * 5.61 * sum(((1 / slo[i].sqrt()) * (arb(Tn[i + 1]) - arb(Tn[i])) for i in range(M)), arb(0)) * 2 <= 10 ** 4) and bool(2 * arb.pi() * w1 <= 10 ** 4)
    S0 = S4_ = Q(0); max_D0 = Q(0); max_D4 = Q(0); ok_ep = True
    for d in CJ.values():
        ep = qs(d['l_rel']); ok_ep &= (0 <= ep <= W / 8)
        D0 = qs(d['th0_w']) + 5 * ep * (K0_ + (A0 + K0_) + K0_); D4 = qs(d['k3_om']) + 20 * ep * (2 ** 20 * (A4 + K4_) + K4_)
        max_D0 = max(max_D0, D0); max_D4 = max(max_D4, D4)
        S0 += 2 * A0 * D0 + D0 ** 2; S4_ += 2 * A4 * D4 + D4 ** 2
    ok_D0D4 = (max_D0 <= nD0) and (max_D4 <= nD4) and ok_ep
    Y0_actual = Q('1e-28') + S0 + 2 * PHI / al; Z0_actual = Q('1e-16') + S4_ + Cc * Y0_actual / be + (Cc * Y0_actual + 2 * PHI4) / al
    Y0_lean = Q('1e-28') + 179 * (2 * A0 * nD0 + nD0 ** 2) + 2 * PHI / al
    Z0_lean = Q('1e-16') + 179 * (2 * A4 * nD4 + nD4 ** 2) + Cc * (nY0 / be) + (Cc * nY0 + 2 * PHI4) / al

    # BaseCert extra clauses (INTERFACES.md rows 3-6): mesh X_i on [-1,1], jointX, jointLam, the, SwitchCert, fin, finL, finLam, finWt + final_norms sup_bounds
    BS = {i: base(i) for i in range(2, 181)}
    l_lo, l_hi, X_val = {}, {}, {}
    ok_meshX = True
    for i in range(2, 181):
        p_ell = BS[i].ell
        lo_i = fmin(T.trange(p_ell(arb_poly([F(2 * k + 1, 64) - 1, F(1, 64)]))).lower() for k in range(64))
        hi_i = fmax(T.trange(p_ell(arb_poly([F(2 * k + 1, 64) - 1, F(1, 64)]))).upper() for k in range(64))
        l_lo[i], l_hi[i] = lo_i, hi_i
        Xi = (F(19, 10) * hi_i + 2 * lo_i) / 2
        X_val[i] = Xi
        ok_meshX &= bool(BS[i].mesh.xtip[0] == 0.0) and bool(F(19, 10) * hi_i <= Xi) and bool(Xi <= 2 * lo_i)
    c0_ok = bool(J('c0.json')['all'])
    ok_jointX = True; ok_jointLam = True; max_jlam = arb(0)
    for i in range(2, 180):
        m_ell = BS[i].ell(arb(1)).upper().max(BS[i + 1].ell(arb(-1)).upper())
        ok_jointX &= bool(F(19, 10) * m_ell <= X_val[i]) and bool(F(19, 10) * m_ell <= X_val[i + 1])
        dj = abs(BS[i + 1].lnlam(arb(-1)) - BS[i].lnlam(arb(1))).upper()
        max_jlam = max_jlam.max(dj)
        ok_jointLam &= bool(dj <= arb('1e-29'))

    # `the`: |-pi - bthe| <= 3.5e-14 on all slabs: initial offset from c7 + max |bthe_tau| * tau_length + sum of joint angle jumps
    c7 = J('c7_run1.json'); c5 = J('c5.json')
    IW_lo = W0(arb(16), 7) * 16 * F(2, 3)
    j_the_sum = sum((arb(d['th0_w']) / IW_lo.lower().sqrt() for d in CJ.values()), arb(0)).upper()
    the_sup_bd = (arb(c7['theta_e']) + arb('1.2e-15') * arb(c5['tau_length'][1]) + j_the_sum).upper()
    ok_the = bool(the_sup_bd <= ar(de))

    # `SwitchCert`: verify against End96Data.lean and Statements.lean literals
    LEAN_CS = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Cert4Split/'
    end96_txt = open(LEAN_CS + 'End96Data.lean').read(); stmt_txt = open(LEAN_CS + 'Statements.lean').read()
    m_lo = re.search(r'def L96_lo_q : ℚ := (\d+) / (\d+)', end96_txt); m_hi = re.search(r'def L96_hi_q : ℚ := (\d+) / (\d+)', end96_txt)
    assert m_lo and m_hi
    L96_lo = Q(int(m_lo.group(1)), int(m_lo.group(2))); L96_hi = Q(int(m_hi.group(1)), int(m_hi.group(2)))
    ck96 = json.load(open(S4 + '/t3/p1/ckpt/slab_00096.json'))
    q2 = lambda v: Q(int(v[0])) * (Q(2) ** int(v[1]) if int(v[1]) >= 0 else Q(1, 2 ** (-int(v[1]))))
    Lm_ck, Lr_ck = q2(ck96['L'][:2]), q2(ck96['L'][2:])
    e96_lean = [qs(x) for x in re.search(r'def e96 : Fin 5 → ℚ := !\[([^\]]+)\]', stmt_txt).group(1).replace(' ', '').split(',')]
    ok_switch = (
        c7['sha_ckpt'] == '9a53a8b6be713c3a66efc50a537c09afcbac8b74e21c412f9aa8c27c840a7152' and
        Lm_ck - Lr_ck == L96_lo and Lm_ck + Lr_ck == L96_hi and
        e96_lean == [qs(x) for x in ('4.5754046918e-15', '4.6775304378e-13', '6.8620782601e-11', '1.2812898986e-8', '2.9634409772e-6')] and
        qs(c7['rel_l']) <= W and
        qs(c7['centre_norms'][0]) + qs(c7['ball_norms'][0]) <= Q('1e-14') and
        qs(c7['centre_norms'][4]) + qs(c7['ball_norms'][4]) <= Q('1e-8')
    )

    # `fin`, `finL`, `finLam`, `finWt`, and `Assembly.final_norms` strict chain at A4 = 1.35e-6
    l180 = BS[180].ell(arb(1)); lam180 = BS[180].lnlam(arb(1)).exp()
    c6t, c6r, c6c = J('c6tip.json'), J('c6ray.json'), J('c6cyl.json')
    q0_1 = Q(int(c6t['q0_times_2_80'][1]), 2 ** 80); R_tip = Q(1, 2 ** 32)
    c6_n = [qs(x) for x in c6c['n']]
    ok_finL = bool(ar(XBF) <= F(51, 50) * l180) and bool((1 + ar(W)) * l180 <= ar(XMF))
    ok_finLam = bool(lam180 * (1 + arb('1e-9')) <= ar(LMAXF))
    ok_fin = (
        bool(c6t['all']) and bool(c6r['all_amended']) and bool(c6c['all']) and
        qs(c6c['XB']) == XBF and qs(c6c['Xm']) == XMF and
        all(NF[j] <= c6_n[j] for j in range(5)) and
        XMF <= qs(c6c['families']['cF']['b']) and
        LMAXF * (q0_1 + R_tip) <= Q('6.75e-5') and
        bool(arb(c6r['X1']) <= (1 - ar(W)) * l180)
    )
    ok_finWt = (
        V['s1'] == Q('1.61') and V['s2'] == Q('2.29') and V['s3'] == Q('5.4') and
        all(V[f'k{j}'] >= 0 for j in (1, 2, 3)) and
        NF[0] * NF[2] + V['s1'] * NF[0] * NF[1] < NF[1] ** 2 and
        NF[1] * NF[3] + V['s2'] * NF[1] * NF[2] < NF[2] ** 2 and
        NF[2] * N4_END + V['s3'] * NF[2] * NF[3] < NF[3] ** 2
    )

    cl = dict(
        Y0_actual='%.8g' % float(Y0_actual), Z0_actual='%.6g' % float(Z0_actual),
        Y0_lean='%.8g' % float(Y0_lean), Y0_le_nY0=bool(Y0_lean <= nY0), nY0_lt_A0sq=bool(nY0 < A0 ** 2),
        N0='%.6g' % math.sqrt(float(Y0_lean)),
        Z0_lean='%.6g' % float(Z0_lean), Z0_lt_A4sq=bool(Z0_lean < A4 ** 2),
        N4='%.6g' % math.sqrt(float(Z0_lean)), N4_le_1p35e6=bool(Z0_lean <= N4_END ** 2),
        max_D0='%.4g' % float(max_D0), max_D4='%.4g' % float(max_D4), D0D4_ok=bool(ok_D0D4),
        joints=['%.3g' % float(S0), '%.3g' % float(S4_)], joint_norms=bool(ok_jnorms)
    )
    basecert_extra = dict(
        c0_mesh=c0_ok, meshX=ok_meshX, jointX=ok_jointX, jointLam=ok_jointLam, max_jointLam=up(max_jlam, 4),
        the=ok_the, the_sup_bd=up(the_sup_bd, 5), switch=ok_switch,
        fin=ok_fin, finL=ok_finL, finLam=ok_finLam, finWt_and_final_norms=ok_finWt
    )
    all_extra = all(basecert_extra.values())
    r_ = dict(
        cert='BaseCert: SupCert, Cert0N, Cert4, FullNum, Arith4, Arith0, JointCert, SwitchCert, C6 hand-off, closing',
        A4_scale=NEG, slabs=len(rows),
        box=dict(A0=str(A0), A1=str(A1), A2=str(A2), A3=str(A3), A4=str(A4), W=str(W), de=str(de)),
        const=dict(alpha=str(al), beta=str(be), Phi=str(PHI), Cc=str(Cc), Phi4=str(PHI4), nY0=str(nY0), nD0=str(nD0), nD4=str(nD4), N4_end=str(N4_END), m=str(m), n=str(n), eta4=str(eta4), Kp=str(Kp)),
        weights={k: str(v) for k, v in V.items()},
        strict_chain=bool(okS), damp_weight=bool(okP),
        sup={k: '%.8g' % float(v) for k, v in Gx.items()},
        smallest_room={k: ['%.4f' % v[0], v[1]] for k, v in mg.items()},
        closing=cl, basecert_extra=basecert_extra, slabs_ok=bool(allok), rows=out_rows
    )
    r_['all'] = bool(okS and okP and allok and cl['Y0_le_nY0'] and cl['nY0_lt_A0sq'] and cl['Z0_lt_A4sq'] and cl['N4_le_1p35e6'] and cl['D0D4_ok'] and ok_jnorms and all_extra)
    json.dump(r_, open(OUTF, 'w'), indent=0)
    print(json.dumps({k: v for k, v in r_.items() if k != 'rows'}))
    print([(x['slab'], [k for k, v in x['ok'].items() if not v]) for x in out_rows if not all(x['ok'].values())][:20])
