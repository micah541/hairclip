"""[cert] Level 4 and the bootstrap in the form of the Lean structures frozen in P2L1/LOG.md: `Maj.OK`, `SupCert` (P2/Boot.lean), `Cert4`, the u-dependent fields m, rm, f of `Cert0` (P2/BootAt.lean),
`FullNum`, `Arith4`, `Arith0`, the numbers of `JointCert`, and the closing inequalities of `p2_bounds`; every slab, all times.
Input (certified): w4.json (weights), c1_run1 (norms, l-range, bracket, damping, |k_j| <= K_j sg^(-(j+1)/2)), c1x_run1 (products), c1k (|k| for x <= 40), c3_run1 (rho''), c1j_run1 (joints).
Majorants: U_a^2 = C_a/(w sg^(a+1/2)), C_a = kap_a A_a^2 + 2 A_a A_(a+1), on [0,1.02 l] (a = 1, 2) and on [0,1.9 l] (a = 3); zone, a = 1, 2: U_a(x) = U_a(2l-x) + hh_a(x) Lb;
ks_m = sup of |k_m| + U_(m+1) on the window 2 W l.  Tables: w decreasing, sg increasing on each cell.  One field is certified in the AMENDED form of P2L1/LOG.md (second finding of Dec 24):
 gx' = |sg^2 z^4 (x th5 + 4 th4)|_w, eta4:  alpha/2 + eta4/2 <= m,  Kf kF + (K' gk gx')^2/(2 eta4) <= Cc/2.
usage: c4l.py OUTFILE [--A4 q] (negative test: box number A4 multiplied by q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
_a = sys.argv; OUTF = _a[1]; NEG = _a[_a.index('--A4') + 1] if '--A4' in _a else None; sys.argv = [_a[0]]
from quad import *
from fractions import Fraction as Q
from bisect import bisect_right
import c4a, math
qs = lambda s: Q(str(s)); ar = lambda q: arb(fmpq(q.numerator, q.denominator)); J = lambda f: json.load(open(os.path.join(OUT, f))); JL = lambda f: [json.loads(l) for l in open(os.path.join(OUT, f))]
w4 = J('w4.json'); assert w4['all'] and w4['shrink'] is None; V = {k: qs(v) for k, v in w4['need'].items()}
A0, A4, W, de, Kp = Q(2, 10 ** 12), Q(3, 10 ** 6) * (qs(NEG) if NEG else 1), Q(5, 10 ** 5), Q('3.5e-14'), Q(10); al, be, PHI = Q(2, 25), Q(1, 20), Q('4.12e-26'); m, n = Q(17, 100), Q(9, 20)
Cc, PHI4, eta4 = Q(26 * 10 ** 9), Q('6e-15'), Q(1, 10)
def ru(x, d=6):
    """float -> rational a little above, d digits"""
    return Q('%.*e' % (d - 1, x * (1 + 10. ** -(d - 1))))
# (1) chain: strict supersolution
a = [float(A0) ** (1 - t) * float(A4) ** t for t in (0, .25, .5, .75, 1)]; s = [None] + [1.0002 * float(V[f's{j}']) for j in (1, 2, 3)]
for _ in range(20000):
    for j in (1, 2, 3): a[j] = (s[j] * a[j - 1] + math.sqrt((s[j] * a[j - 1]) ** 2 + 4 * a[j - 1] * a[j + 1])) / 2
A1, A2, A3 = (ru(a[j], 7) for j in (1, 2, 3)); AA = [A0, A1, A2, A3, A4]
okS = all(AA[j - 1] * AA[j + 1] + V[f's{j}'] * AA[j - 1] * AA[j] < AA[j] ** 2 for j in (1, 2, 3)); CU = [None] + [V[f'k{j}'] * AA[j] ** 2 + 2 * AA[j] * AA[j + 1] for j in (1, 2, 3)]
# (2) table of U_a on cells (formula on the whole line)
Tn = [i / 16 for i in range(16 * 60 + 1)]
while Tn[-1] < 7.2e5: Tn.append(Tn[-1] * 1.01)
br = lambda b: 7 if b > 16 else max([i for i in range(8) if float(ND[i].p) < b] or [0])
wv = lambda x: (-phi(arb(x), br(x))).exp(); M = len(Tn) - 1; wlo = [fin(wv(Tn[i + 1]).lower()) for i in range(M)]; wup = [fin(wv(x).upper()) for x in Tn[:-1]]
slo = [sig(arb(x)).lower() for x in Tn[:-1]]; sup_ = [sig(arb(x)).upper() for x in Tn[1:]]
UT = [None] + [[fin((ar(CU[j]) / (wlo[i] * slo[i] ** j * slo[i].sqrt())).sqrt().upper()) for i in range(M)] for j in (1, 2, 3)]
def look(t, lo, hi):
    i0, i1 = max(bisect_right(Tn, lo) - 1, 0), min(bisect_right(Tn, hi), M); assert Tn[i0] <= lo and hi <= Tn[i1]; return fmax(t[i0:i1])
KX = [arb(v) for v in J('c1k.json')['Kmax']]; KFAR = arb(J('c1k.json')['Kfar']); assert len(KX) == 640 and J('c1k.json')['slabs'] == [2, 180]                 # |k| on the cells of 1/16, x <= 40
K = [arb(v) for v in ('5.61', '10.4', '31.6', '392', '2770')]; hs = lambda s_, e: s_.sqrt() ** e if e >= 0 else 1 / s_.sqrt() ** (-e)
kb = lambda j, slow: (K[j] * hs(slow, -(j + 1))).upper()                                    # |k_j| for sg >= slow
class Acc:
    def __init__(s): s.d = {}
    def r(s, nm, v): s.d[nm] = amax(s.d.get(nm), fin(v.upper()))
def terms(R, sl, su, u):
    """sl <= sg <= su on the cell; u = [.., U1, U2, U3] upper bounds; the k-only parts are in c1x/c1.  sg^p |k_j| <= K_j sg^(p-(j+1)/2) evaluated at the right end"""
    k = lambda j, e: (K[j] * (hs(su, e - (j + 1)) if e >= j + 1 else hs(sl, e - (j + 1)))).upper(); _, u1, u2, u3 = u; p = lambda e: hs(su, e)
    R.r('d4', p(1) * u1); R.r('d3', 4 * k(0, 3) * u2 + 6 * u1 * k(1, 3) + 6 * p(3) * u1 * u2); R.r('d2', 4 * k(1, 4) * u2 + 2 * p(4) * u2 * u2 + 6 * u1 * k(2, 4))
    R.r('d1', 2 * k(1, 4) * u3 + 2 * u2 * k(2, 4) + 2 * p(4) * u2 * u3 + u1 * k(3, 4)); R.r('da', 2 * (k(1, 5) * u3 + u2 * k(2, 5) + p(5) * u2 * u3)); R.r('X', 2 * k(1, 0) * u2 + u2 * u2); R.r('m', u1)
core = [Acc() for _ in range(M)]; cum = [dict(rm=arb(0), iq=arb(0), w1=arb(0), u2=arb(0), f=arb(0))]
for i in range(M):
    u = [None] + [UT[j][i] for j in (1, 2, 3)]; terms(core[i], slo[i], sup_[i], u); h = arb(Tn[i + 1]) - arb(Tn[i]); c = cum[-1]
    cum.append(dict(rm=c['rm'] + core[i].d['X'] * h, iq=c['iq'] + u[2] ** 2 / wlo[i] * h, w1=c['w1'] + wup[i] * h, u2=c['u2'] + u[2] ** 2 * h, f=c['f'] + wup[i] * (c['u2'] + u[2] ** 2 * h) ** 2 * (KX[i] if i < 640 else KFAR) ** 2 * h))   # f: int w k^2 (int U2^2)^2
pre = []                                                                                    # running maxima
for i in range(M): pre.append({k: (v if i == 0 else fmax([v, pre[-1][k]])) for k, v in core[i].d.items()})
C1 = {d['slab']: d for d in JL('c1_run1.jsonl')}; CX = {d['slab']: d for d in JL('c1x_run1.jsonl')}; C3 = {d['slab']: d for d in JL('c3_run1.jsonl')}; CJ = {d['joint']: d for d in JL('c1j_run1.jsonl')}
IDS = list(range(2, 181)) if '--partial' not in _a else [i for i in range(2, 181) if i in CX]
for D in (C1, CX, C3): assert all(D[i]['ok'] is True or (isinstance(D[i]['ok'], dict) and all(D[i]['ok'].values())) for i in IDS)
assert set(CJ) == set(range(2, 180)) and all(d['ok'] for d in CJ.values())
Zf = lambda z: (1 - z) ** 3 * (1 + 3 * z + 6 * z * z); NR = 88; de3 = ar(1000 * de)
# |ph + x/(8 sg)| <= 1.21 and x |..| <= 20 (for `damp`): x <= 16 by cells; x >= 16: x ph = -5/2, x^2/(8 sg) = 8 - 8/sg in [6.4, 8]
okP = True
for j_ in range(7):
    for q_ in range(400):
        x_ = arb(ND[j_]) + (arb(ND[j_ + 1]) - arb(ND[j_])) * (F(2 * q_ + 1, 800) + arb(0, 1) * F(1, 800)); v_ = abs(-dphi(x_, j_) + x_ / (8 * sig(x_))); okP &= bool(v_ < arb('1.21')) and bool(x_ * v_ < 20)
def slab(i):
    d = C1[i]; l0, l1 = qs(d['l'][0]), qs(d['l'][1]); L0, L1 = ar(l0), ar(l1); f0, f1 = float(L0.lower()) * (1 - 1e-14), float(L1.upper()) * (1 + 1e-14); ok = {}; nm = {k: qs(v) for k, v in d['norms'].items()}; z = {k: qs(v) for k, v in d['zone'].items()}
    wl0, wl1 = (-phi(L0, 7)).exp(), (-phi(L1, 7)).exp()
    mub = ru(float(((2 / L0 * ar(A0 ** 2) + 2 * ar(A0 * A1)) / wl1).sqrt().upper()), 5); ok['mu'] = bool(2 / L0 * ar(A0 ** 2) + 2 * ar(A0 * A1) <= wl1 * ar(mub ** 2))
    km = Q(189, 10) / l1; Lbr = (ar(mub) + de3) * (wl0 / wl1).sqrt()                        # Lb = sqrt(w(l0))(mub + 1000 de) >= LamD at every time;  Lbr >= Lb/sqrt(w(l))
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
    sl_ = [(2 * look(UT[j], .1 * f0 - win, .98 * f1 + win) * L0 ** j).upper() for j in (1, 2, 3)]                 # ks - |k_m| against the slack used for H0..H2, e1, e2 in c1.py
    ok['slack'] = all(bool(v <= arb(b)) for v, b in zip(sl_, ('.0022', '5', '14000'))); ok['window'] = float(CX[i]['min_zone_width_over_l']) / d['grid'][1] > 2.02 * float(W) * f1 / f0
    D = {k_: qs(up(v, 6)) for k_, v in R.d.items()}; rmq = qs(up(rm, 6)); q2 = qs(up(iq.sqrt(), 6)); Gm = kk * A0; fq = qs(up(cum[e + 1]['f'].sqrt() + ar(nm['kz']) * (cum[e + 1]['u2'] + z2), 6))
    G = dict(g4=(Q('5.61') + D['d4']) ** 2, g3=Q('143.5') + D['d3'], g2=Q(573) + D['d2'], g1=Q('40.5') + D['d1'], a2=Q(448) + D['da'], qJ=2 * nm['dk'] + q2)
    ok['damp'] = Q(7, 2) * (D['X'] + Gm) + (Q(121, 100) * rmq + 20 * Gm) / 2 <= Q(18, 100) - m; ok['cut'] = rmq + Gm * Q(19, 10) * l1 <= Q(1, 100)
    C = dict(nm); C.update(z); C.update(km=Q('5.61'), l=l0, Cx=Q(c4a.W['values']['Cx']), q=Q(c4a.W['values']['q']) + 2 * z['d1'], Nb=A0, m=D['m'], rm=rmq, sm=fq, kw=Q(1), s1=qs(C3[i]['n1']), s2=qs(C3[i]['n2']))
    Y, (v, y0, y1, q1) = c4a.search(C); chk = c4a.check(C, Y, y0, y1, q1); ok['Arith0'] = all(x <= y for x, y in chk.values()); s_, s5_, t = Y
    H1, H2 = C['H1'] ** 2, C['H2'] ** 2; lam0, lam1 = Q(101, 100) * (2 / l0 + t), Q(101, 100) / t; kap = Q(27, 100); dl = 101 * Q('8e-8') * (1000 * de) ** 2
    kF = max((3 + 2 * H1 * lam1) / 2, (3 + 2 * H1 * lam1) * (Q(1, 2) + kap) + 2 * H1 * lam0, 3 + H2 * lam1, 2 * H2 * (lam0 + lam1 * (Q(1, 2) + kap))); dF = max(2 * H1 * dl, 2 * H2 * dl)
    G.update(kk2=nm['qR'], gx=nm['qF'], R2=qs(C3[i]['n3']), gk=nm['xk'], kF=kF, dF=dF); return ok, G, chk, dict(Y=[str(x) for x in (*Y, y0, y1, q1)], mub=str(mub), rm=up(rm, 4), f=float(fq), m=up(R.d['m'], 4), q2=up(iq.sqrt(), 4), slack=[up(v, 4) for v in sl_], d={k_: up(v, 3) for k_, v in R.d.items()}, wl=dn(wl1, 4))
def kfks(r, G):
    r3, r4, r5, h1, h2, h3 = r; p1, p2, s3, s4, s5 = V['p1'], V['p2'], V['c3'], V['c4'], V['c5']; g1, g2, g3, g4, a2 = (G[k] for k in ('g1', 'g2', 'g3', 'g4', 'a2'))
    e5 = 1 / r5; f5 = (r5 + s3 + s4 + s5) * (r5 + s4 + s5) * (r5 + s5); e4 = e5 / r4; f4 = f5 / r4 + (r4 + s3 + s4) * (r4 + s4); e3 = e4 / r3; f3 = f4 / r3 + (r3 + s3)
    uD = 1 + 2 * p1 * e5 + p2 * e4; uF = 2 * p1 * f5 + p2 * f4; hD = g4 * e4 + g3 * e3; hF = g4 * f4 + g3 * f3 + (g2 + G['kk2'] * G['qJ']) + g1
    cDD = p2 * e5 ** 2 + p2 * e4 + uD * hD + 3 * a2 * (e4 * e3) + n * e4 ** 2; cDF = 2 * p2 * e5 * f5 + p2 * f4 + uD * hF + uF * hD + 2 * a2 * (e5 + p1 * e4) + 3 * a2 * (e4 * f3 + f4 * e3) + 2 * n * e4 * f4
    cFF = p2 * f5 ** 2 + uF * hF + 2 * a2 * (f5 + p1 * f4) + 3 * a2 * (f4 * f3) + n * f4 ** 2
    return cDF ** 2 / (4 * h1) + cFF + h3 * uF ** 2, uD ** 2 / (4 * h2) + 1 / (4 * h3), cDD + h1 + h2
if __name__ == '__main__':
    rows = {i: slab(i) for i in IDS}; Gx = {k: max(r[1][k] for r in rows.values()) for k in rows[2][1]}
    # Young parameters: float search with Ks <= 3.2, the result exact
    from scipy.optimize import minimize
    class Fl(dict): pass
    Vq = dict(V); Gf = {k: float(v) for k, v in Gx.items()}; nq = n
    def val(p):
        global V, n
        V, n = {k: float(v) for k, v in Vq.items()}, float(nq); a, b, c = kfks([math.exp(t) for t in p], Gf); V, n = Vq, nq
        return math.log(a) + 1e3 * max(0, c - .9999) + 1e3 * max(0, math.log(b / 3.2))
    p = [math.log(x) for x in (31, 17, 11, .4, .18, .4)]
    for _ in range(12): p = minimize(val, p, method='Nelder-Mead', options=dict(maxiter=6000, maxfev=9000, xatol=1e-9, fatol=1e-10)).x
    r = [Q('%.5g' % math.exp(t)) for t in p]; out_rows = []; allok = True; g0 = lambda G: Kp * G['gk']; mg = {}
    for i in IDS:
        ok, G, chk, inf = rows[i]; Kf, Ks, cd = kfks(r, G); ok.update(hD=cd <= 1, hm=al / 2 + eta4 / 2 <= m, hC=Kf * G['kF'] + (g0(G) * G['gx']) ** 2 / (2 * eta4) <= Cc / 2, hB=Kf * G['kF'] <= Cc / 2, hPhi=Kf * G['dF'] + 2 * Ks * G['R2'] ** 2 <= PHI4)
        ok = {k: bool(v) for k, v in ok.items()}; allok &= all(ok.values()); rm_ = {k: float(y / x) for k, (x, y) in chk.items()}; rm_['hC'] = float(Cc / 2 / (Kf * G['kF'] + (g0(G) * G['gx']) ** 2 / (2 * eta4))); rm_['hPhi'] = float(PHI4 / (Kf * G['dF'] + 2 * Ks * G['R2'] ** 2))
        for k, v in rm_.items(): mg[k] = min(mg.get(k, (9e9, 0)), (v, i))
        out_rows.append(dict(slab=i, ok=ok, Kf='%.6g' % Kf, Ks='%.6g' % Ks, G={k: '%.8g' % float(v) for k, v in G.items()}, room={k: '%.4f' % v for k, v in rm_.items()}, **inf))
    # joints and closing
    w1 = cum[-1]['w1'].sqrt().upper(); K0_ = Q(10 ** 4); K4_ = Q(10 ** 4); ok1 = bool(392 * w1 <= 10 ** 4) and bool(w1 * 5.61 * sum(((1 / slo[i].sqrt()) * (arb(Tn[i + 1]) - arb(Tn[i])) for i in range(M)), arb(0)) * 2 <= 10 ** 4); S0 = S4_ = Q(0)
    for d in CJ.values():
        ep = qs(d['l_rel']); assert ep <= W / 8; D0 = qs(d['th0_w']) + 5 * ep * (K0_ + (A0 + K0_) + K0_); D4 = qs(d['k3_om']) + 20 * ep * (2 ** 20 * (A4 + K4_) + K4_); S0 += 2 * A0 * D0 + D0 ** 2; S4_ += 2 * A4 * D4 + D4 ** 2
    Y0 = Q('1e-28') + S0 + 2 * PHI / al; Z0 = Q('1e-16') + S4_ + Cc * Y0 / be + (Cc * Y0 + 2 * PHI4) / al
    cl = dict(Y0='%.8g' % float(Y0), Y0_lt=Y0 < A0 ** 2, N0='%.6g' % math.sqrt(Y0), Z0='%.6g' % float(Z0), Z0_lt=Z0 < A4 ** 2, N4='%.6g' % math.sqrt(Z0), N4_le_1p2e6=Z0 <= Q('1.2e-6') ** 2, joints=['%.3g' % float(S0), '%.3g' % float(S4_)], joint_norms=ok1)
    r_ = dict(cert='SupCert, Cert4, FullNum, Arith4, Arith0, JointCert numbers', A4_scale=NEG, slabs=len(rows), box=dict(A0=str(A0), A1=str(A1), A2=str(A2), A3=str(A3), A4=str(A4), W=str(W), de=str(de)), const=dict(alpha=str(al), beta=str(be), Phi=str(PHI), Cc=str(Cc), Phi4=str(PHI4), m=str(m), n=str(n), eta4=str(eta4), Kp=str(Kp)), weights={k: str(v) for k, v in V.items()},
      young=[str(x) for x in r], strict_chain=okS, damp_weight=okP, sup={k: '%.8g' % float(v) for k, v in Gx.items()}, smallest_room={k: ['%.4f' % v[0], v[1]] for k, v in mg.items()}, closing=cl, slabs_ok=allok, rows=out_rows)
    r_['all'] = bool(okS and okP and allok and cl['Y0_lt'] and cl['Z0_lt'] and cl['N4_le_1p2e6'] and ok1); json.dump(r_, open(OUTF, 'w'), indent=0); print(json.dumps({k: v for k, v in r_.items() if k != 'rows'})); print([(x['slab'], [k for k, v in x['ok'].items() if not v]) for x in out_rows if not all(x['ok'].values())][:20]); print(out_rows[0], out_rows[-1])
