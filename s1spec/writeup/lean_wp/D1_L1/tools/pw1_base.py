"""D1_L1 pre-check part 1 (exact rationals, Lean's formulas = chain formulas): level-1 base coefficients, L4 allocation,
ramp foot, YC per region, Ghat, Ytilde checks, budgets, crude zones.  ln 2 enters through etap = 15/(8 ln 2) (upper bound
from a lower bound LN2LO of ln 2).  Read-only on the chain (imports arlib/weights_exact for the symbolic At and the tables).
Usage: python3 -B pw1_base.py [d9|d10|d16]"""
import sys, os, re, json
from fractions import Fraction as F
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd()
import arlib as L
from arlib import WX, Q_
import sympy as sp
os.chdir(cwd)
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
src = open(H + 'NumD1.lean').read()
F1 = {}
for m in re.finditer(r'^\s+(\w+)_(a|b)(\d) : ∀ p : ℝ, \|p\| ≤ [^→]+→ \|[^|]+\| ≤ ([0-9.e\-+]+)\s*$', src, re.M):
    F1[(m.group(1), m.group(2), int(m.group(3)))] = F(m.group(4))
assert len(F1) == 32
mode = sys.argv[1] if len(sys.argv) > 1 else 'd9'
LN2LO = {'d9': F('0.6931471803'), 'd10': F(287209, 414355) - F(1, 10**10), 'd16': F('0.6931471805599453')}[mode]
etap = F(15, 8) / LN2LO
P = F(10246, 10000); KAP = 5; DFRAC = F(1, 10); DEL2 = F(1, 2)
T = WX.build_tables()
def amin(M0): return 1 / (1 + M0 * M0) ** 2
BOX = dict(core=(F(11, 100), F(13, 25), F(1, 20), F(1, 50), F(13, 25), 'core'),
           seg=(F(3, 20), F(13, 25), F(2, 25), F(161, 1000), F(61, 100), 'seg'),
           O=(F(1, 2), F(1), F(81, 500), F(331, 500), F(583, 500), 'O'))
def At_exact(box):
    M0, M1, U, z0, z1, fk = box
    Asym = L.asym(Q_(U.numerator, U.denominator))[0]
    subs = {}
    for k in range(4):
        subs[sp.Symbol('fa%d' % k)] = sp.Rational(F1[(fk, 'a', k)].numerator, F1[(fk, 'a', k)].denominator)
        subs[sp.Symbol('fb%d' % k)] = sp.Rational(F1[(fk, 'b', k)].numerator, F1[(fk, 'b', k)].denominator)
    subs[sp.Symbol('m1')] = sp.Rational(M1.numerator, M1.denominator)
    out = {}
    for key in [(i, r) for i in range(3) for r in range(3)]:
        out[key] = {}
        for X, lst in Asym[key].items():
            tot = F(0)
            for c in lst:
                coef, rest = c.as_coeff_Mul(); v = sp.Abs(coef) * rest
                v = sp.Rational(v.subs(subs)); assert v.is_Rational; tot += F(int(v.p), int(v.q))
            out[key][X] = tot
    return out
def classify(j, At, z0q, z1q):
    n = j + 2; sup = {0: z0q, 1: z1q}; items = []
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        W = {}
        for (m, i, r), co in mons.items():
            for zk, v in At[(i, r)].items():
                if zk: W[zk] = W.get(zk, F(0)) + F(co) * v
        for X, w in W.items():
            lows = [x for x in (a, b) if x < 2]; R = sorted([x for x in (a, b) if x >= 2] + list(X)); Ml = F(1)
            for l in lows: Ml *= sup[l]
            if len(R) == 1:
                assert len(lows) == 2; lo = sorted(lows, key=lambda l: sup[l]); items.append(('P', lo[1], R[0], w * sup[lo[0]], (a, b, X)))
            elif len(R) == 2: items.append(('P', R[0], R[1], w * Ml, (a, b, X)))
            elif len(R) == 3 and R.count(2) >= 2:
                r = list(R); r.remove(2); r.remove(2); items.append(('L4', r[0], w * Ml, (a, b, X)))
            else: raise ValueError(('unhandled', (a, b), X, R))
    return items
def YCbase(j, At):
    n = j + 2; YC = {k: F(0) for k in range(n + 1)}
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        gC = sum((F(co) * At[(i, r)].get((), F(0)) for (m, i, r), co in mons.items()), F(0))
        if a == b: YC[a] += gC
        else: YC[a] += gC / 2; YC[b] += gC / 2
    return YC
def level(box, j):
    At = At_exact(box); M0, M1, U, z0, z1, fk = box; am = amin(M0); n = j + 2
    YC = YCbase(j, At); used = F(0); L4 = {}; items = classify(j, At, z0, z1)
    for it in items:
        if it[0] == 'P':
            x, y, wt = it[1], it[2], it[3]
            if x > y: x, y = y, x
            if x == y == n: used += wt
            elif y == n: d = DFRAC * am; YC[x] += wt ** 2 / (4 * d); used += d
            elif x == y: YC[x] += wt
            else: YC[x] += wt / 2; YC[y] += wt / 2
        else: L4[it[1]] = L4.get(it[1], F(0)) + it[2]
    return dict(YC=YC, used=used, L4=L4, M1=z1, amin=am, items=items, At=At)
j = 1; n = 3
dC, dS, dO = level(BOX['core'], 1), level(BOX['seg'], 1), level(BOX['O'], 1)
CC = {('L4', r): (W, dC['M1'], dC['amin']) for r, W in dC['L4'].items()}   # core reference (piece P1)
CO = {('L4', r): (W, dO['M1'], dO['amin']) for r, W in dO['L4'].items()}
M1r = F(13, 25)
def alloc(data, Cst, foot, chi=F(1), sc=F(1), q=F(0)):
    YC = {k: F(0) for k in range(n + 1)}; used = F(0); fw = F(0); M1 = data['M1']
    for r, W in data['L4'].items():
        Wr, M1ref, amref = Cst[('L4', r)]
        Wc = W * sc
        # product 3 ||Wc z_r|| ||M1 sc z3||: Young, delta = DFRAC amref / M1ref^2
        d = DFRAC * amref / (M1ref ** 2); b = M1 * sc; used += d * b * b; YC[r] += 9 * Wc * Wc / (4 * d)
        # product 1 ||Wc z_r|| ||M1 (KAP sc + q) z2||: AM-GM, mu = (KAP M1ref)/Wr
        mu = (KAP * M1ref) / Wr; b2 = M1 * (KAP * sc + q); YC[r] += mu * Wc * Wc / 2; YC[2] += b2 * b2 / (2 * mu)
        if foot:
            cf = 2 * M1r * etap; YC[r] += cf * DEL2 * Wc * Wc / Wr; fw += cf * Wr / (4 * DEL2)
    return YC, used, fw
YCa, ua, fw = alloc(dC, CC, True); YCc = {k: dC['YC'][k] + YCa[k] for k in range(n + 1)}; used_c = dC['used'] + ua
YCa, ua, _ = alloc(dS, CC, True); YCs = {k: dS['YC'][k] + YCa[k] for k in range(n + 1)}; used_s = dS['used'] + ua
YCa, ua, _ = alloc(dO, CO, False); YCo = {k: dO['YC'][k] + YCa[k] for k in range(n + 1)}; used_o = dO['used'] + ua
out = dict(mode=mode, LN2LO=str(LN2LO))
def fl(x): return float(x)
out['YCc'] = {k: fl(v) for k, v in YCc.items()}; out['YCs'] = {k: fl(v) for k, v in YCs.items()}; out['YCo'] = {k: fl(v) for k, v in YCo.items()}
out['YCc2_digits'] = '%.18f' % fl(YCc[2]); out['footw'] = fl(fw)
out['used'] = dict(c=fl(used_c / dC['amin']), s=fl(used_s / dS['amin']), o=fl(used_o / dO['amin']))
out['L4'] = dict(c=fl(dC['L4'][2]), s=fl(dS['L4'][2]), o=fl(dO['L4'][2]))
CHK = {}
def chk(nm, lhs, rhs):
    CHK[nm] = dict(ok=bool(lhs <= rhs), lhs=fl(lhs), rhs=fl(rhs), rel_room=fl(rhs / lhs - 1) if lhs else None)
YqL = F('8.7336484641982e1'); GrL = F('2.428951457826e3'); Gr0L = F('5.9177781334618e-1'); G10 = F('0.591777813938')
ac, a_s, a_o, a_r = dC['amin'], dS['amin'], dO['amin'], amin(F(1, 20))
chk('YCc2 <= YC literal of q_1_1 (A-2)', YCc[2], YqL)
chk('YCc0 <= G10 (SAlit)', YCc[0], G10)
chk('YCc0 <= Ghat literal of q_1_0', YCc[0], Gr0L)
def G(Y0, Y, c, Yp=F(0), Ypp=F(0)): return Y0 + Y * (Y / (4 * c) + F(25, 2)) + 5 * Yp + Ypp / 2
for nm, Ya in (('Ya=q-literal', YqL), ('Ya=tree Yc', F('8.7336484642078e1'))):
    out['Ghat_ramp11[%s]' % nm] = fl(G(YCc[1], Ya, F(3, 2) * a_r)); out['Ghat_core11[%s]' % nm] = '%.16f' % fl(G(YCc[1], Ya, F(9, 20) * ac))
chk('Ghat_ramp11(YqL) <= q_1_1 Ghat literal', G(YCc[1], YqL, F(3, 2) * a_r), GrL)
chk('retained core 1.249', F(1249, 1000) * ac, 2 * ac - F(9, 20) * ac - used_c)
chk('ramp slack (3/2+0.2054)a_r + used_c <= 2a_r', (F(3, 2) + F('0.2054')) * a_r + used_c, 2 * a_r)

# ============================================================== part 2: gp1, forcing, zones, O, outer kappa, comps
from decimal import Decimal as Dc, getcontext, ROUND_CEILING
getcontext().prec = 60
def sqrt_up(x, dig=18):
    r = (Dc(x.numerator) / Dc(x.denominator)).sqrt(); q = F((r * Dc(10) ** dig).to_integral_value(rounding=ROUND_CEILING) / Dc(10) ** dig)
    assert q * q >= x; return q
LC = {}
for mm in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+\-]+)\s*$', open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA/Consts.lean').read(), re.M):
    LC[mm.group(1)] = F(mm.group(2))
abar = LC['abar']; e28 = F(1, 28 ** 4)
Ya = YqL; Gh11 = F('5.4920700500394e3')
Gc1 = G(YCc[1], Ya, F(9, 20) * ac)
chk('Ghat_core11(Ya) <= Gh11 node literal', Gc1, Gh11)
chk('gp1 <= 1/4 - abar - 2 abar/14 - e28 Gh11', LC['gp1'], F(1, 4) - abar - abar / 14 - abar / 14 - e28 * Gh11)
pE = P; cU = F(13056, 10000); alpha1 = F(3, 20000)
r0F = cU * (LC['betabar'] + LC['DL'] * alpha1) + cU * pE * alpha1 * (abar + abar / 14)
qI = F('159.2486838184386'); qF1 = sqrt_up(F('3.4850669069932e-17')); out['qF1'] = str(qF1)
assert qI ** 2 >= F('2.5360143297905e4')
chk('forc1: (r0F p qI + qF1)^2 <= F2_1', (r0F * pE * qI + qF1) ** 2, LC['F2_1'])
chk('footw (Lean, d9) <= 1.9406565552703', fw, F('1.9406565552703'))
# ---- plateaus
Y1 = F('1.0789867354518e2'); Y2 = F('9.28450026813e2')
chk('YCs2 <= Y1', YCs[2], Y1); chk('Ya <= Y1', Ya, Y1); chk('Y1 <= Y2', Y1, Y2)
# outer foot base halves (weights_t2.py:181-184) and ofoot
Z1o = F(583, 500); HF = F('3.3420330496712e-11'); ofoot = F(0); YCoF = dict(YCo)
MU_O = {}
for r, Wr in dO['L4'].items():
    mu = F(repr(float((dO['YC'][r] + 1) / (Z1o * Wr * Wr)))); MU_O[r] = mu
    YCoF[r] += Z1o / 2 * mu * Wr * Wr; ofoot += Z1o / 2 * HF / mu
out['mu_outer_foot'] = {str(k): str(v) for k, v in MU_O.items()}; out['ofoot'] = fl(ofoot); out['YCoF'] = {k: fl(v) for k, v in YCoF.items()}
chk('YCoF2 <= Y2', YCoF[2], Y2)
# ---- crude zones (d1_replay_v3 zone_crude): rates eps(ya) Ghat_1k(zone) <= e28 Ghat^core_1k, k = 0, 1 (core rate 0: YCc0)
PI_HI = F('3.141593'); Gcore = {0: YCc[0], 1: Gc1}
rr = F(5, 4) * ac
def zone(nm, ya, yb, parts, Yl, Yh, amz, rise, Ycheck=True):
    ell = 1 - F(ya, yb); qmax = PI_HI * F(15, 8) / ell
    YCt = {k: F(0) for k in range(n + 1)}; used = F(0)
    for (d_, C_, ft, side) in parts:
        if side == 'one': YA, uA, _ = alloc(d_, C_, ft)
        else: YA, uA, _ = alloc(d_, C_, ft, sc=F(1), q=qmax)
        for k in range(n + 1): YCt[k] += YA[k] + d_['YC'][k]
        used += uA + d_['used']
        if d_ is dO:
            for r, Wr in dO['L4'].items(): YCt[r] += Z1o / 2 * MU_O[r] * Wr * Wr
    avail = 2 - used / amz - rr / amz
    bc = F(int((avail * 10 ** 6)), 10 ** 6); assert bc <= avail and bc > 0
    if rise: Yt = Yh; Yp = (Yh - Yl) * F(15, 8) / ell; Ypp = (Yh - Yl) * 6 / ell ** 2
    else: Yt = Yh; Yp = Ypp = F(0)
    eps = F(1, ya ** 4)
    Gz = {0: YCt[0], 1: G(YCt[1], Yt, bc * amz, Yp, Ypp)}
    for k in (0, 1): chk('zone %s rate k=%d' % (nm, k), eps * Gz[k], e28 * Gcore[k])
    if Ycheck: chk('zone %s Y: YC2 <= Ytilde_min' % nm, YCt[2], Yl)
    out.setdefault('zone_info', {})[nm] = dict(bc=str(bc), YC2=fl(YCt[2]), used=fl(used / amz))
PA, PS, P2 = (dC, CC, True), (dS, CC, True), (dO, CO, False)
zone('28_40', 28, 40, [PA + ('one',)], Ya, Ya, ac, False)
zone('40_50', 40, 50, [PA + ('one',)], Ya, Y1, ac, True)
zone('50_60', 50, 60, [PA + ('one',)], Y1, Y1, ac, False)
zone('60_175', 60, 175, [PS + ('one',)], Y1, Y1, a_s, False)
zone('175_250', 175, 250, [PS + ('one',)], Y1, Y2, a_s, True)
zone('250_350', 250, 350, [PS + ('a',), P2 + ('b',)], Y2, Y2, a_s, False, Ycheck=False)
chk('zone 250_350 Y via F3 field: 858.52715389352 <= Y2', F('8.5852715389352e2'), Y2)
# O region: bc_o = 724999/500000, Ytilde = Y2, eps(350); reserve 1/4
bc_o = F(724999, 500000); chk('O budget', bc_o, 2 - used_o / a_o - F(1, 4))
Go = {0: YCoF[0], 1: G(YCoF[1], Y2, bc_o * a_o)}
for k in (0, 1): chk('O rate k=%d' % k, F(1, 350 ** 4) * Go[k], e28 * Gcore[k])
# segment plateau bc (chain 15349/40000) and retained requirement on segments
bc_s = F(15349, 40000); chk('seg budget (60,175]', bc_s, 2 - used_s / a_s - rr / a_s)
# ---- outer kappa (level 1)
mu01 = F(repr(2 ** 0.5)); mu12 = F(5)
s01, s11, s12, s22 = F('7.0470436154686e-11'), F('6.7151082527503e-10'), F('3.8528625322374e-9'), F('2.9212808881278e-10')
s13 = F('1.1022700354831e-10'); supRho = F('2.5701748939521e-11')
dl13 = F(249750000, 10 ** 9)                       # outer_L2.json res.1 classes (1,3) delta = 0.24975 (exact)
chk('outer reserve: dl13 <= 1/4', dl13, F(1, 4))
kap = {0: s01 * mu01 / 2, 1: s01 / (2 * mu01) + s11 + s12 * mu12 / 2 + s13 / (4 * dl13 * a_o) + Y2 * supRho, 2: s12 / (2 * mu12) + s22 + ofoot}
for k in range(3): chk('kap1%d <= SAlit' % k, kap[k], LC['kap1%d' % k])
out['kap'] = {k: fl(v) for k, v in kap.items()}
out['checks'] = CHK
bad = [k for k, v in CHK.items() if not v['ok']]
print('FAILED:', bad)
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L1/out/pw1_base_%s.json' % mode, 'w'), indent=1)
for k, v in CHK.items(): print('%-60s %s room %.3e' % (k, v['ok'], v['rel_room'] if v['rel_room'] is not None else float('nan')))
