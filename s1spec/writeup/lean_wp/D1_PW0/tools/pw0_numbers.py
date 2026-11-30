"""D1_PW0: exact-rational replay (fractions) of the level-0 PW0 numeric tree in LEAN's formulas, from the NumD1 F1
literals (parsed from SAD1/NumD1.lean) and the NumD1 comps literals (NumD1Comps.lean). Kill check before Lean.
Writes out/pw0_numbers.json. No arb needed: every check is an exact inequality between rationals."""
import re, json, math
from fractions import Fraction as F
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
src = open(H + 'NumD1.lean').read(); comps_src = open(H + 'NumD1Comps.lean').read()
def dec(s): return F(s)
F1 = {}
for m in re.finditer(r'^\s+(\w+)_(a|b)(\d) : ∀ p : ℝ, \|p\| ≤ [^→]+→ \|[^|]+\| ≤ ([0-9.e\-+]+)\s*$', src, re.M):
    F1[(m.group(1), m.group(2), int(m.group(3)))] = dec(m.group(4))
assert len(F1) == 32, len(F1)
COMPS = {}
for m in re.finditer(r'^def (c_\w+) : Comps := \[(.*)\]\s*$', comps_src, re.M):
    COMPS[m.group(1)] = [(int(a), int(b), dec(c)) for a, b, c in re.findall(r'\((\d+), (\d+), ([0-9.e\-+]+)\)', m.group(2))]
p = F(5123, 5000); c1 = p * p - p
def amin(M0): return 1 / (1 + M0 * M0) ** 2
BOX = dict(core=(F(11, 100), F(13, 25), F(1, 20), F(1, 50), F(13, 25), 'core'),
           seg=(F(3, 20), F(13, 25), F(2, 25), F(161, 1000), F(61, 100), 'seg'),
           O=(F(1, 2), F(1), F(81, 500), F(331, 500), F(583, 500), 'O'),
           rampcut=(F(1, 20), F(9, 10), F(1, 20), F(1, 50), None, 'ramp'),
           Ocut=(F(1, 2), F(1), F(81, 500), F(331, 500), F(583, 500), 'O'))
def Ab(box):
    M0, M1, U, Z0, Z1, fk = box
    a = [F1[(fk, 'a', k)] for k in range(4)]; b = [F1[(fk, 'b', k)] for k in range(4)]
    d = {}
    d['20'] = a[0]; d['21'] = a[1] * M1; d['22'] = a[2] * M1**2 + a[1] * p**2 * U; d['t22'] = a[1]
    d['10'] = a[0] + b[0] * (M1 + p * U); d['11'] = a[1] * M1 + b[0] * 2 * p**2 * U + b[1] * M1 * (M1 + p * U); d['t11'] = b[0]
    d['00'] = a[1] * c1 * U + b[1] * p**2 * U**2
    d['01'] = a[1] * c1 * p * U + b[1] * 2 * p * p**2 * U**2 + a[2] * M1 * c1 * U + b[2] * M1 * p**2 * U**2
    d['02'] = (a[1] * c1 * p**2 * U + b[1] * (2 * p)**2 * p**2 * U**2 + 2 * (a[2] * M1 * c1 * p * U + b[2] * M1 * 2 * p * p**2 * U**2)
               + (a[3] * M1**2 + a[2] * p**2 * U) * c1 * U + (b[3] * M1**2 + b[2] * p**2 * U) * p**2 * U**2)
    d['t02'] = a[2] * c1 * U + b[2] * p**2 * U**2
    return d
OUT = {}; FAIL = []
def chk(name, lhs, rhs):
    ok = lhs <= rhs; OUT.setdefault('checks', {})[name] = dict(ok=ok, lhs=float(lhs), rhs=float(rhs), rel_room=float(rhs / lhs - 1) if lhs else None)
    if not ok: FAIL.append(name)
    return ok
def YC(box, d_):
    A = Ab(box); M0, M1, U, Z0, Z1, fk = box
    g00 = 12 * A['00'] + 10 * A['01'] + 2 * A['02']
    g01 = 4 * A['00'] + 2 * A['01'] + 12 * A['10'] + 60 * A['20'] + 12 * A['21']
    g11 = 2 * A['00'] + 5 * A['10'] + A['11'] + 37 * A['20'] + 5 * A['21']
    w02 = 2 * A['t02'] * Z0; w12 = A['t11'] * Z1
    return g00 + g01 / 2 + w02**2 / (4 * d_), g01 / 2 + g11 + w12**2 / (4 * d_), A
ac = amin(F(11, 100)); a_s = amin(F(3, 20)); a_o = amin(F(1, 2)); a_r = amin(F(1, 20))
Ya = F('83.704656982539'); Y1 = F('85.630858328634'); Y2 = F('121.01244111945')
Gh00 = F('4347.6556357949'); GhR = F('2258.9502367863'); delta = F('0.3034')
bc_c, bc_r, bc_s, bc_o = F(11, 20), F(3, 2), F(262089, 500000), F(774999, 500000)
e28 = F(1, 28**4); r0 = F(1249, 1000)
YC0c, YC1c, Ac = YC(BOX['core'], ac / 10); YC0s, YC1s, As = YC(BOX['seg'], a_s / 10); YC0o, YC1o, Ao = YC(BOX['O'], a_o / 10)
OUT['YC'] = dict(core=[float(YC0c), float(YC1c)], seg=[float(YC0s), float(YC1s)], O=[float(YC0o), float(YC1o)])
OUT['YC1c_exact_digits'] = '%.20f' % float(YC1c); OUT['YC1c_minus_Ya'] = float(YC1c - Ya)
def G(Y0, Y, c, Yp=F(0), Ypp=F(0)): return Y0 + Y * (Y / (4 * c) + F(25, 2)) + 5 * Yp + Ypp / 2
chk('YC1c<=Ya', YC1c, Ya)
chk('Ghat_ramp<=GhR', G(YC0c, Ya, bc_r * a_r), GhR)
chk('Ghat_core<=Gh00', G(YC0c, Ya, bc_c * ac), Gh00)
chk('ramp_slack: (3/2+delta)a_r + 2ac/10 <= 2a_r', (bc_r + delta) * a_r + 2 * ac / 10, 2 * a_r)
chk('core retained', r0 * ac, 2 * ac - 2 * ac / 10 - bc_c * ac)
chk('YC1s<=Y1', YC1s, Y1); chk('Ya<=Y1', Ya, Y1); chk('Y1<=Y2', Y1, Y2)
chk('seg retained', r0 * ac, 2 * a_s - 2 * a_s / 10 - bc_s * a_s)
chk('YC1o<=Y2', YC1o, Y2); chk('O retained>=0', F(0), 2 * a_o - 2 * a_o / 10 - bc_o * a_o)
def eps(y): return F(1, y**4)
# zones (crude): ell >= 1 - ya/yb
def zone(nm, ya, yb, Y0, c, Ya_, Yb_):
    ell = 1 - F(ya, yb); Yp = (Yb_ - Ya_) * F(15, 8) / ell; Ypp = (Yb_ - Ya_) * 6 / ell**2
    chk('zone ' + nm, eps(ya) * G(Y0, Yb_, c, Yp, Ypp), e28 * Gh00)
zone('28_40', 28, 40, YC0c, bc_c * ac, Ya, Ya)
zone('40_50', 40, 50, YC0c, bc_c * ac, Ya, Y1)
zone('50_60', 50, 60, YC0c, bc_c * ac, Y1, Y1)
zone('60_175', 60, 175, YC0s, bc_s * a_s, Y1, Y1)
zone('175_250', 175, 250, YC0s, bc_s * a_s, Y1, Y2)
zone('250_350', 250, 350, YC0s, bc_s * a_s, Y2, Y2)
zone('O', 350, 700, YC0o, bc_o * a_o, Y2, Y2)
OUT['zone_ratios'] = {k: v['lhs'] / v['rhs'] for k, v in OUT['checks'].items() if k.startswith('zone')}
# comps truth
R = Ab(BOX['rampcut']); O = Ab(BOX['Ocut'])
def comps_true():
    q = {(1, 0): F(1, 2) * (4 * (6 * R['21'] + 28 * R['20'] + 6 * R['10'] + 2 * R['00']) + (6 * R['22'] + 28 * R['21'] + 6 * R['11'] + 2 * R['01'])),
         (1, 1): F(1, 2) * (6 * R['21'] + 28 * R['20'] + 6 * R['10'] + 2 * R['00']),
         (2, 0): F(1, 2) * (4 * (2 * R['21'] + 14 * R['20'] + 2 * R['10']) + (2 * R['22'] + 14 * R['21'] + 2 * R['11'])),
         (2, 1): F(1, 2) * (2 * R['21'] + 14 * R['20'] + 2 * R['10'])}
    young = {(1, 0): F(1, 2) * (6 * R['t22'] + 6 * R['t11']) / 50, (2, 0): F(1, 2) * (2 * R['t22'] + 2 * R['t11']) / 50}
    top = {(1, 0): 2 * R['21'] + 17 * R['20'] + 3 * R['10'], (2, 0): 4 * R['20']}
    cls01 = {(3, 0): 2 * R['20']}
    o01 = {(1, 0): 6 * O['21'] + 28 * O['20'] + 6 * O['10'] + 2 * O['00'], (2, 0): 2 * O['21'] + 14 * O['20'] + 2 * O['10'], (3, 0): 2 * O['20']}
    o11 = {(1, 0): 2 * O['21'] + 17 * O['20'] + 3 * O['10'], (2, 0): 4 * O['20']}
    return dict(c_F2_ramp_0_q_0_0=q, c_F2_ramp_0_cls02_young_0=young, c_F2_ramp_0_topJ_1=top, c_F2_ramp_0_cls01_data_0_0=cls01,
                c_F4_outer_0_cls01_sup_w=o01, c_F4_outer_0_cls11_sup_w=o11)
for nm, tr in comps_true().items():
    lit = {(a, b): c for a, b, c in COMPS[nm]}
    assert set(lit) == set(tr), (nm, lit.keys(), tr.keys())
    for k in tr: chk('comps %s %s' % (nm, k), tr[k], lit[k])
# outer kappa
sw01 = F('3.8640262692296e-9'); sw11 = F('3.3668392600047e-10'); suprho = F('2.5701748939521e-11')
mu = F(6369051672525773, 2**52)
kap00 = F('5.84251056371e-9'); kap01 = F('1.70282351654e-9')
chk('kappa00', sw01 * mu / 2 + Y2 * suprho, kap00); chk('kappa01', sw01 / (2 * mu) + sw11, kap01)
OUT['fail'] = FAIL; OUT['Ab'] = {k: {kk: float(vv) for kk, vv in Ab(BOX[k]).items()} for k in BOX}
json.dump(OUT, open('/home/claude/s1spec/writeup/lean_wp/D1_PW0/out/pw0_numbers.json', 'w'), indent=1)
for k, v in OUT['checks'].items(): print('%-70s %s room %s' % (k, v['ok'], v['rel_room']))
print('YC', OUT['YC']); print('FAIL', FAIL)
