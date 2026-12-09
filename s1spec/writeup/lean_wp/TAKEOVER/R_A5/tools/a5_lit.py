#!/usr/bin/env python3
"""R_A5 check, part 2 [cert: python-flint arb 128 bit, outward; exact Fraction comparisons]: the A5 (ChartNum) literal inequalities with the boxes
chosen in DESIGN_A5.md.
 (L1) RampBox literals (decimal, as Lean will hold them) <= the certificate's boxes UPd(raw double) of n1_chart.py  [exact].
 (L2) ramp fields: the pinned n1_chart values (certified uppers, manifest_v39) <= the Lean literals of SA/Consts.lean  [exact; the certificate box = RampBox].
 (L3) core fields with the TWO-ZONE CoreBox: sigma in [28, 32] (x = sigma - sigma_tip <= 34.25): RampBox (raw verifier doubles);
      sigma in [32, 60]: member boxes |w| <= 1/2 (B1c.w60), |w'| <= 0.02 (B1c.d1), |w''| <= 0.6/32 (MemB2.s1, y >= 32), |alpha| <= alpha_far.
      n1_chart.py used the raw verifier doubles on ALL of [28, 60]; the verifier certifies them only for x <= 34.25.  Replay of n1_chart.cell
      (levels 0, 1 and e; B_02 = B_03 = B_12 = B_13 = 0) with the two-zone boxes against chiC0, chiC1, eC.
 (L4) shell fields: pinned chart4_shell values <= the 6-digit literals proposed by gate A0 (GATES_REPORT sec. A.4)  [exact]; ShellBox literals <= cert boxes.
The certificate expressions are rebuilt verbatim from n1_chart.py (k <= 1).  Output R_A5/out/a5_lit.json."""
import sys, os, json, math, time
os.environ.setdefault('GATES_OUT', '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/R_A5/out')
sys.path.insert(0, '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES/tools')
import gcommon as G
from fractions import Fraction as Fr
from decimal import Decimal
sys.path.insert(0, '/home/claude/s1spec/step4/p2/t9h'); sys.path.insert(0, '/home/claude/s1spec/step3nl/agent_int/v3'); sys.path.insert(0, '/home/claude/s1spec/step3nl')
sys.path.insert(0, '/home/claude/s1spec/step3')
import sympy as sp
from flint import arb, ctx
import s1chart
import hstail as HT
import lintail2 as LT
import c4fun as C4
ctx.prec = 128
T0 = time.time(); CHK = {}
def ok(name, val):
    CHK[name] = bool(val); print('%-120s %s (%.0fs)' % (name, bool(val), time.time() - T0), flush=True); assert val, name
UPf = lambda v: math.nextafter(float(abs(v).upper()), math.inf)
UPd = lambda x: math.nextafter(float(x), math.inf)
STIP = s1chart.SIG_TIP
P = arb('1.0246'); C13 = arb('1.3056')
RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
N1J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json'
C4J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json'
L_CONSTS = os.path.join(G.LEAN, 'SA/Consts.lean')
V = json.load(open(RT)); assert V['alpha1'] == 0.00015
FM = V['far_max']; SR = V['S_ramp_max_along_trajectory']
N1 = json.load(open(N1J)); C4R = json.load(open(C4J))['res']; LL = G.lean_defs(L_CONSTS)
D = lambda t: Fr(Decimal(t))
# ------------------------------------------------------------------ (L1) RampBox literals
RB = dict(w0='7.475057733935293e-4', w1='0.001160564936278624', w2='0.015459208322197328')         # Lean decimals (repr of the raw doubles)
certbox = dict(w0=UPd(max(FM['far_w'], SR)), w1=UPd(max(FM['sI1'], SR)), w2=UPd(FM['sI2']))
ok('L1: n1_chart recorded boxes == UPd(raw doubles)', certbox['w0'] == N1['verifier']['w_sup'] and certbox['w1'] == N1['verifier']['w1_sup'] and certbox['w2'] == N1['verifier']['w2_sup'])
ok('L1: RampBox decimals <= certificate boxes (exact)', all(D(RB[k]) <= Fr(certbox[k]) for k in RB))
ok('L1: RampBox decimals == exact value of the raw verifier doubles up to < 1 ulp (decimal repr)', all(float(RB[k]) == {'w0': max(FM['far_w'], SR), 'w1': max(FM['sI1'], SR), 'w2': FM['sI2']}[k] for k in RB))
# ------------------------------------------------------------------ (L2) ramp literals vs pinned certificate values
MAPR = dict(chiR0=('ramp', 'sup_add', 0), chiR1=('ramp', 'sup_add', 1), chiR2=('ramp', 'sup_add', 2), chiR3=('ramp', 'sup_add', 3),
            XR0=('ramp', 'X_W', 0), XR1=('ramp', 'X_W', 1), XR2=('ramp', 'X_W', 2), XR3=('ramp', 'X_W', 3),
            b22R=('ramp', 'beta22', None), b32R=('ramp', 'beta32', None), b33R=('ramp', 'beta33', None), db22R=('ramp', 'Dbeta22', None),
            epsR=('ramp', 'eps', None), eR=('ramp', 'e', None), rhoR=('ramp', 'rho_meas', None),
            chiC0=('core', 'sup_add', 0), chiC1=('core', 'sup_add', 1), eC=('core', 'e', None))
L2 = {}
for nm, (blk, key, idx) in MAPR.items():
    cert = N1[blk][key][idx] if idx is not None else N1[blk][key]
    L2[nm] = dict(literal=G.fstr(LL[nm], 16), certified=cert, holds=bool(LL[nm] >= Fr(cert)), room=float(LL[nm] / Fr(cert) - 1))
ok('L2: all 18 SA/Consts chart literals >= pinned n1_chart certified values (exact)', all(v['holds'] for v in L2.values()))
ok('L2: ramp shift e < 2^-19 and eta < 1 (Y\' > 0)', Fr(N1['ramp']['e']) < Fr(1, 2 ** 19) and N1['ramp']['eta'] < 1)
# ------------------------------------------------------------------ certificate expressions, k <= 1 (n1_chart.py verbatim)
s = sp.Symbol('s', positive=True)
dlf = sp.Function('dl')(s); uf = sp.Function('u')(s); ef = sp.Function('e')(s); Ef = sp.Function('E')(s)
kf = dlf.diff(s); bf = uf.diff(s)
ETA = 2 * sp.sin(dlf / 2) ** 2 + bf * sp.sin(dlf) + uf * kf * sp.cos(dlf)
EPS = (ef / s + ETA) / (1 - ETA)
NUM = (1 - kf * uf + bf ** 2) * sp.sin(dlf) + kf * uf * bf * sp.cos(dlf); DEN = (1 - kf * uf) * sp.cos(dlf) - bf * sp.sin(dlf); PHI = NUM / DEN
DS = sp.symbols('d0:6'); US = sp.symbols('u0 b0 b1 b2 b3 b4'); E0 = sp.Symbol('e0')
def to_syms(ex, K):
    for i in range(K, -1, -1): ex = ex.subs(Ef.diff(s, i) if i else Ef, EPS.diff(s, i) if i else EPS)
    for n in range(6, 0, -1): ex = ex.subs(ef.diff(s, n), -ETA.diff(s, n - 1))
    for n in range(5, -1, -1): ex = ex.subs(uf.diff(s, n) if n else uf, US[n])
    for n in range(5, -1, -1): ex = ex.subs(dlf.diff(s, n) if n else dlf, DS[n])
    return ex.subs(ef, E0)
Top = lambda F: (1 + Ef) * s * F.diff(s); Dop = lambda F: s * F.diff(s)
CHI = {}; Fb = bf; Fp = PHI; Db = bf
for kk in range(2):
    if kk: Fb, Fp, Db = Top(Fb), Top(Fp), Dop(Db)
    CHI[kk] = to_syms(sp.expand(Fb - Db), kk) + to_syms(Fp, kk)
b2, b3 = US[3], US[4]
ok('chi_0, chi_1 free of b2, b3 (B_02 = B_03 = B_12 = B_13 = 0)', all(b2 not in CHI[k].free_symbols and b3 not in CHI[k].free_symbols for k in (0, 1)))
ETA_S = ETA.subs({bf: US[1], uf: US[0], kf: DS[1]}).subs(dlf, DS[0])
IP = sp.Function('ipow')
def ipow(a, n):
    n = int(n)
    if n < 0: return 1 / ipow(a, -n)
    r = arb(1)
    for _ in range(n): r = r * a
    return r
fixpow = lambda ex: ex.replace(lambda q: q.is_Pow and q.exp.is_Integer, lambda q: IP(q.base, q.exp))
MODL = [{'sin': lambda a: a.sin(), 'cos': lambda a: a.cos(), 'ipow': ipow}]
ARGS = (s, E0, *DS[:5], US[0], US[1], US[2])
LAM = lambda ex: sp.lambdify(ARGS, fixpow(sp.sympify(ex)), modules=MODL)
FA = {kk: LAM(CHI[kk]) for kk in range(2)}; FETA = LAM(ETA_S)
ev = lambda f, a: arb(UPf(arb(0) + f(*a)))
def cell(s0, s1, al, wsup, w1sup, w2sup):
    S = s0.union(s1)
    kb, mb, pb, qs = HT.profile_bounds(s0); mu = LT.mu(s0); dlb = kb / mu
    X = S - STIP; Jp = C4.PSI.jets_any(X, float(X.mid()), 5); Jh = C4.H2.jets_any(X, float(X.mid()), 5)
    pj = lambda j: al * abs(Jp[j]) + al * al * abs(Jh[j])
    Ub = wsup + pj(0); B0b = w1sup + pj(1); B1b = w2sup + pj(2)
    sn = (dlb / 2).sin(); eb = qs + 2 * s1 * sn * sn + (pb + Ub) * dlb
    bx = lambda v: arb(0, UPf(v))
    a = (S, bx(eb), bx(dlb), bx(kb), bx(mb), bx(pb / 4), bx(kb * (s1 + qs) / 4), bx(Ub), bx(B0b), bx(B1b))
    e = arb(UPf(eb)); A = [ev(FA[k], a) for k in range(2)]
    dU = e * C13 * al * P * (s1 + e) ** (P - 1)
    Z = arb(UPf(arb(0)))                                     # n1_chart's ev() of the identically zero B_k2, B_k3 (k <= 1): one denormal, kept for bit-identity
    add = [arb(UPf(A[k] + Z * pj(3) + Z * pj(4) + (Z / s0 ** 2 + 2 * Z / s0 ** 3) * s1 * w2sup + P ** k * dU)) for k in range(2)]
    return dict(add=add, e=e, eta=ev(FETA, a), pb=float(pb.upper()), dlb=float(dlb.upper()))
mx = lambda L: UPf(arb(UPf(max(L, key=lambda v: float(v.upper())))))        # n1_chart: UPf(mx(..)), mx = arb(UPf(max))
core_edges = [arb(28) + arb(i) / 4 for i in range(32 * 4 + 1)]
AL1 = arb('1.5e-4'); AL2 = arb('2.5e-4')
WR = (arb(certbox['w0']), arb(certbox['w1']), arb(certbox['w2']))
WF = (arb('0.5'), arb('0.02'), arb('0.6') / 32)
res = {}
# reproduction of the pinned core values with the certificate's (one-zone) boxes
one = [cell(core_edges[i], core_edges[i + 1], AL1, *WR) for i in range(128)]
rep = dict(sup_add=[mx([c['add'][k] for c in one]) for k in range(2)], e=mx([c['e'] for c in one]))
print('one-zone replay', rep, 'pinned', N1['core']['sup_add'][:2], N1['core']['e'], flush=True)
ok('L3: one-zone replay == pinned n1_chart core (sup_add_0, sup_add_1, e), bit for bit', rep['sup_add'][0] == N1['core']['sup_add'][0] and rep['sup_add'][1] == N1['core']['sup_add'][1] and rep['e'] == N1['core']['e'])
for tag, alf in (('alpha1', AL1), ('alpha2.5e-4', AL2)):
    near = [cell(core_edges[i], core_edges[i + 1], AL1, *WR) for i in range(16)]            # sigma in [28, 32]
    far = [cell(core_edges[i], core_edges[i + 1], alf, *WF) for i in range(16, 128)]        # sigma in [32, 60]
    r = dict(near=dict(sup_add=[mx([c['add'][k] for c in near]) for k in range(2)], e=mx([c['e'] for c in near])),
             far=dict(sup_add=[mx([c['add'][k] for c in far]) for k in range(2)], e=mx([c['e'] for c in far]), eta=mx([c['eta'] for c in far])))
    tz = dict(chiC0=max(r['near']['sup_add'][0], r['far']['sup_add'][0]), chiC1=max(r['near']['sup_add'][1], r['far']['sup_add'][1]), eC=max(r['near']['e'], r['far']['e']))
    r['two_zone'] = {nm: dict(value=v, literal=G.fstr(LL[nm], 16), holds=bool(LL[nm] >= Fr(v)), room=float(LL[nm] / Fr(v) - 1),
                              far_over_literal=float(Fr(r['far']['sup_add'][0] if nm == 'chiC0' else r['far']['sup_add'][1] if nm == 'chiC1' else r['far']['e']) / LL[nm])) for nm, v in tz.items()}
    res[tag] = r
    ok('L3 (%s on the far zone): chiC0, chiC1, eC hold with the two-zone CoreBox' % tag, all(v['holds'] for v in r['two_zone'].values()))
    print('   ', tag, {nm: ('far/literal %.3e' % v['far_over_literal']) for nm, v in r['two_zone'].items()}, 'far eta', r['far']['eta'], flush=True)
# what the one-zone *member* box would give on the first far cell [32, 32.25] vs near: recorded for the report
# ------------------------------------------------------------------ (L4) shell
SH6 = dict(Abar0='1.68492e-44', Abar1='2.25973e-42', Abar2='3.02299e-40', Abar3='4.07569e-38', Abar4='5.54553e-36', Bbar22='3.54039e-40', Bbar32='9.61483e-38', Bbar33='2.58601e-38',
           Bbar42='2.18232e-35', Bbar43='8.83222e-36', Bbar44='1.77122e-36', B422='1.39685e-36', e='1.60368e-44', rho_meas='2.22045e-16', eps_c='3.91979e-44')
certsh = {**{'Abar%d' % k: C4R['Abar'][k]['up'] for k in range(5)}, **{'Bbar' + k: v['up'] for k, v in C4R['Bbar'].items()}, 'B422': C4R['B422']['up'], 'e': C4R['e']['up'],
          'rho_meas': C4R['rho_meas']['up'], 'eps_c': C4R['eps_c']['up']}
L4 = {k: dict(literal=SH6[k], certified=certsh[k], holds=bool(D(SH6[k]) >= Fr(certsh[k])), room=float(D(SH6[k]) / Fr(certsh[k]) - 1)) for k in SH6}
ok('L4: the 6-digit shell literals >= pinned chart4_shell certified values (exact)', all(v['holds'] for v in L4.values()))
SB = dict(alpha='2.5e-4', w0='0.5', w1='0.0153')
ok('L4: ShellBox literals <= chart4_shell boxes (alpha 2.5e-4, w 1/2, w1 = S0V up, w2 = up(S1V/54.75) >= 0.6/54.75)',
   D(SB['w1']) <= Fr(C4R['boxes']['w1']) and Fr(6, 10) / Fr(5475, 100) <= Fr(C4R['boxes']['w2']) and C4R['boxes']['alpha'] == '2.5e-4' and C4R['boxes']['w'] == '0.5')
ok('L4: shell [54.75, 57.76] contains [57, 60) + sigma_tip for sigma_tip in [-2.25, -2.249]', Fr(5475, 100) <= 57 - Fr(225, 100) and 60 - Fr(2249, 1000) <= Fr(5776, 100))
out = dict(stage='R_A5 a5_lit', rampbox=dict(lean_decimals=RB, cert_boxes=certbox), ramp_core_literals=L2, core_one_zone_replay=rep, core_two_zone=res,
           corebox=dict(near='sigma <= 32: RampBox', far='sigma > 32: |w| <= 1/2, |w\'| <= 0.02, |w\'\'| <= 0.6/32'), shell_literals=L4, shellbox=SB, checks=CHK, all_pass=all(CHK.values()),
           args=G.args_block([os.path.abspath(__file__), os.path.join('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES/tools', 'gcommon.py'), RT, N1J, C4J, L_CONSTS,
                              s1chart.__file__, HT.__file__, LT.__file__, C4.__file__, '/home/claude/s1spec/step3nl/psi3fun.py', '/home/claude/s1spec/step3nl/h2fun.py',
                              '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py', '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/code/chart4_shell.py']))
h = G.dump('a5_lit.json', out)
print('a5_lit done, all_pass', out['all_pass'], 'sha', h, '(%.0fs)' % (time.time() - T0))
