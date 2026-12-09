#!/usr/bin/env python3
"""Chart addendum stage (step3nl_v4c_chart_addendum), certified: python-flint arb at 128 bits with outward rounding
(math.nextafter on every double read-out), exact Fraction comparisons with the Lean literals.

(a) CORE, two-zone replay of n1_chart.py (fix13_v37chain/n1, pinned v39), levels 0, 1 and the shift e, sigma in [28, 60]:
      sigma <= 32 (x = sigma - sigma_tip <= 34.25): RampBox = the raw verifier doubles (rate_table_fin13v4c_a0.00015.json, one ulp up,
                  exactly n1_chart's WSUP/W1SUP/W2SUP), |alpha| <= alpha1 = 1.5e-4;
      sigma >  32: member boxes |w| <= 1/2 (B1cBox.w60), |w'| <= 0.02 (B1cBox.d1), |w''| <= 0.6/32 (MemB2.s1), |alpha| <= alpha1.
    Corrects F-2: n1_chart.py:54-56 applied the verifier sups (certified only on x <= 34.25) to every core cell up to sigma = 60 (x <= 62.25).
    First the one-zone replay must reproduce the pinned core sup_add[0], sup_add[1], e bit for bit (evaluator identity), then the
    two-zone values are compared with the committed Lean literals chiC0, chiC1, eC (SA/Consts.lean).
    Supplementary variant (robustness, recorded, not a ChartNum field): far zone at |alpha| <= 2.5e-4 with |w''| <= 0.6/31.
(b) SHELL: the 6-digit shell literals of gate A0 (GATES_REPORT.md sec. A.4; DESIGN_A5.md sec. 2.3: AshK, Bsh*, eSh, epsSh, rhoSh)
    >= the pinned chart4_shell.json certified uppers (|alpha| <= 2.5e-4, member boxes), exact; ShellBox literals <= the certificate boxes.
(c) FEED: sup over all shapes with Lambda <= peak^2, peak = SA.peak = 5.3085e-8, of the Lean derived-sup formulas
    (EIS/DerivedSups.lean, eiC literals of EIS/Const.lean, exact) against the RampBox literals wR0, wR1, wR2 (decimal repr of the raw
    doubles), field by field of RampSupNum (DESIGN_A5 sec. 3.4), incl. the x-sliver [16.249, 16.25) via f12_sliver F2 constants
    rounded up to the Lean literals 2.7e-14, 1.08e-10. Method: the formulas are nondecreasing in each norm (all constants >= 0), so on an
    angle box [t0, t1] of the quarter ellipse the value at (cos t0, sin t1) bounds the box; NBOX boxes cover [0, pi/2].
Output out/chart_addendum.json (+ out/chart_addendum.timing.json)."""
import sys, os, json, math, time
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c_chart_addendum/code')
import common as G
from fractions import Fraction as Fr
from decimal import Decimal
P2 = '/home/claude/s1spec/step4/p2'
for d in (P2 + '/t9h', '/home/claude/s1spec/step3nl/agent_int/v3', '/home/claude/s1spec/step3nl', '/home/claude/s1spec/step3', '/home/claude/s1spec/lin'):
    sys.path.insert(0, d)
import sympy as sp
from flint import arb, ctx
import s1chart
import hstail as HT
import lintail2 as LT
import c4fun as C4
ctx.prec = 128
T0 = time.time(); CHK = {}; TIMES = {}


def ok(name, val):
    CHK[name] = bool(val)
    TIMES[name] = round(time.time() - T0, 1)
    print('%-118s %s (%.0fs)' % (name, bool(val), time.time() - T0), flush=True)
    assert val, name


UPf = lambda v: math.nextafter(float(abs(v).upper()), math.inf)
UPd = lambda x: math.nextafter(float(x), math.inf)
D = lambda t: Fr(Decimal(t))
STIP = s1chart.SIG_TIP
P = arb('1.0246'); C13 = arb('1.3056')

# ------------------------------------------------------------------ inputs
N1PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py'
N1J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json'
C4PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/code/chart4_shell.py'
C4J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json'
RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
F12 = '/home/claude/s1spec/step4/p2/out_v38/f12/f12_sliver.json'
MODS = [s1chart.__file__, HT.__file__, LT.__file__, C4.__file__, '/home/claude/s1spec/step3nl/psi3fun.py', '/home/claude/s1spec/step3nl/h2fun.py']
L_SA = os.path.join(G.LEAN, 'SA/Consts.lean')
L_EIC = os.path.join(G.LEAN, 'EIS/Const.lean')
L_EN = os.path.join(G.LEAN, 'DefsEnergy.lean')
L_EISD = os.path.join(G.LEAN, 'EIS/Defs.lean')
L_CUT = os.path.join(G.LEAN, 'DefsCutoff.lean')
L_HO = os.path.join(G.LEAN, 'HandOff.lean')
L_BSM = os.path.join(G.LEAN, 'BSMembers.lean')
L_DS = os.path.join(G.LEAN, 'EIS/DerivedSups.lean')
DES = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/R_A5/DESIGN_A5.md'
GREP = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES/GATES_REPORT.md'
REQ_PINNED = [N1PY, N1J, C4PY, C4J, RT, F12] + MODS
ARGS = G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'common.py'),
                     N1PY, N1J, C4PY, C4J, RT, F12, L_SA, L_EIC, L_EN, L_EISD, L_CUT, L_HO, L_BSM, L_DS, DES, GREP] + MODS, REQ_PINNED)

V = json.load(open(RT)); assert V['alpha1'] == 0.00015
FM = V['far_max']; SR = V['S_ramp_max_along_trajectory']
N1 = json.load(open(N1J)); C4R = json.load(open(C4J))['res']; F2 = json.load(open(F12))['F2']
LSA = G.lean_defs(L_SA); LEN = G.lean_defs(L_EN); LHO = G.lean_defs(L_HO)
EIC = G.lean_struct_fields(L_EIC, 'def eiC : EIC where')

# ------------------------------------------------------------------ Lean-side facts read as text (fidelity of the inputs)
ok('lean: alpha1 = 3/20000 (HandOff.lean); muL = 2/25, epsI = 3/100000, epsE = 1/100000 (DefsEnergy.lean)',
   LHO['alpha1'] == Fr(3, 20000) and LEN['muL'] == Fr(2, 25) and LEN['epsI'] == Fr(3, 100000) and LEN['epsE'] == Fr(1, 100000))
ok('lean: SA.peak = 5.3085e-8; chiC0, chiC1, eC present (SA/Consts.lean)', LSA['peak'] == D('5.3085e-8') and all(k in LSA for k in ('chiC0', 'chiC1', 'eC')))
_tx = open(L_EISD, encoding='utf-8').read(); _tc = open(L_CUT, encoding='utf-8').read(); _tb = open(L_BSM, encoding='utf-8').read(); _td = open(L_DS, encoding='utf-8').read()
ok('lean: KR16 = Real.exp (phi 16.25), phi x = (1 + x ^ 2) ^ (2 / 3 : ℝ) / 4 (text)', 'def KR16 : ℝ := Real.exp (phi 16.25)' in _tx and 'def phi (x : ℝ) : ℝ := (1 + x ^ 2) ^ (2 / 3 : ℝ) / 4' in _tc)
ok('lean: member boxes w60 |w| <= 1/2, d1 |w\'| <= 0.02, s1 yOf x * |w\'\'| <= 0.6 (BSMembers.lean text)',
   '|w x| ≤ 1 / 2' in _tb and 'd1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 w x| ≤ 0.02' in _tb and 'yOf x * |wD2 (B.w D τ) x| ≤ 0.6' in _tb)
ok('lean: derived-sup formulas sI1V, sI2V, sset0, sset1, S0sV as used in (c) (EIS/DerivedSups.lean text)',
   'Real.sqrt (N.V0 * (C.KW * (C.PSI1W * N.V0 + 2 * N.V1)))' in _td and 'Real.sqrt (N.V1 * (C.KW * (C.PSI1W * N.V1 + 2 * N.V2)))' in _td and
   'Real.sqrt (N.A * (K * (C.PHX * N.A + 2 * N.W1)))' in _td and 'Real.sqrt (N.W1 * (K * (C.PHX * N.W1 + 2 * N.B)))' in _td and
   'sset0 C N KR16 + Real.sqrt (min C.PHI34 C.PHI34_c4) * N.V0' in _td)
EIC_NEED = ('KW', 'PSI1W', 'C1W', 'c1', 'PHX', 'K12', 'PHI34', 'PHI34_c4')
ok('lean: eiC fields %s present and > 0 (EIS/Const.lean)' % (EIC_NEED,), all(k in EIC and EIC[k] > 0 for k in EIC_NEED))
ok('sigma_tip enclosure inside [-2.25, -2.249] (s1chart.SIG_TIP)', (STIP + arb('2.25')).lower() >= 0 and (STIP + arb('2.249')).upper() <= 0)

# ================================================================== (a) two-zone core
RB = dict(w0='7.475057733935293e-4', w1='0.001160564936278624', w2='0.015459208322197328')        # Lean decimals wR0, wR1, wR2
raw = dict(w0=max(FM['far_w'], SR), w1=max(FM['sI1'], SR), w2=FM['sI2'])
certbox = {k: UPd(v) for k, v in raw.items()}
ok('(a) n1_chart recorded verifier boxes == UPd(raw doubles of the pinned rate table)',
   certbox['w0'] == N1['verifier']['w_sup'] and certbox['w1'] == N1['verifier']['w1_sup'] and certbox['w2'] == N1['verifier']['w2_sup'])
ok('(a) RampBox decimals wR0..2 parse to the raw doubles and are <= the certificate boxes (exact)',
   all(float(RB[k]) == raw[k] and D(RB[k]) <= Fr(certbox[k]) for k in RB))

# --- certificate expressions chi_0, chi_1, eta: rebuilt verbatim from n1_chart.py (lines 57-104), k <= 1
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
ok('(a) chi_0, chi_1 free of b2, b3 (B_02 = B_03 = B_12 = B_13 = 0) [sym]', all(b2 not in CHI[k].free_symbols and b3 not in CHI[k].free_symbols for k in (0, 1)))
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
LARGS = (s, E0, *DS[:5], US[0], US[1], US[2])
LAM = lambda ex: sp.lambdify(LARGS, fixpow(sp.sympify(ex)), modules=MODL)
FA = {kk: LAM(CHI[kk]) for kk in range(2)}; FETA = LAM(ETA_S)
ev = lambda f, a: arb(UPf(arb(0) + f(*a)))


def cell(s0, s1, al, wsup, w1sup, w2sup):
    """n1_chart.boxes + cell (levels 0, 1, e, eta) with explicit alpha level and boxes (wsup, w1sup, w2sup)"""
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
    Z = arb(UPf(arb(0)))       # n1_chart's ev() of the identically zero B_k2, B_k3 (k <= 1) is one denormal; kept for bit identity
    add = [arb(UPf(A[k] + Z * pj(3) + Z * pj(4) + (Z / s0 ** 2 + 2 * Z / s0 ** 3) * s1 * w2sup + P ** k * dU)) for k in range(2)]
    return dict(add=add, e=e, eta=ev(FETA, a))


mx = lambda L: UPf(arb(UPf(max(L, key=lambda v: float(v.upper())))))
core_edges = [arb(28) + arb(i) / 4 for i in range(32 * 4 + 1)]
assert core_edges[16] == 32 and core_edges[-1] == 60
AL1 = G.farb(LHO['alpha1']); AL2 = arb('2.5e-4')
WR = (arb(certbox['w0']), arb(certbox['w1']), arb(certbox['w2']))           # = n1_chart WSUP, W1SUP, W2SUP
WF = (arb(1) / 2, arb(2) / 100, arb(6) / 10 / 32)
WF_wide = (arb(1) / 2, arb(2) / 100, arb(6) / 10 / 31)
one = [cell(core_edges[i], core_edges[i + 1], AL1, *WR) for i in range(128)]
rep = dict(sup_add=[mx([c['add'][k] for c in one]) for k in range(2)], e=mx([c['e'] for c in one]))
ok('(a) one-zone replay == pinned n1_chart core sup_add[0], sup_add[1], e, bit for bit (evaluator identity)',
   rep['sup_add'][0] == N1['core']['sup_add'][0] and rep['sup_add'][1] == N1['core']['sup_add'][1] and rep['e'] == N1['core']['e'])
argmax = lambda L, f: max(range(len(L)), key=lambda i: f(L[i]))
TWO = {}
for tag, alf, wf in (('main_alpha1_w2_0.6over32', AL1, WF), ('variant_alpha2.5e-4_w2_0.6over31', AL2, WF_wide)):
    near = one[:16]                                                                              # sigma in [28, 32]: RampBox, alpha1
    far = [cell(core_edges[i], core_edges[i + 1], alf, *wf) for i in range(16, 128)]             # sigma in [32, 60]: member boxes
    vals = dict(chiC0=(mx([c['add'][0] for c in near]), mx([c['add'][0] for c in far])),
                chiC1=(mx([c['add'][1] for c in near]), mx([c['add'][1] for c in far])),
                eC=(mx([c['e'] for c in near]), mx([c['e'] for c in far])))
    r = dict(far_box=dict(alpha=str(alf), w0='1/2', w1='0.02', w2='0.6/32' if wf is WF else '0.6/31'),
             far_eta_max=mx([c['eta'] for c in far]), near_eta_max=mx([c['eta'] for c in near]),
             argmax_cell_sigma0=dict(chiC0=str(28 + argmax(one, lambda c: float(c['add'][0].upper())) / 4)), fields={})
    for nm, (vn, vf) in vals.items():
        v = max(vn, vf); L = LSA[nm]
        r['fields'][nm] = dict(near=vn, far=vf, two_zone=v, lean_literal=float(L), lean_literal_exact=str(L), holds=bool(L >= Fr(v)),
                               rel_room=float(L / Fr(v) - 1), far_over_literal=float(Fr(vf) / L), near_equals_pinned_one_zone=bool(vn == (rep['e'] if nm == 'eC' else rep['sup_add'][0 if nm == 'chiC0' else 1])))
    TWO[tag] = r
    ok('(a) [%s] chiC0, chiC1, eC >= two-zone enclosures (exact vs Lean literal); far eta < 1' % tag,
       all(f['holds'] for f in r['fields'].values()) and r['far_eta_max'] < 1 and r['near_eta_max'] < 1)
ok('(a) main: near-zone sups equal the pinned one-zone values (core sups attained in [28, 32])',
   all(f['near_equals_pinned_one_zone'] for f in TWO['main_alpha1_w2_0.6over32']['fields'].values()))
ok('(a) near zone sigma <= 32 lies in x = sigma - sigma_tip <= 34.25 (verifier sup range [16.25, 34.25])', (arb(32) - STIP).upper() <= 34.25)

# ================================================================== (b) shell literals
def parse_design_shell():
    import re
    t = open(DES, encoding='utf-8').read()
    m = re.search(r'def AshK : Fin 5 → ℝ := !\[([^\]]*)\]', t); ash = [x.strip() for x in m.group(1).split(',')]
    out = {'Abar%d' % i: v for i, v in enumerate(ash)}
    for lean, key in (('Bsh22', 'Bbar22'), ('Bsh32', 'Bbar32'), ('Bsh33', 'Bbar33'), ('Bsh42', 'Bbar42'), ('Bsh43', 'Bbar43'), ('Bsh44', 'Bbar44'),
                      ('Bsh422', 'B422'), ('eSh', 'e'), ('epsSh', 'eps_c'), ('rhoSh', 'rho_meas')):
        out[key] = re.search(r'def %s : ℝ := ([0-9.eE+\-]+)' % lean, t).group(1)
    return out


SH6 = dict(Abar0='1.68492e-44', Abar1='2.25973e-42', Abar2='3.02299e-40', Abar3='4.07569e-38', Abar4='5.54553e-36', Bbar22='3.54039e-40',
           Bbar32='9.61483e-38', Bbar33='2.58601e-38', Bbar42='2.18232e-35', Bbar43='8.83222e-36', Bbar44='1.77122e-36', B422='1.39685e-36',
           e='1.60368e-44', eps_c='3.91979e-44', rho_meas='2.22045e-16')
LEANNAME = dict(Abar0='AshK 0', Abar1='AshK 1', Abar2='AshK 2', Abar3='AshK 3', Abar4='AshK 4', Bbar22='Bsh22', Bbar32='Bsh32', Bbar33='Bsh33',
                Bbar42='Bsh42', Bbar43='Bsh43', Bbar44='Bsh44', B422='Bsh422', e='eSh', eps_c='epsSh', rho_meas='rhoSh')
ok('(b) the 15 shell literals == those of DESIGN_A5 sec. 2.3 (ChartNum draft)', parse_design_shell() == SH6)
_g = open(GREP, encoding='utf-8').read()
ok('(b) the 14 gate-A0 shell literals appear in GATES_REPORT sec. A.4 (eps_c is DESIGN_A5 only)', all(SH6[k] in _g for k in SH6 if k != 'eps_c'))
certsh = {**{'Abar%d' % k: C4R['Abar'][k]['up'] for k in range(5)}, **{'Bbar' + k: v['up'] for k, v in C4R['Bbar'].items()}, 'B422': C4R['B422']['up'],
          'e': C4R['e']['up'], 'rho_meas': C4R['rho_meas']['up'], 'eps_c': C4R['eps_c']['up']}
SHELL = {k: dict(lean=LEANNAME[k], literal=SH6[k], certified_upper=certsh[k], holds=bool(D(SH6[k]) >= Fr(certsh[k])),
                 rel_room=float(D(SH6[k]) / Fr(certsh[k]) - 1), is_minimal_6digit_up=bool(D(SH6[k]) == G.rup(Fr(certsh[k]), 6))) for k in SH6}
ok('(b) all 15 shell literals >= pinned chart4_shell certified uppers (exact)', all(v['holds'] for v in SHELL.values()))
B = C4R['boxes']
ok('(b) chart4_shell boxes: alpha 2.5e-4, |w| <= 1/2; ShellBox |w\'| <= 0.0153 <= cert w1, 0.6/54.75 <= cert w2 (exact)',
   B['alpha'] == '2.5e-4' and B['w'] == '0.5' and D('0.0153') <= Fr(B['w1']) and Fr(6, 10) / Fr(5475, 100) <= Fr(B['w2']))
ok('(b) shell sigma-range [54.75, 57.76] contains [57, 60] - sigma_tip for sigma_tip in [-2.25, -2.249]',
   Fr(5475, 100) <= 57 - Fr(225, 100) and 60 - Fr(2249, 1000) <= Fr(5776, 100))

# ================================================================== (c) feed: far sups over all shapes at the Lean peak
NBOX = int(os.environ.get('NBOX', '100000'))
F = {k: G.farb(EIC[k]) for k in EIC_NEED}
KW, PSI, C1W, c1, PHX, K12 = F['KW'], F['PSI1W'], F['C1W'], F['c1'], F['PHX'], F['K12']
PHImin = G.farb(min(EIC['PHI34'], EIC['PHI34_c4']))
KR16 = (((1 + arb('16.25') ** 2) ** (arb(2) / 3)) / 4).exp()
peak = G.farb(LSA['peak']); muL = G.farb(LEN['muL']); epsI = G.farb(LEN['epsI']); epsE = G.farb(LEN['epsE'])
WRL = {k: G.farb(D(v)) for k, v in RB.items()}
GSL, GXL = D('2.7e-14'), D('1.08e-10')                                    # Lean literals of RampSupNum.far (sliver)
ok('(c) sliver literals 2.7e-14 >= f12 sup|1/zeta - 1| and 1.08e-10 >= f12 sup|(1/zeta)\'| (pinned f12_sliver F2, exact)',
   GSL >= Fr(F2['sup_g_minus_1']) and GXL >= Fr(F2['sup_g_x']) and F2['sliver'].startswith('x in [16.249, 16.25]') and F2['label'] == 'certified')
hp = arb.pi() / 2
up = lambda v: arb(v.upper())
best = dict(sI1=arb(0), sI2=arb(0), sl=arb(0), s0_12=arb(0), s1_12=arb(0), s0_16=arb(0), s1_16=arb(0))
bfl = {k: -1.0 for k in best}


def upd(k, v):
    f = float(v.upper())
    if f > bfl[k]: bfl[k] = f; best[k] = v


for i in range(NBOX):
    t0 = hp * i / NBOX; t1 = hp * (i + 1) / NBOX
    c = arb(1) if i == 0 else up(t0.cos())
    sn = arb(1) if i == NBOX - 1 else up(t1.sin())
    # V-ellipse  muL (V0^2 + epsI V2^2) <= peak^2;  V1 <= sqrt(V0 (V2 + C1W V0))
    V0 = peak * c / muL.sqrt(); V2 = peak * sn / (muL * epsI).sqrt(); V1 = (V0 * (V2 + C1W * V0)).sqrt()
    sI1 = (V0 * (KW * (PSI * V0 + 2 * V1))).sqrt(); sI2 = (V1 * (KW * (PSI * V1 + 2 * V2))).sqrt()
    upd('sI1', sI1); upd('sI2', sI2); upd('sl', (1 + G.farb(GSL)) * sI2 + G.farb(GXL) * sI1)
    # (A, B)-ellipse  A^2 + epsE B^2 <= peak^2;  W1 <= sqrt(A (B + c1 A))
    Aa = peak * c; Bb = peak * sn / epsE.sqrt(); W1 = (Aa * (Bb + c1 * Aa)).sqrt()
    for nm, K in (('12', K12), ('16', KR16)):
        upd('s0_' + nm, (Aa * (K * (PHX * Aa + 2 * W1))).sqrt()); upd('s1_' + nm, (W1 * (K * (PHX * W1 + 2 * Bb))).sqrt())
V0max = peak / muL.sqrt()
S0s = best['s0_16'] + PHImin.sqrt() * V0max
rows = [('far.sI1', best['sI1'], 'w1', "RampSupNum.far (1): sI1 <= wR1: |w'| on [16.25, 34.25]"),
        ('far.sI2', best['sI2'], 'w2', "sI2 <= wR2: |w''| on [16.25, 34.25] (implied by far (2))"),
        ('far.sliver', best['sl'], 'w2', "RampSupNum.far (2): (1 + 2.7e-14) sI2 + 1.08e-10 sI1 <= wR2: |w''| on x in [16.249, 16.25)"),
        ('ir.sset0_K12', best['s0_12'], 'w0', 'RampSupNum.ir: sset0(K12) <= wR0'),
        ('ir.sset1_K12', best['s1_12'], 'w0', 'RampSupNum.ir: sset1(K12) <= wR0'),
        ('ir.sset0_KR16', best['s0_16'], 'w0', 'RampSupNum.ir: sset0(KR16) <= wR0'),
        ('ir.sset1_KR16', best['s1_16'], 'w0', "RampSupNum.ir: sset1(KR16) <= wR0  (|w|, |w'| on [10.25, 16.25], covers the x-sliver for w, w')"),
        ('s0s', S0s, 'w0', 'RampSupNum.s0s: sset0(KR16) + sqrt(min PHI34 PHI34_c4) V0 <= wR0 (independent maxima): |w| on [16.25, 34.25]')]
FEED = {}
for nm, bnd, box, what in rows:
    holds = bool((WRL[box] - bnd).lower() > 0)
    FEED[nm] = dict(what=what, bound_upper=UPf(bnd), box='wR' + box[1], box_literal=RB[box], holds=holds,
                    rel_room=float((1 - bnd / WRL[box]).lower()), abs_room=float((WRL[box] - bnd).lower()))
    print('   %-14s bound %.12e  box %s  rel room %.4e  %s' % (nm, FEED[nm]['bound_upper'], RB[box], FEED[nm]['rel_room'], holds), flush=True)
ok('(c) all RampSupNum rows hold at peak = 5.3085e-8, NBOX = %d (certified, monotone corners)' % NBOX, all(v['holds'] for v in FEED.values()))
# context (not a check): the pinned verifier values at s = sqrt(Lambda_max) have no room against themselves
CTX = dict(pinned_far_max=dict(sI1=FM['sI1'], sI2=FM['sI2'], far_w=FM['far_w']), pinned_S_ramp=SR,
           note='verifier values at sqrt(Lambda_max) of the alpha1 row; homogeneous of degree 1 in s: the room above comes from the finer joint sup, not from these')

out = dict(stage='step3nl_v4c_chart_addendum', label='certified (python-flint arb 128 bit, outward via math.nextafter; exact Fraction comparisons); not yet pinned',
           spec='writeup/lean_wp/TAKEOVER/R_A5/DESIGN_A5.md sec. 2.3, 3.4, 4.3, 5 (F-2), 6',
           a_core_two_zone=dict(rampbox=dict(lean_decimals=RB, cert_boxes=certbox), one_zone_replay=rep,
                                corebox=dict(near='sigma <= 32: RampBox, |alpha| <= 1.5e-4', far='sigma > 32: |w| <= 1/2, |w\'| <= 0.02, |w\'\'| <= 0.6/32, |alpha| <= 1.5e-4'),
                                results=TWO),
           b_shell=dict(literals=SHELL, boxes=B), c_feed=dict(peak='5.3085e-8', nbox=NBOX, rows=FEED, KR16_upper=UPf(KR16), context=CTX),
           checks=CHK, all_pass=all(CHK.values()), args=ARGS, timing=dict(check_times_s=TIMES, total_s=round(time.time() - T0, 1)))
h = G.dump('chart_addendum.json', out)
print('chart_addendum done, all_pass', out['all_pass'], 'sha256', h, '(%.0fs)' % (time.time() - T0))
