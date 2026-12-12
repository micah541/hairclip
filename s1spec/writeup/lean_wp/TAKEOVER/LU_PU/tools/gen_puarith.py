#!/usr/bin/env python3
"""G-PU generator for `LemmaU/PUArith*.lean` (LU_PLAN G-PU row).  Emission authorised by the main session after PU-S
(`TAKEOVER/LU_PUS/REPORT.md` §3, PUForm sha256 8888383639d7…).

Input: the gate data model `out/gpu_gate_run1_cells.json` (written by gpu_gate.py; cellLit route: cell data = closed sweep sums
and Φ rounded UP to 15 significant digits, launch exact).  For every centre this script builds a `PUCert` (PUArithCore.lean):
every intermediate of `u_exact.py:89–114` rounded UP to 20 significant digits and every square-root witness at 18 digits
(`x ≤ r²` checked exactly here and again by `norm_num` in Lean), the lower witness `rl² ≤ 0.6931471803` for `√(log 2)`.
All arithmetic is exact (fmpq / Python ints).  It checks every `PUCert.Valid` condition exactly, `B_j ≤ B̂_j` (57) and the
U-fine `B_j ≤ B̂^fine_j` (6), and only then writes the Lean files:

  PUArithLit.lean    literal lemmas (rfl), UNn for the literal inputs, side conditions, Φ and launch bounds, cellLit defs
  PUArithCellsK.lean (K = 1..4) per-cell certificates, `Valid` proofs, the (K2) / U-fine theorems
  PUArith.lean       aggregator + axiom guards

  python3 gen_puarith.py --cells ../out/gpu_gate_run1_cells.json --outdir ../out/lean    (--plan: summary only)"""
import json, argparse, os, sys, hashlib, math
from fractions import Fraction as Fr

PUFORM_SHA = '8888383639d78498602203f9e620bd1ee704b84bd1289a68d39e16a37d1ce9ed'
NAMES = dict(namespace='CWFlow.Hairclip.Step3.LemmaU.PU', CellData='CellData', centreB='centreB', UData='UData',
             Bh='Glue.hairK.Bh', BhFine='LemmaU.BhFine', puLit='puLit', PhiOf='PhiOf', launchPresent='launchPresent',
             launchLate='launchLate')
ap = argparse.ArgumentParser()
ap.add_argument('--cells', required=True); ap.add_argument('--plan', action='store_true'); ap.add_argument('--outdir')
ap.add_argument('--puform', default='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/PUForm.lean')
A = ap.parse_args()
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
assert sha(A.puform) == PUFORM_SHA, 'PUForm.lean changed since PU-S; re-check NAMES'
D = json.load(open(A.cells)); CSHA = sha(A.cells)
IN = D['inputs']; F = IN['F']; LC = IN['LEANC']
def q(s): return Fr(s)

# ---------------------------------------------------------------- exact decimal helpers
def is_dec(x):
    d = x.denominator
    for p in (2, 5):
        while d % p == 0: d //= p
    return d == 1
def mag(x):
    """e with 10^e <= x < 10^(e+1), x > 0"""
    e = len(str(x.numerator // x.denominator)) - 1 if x >= 1 else -len(str(x.denominator // x.numerator))
    while Fr(10) ** e > x: e -= 1
    while Fr(10) ** (e + 1) <= x: e += 1
    return e
def up(x, n=20):
    if x == 0: return Fr(0)
    assert x > 0; s = mag(x) - (n - 1); u = Fr(10) ** s
    m = math.ceil(x / u); return m * u
def sqw(x, n=18):
    """n-digit decimal r >= sqrt(x), r^2 >= x exactly"""
    if x == 0: return Fr(0)
    e = mag(x) // 2; s = e - (n - 1)              # unit 10^s
    k = -s                                          # r = m / 10^k
    N = x * Fr(10) ** (2 * k); m = math.isqrt(math.ceil(N))
    while Fr(m) ** 2 < N: m += 1
    r = Fr(m) / Fr(10) ** k; assert r * r >= x and r >= 0; return r
def sqlo(x, n=18):
    e = mag(x) // 2; s = e - (n - 1); k = -s
    N = x * Fr(10) ** (2 * k); m = math.isqrt(math.floor(N))
    while Fr(m) ** 2 > N: m -= 1
    r = Fr(m) / Fr(10) ** k; assert 0 < r and r * r <= x; return r
def lean(x):
    """exact decimal literal of a Fraction (must be a finite decimal)"""
    x = Fr(x); assert is_dec(x), x
    if x == 0: return '0'
    neg = x < 0; x = abs(x); k = 0
    while (x * 10 ** k).denominator != 1: k += 1
    m = (x * 10 ** k).numerator
    s = str(m)
    # normalise: strip trailing zeros of m
    while k > 0 and s.endswith('0'): s = s[:-1]; k -= 1
    t = s if k == 0 else '%se-%d' % (s, k)
    return ('-' if neg else '') + t

# ---------------------------------------------------------------- constants (Lean literals)
EH = [q(x) for x in LC['Eh']]; BH = [q(x) for x in LC['Bh']]; BHF = [q(x) for x in LC['BhFine']]
C0 = [q(x) for x in LC['C0']]; C1 = [q(x) for x in LC['C1']]; H2 = [q(x) for x in LC['H2']]; H3 = [q(x) for x in LC['H3']]
ABAR = q(LC['abar']); G = q(LC['g'])
K = {k: q(v) for k, v in F['K'].items()}; GH = {k: q(v) for k, v in F['GH'].items()}
D28 = q(F['D28p']); GAM1 = q(F['Gam1']); PHI28 = q(F['phi28']); LMAX = q(F['Lmax']); R = q(F['R'])
C33 = q(F['c33']); C223 = q(F['c223']); FOOT = [q(x) for x in F['footw']]; OUTER = [q(x) for x in F['outer']]
DU = [q(x) for x in F['deltaU']]; CAD = q(F['CAD']); QD = q(F['qD']); DIN = [q(x) for x in F['Din']]
INTW = q(F['intW']); EXP06 = q(F['exp06']); CPR = [q(x) for x in F['cprime']]
P = Fr(5123, 5000); KB = Fr(1, 1000); EPS28 = Fr(1, 28 ** 4); LN2LO = Fr('0.6931471803'); UMAX = Fr(9, 100)
CMIN = Fr(1, 4) - ABAR; CPLUS = Fr(1, 4) + ABAR + ABAR / 28
SURP = [(1 - 4 * ABAR) * G - GH['%d%d' % (k, k)] * D28 for k in range(3)]
BDEN = CMIN * KB - ABAR * ((GAM1 + 1) + KB / 28)
BABS = CMIN * KB / (2 * ABAR * ((GAM1 + 4) + KB / 28))
assert SURP[0] > 0 and SURP[1] > 0 and SURP[2] < 0 and BDEN > 0

# ---------------------------------------------------------------- per-centre data (cellLit) and certificates
CELLS = D['cells']; CIN = {c['name']: c for c in IN['cells']}
ORDER = ['late'] + [c['name'] for c in IN['cells']]
YC = {'late': Fr(56)}; YC.update({c['name']: q(c['yc']) for c in IN['cells']})
UF = {c['name']: c['ufine'] for c in IN['cells']}; UF['late'] = False
def cell_lit(n):
    c = CELLS[n]; d = c['data']
    lit = dict(SigIn=q(d['Sigma_in']), SigE=q(d['Sigma_E']), SigX=q(d['Sigma_X']), SigRs=q(d['Sigma_rs2']), SX=q(d['S_X']),
               launch=[q(x) for x in c['launch']], Phi=[q(x) for x in c['Phi']])
    for k in ('SigIn', 'SigE', 'SigX', 'SigRs', 'SX'): assert is_dec(lit[k])
    assert all(is_dec(x) for x in lit['launch'] + lit['Phi'])
    return lit
def cert(L):
    C = {}
    C['we'] = [sqw(EH[j] * DU[j]) for j in range(3)]
    C['ek'] = [up(EH[j] + DU[j] + 2 * C['we'][j]) for j in range(3)]
    C['J'] = up(EPS28 * L['SigE'])
    C['d0'] = up(L['SX'] * C0[0] + C1[0] * L['SigX']); C['d1'] = up(L['SX'] * C0[1] + C1[1] * L['SigX'])
    C['x1'] = up(C['J'] * C['ek'][1]); C['x2'] = up(C['J'] * C['ek'][2])
    b_ = C['J'] * P ** 6 * DU[0]
    C['wx3'] = sqw(C['d1'] * b_); C['x3'] = up(C['d1'] + b_ + 2 * C['wx3'])
    C['jf'] = up(C['J'] * C['ek'][2]); C['jg'] = up(2 * (C['x3'] + LMAX ** 2 * C['jf'] / 4))
    C['p2'] = up(2 * R * D28 * C['ek'][2]); C['wp2'] = sqw(C['p2'])
    C['wqa'] = sqw(C['jf'] ** 3 * C['jg']); C['wqb'] = sqw(C['wqa'])
    C['rl'] = sqlo(LN2LO); C['rt2'] = sqw(Fr(2))
    C['s33'] = up(C33 * C['wp2'] * (C['jf'] / C['rl'] + C['rt2'] * C['wqb']))
    C['wjg'] = sqw(C['jf'] * C['jg']); C['wt1'] = sqw(C['p2'] * (C['jf'] / LN2LO + 2 * C['wjg']))
    C['wsx'] = sqw(C['x3']); C['t223'] = up(C223 * C['wt1'] * C['wsx'])
    ek, J = C['ek'], C['J']; tot = [None] * 3; wt = [None] * 3; B = [None] * 3
    tot[0] = up(L['launch'][0] + CPLUS * L['SigIn'] * ek[0] + K['00'] * J * ek[0] + K['01'] * C['x1'] + OUTER[0])
    wt[0] = sqw(tot[0]); B[0] = up((wt[0] + L['Phi'][0]) ** 2)
    tot[1] = up(L['launch'][1] + CPLUS * L['SigIn'] * ek[1] + (K['10'] * J * ek[0] + K['11'] * J * ek[1])
                + (K['12'] * C['x2'] + K['13'] * C['x3']) + FOOT[1] * C['jf'] + GH['10'] * (J * ek[0] + D28 * B[0] / SURP[0]) + OUTER[1])
    wt[1] = sqw(tot[1]); B[1] = up((wt[1] + L['Phi'][1]) ** 2)
    tot[2] = up(L['launch'][2] + CPLUS * L['SigIn'] * ek[2] + (K['20'] * J * ek[0] + K['21'] * J * ek[1] + K['22'] * J * ek[2])
                + K['23'] * C['x3'] + L['SigRs'] * ek[2] + FOOT[2] * C['jf'] + C['s33'] + C['t223']
                + (GH['20'] * (J * ek[0] + D28 * B[0] / SURP[0]) + GH['21'] * (J * ek[1] + D28 * B[1] / SURP[1]))
                + ABAR * B[1] / BDEN + OUTER[2])
    wt[2] = sqw(tot[2]); B[2] = up((wt[2] + L['Phi'][2]) ** 2)
    C['tot'], C['wt'], C['B'] = tot, wt, B
    return C
LITS = {n: cell_lit(n) for n in ORDER}; CERTS = {n: cert(LITS[n]) for n in ORDER}
ROOMS = {n: dict(K2=[BH[j] / CERTS[n]['B'][j] for j in range(3)], UF=[BHF[j] / CERTS[n]['B'][j] for j in range(3)] if UF[n] else [])
         for n in ORDER}
for n in ORDER:
    assert all(r >= 1 for r in ROOMS[n]['K2']), (n, ROOMS[n])
    assert all(r >= 1 for r in ROOMS[n]['UF']), (n, ROOMS[n])
    # sanity: the certificate B agrees with the gate's cellLit B (both are upper bounds of the same exact value) to 1e-12 rel
    gB = [q(x) for x in CELLS[n]['B']]
    assert all(abs(CERTS[n]['B'][j] / gB[j] - 1) < Fr(1, 10 ** 12) for j in range(3)), (n, [float(CERTS[n]['B'][j] / gB[j] - 1) for j in range(3)])
# side: launch (present exact, late with witnesses), Phi with witnesses
LATEW = [sqw(CAD * EH[j] * DIN[j]) for j in range(3)]
for j in range(3):
    assert EH[j] * CAD + DIN[j] + 2 * LATEW[j] + QD * 2 * BH[j] <= LITS['late']['launch'][j]
for n in ORDER[1:]:
    c = CIN[n]
    for j in range(3): assert q(c['c2']) * H2[j] + q(c['c3']) * H3[j] <= LITS[n]['launch'][j]
WA = sqw(D28 * INTW); WB = sqw(D28)
def phi_w(yc, j): return (ABAR * P * UMAX / yc * WA + CPR[j] * UMAX * EXP06 * WB / (4 * 28 ** 4) * (Fr(28) / yc) ** 2) / CMIN
for n in ORDER:
    for j in range(3): assert phi_w(YC[n], j) <= LITS[n]['Phi'][j], (n, j)
# fixed-number side conditions
SIDE = dict(babs=BABS, R2=((1 - 4 * ABAR) * G, GH['22'] * (1 + G / Fr(56 ** 4)) * PHI28), theta=G / (Fr(28 ** 4) + G))
assert BABS >= 71 and SIDE['R2'][0] >= SIDE['R2'][1] and SIDE['theta'] <= Fr(3, 5)
minK2 = min((float(ROOMS[n]['K2'][j]), n, j) for n in ORDER for j in range(3))
minUF = min((float(ROOMS[n]['UF'][j]), n, j) for n in ORDER for j in range(len(ROOMS[n]['UF'])))
summary = dict(cells=len(ORDER), minK2=minK2, minUF=minUF, ufine={n: [float(x) for x in ROOMS[n]['UF']] for n in ORDER if UF[n]},
               babs=float(BABS), R2=float(SIDE['R2'][0] / SIDE['R2'][1]), theta=float(SIDE['theta']), cells_json_sha=CSHA)
print(json.dumps(summary, indent=1))
if A.plan: sys.exit(0)

# ---------------------------------------------------------------- Lean emission
HDR = '''/-!
# Lemma U, unit G-PU: {title}

GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/LU_PU/tools/gen_puarith.py` from `out/gpu_gate_run1_cells.json`
(sha256 `{csha}`; gate `GPU_REPORT.md`). Do not edit by hand; rerun the generator.
{body}
-/
'''
def lid(n): return n.replace('o', '_')    # Lean-safe cell id (c159_16867o100 -> c159_16867_100)
def fun3(v): return 'fun j => match j with | 0 => %s | 1 => %s | _ => %s' % tuple(lean(x) for x in v)
NS = NAMES['namespace']
OPEN = 'open Real\n\nnoncomputable section\n\nnamespace %s\n\nopen CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair\n' % NS
def tag(path, key, raw, lit, d='up', kind='a'):
    return '@cert file=%s key=%s raw=%s lit=%s dir=%s kind=%s' % (path, key, raw, lit, d, kind)
CJREL = 's1spec/writeup/lean_wp/TAKEOVER/LU_PU/out/gpu_gate_run1_cells.json'
def ftag(x):
    """a plain decimal string for tag raw/lit (numerics_table parses it exactly)"""
    x = Fr(x); return lean(x)

# ---- PUArithLit.lean
L = []
L.append('import CWFlow.Hairclip.LemmaU.PUArithCore\nimport CWFlow.Hairclip.Glue.HairConsts\nimport CWFlow.Hairclip.LemmaU.Spec\n')
L.append(HDR.format(title='literal inputs, side conditions, Φ and launch bounds, cellLit data', csha=CSHA, body='''
* rfl lemmas exposing the literals `centreB` reads (`puLit`, `hairK`, `BhFine`), used as the `norm_num` simp set;
* `unn_lit c`: the literal inputs are nonnegative (`UNn`) for every nonnegative `CellData`;
* side conditions of `UX:80–84`: `babs ≥ 71`, (R2), θ(28) ≤ 3/5; budgets of the three levels (merged Young at level 2);
* `PhiOf puLit y_c j ≤ Φ-literal` (18 launch positions, `RP:98–100`) and the launch bounds (present: `c₂H₂ + c₃H₃`, exact; late:
  `launchLate`, witness form `UX:118`);
* the 19 `cellLit_*` records (sweep closed sums and Φ rounded up to 15 digits; launch exact) and `uLit_*` (`UData`).'''))
L.append(OPEN)
rl = []
UNF = ('puLit, QHair, Glue.hairK, LemmaU.BhFine, GhL, lit_Ghat_00, lit_Ghat_10, lit_Ghat_11, lit_Ghat_20, lit_Ghat_21, lit_Ghat_22, '
       'lit_K_00, lit_K_01, lit_K_10, lit_K_11, lit_K_12, lit_K_13, lit_K_20, lit_K_21, lit_K_22, lit_K_23, lit_footw_1, lit_footw_2, '
       'lit_c33, lit_c223')
def rfl(name, lhs, val):
    # a scientific literal is syntactically the Lean field literal (`rfl`); an integer literal (e.g. 23426 = 2.3426e4) is not
    pf = 'rfl' if 'e' in lean(val) else 'norm_num [%s]' % UNF
    rl.append('theorem %s : %s = (%s : ℝ) := by\n  %s' % (name, lhs, lean(val), pf))
for kk in K: rfl('pl_K%s' % kk, 'puLit.K %s %s' % (kk[0], kk[1]), K[kk])
rfl('pl_footw1', 'puLit.footw 1', FOOT[1]); rfl('pl_footw2', 'puLit.footw 2', FOOT[2])
rfl('pl_c33', 'puLit.c33', C33); rfl('pl_c223', 'puLit.c223', C223); rfl('pl_Lmax', 'puLit.Lmax', LMAX); rfl('pl_R', 'puLit.R', R)
for j in range(3):
    rfl('pl_outer%d' % j, 'puLit.outer %d' % j, OUTER[j]); rfl('pl_dU%d' % j, 'puLit.dU %d' % j, DU[j])
    rfl('pl_Din%d' % j, 'puLit.Din %d' % j, DIN[j]); rfl('pl_cprime%d' % j, 'puLit.cprime %d' % j, CPR[j])
    rfl('hk_Eh%d' % j, 'Glue.hairK.Eh %d' % j, EH[j]); rfl('hk_Bh%d' % j, 'Glue.hairK.Bh %d' % j, BH[j])
    rfl('hk_C0_%d' % j, 'Glue.hairK.C0 %d' % j, C0[j]); rfl('hk_C1_%d' % j, 'Glue.hairK.C1 %d' % j, C1[j])
    rfl('bf_%d' % j, 'LemmaU.BhFine %d' % j, BHF[j])
rfl('pl_CAD', 'puLit.CAD', CAD); rfl('pl_qD', 'puLit.qD', QD); rfl('pl_intW', 'puLit.intW', INTW); rfl('pl_exp06', 'puLit.exp06', EXP06)
for jk in GH: rfl('gh_%s' % jk, 'GhL %s %s' % (jk[0], jk[1]), GH[jk])
L.append('/-! ### Literal lemmas (all `rfl`) -/\n\n' + '\n'.join(rl) + '\n')
SIMP = ', '.join(['pl_K%s' % k for k in K] + ['pl_footw1', 'pl_footw2', 'pl_c33', 'pl_c223', 'pl_Lmax', 'pl_R'] +
                 ['pl_outer%d' % j for j in range(3)] + ['pl_dU%d' % j for j in range(3)] + ['hk_Eh%d' % j for j in range(3)] +
                 ['hk_C0_%d' % j for j in range(3)] + ['hk_C1_%d' % j for j in range(3)] + ['gh_%s' % k for k in GH] +
                 ['D28pL', 'surp', 'bden', 'cminU', 'cplusB', 'eps28', 'pExp', 'Kb', 'Gam1L', 'SA.abar', 'gU'])
L.append('''/-! ### Nonnegativity of the literal inputs -/

/-- Every nonnegative `CellData`, with the literal field constants and `hairK`'s `Ê, C0, C1`, gives `UNn`. -/
theorem unn_lit (c : CellData) (h1 : 0 ≤ c.SigIn) (h2 : 0 ≤ c.SigE) (h3 : 0 ≤ c.SigX) (h4 : 0 ≤ c.SigRs) (h5 : 0 ≤ c.SX)
    (h6 : ∀ j < 3, 0 ≤ c.launch j) (h7 : ∀ j < 3, 0 ≤ c.Phi j) :
    UNn ⟨puLit, Glue.hairK.Eh, Glue.hairK.C0, Glue.hairK.C1, c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5, h6, h7⟩
  · intro j k h
    simp only [KIdx, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [%s]
  all_goals first
    | (intro j hj; interval_cases j <;> norm_num [%s])
    | norm_num [%s]
''' % (SIMP, SIMP, SIMP))
L.append('''/-! ### Side conditions (`UX:80–84`, budgets `RP:115–120`) -/

/-- b-absorber factor `≥ 71` (gate: %s). -/
theorem babs_ge : (71 : ℝ) ≤ babs := by norm_num [babs, cminU, Kb, Gam1L, SA.abar]

/-- (R2): `(1 − 4ā)g ≥ Ĝ₂₂(1 + g/56⁴)φ(28)` (gate room ×%.6f). -/
theorem R2_holds : GhL 2 2 * (1 + gU / 56 ^ 4) * phi28L ≤ (1 - 4 * SA.abar) * gU := by
  norm_num [gh_22, gU, phi28L, SA.abar]

/-- θ(28) = g/(28⁴ + g) ≤ 3/5. -/
theorem theta28_le : gU / (28 ^ 4 + gU) ≤ (3 / 5 : ℝ) := by norm_num [gU]

/-- Budget of the top-order steps: level 0 (2 steps), level 1 (3 steps), level 2 (5 steps, ε = 1/10, reserve 1/10). -/
theorem budget_levels : (3 / 2 : ℝ) + 2 * (2 / 25) ≤ 2 ∧ (3 / 2 : ℝ) + 3 * (2 / 25) ≤ 2 ∧
    (3 / 2 : ℝ) + 5 * (2 / 25) * (1 - 1 / 10) + 1 / 10 ≤ 2 ∧ (1 / 25 : ℝ) ≤ 2 - ((3 / 2) + 5 * (2 / 25) * (1 - 1 / 10) + 1 / 10) := by
  norm_num
''' % (float(BABS), float(SIDE['R2'][0] / SIDE['R2'][1])))
# Phi
L.append('''/-! ### Φ_j (`RP:98–100`) -/

theorem PhiOf_le_wit (yc wA wB : ℝ) (hyc : 0 < yc) (j : ℕ) (hc : 0 ≤ puLit.cprime j) (hA : D28pL * puLit.intW ≤ wA ^ 2)
    (hA0 : 0 ≤ wA) (hB : D28pL ≤ wB ^ 2) (hB0 : 0 ≤ wB) :
    PhiOf puLit yc j ≤ (SA.abar * pExp * UmaxU / yc * wA
      + puLit.cprime j * UmaxU * puLit.exp06 * wB / (4 * 28 ^ 4) * (28 / yc) ^ 2) / cminU := by
  unfold PhiOf
  have hcm := cminU_pos
  have ha := abar_pos
  have he : (0 : ℝ) ≤ puLit.exp06 := by norm_num [pl_exp06]
  have h1 := sqrt_le_wit le_rfl hA hA0
  have h2 := sqrt_le_wit le_rfl hB hB0
  have hp : (0 : ℝ) ≤ pExp := pExp_pos.le
  have hU : (0 : ℝ) ≤ UmaxU := by norm_num [UmaxU]
  have t1 : SA.abar * pExp * UmaxU / yc * √(D28pL * puLit.intW) ≤ SA.abar * pExp * UmaxU / yc * wA :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg (mul_nonneg ha.le hp) hU) hyc.le)
  have t2 : puLit.cprime j * UmaxU * puLit.exp06 * √D28pL / (4 * 28 ^ 4) * (28 / yc) ^ 2 ≤
      puLit.cprime j * UmaxU * puLit.exp06 * wB / (4 * 28 ^ 4) * (28 / yc) ^ 2 := by
    have hcoef : 0 ≤ puLit.cprime j * UmaxU * puLit.exp06 := mul_nonneg (mul_nonneg hc hU) he
    have hm := mul_le_mul_of_nonneg_left h2 hcoef
    have k : (0 : ℝ) ≤ (28 / yc) ^ 2 / (4 * 28 ^ 4) := by positivity
    calc _ = puLit.cprime j * UmaxU * puLit.exp06 * √D28pL * ((28 / yc) ^ 2 / (4 * 28 ^ 4)) := by ring
      _ ≤ puLit.cprime j * UmaxU * puLit.exp06 * wB * ((28 / yc) ^ 2 / (4 * 28 ^ 4)) := mul_le_mul_of_nonneg_right hm k
      _ = _ := by ring
  exact (div_le_div_iff_of_pos_right hcm).2 (add_le_add t1 t2)

/-- `√(D(28)φ(28)·∫We^{−2σ}) ≤ %s`, `√(D(28)φ(28)) ≤ %s` (witnesses). -/
theorem phi_wA : D28pL * puLit.intW ≤ (%s : ℝ) ^ 2 := by norm_num [D28pL, pl_intW]
theorem phi_wB : D28pL ≤ (%s : ℝ) ^ 2 := by norm_num [D28pL]
''' % (lean(WA), lean(WB), lean(WA), lean(WB)))
phi_thms = {}
for n in ORDER:
    yc = YC[n]; sw = CIN[n]['sw'] if n != 'late' else '56'
    for j in range(3):
        nm = 'phi_le_%s_%d' % (lid(n), j); phi_thms[(n, j)] = nm; lit = lean(LITS[n]['Phi'][j])
        L.append('''/-- `Φ_%d(y_c = %s) ≤ %s` (cell `%s`). @cert file=%s key=inputs/Phi_exact_up25/%s/%d raw=%s lit=%s dir=up kind=a -/
theorem %s : PhiOf puLit %s %d ≤ (%s : ℝ) := by
  refine (PhiOf_le_wit %s %s %s (by norm_num) %d (by norm_num [pl_cprime%d]) phi_wA (by norm_num) phi_wB (by norm_num)).trans ?_
  norm_num [SA.abar, pExp, UmaxU, pl_cprime%d, pl_exp06, cminU]
''' % (j, lean(yc), lit, n, CJREL, sw, j, lean(q(IN['Phi_exact_up25'][sw][j])), lit, nm, lean(yc), j, lit, lean(yc),
       lean(WA), lean(WB), j, j, j))
# launch
L.append('''/-! ### Launch (`UX:118`, `UX:121`) -/

theorem launchLate_le_wit (j : ℕ) (w : ℝ) (hw : puLit.CAD * Glue.hairK.Eh j * puLit.Din j ≤ w ^ 2) (hw0 : 0 ≤ w) :
    launchLate puLit Glue.hairK.Eh Glue.hairK.Bh j ≤ Glue.hairK.Eh j * puLit.CAD + puLit.Din j + 2 * w + puLit.qD * 2 * Glue.hairK.Bh j := by
  unfold launchLate
  have := sqrt_le_wit le_rfl hw hw0
  linarith
''')
launch_thms = {}
for j in range(3):
    nm = 'launch_le_late_%d' % j; launch_thms[('late', j)] = nm
    L.append('''theorem %s : launchLate puLit Glue.hairK.Eh Glue.hairK.Bh %d ≤ (%s : ℝ) :=
  (launchLate_le_wit %d %s (by norm_num [pl_CAD, hk_Eh%d, pl_Din%d]) (by norm_num)).trans
    (by norm_num [pl_CAD, hk_Eh%d, pl_Din%d, pl_qD, hk_Bh%d])
''' % (nm, j, lean(LITS['late']['launch'][j]), j, lean(LATEW[j]), j, j, j, j, j))
for n in ORDER[1:]:
    c = CIN[n]
    for j in range(3):
        nm = 'launch_le_%s_%d' % (lid(n), j); launch_thms[(n, j)] = nm
        L.append('''theorem %s : launchPresent QHair.c2_%s QHair.c3_%s %d ≤ (%s : ℝ) := by
  norm_num [launchPresent, QHair, H2thr, H3thr]
''' % (nm, n, n, j, lean(LITS[n]['launch'][j])))
# cellLit + uLit
for n in ORDER:
    Lt = LITS[n]; sw = CIN[n]['sw'] if n != 'late' else '56'; ex = IN['sweep_exact_up25'][sw]
    keys = dict(SigIn='Sigma_in', SigE='Sigma_E', SigX='Sigma_X', SigRs='Sigma_rs2', SX='S_X')
    tags = '; '.join('%s: %s' % (k, tag(CJREL, 'inputs/sweep_exact_up25/%s/%s' % (sw, v), lean(q(ex[v])), lean(Lt[k]))) for k, v in keys.items())
    L.append('''/-- cellLit `%s` (y_c = %s): closed sweep sums of the Lean lists (`NumUHairSweeps`, `u_sweeps.sweep_values`) rounded
up to 15 digits; launch exact; Φ from `phi_le_*`.
%s -/
def cellLit_%s : CellData where
  SigIn := %s
  SigE := %s
  SigX := %s
  SigRs := %s
  SX := %s
  launch := %s
  Phi := %s

/-- The literal inputs of centre `%s`. -/
def uLit_%s : UData := ⟨puLit, Glue.hairK.Eh, Glue.hairK.C0, Glue.hairK.C1, cellLit_%s⟩

theorem unn_%s : UNn uLit_%s :=
  unn_lit _ (by norm_num [cellLit_%s]) (by norm_num [cellLit_%s]) (by norm_num [cellLit_%s]) (by norm_num [cellLit_%s])
    (by norm_num [cellLit_%s]) (fun j hj => by interval_cases j <;> norm_num [cellLit_%s])
    (fun j hj => by interval_cases j <;> norm_num [cellLit_%s])
''' % (n, lean(YC[n]), tags, lid(n), lean(Lt['SigIn']), lean(Lt['SigE']), lean(Lt['SigX']), lean(Lt['SigRs']), lean(Lt['SX']),
       fun3(Lt['launch']), fun3(Lt['Phi']), n, lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n)))
L.append('end %s\n' % NS)
LIT = '\n'.join(L)

# ---- cells files
def cert_def(n):
    C = CERTS[n]
    sc = ['J', 'd0', 'd1', 'x1', 'x2', 'wx3', 'x3', 'jf', 'jg', 'p2', 'wp2', 'wqa', 'wqb', 'rl', 'rt2', 's33', 'wjg', 'wt1', 'wsx', 't223']
    lines = ['def cert_%s : PUCert where' % lid(n)]
    for k in ('ek', 'we'): lines.append('  %s := %s' % (k, fun3(C[k])))
    for k in sc: lines.append('  %s := %s' % (k, lean(C[k])))
    for k in ('tot', 'wt', 'B'): lines.append('  %s := %s' % (k, fun3(C[k])))
    return '\n'.join(lines)
SIMPC = lambda n: 'uLit_%s, cellLit_%s, cert_%s, %s' % (lid(n), lid(n), lid(n), SIMP)
def cell_block(n):
    s = SIMPC(n); r = ROOMS[n]
    out = ['/-- Certificate of centre `%s` (gate rooms (K2) %s%s). -/' % (n, ', '.join('×%.9f' % float(x) for x in r['K2']),
           ('; U-fine ' + ', '.join('×%.9f' % float(x) for x in r['UF'])) if r['UF'] else ''), cert_def(n), '']
    out.append('''theorem valid_%s : cert_%s.Valid uLit_%s := by
  constructor
  all_goals first
    | (intro j hj; interval_cases j <;> norm_num [%s])
    | norm_num [%s]
''' % (lid(n), lid(n), lid(n), s, s))
    out.append('''/-- (K2) at centre `%s`: `centreB j ≤ B̂_j`, `j = 0, 1, 2`. -/
theorem centreB_le_Bh_%s : centreB uLit_%s 0 ≤ Glue.hairK.Bh 0 ∧ centreB uLit_%s 1 ≤ Glue.hairK.Bh 1 ∧
    centreB uLit_%s 2 ≤ Glue.hairK.Bh 2 := by
  obtain ⟨h0, h1, h2⟩ := centreB_le_cert (ULe.refl _) unn_%s valid_%s
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩ <;> norm_num [cert_%s, hk_Bh0, hk_Bh1, hk_Bh2]
''' % (n, lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n)))
    if UF[n]:
        out.append('''/-- U-fine at centre `%s`: `centreB j ≤ B̂^fine_j`. -/
theorem centreB_le_BhFine_%s : centreB uLit_%s 0 ≤ LemmaU.BhFine 0 ∧ centreB uLit_%s 1 ≤ LemmaU.BhFine 1 ∧
    centreB uLit_%s 2 ≤ LemmaU.BhFine 2 := by
  obtain ⟨h0, h1, h2⟩ := centreB_le_cert (ULe.refl _) unn_%s valid_%s
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩ <;> norm_num [cert_%s, bf_0, bf_1, bf_2]
''' % (n, lid(n), lid(n), lid(n), lid(n), lid(n), lid(n), lid(n)))
    return '\n'.join(out)
GROUPS = [ORDER[0:5], ORDER[5:10], ORDER[10:15], ORDER[15:19]]
FILES = {'PUArithLit.lean': LIT}
for gi, grp in enumerate(GROUPS, 1):
    body = ['import CWFlow.Hairclip.LemmaU.PUArithLit\n', HDR.format(title='per-centre certificates, group %d' % gi, csha=CSHA,
            body='\nCentres: %s. Each: `cert_*` (UX intermediates up to 20 digits, √-witnesses 18 digits), `valid_*`\n(`PUCert.Valid`, every condition by `norm_num`), `centreB_le_Bh_*` (K2), and `centreB_le_BhFine_*` for the two U-fine cells.' % ', '.join('`%s`' % x for x in grp)), OPEN]
    for n in grp: body.append(cell_block(n))
    body.append('end %s\n' % NS)
    FILES['PUArithCells%d.lean' % gi] = '\n'.join(body)
# aggregator
ag = ['\n'.join('import CWFlow.Hairclip.LemmaU.PUArithCells%d' % i for i in range(1, 5)) + '\n',
      HDR.format(title='aggregator', csha=CSHA, body='''
The 19 × 3 (K2) bounds `centreB (uLit c) j ≤ B̂_j` and the 2 × 3 U-fine bounds `≤ B̂^fine_j`, plus the side conditions, collected.
Minimum rooms (exact, certificate route): (K2) ×%.9f at `%s` level %d; U-fine ×%.9f at `%s` level %d.''' % (minK2[0], minK2[1], minK2[2], minUF[0], minUF[1], minUF[2])), OPEN]
ag.append('/-- All 19 centres, (K2). -/\ntheorem centreB_le_Bh_all : ' + ' ∧\n    '.join('(centreB uLit_%s 0 ≤ Glue.hairK.Bh 0 ∧ centreB uLit_%s 1 ≤ Glue.hairK.Bh 1 ∧ centreB uLit_%s 2 ≤ Glue.hairK.Bh 2)' % (lid(n), lid(n), lid(n)) for n in ORDER)
          + ' :=\n  ⟨' + ', '.join('centreB_le_Bh_%s' % lid(n) for n in ORDER) + '⟩\n')
ufn = [n for n in ORDER if UF[n]]
ag.append('/-- The two U-fine centres. -/\ntheorem centreB_le_BhFine_all : ' + ' ∧\n    '.join('(centreB uLit_%s 0 ≤ LemmaU.BhFine 0 ∧ centreB uLit_%s 1 ≤ LemmaU.BhFine 1 ∧ centreB uLit_%s 2 ≤ LemmaU.BhFine 2)' % (lid(n), lid(n), lid(n)) for n in ufn)
          + ' :=\n  ⟨' + ', '.join('centreB_le_BhFine_%s' % lid(n) for n in ufn) + '⟩\n')
for t in ['centreB_le_cert', 'centreB_le_Bh_all', 'centreB_le_BhFine_all', 'babs_ge', 'R2_holds', 'theta28_le', 'budget_levels', 'unn_lit', 'phi_le_late_0', 'launch_le_late_2']:
    ag.append("/-- info: '%s.%s' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in #print axioms %s\n" % (NS, t, t))
ag.append('set_option pp.parens true in\n#check @centreB_le_Bh_c150_159\nset_option pp.parens true in\n#check @centreB_le_BhFine_c150_159\n')
ag.append('end %s\n' % NS)
FILES['PUArith.lean'] = '\n'.join(ag)
os.makedirs(A.outdir, exist_ok=True)
for fn, txt in FILES.items():
    open(os.path.join(A.outdir, fn), 'w', encoding='utf-8').write(txt)
json.dump(dict(summary=summary, files={fn: hashlib.sha256(t.encode()).hexdigest() for fn, t in FILES.items()},
               rooms={n: {k: [float(x) for x in v] for k, v in r.items()} for n, r in ROOMS.items()}),
          open(os.path.join(A.outdir, 'GEN_SUMMARY.json'), 'w'), indent=1, sort_keys=True)
print('wrote', sorted(FILES))
