#!/usr/bin/env python3
"""U_GATE driver: Lean-shaped replay of Prop. U's closure (U-crude (K2), U-fine, (K3), M1z, b-absorber, (R2)/(R<2)) at the CURRENT
Lean constants of repo HEAD 8043db9 (hairK Eh/Bh/C0/C1, BhFine, abar/bbar of SA.Consts, H2/H3 thresholds, rampN2), the NumUHair
field list with a u_export prototype, sweeps as step-function majorants, and the level-2 dissipation budget in exact rationals.

  cd tools && PYTHONHASHSEED=0 python3 wd.py 800 ../logs/runN.log -- python3 -B u_replay.py --out ../out/u_replay_runN.json

Basis: the bhat101 copy of the LU_GATE port (tools/base/, verbatim, sha256 in base_SHA256.txt); importing base/gate_core reruns
the gate (every input sha256 asserted against manifest_v39 / cert5 README hash).  Python only; one process; deterministic output."""
import os, sys, json, math, re, argparse, subprocess, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'base')); sys.path.insert(1, HERE)
ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); ap.add_argument('--grids', default='0.0025:800,0.005:400,0.01:400,0.02:400,0.05:200')
ap.add_argument('--choose', default='0.01:400'); A_ = ap.parse_args()
ARGV = list(sys.argv); sys.argv = [sys.argv[0]]
import gate_core as G                                     # runs the LU_GATE port (~200 s)
from flint import arb, fmpq, ctx
import common as C
from common import Q, A, AD, upf, lof, use, astr
import g_ghat as GG, g_K as GK
import u_sweeps as SW
import u_exact as UX
ctx.prec = 128
REPO = C.REPO; LEAN = REPO + '/lean/CWFlow/Hairclip'
OUT = dict(what='U_GATE Lean-shaped replay of Prop. U (lemmaU_v44.tex) at the Lean constants of repo HEAD', rows=[], notes={})

def git(*a): return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True, check=True).stdout.strip()
HEAD = git('rev-parse', 'HEAD'); assert HEAD.startswith('8043db9'), HEAD
for f in ('Glue/HairConsts.lean', 'LemmaU/Spec.lean', 'LemmaU/B3bcStrict.lean', 'SA/Consts.lean', 'SA/ConstsR.lean', 'SA/ConstsR2.lean',
          'HandOff.lean', 'LemmaU/Profile.lean', 'LemmaU/Weight.lean', 'Defs2Far.lean'):
    p = LEAN + '/' + f; rel = os.path.relpath(p, REPO)
    assert git('status', '--porcelain', '--', rel) == '', ('modified vs HEAD', rel)
    C.INPUTS[p] = dict(sha256=C.sha(p), pin='git HEAD %s blob %s (clean)' % (HEAD[:12], git('rev-parse', 'HEAD:' + rel)[:12]))
for f in ('base_SHA256.txt',):
    use(os.path.join(HERE, f), pin_required=False)
BHAT101 = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
use(BHAT101, pin_required=False)
NUM = json.load(open(BHAT101))['numU_literals']['values']
DIVF = '/home/claude/s1spec/writeup/lean_wp/WP23a_U0/out/divform_L012.json'; use(DIVF, pin_required=False)

# ------------------------------------------------------------------------------------------------ Lean constants (parsed, asserted)
def rd(f): return open(LEAN + '/' + f).read()
hc = rd('Glue/HairConsts.lean')
m = re.search(r'Eh := fun j => match j with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  Bh := fun j => match j with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  C0 := fun k => match k with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)\n  C1 := fun k => match k with\n    \| 0 => ([\d.e-]+)\n    \| 1 => ([\d.e-]+)\n    \| _ => ([\d.e-]+)', hc)
assert m, 'hairK layout'
v = [Q(x) for x in m.groups()]
sp = rd('LemmaU/Spec.lean')
mb = re.search(r'def BhFine : ℕ → ℝ\n  \| 0 => ([\d.e-]+)\n  \| 1 => ([\d.e-]+)\n  \| _ => ([\d.e-]+)', sp); assert mb
mr = re.search(r'def rampN2 : ℕ → ℝ\n  \| 0 => ([\d.e-]+)\n  \| 1 => ([\d.e-]+)\n  \| 2 => ([\d.e-]+)\n  \| _ => ([\d.e-]+)', sp); assert mr
sc = rd('SA/Consts.lean')
ABAR = Q(re.search(r'def abar : ℝ := ([\d.e-]+)', sc).group(1)); BETAB = Q(re.search(r'def betabar : ℝ := ([\d.e-]+)', sc).group(1))
assert 'def EhdispR : Fin 3 → ℝ := ![1.2004e-6, 1.0442e-4, 0.0567904]' in rd('SA/ConstsR.lean')
assert re.search(r'theorem cdU_le : cdU ≤ 1.46343e-8', rd('LemmaU/Profile.lean'))
ho = rd('HandOff.lean'); assert re.search(r'def H3thr : ℕ → ℝ\n  \| 0 => 2e-7\n  \| _ => 1e-5', ho) and re.search(r'def H2thr : ℕ → ℝ\n  \| 0 => 1e-8\n  \| 1 => 1e-6\n  \| _ => 1e-3', ho)
assert 'theorem hairK_Bh' in hc
LEANC = dict(Eh=v[0:3], Bh=v[3:6], C0=v[6:9], C1=v[9:12], BhFine=[Q(x) for x in mb.groups()], rampN2=[Q(x) for x in mr.groups()],
             abar=ABAR, betabar=BETAB, g=Q(361147), H2=[Q('1e-8'), Q('1e-6'), Q('1e-3')], H3=[Q('2e-7'), Q('1e-5'), Q('1e-5')])
OUT['lean_constants'] = {k: ([str(x) for x in val] if isinstance(val, list) else str(val)) for k, val in LEANC.items()}
assert [str(x) for x in LEANC['Bh']] == [str(Q(x)) for x in ('4.92217e-6', '5.64998e-4', '0.370787')]

ROWS = OUT['rows']
def row(id_, what, enc, lit, d='up', note='', group=''):
    L = A(Q(lit)) if not isinstance(lit, fmpq) else A(lit)
    ok = bool(arb(enc.upper()) <= L) if d == 'up' else bool(arb(enc.lower()) >= L)
    r = dict(id=id_, group=group, what=what, enclosure=astr(enc, 15), literal=str(lit), dir=d,
             room=(lof(L / arb(enc.upper())) if d == 'up' else lof(arb(enc.lower()) / L)) if enc != 0 else None, status='PASS' if ok else 'FAIL', note=note)
    ROWS.append(r); return r

# ------------------------------------------------------------------------------------------------ 1. fields with enclosures
FIELDS = []
def field(name, group, meaning, enc, lit=None, d='up', method='', lean='', n=7):
    """a NumUHair meaning field: literal (NumU/bhat101 literal if it bounds the enclosure, else an n-digit outward decimal)"""
    if lit is not None and enc is not None:
        ok = (arb(enc.upper()) <= A(Q(lit))) if d == 'up' else (arb(enc.lower()) >= A(Q(lit)))
        if not ok: lit = None
    if lit is None:
        lit = str(UX.dec_up(enc, n) if d == 'up' else UX.dec_lo(enc, n))
    r = dict(name=name, group=group, meaning=meaning, literal=str(lit), dir=d, method=method, lean=lean)
    if enc is not None:
        r['enclosure'] = astr(enc, 15); r['room'] = lof(A(Q(lit)) / arb(enc.upper())) if d == 'up' else lof(arb(enc.lower()) / A(Q(lit)))
    FIELDS.append(r); return Q(lit)

F = {}
# weight
F['Gam1'] = field('Gamma1_Theta', 'weight', 'Gamma_1(Theta) = sup|Theta\'/Theta| (C_j of Lemma T(iii))', G.wb['G1'], '4.00000000000000000000054', method='g_weight B&B + tails')
for k_, lit in (('G1', '4.0000358'), ('G2', '16.000322'), ('G3', '64.00218'), ('kap', '8.0000358'), ('kap2', '64.00061')):
    F[k_ + 'P'] = field('%s_Theta_phi' % k_, 'weight', 'Gamma_m(Theta phi) / kappa~ / kappa~_2 (Leibniz from Theta)', G.TP[k_], lit, method='g_weight + Leibniz')
F['D28p'] = field('D28phi28', 'weight', 'D(28) phi(28) = (1 + g/28^4) e^{1/28000}', G.D28p, NUM['D28phi28'], method='closed form (exp bound)')
F['phi28'] = field('phi28', 'weight', 'phi(28) = e^{K_b/28}', (A(Q(1, 28000))).exp(), '1.0000358', method='exp bound')
F['ell_lo'] = field('ell1_lo', 'weight', 'ln 1.5 >= literal', (arb(3) / 2).log(), '0.4054651', d='lo', method='log bound')
# A-coefficient sups (base box M0 = 0.15, ramp box 0.11)
for kind in 'ab':
    for k in range(9):
        for M0q, tg in ((Q(15, 100), 'base'), (Q(11, 100), 'ramp')):
            field('F%s_%d_%s' % (kind, k, tg), 'A-coef', 'sup_{|f|<=%s} |d^%d %s(f)|, %s(f) = %s' % (M0q, k, kind, kind, '(1+f^2)^-2' if kind == 'a' else '-3f(1+f^2)^-3'),
                  GG.sup_ab(kind, k, M0q), None, method='exact rational function, 1000-cell centred form', n=10)
# Ghat, K etc. (the closure consumes the NumU literals; the meaning-field route to them is checked in section 3)
F['GH'] = [[Q(NUM['Ghat_%d%d' % (j, k)]) for k in range(j + 1)] for j in range(3)]
num_k = {(0, 0): 'K_00', (0, 1): 'K_01', (1, 0): 'K_10', (1, 1): 'K_11', (1, 2): 'K_12', (1, 3): 'K_13', (2, 0): 'K_20', (2, 1): 'K_21', (2, 2): 'K_22', (2, 3): 'K_23'}
for (j, k), nm in num_k.items():
    field(nm, 'inner-ramp', 'inner cutoff column sum K_%d%d incl. folded jet classes: sup over (t, w, a_W, g) of an explicit function with the coefficient vector of the tables x A-sups (box (0.11, 0.52), U_ramp = 1/80)' % (j, k),
          G.Kaug[j][k], NUM[nm], method='g_K B&B', lean='field with comps (coefficient list) as d1_export')
F['K'] = {j: {k: Q(FIELDS[[f['name'] for f in FIELDS].index(num_k[(j, k)])]['literal']) for (jj, k) in num_k if jj == j} for j in range(3)}
for nm, enc, lit, mean in (('c33', G.c33, NUM['c33'], 'W33 C_eta/3 + (2,2,2) class sup'), ('c223', G.c223, NUM['c223'], '(2,2,3) class sup'),
                           ('L_max', G.LMAX, NUM['L_max'], 'sup |Xi\'/Xi| on the inner ramp at g = 361147'), ('R_ratio', G.RR, NUM['R_ratio'], 'exp(L_max ln 2) >= sup Xi / inf Xi'),
                           ('C_eta', G.CETA, '13.376', 'sup |(Xi eta eta\')\'|/Xi'), ('footw_1', G.FW[1], NUM['footw_1'], 'inner L4/S33 foot data weight, level 1'),
                           ('footw_2', G.FW[2], NUM['footw_2'], 'inner L4/S33 foot data weight, level 2')):
    F[nm] = field(nm, 'inner-ramp', mean, enc, lit, method='g_K / g_ghat')
F['Lmax'] = F['L_max']; F['R'] = F['R_ratio']; F['footw'] = [fmpq(0), F['footw_1'], F['footw_2']]
# outer ramp: Delta_j as one field each (checked below against the closed arithmetic from rampN2 + K^o fields)
OUTER = [G.OUTER[j] for j in range(3)]
F['outer'] = [field('outer_%d' % j, 'outer-ramp', 'Delta_%d = DeltaR_%d D(253) phi(253) + DeltaR^b_%d at the B4 data rampN2' % (j, j, j), OUTER[j], NUM['outer_%d' % j], method='g_zone3 + own K^o') for j in range(3)]
# launch
F['CAD'] = field('CA_D', 'launch', 'sup_[28,350] W(ln(y/56)) D phi y/28', G.PR['CAD'], NUM['CA_D'], method='1D B&B')
F['qD'] = field('qD', 'launch', 'D(350) phi(350) sum_i W(sigma_0 + i l1)/w_min', G.PR['qD'], NUM['qD'], method='finite sum + geometric tail')
dinr = {r['id']: r for r in G.ROWS if r['id'].startswith('U08d')}
F['Din'] = [field('Delta_in_%d' % j, 'launch', 'p^{2j} c_dU^2 int_{ln28}^{ln350} W(s - ln56) D phi e^{2ps} ds', arb(dinr['U08d.%d' % j]['enclosure']), NUM['Delta_in_%d' % j], method='acb.integral') for j in range(3)]
p_ = A(Q('1.0246')); cdU = A(Q('1.46343e-8'))
dU_enc = [(p_ ** j * cdU * (arb(56).log() * p_).exp()) ** 2 * arb(2).log() for j in range(3)]
F['deltaU'] = [field('deltaU_%d' % j, 'mismatch', '(p^j c_dU 56^p)^2 ln 2 with c_dU <= 1.46343e-8 (Lean cdU_le)', dU_enc[j], NUM['deltaU_%d' % j], method='closed form (rpow, log)') for j in range(3)]
cells = []
for key in [k for k in G.C5['launch'] if k.startswith('c') and '_' in k]:
    lo_, hi_ = key[1:].split('_'); a = Q(lo_.replace('o', '/')); b = Q(hi_.replace('o', '/'))
    e2 = arb([r for r in G.ROWS if r['id'] == 'U08e.' + key][0]['enclosure']); e3 = arb([r for r in G.ROWS if r['id'] == 'U08f.' + key][0]['enclosure'])
    c2 = field('c2_' + key, 'launch', 'c_2 on y_c-cell [%s, %s] (sup_[28,60] W D phi y/28 at the left end)' % (a, b), e2, NUM['c2_' + key], method='monotone in y -> value at y = 60')
    c3 = field('c3_' + key, 'launch', 'c_3 on y_c-cell [%s, %s] (5 windows)' % (a, b), e3, NUM['c3_' + key], method='closed form (W unimodal)')
    cells.append(dict(name='c' + key[1:], sw=lo_, c2=c2, c3=c3, ufine=bool(a >= 150 and b <= Q(16867, 100)), zoneI_II=bool(b <= Q(16867, 100)), b=b))
assert len(cells) == 18
# forcing: Phi_j as closed arithmetic from 3 fields (int W e^{-2 sigma}, e^{0.6}, c'_j) + D28phi28, with witnesses
IWe = field('int_W_em2s', 'forcing', 'int_R W(s) e^{-2s} ds', G.PR['intWe'], NUM['int_W_em2s'], method='acb.integral + tails')
E06 = field('exp_0p6', 'forcing', 'e^{2 a_W} = e^{0.6}', (A(Q(3, 5))).exp(), None, method='exp bound', n=9)
CPR = [field('cprime_%d' % j, 'forcing', "c'_%d = sup_{0<U<=0.1} |(D-4)^%d (D-2)(D-3) Phi(U)|/U (v3.2 Prop. B')" % (j, j), G.PR['cprime'][j], ('0.0520', '0.1446', '0.4324')[j],
            method='exact rational functions + 1D B&B (gate U04)', lean='Lean unit U4 can prove it instead (power profile)') for j in range(3)]
UMAX = Q(9, 100); cm_q = Q(1, 4) - ABAR
def Phi_exact(yc):
    t1 = ABAR * Q('1.0246') * UMAX / yc * UX.sq_up(F['D28p'] * IWe)
    out = []
    for j in range(3):
        t2 = CPR[j] * UMAX * E06 * UX.sq_up(F['D28p']) / (4 * Q(28 ** 4)) * (Q(28) / yc) ** 2
        out.append((t1 + t2) / cm_q)
    return out
PHI = {}
for yc in SW.YC_LIST:
    key = str(yc).replace('/', 'o'); PHI[key] = Phi_exact(yc)
    for j in range(3):
        node_lit = Q(NUM['Phi_%d_yc%s' % (j, key)])
        ROWS.append(dict(id='PHI.%s.%d' % (key, j), group='forcing', what='Phi_%d(y_c=%s) closed arithmetic from fields (Lean witness sqrt) <= NumU literal' % (j, key),
                         value=float(PHI[key][j]), literal=str(node_lit), room=float(node_lit / PHI[key][j]), status='PASS' if PHI[key][j] <= node_lit else 'FAIL'))
# U_1 at the window ends (K3): U_1(y) = 1.3056 alpha_1 y^p
U1E = lambda y: A(Q('1.3056')) * A(Q('1.5e-4')) * (A(y).log() * p_).exp()
F['U1at'] = {'84': field('U1_84', 'K3', 'U_1(84 lambda_1) (late windows)', U1E(Q(84)), None, method='rpow bound', n=9)}
for c in cells:
    if c['zoneI_II']: F['U1at'][c['name']] = field('U1_' + c['name'], 'K3', 'U_1(1.5 b) at the right end of %s' % c['name'], U1E(c['b'] * Q(3, 2)), None, method='rpow bound', n=9)

# ------------------------------------------------------------------------------------------------ 2. outer: Lean-shaped Delta from zone-III literals
RCHI = arb(253); q_ = 1 / (1 - 4 * A(ABAR)); DPHI = (1 + arb(600000) / RCHI ** 4) * (A(Q('0.001')) / RCHI).exp(); pref = q_ * RCHI ** -4 * DPHI
ELL = (arb(3) / 2).log(); D253p = (1 + arb(361147) / arb(253) ** 4) * (A(Q(1, 1000)) / 253).exp()
pU1_3795 = p_ * U1E(Q('379.5'))
ZIII = dict(current=dict(box=[Q('0.10032'), Q('0.41974'), Q('0.014291')], N2=LEANC['rampN2'], Z1R=Q('0.50786')),
            padded_D2=dict(box=[Q('0.1009'), Q('0.4220'), Q('0.01437')], N2=[Q('8.33e-5'), Q('0.1021'), Q('1.3640'), Q('25480')], Z1R=None),
            padded_min=dict(box=[Q('0.10032'), Q('0.42016'), Q('0.014306')], N2=[Q('8.289e-5'), Q('0.10160'), Q('1.35806'), Q('25350')], Z1R=None))
OUTERV = {}
for zn, Z in ZIII.items():
    z1r = Z['Z1R'] if Z['Z1R'] is not None else UX.dec_up(A(Z['box'][1]) + pU1_3795, 6)
    Z['Z1R'] = z1r
    row('Z1R.' + zn, 'zone III |z_1| <= b1 + p U1(379.5) (b1 = %s) <= Z1R literal %s' % (Z['box'][1], z1r), A(Z['box'][1]) + pU1_3795, z1r, group='outer')
    row('Z1R.M1.' + zn, 'Z1R <= M_1 = 0.52 (outer foot b_out uses M_1; and <= M1z 0.534)', A(z1r), '0.52', group='outer')
    row('Z1box.' + zn, 'Z1 |f| <= b0 <= M_0 = 0.15', A(Z['box'][0]), '0.15', group='outer')
    row('Z1bz.' + zn, 'Z1 |z_0| <= bz <= M_0^z = 0.16', A(Z['box'][2]), '0.16', group='outer')
    Kf, GEN, _ = GK.fold(G.Ko, G.KZo, {0: A(Z['box'][2]), 1: A(z1r)})
    gen = {j: {} for j in (0, 1, 2)}
    for (j, key), val in GEN.items(): gen[j][key] = val
    N = [A(x) for x in Z['N2']]
    N2s, N3s = N[2].sqrt(), N[3].sqrt()
    sob = (N[2] / ELL + 2 * N2s * N3s).sqrt(); C222 = N[2] * sob; C223 = N2s * sob * N3s
    OUTERV[zn] = []
    for j in range(3):
        pair = sum((Kf[j][k] * N[k] for k in Kf[j]), arb(0))
        cub = gen[j].get((2, 2, 2), arb(0)) * C222 + gen[j].get((2, 2, 3), arb(0)) * C223
        s33 = G.OF_corr[j]['W33'] * G.CXI / 3 * C222; foot = G.OF_corr[j]['footw_out'] * N[2]
        DRl = pref * (pair + cub + s33 + foot); DRb = 8 * A(ABAR) * (A(Q(15, 8)) / ELL) / (RCHI * (1 - 4 * A(ABAR))) * DPHI * N[j]
        val = DRl * D253p + DRb; OUTERV[zn].append(val)
        row('OUT.%s.%d' % (zn, j), 'Delta_%d from the zone-III literals %s (closed arithmetic over K^o, Kz^o, CXI, footw_out, W33 fields) <= NumU outer_%d' % (j, zn, j),
            val, F['outer'][j], group='outer')
F['outer_by'] = {zn: [UX.dec_up(v, 7) for v in vals] for zn, vals in OUTERV.items()}
# ------------------------------------------------------------------------------------------------ 3. Ghat from the meaning fields + the dissipation budget
T = G.T
SUPSAVE = dict(GG._SUP)
for kind in 'ab':                                          # replace the A-sups by their field literals (exact) -> Lean closed arithmetic
    for k in range(9):
        for M0q, tg in ((Q(15, 100), 'base'), (Q(11, 100), 'ramp')):
            lit = [f for f in FIELDS if f['name'] == 'F%s_%d_%s' % (kind, k, tg)][0]['literal']
            GG._SUP[(kind, k, M0q, GG.NCELL)] = A(Q(lit))
GamL = {0: arb(1), 1: A(F['G1P']), 2: A(F['G2P']), 3: A(F['G3P'])}
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
L0f = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, A(F['kapP']), A(F['kap2P']))
OFf = GG.outer_foot(L0f, M0q, M1q, A(F['kapP']))
yaddf = {j: {k: v for k, v in OFf[j]['yadd'].items()} for j in (1, 2)}
LPf = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamL, A(F['kapP']), A(F['kap2P']), yadd=yaddf)
for j in range(3):
    for k in range(j + 1):
        row('GH.%d%d' % (j, k), 'Ghat_%d%d from the field literals (A-sups, Gamma(Theta phi), kappa~, kappa~_2; tables_exact; outer-foot adds with primary items) <= NumU literal' % (j, k),
            LPf[j]['G'][k], NUM['Ghat_%d%d' % (j, k)], group='Ghat')
# budget, exact: list every Young step that charges the top dissipation N_{j+2}^2
amin = Q(160000, 167281)
assert (1 + Q(15, 100) ** 2) ** -2 == amin
BUD = {}
for j, Lv in enumerate(LPf):
    n = j + 2; kap = A(F['kapP']); M1 = A(M1zq); steps = []
    for it in Lv['items']:
        if it[0] == 'P': cand = [(it[1], it[2], it[3])]
        elif it[0] == 'L4': cand = [(3, it[1], 3 * M1 * it[2]), (2, it[1], kap * M1 * it[2])]
        else:
            w = it[1]; cand = [(3, 3, A(Q(3, 2)) * kap * M1 * w), (3, 4, A(Q(3, 2)) * M1 * w), (2, 3, kap * kap / 2 * M1 * w), (2, 4, kap / 2 * M1 * w)]
        for x, y, wt in cand:
            x, y = min(x, y), max(x, y)
            if y == n and x < n: steps.append((x, wt))
            assert not (x == n and y == n)
    reserve = Q(1, 10) if Lv['has33'] else Q(0)
    dfrac = Q(2, 25)
    used = Q(3, 2) + len(steps) * dfrac + reserve        # in units of a_min; available 2 (2 D_j >= 2 a_min N^2)
    BUD[j] = dict(n_young_top=len(steps), by_column={str(x): sum(1 for s in steps if s[0] == x) for x in range(n)}, interpolation='3/2', young='%d x 2/25' % len(steps),
                  reserve=str(reserve), used=str(used), available='2', slack=str(2 - used),
                  weights=[(x, upf(wt)) for x, wt in steps])
    ROWS.append(dict(id='BUD.%d' % j, group='budget', what='level-%d dissipation budget (units a_min = (1+0.15^2)^-2 = 160000/167281): 3/2 interpolation + %d Young steps x 2/25 + reserve %s <= 2' % (j, len(steps), reserve),
                     value=str(used), literal='2', status='PASS' if used <= 2 else 'FAIL', room=str(2 - used)))
# slack-creating alternative at level 2: merge the Young steps per column x (share = count_x * dfrac * (1 - eps)); by Cauchy-Schwarz the merged add
# (sum w)^2 / (4 count dfrac a_min) <= sum w^2 / (4 dfrac a_min) per column; eps frees eps * (count * dfrac) a_min of dissipation
ALT = {}
for eps in ('0', '1e-3', '1e-2', '5e-2', '1e-1'):
    e_ = A(Q(eps)); j = 2; Lv = LPf[j]; YC = dict(Lv['YC']); steps = BUD[j]['weights']
    cols = {}
    for x, wt in [(x, arb(w)) for x, w in steps]: cols.setdefault(x, []).append(wt)
    amn = A(amin); df = A(Q(2, 25))
    for x, ws in cols.items():
        chain_add = sum((w * w for w in ws), arb(0)) / (4 * df * amn)
        merged = sum(ws, arb(0)) ** 2 / (4 * len(ws) * df * (1 - e_) * amn)
        YC[x] = YC[x] - chain_add + merged
    Gn = GG.ghat(YC, 2, M0q, A(F['kap2P']))
    ALT[eps] = dict(Ghat22=upf(Gn[2]), Ghat21=upf(Gn[1]), Ghat20=upf(Gn[0]), freed_dissipation_a_min=str(Q(eps) * len(steps) * Q(2, 25)),
                    Ghat22_le_literal=bool(arb(Gn[2].upper()) <= A(Q(NUM['Ghat_22']))), Ghat21_le=bool(arb(Gn[1].upper()) <= A(Q(NUM['Ghat_21']))))
OUT['notes']['budget'] = BUD; OUT['notes']['budget_alternative_level2'] = ALT
# Lean-shaped Ghat literals: the field route value rounded up to 9 digits (the NumU 6-digit Ghat_22 = 348342 violates (R2), threshold 348341.82)
GH_NUMU = F['GH']
F['GH'] = [[UX.dec_up(LPf[j]['G'][k], 9) for k in range(j + 1)] for j in range(3)]
for j in range(3):
    for k in range(j + 1):
        FIELDS.append(dict(name='Ghat_%d%d' % (j, k), group='Ghat(arith)', meaning='closed arithmetic (Lean norm_num) from the A-sup, Gamma, kappa fields and the exact tables; used as an intermediate literal',
                           literal=str(F['GH'][j][k]), dir='up', method='derived', enclosure=astr(LPf[j]['G'][k], 15)))
R2thr = (1 - 4 * A(ABAR)) * 361147 / ((1 + arb(361147) / arb(56) ** 4) * (A(Q(1, 28000))).exp())
row('R2.numU', '(R2) with the NumU literal Ghat_22 = 348342: needs Ghat_22 <= (1-4abar) g / ((1+g/56^4) e^{K_b/28})', A(Q(NUM['Ghat_22'])), UX.dec_lo(R2thr, 12), group='rates',
    note='threshold %s; the NumU literal is on the wrong side (paper 348341.1 and chain-corrected 348341.315 are fine)' % astr(R2thr, 12))
GG._SUP.clear(); GG._SUP.update(SUPSAVE)
# (iv) table check: divform_L012.json signed tables == tables_exact.pkl |coef| (levels 0, 1, 2; general Xi)
DF = json.load(open(DIVF)); tab_ok = True; tab_n = 0
for j in (0, 1, 2):
    stt = DF['levels'][str(j)]['signed_tables']
    for ab, mons in stt.items():
        abk = tuple(int(x) for x in ab.strip('()').split(','))
        for mk_, co in mons.items():
            mkk = tuple(int(x) for x in mk_.strip('()').split(','))
            te = T[j].get(abk, {}).get(mkk)
            tab_n += 1
            if te is None or te != abs(Q(co)): tab_ok = False
    for abk, mons in T[j].items():
        for mkk, co in mons.items():
            sv = stt.get(str(abk), {}).get(str(mkk))
            if sv is None or abs(Q(sv)) != co: tab_ok = False
ROWS.append(dict(id='TAB', group='identities', what='SAD1 DivAlg/DivAlg2 signed tables (divform_L012.json, general Xi) == tables_exact.pkl |coef|, levels 0-2, both directions',
                 value=tab_n, status='PASS' if tab_ok else 'FAIL'))

# ------------------------------------------------------------------------------------------------ 4. sweeps: step-function majorants
SWEEP_STUDY = {}
def sweep_fields(delta, ny):
    cells_y = SW.profiles(A(LEANC['g']), A(F['GH'][2][2]), A(ABAR), ny); Gd = SW.grid(delta)
    vals, Tt = SW.majorants(cells_y, Gd)
    vq = {k: [UX.dec_up(x, 7) for x in vv] for k, vv in vals.items()}; Tq = {k: UX.dec_up(x, 7) for k, x in Tt.items()}
    sv = SW.sweep_values(Gd, vq, Tq, cm_q)
    swd = {}
    for yc, d in sv.items():
        swd[str(yc).replace('/', 'o')] = dict(Sigma_in=d['inn'], Sigma_E=d['E'], Sigma_X=d['X'], Sigma_rs2=d['rs'], S_X=d['S_X'])
    return Gd, vq, Tq, swd
def numU_sweeps():
    swd = {}
    for yc in SW.YC_LIST:
        a = str(yc).replace('/', 'o')
        swd[a] = {nm: Q(NUM['sweep_%s_yc%s' % (nm, a)]) for nm in ('Sigma_in', 'Sigma_E', 'Sigma_X', 'Sigma_rs2', 'S_X')}
    return swd
EH_ = LEANC
ZSEL = 'current'
def run_closure(swd, tag, record):
    F2 = dict(F); F2['outer'] = F['outer_by'][ZSEL]
    return UX.closure(F2, LEANC, cells, swd, PHI, tag, record=record)
R_num = run_closure(numU_sweeps(), 'numU-sweeps', record=False)
SWEEP_STUDY['numU_cert5_sweep_literals'] = dict(min_slack=float(R_num['worst'][0]), at=[R_num['worst'][1], R_num['worst'][2]], ufine=[float(x) for x in R_num['ufine']],
                                               ufine_le_BhFine=[bool(R_num['ufine'][j] <= LEANC['BhFine'][j]) for j in range(3)])
for spec in A_.grids.split(','):
    dl, ny = spec.split(':'); Gd, vq, Tq, swd = sweep_fields(float(dl), int(ny))
    Rg = run_closure(swd, 'grid' + spec, record=False)
    ratio = {nm: max(float(swd[a][nm] / Q(NUM['sweep_%s_yc%s' % (nm, a)])) for a in swd) for nm in ('Sigma_in', 'Sigma_E', 'Sigma_X', 'Sigma_rs2', 'S_X')}
    SWEEP_STUDY[spec] = dict(grid_points=len(Gd), list_numbers=4 * (len(Gd) - 1) + 4, min_slack=float(Rg['worst'][0]), at=[Rg['worst'][1], Rg['worst'][2]],
                             ufine=[float(x) for x in Rg['ufine']], ufine_le_BhFine=[bool(Rg['ufine'][j] <= LEANC['BhFine'][j]) for j in range(3)],
                             ufine_room=[float(LEANC['BhFine'][j] / Rg['ufine'][j]) for j in range(3)], max_ratio_vs_numU_sweep_literals=ratio)
OUT['notes']['sweep_study'] = SWEEP_STUDY

# ------------------------------------------------------------------------------------------------ 5. the chosen configuration: full node record
dl, ny = A_.choose.split(':'); Gd, vq, Tq, swd = sweep_fields(float(dl), int(ny))
for k in ('inn', 'E', 'X', 'rs'):
    FIELDS.append(dict(name='SW_%s' % k, group='sweeps', meaning='step majorant list G_{%s,i}: for Y in [Y_i, Y_{i+1}], y in [28,56]: f_%s(y) W(ln(y/Y)) <= G_{%s,i}; %d values on the shared rational Y-grid (log-step %s, 56..56e^7)' % (k, k, k, len(Gd) - 1, dl),
                       literal='list[%d] (7 digits, out/sweep_fields.json)' % (len(Gd) - 1), dir='up', method='arb, %d y-cells, W monotone' % int(ny), lean='list-valued field + closed sum'))
    FIELDS.append(dict(name='ST_%s' % k, group='sweeps', meaning='tail: for Y >= Y_N, f_%s(y) W(ln(y/Y)) <= T (Y_N/Y)^4 (W <= e^{4(sigma+a_W)})' % k, literal=str(Tq[k]), dir='up', method='arb'))
UX.NODES.clear()
ZSEL = 'padded_D2'
RCp = run_closure(swd, 'LeanPaddedZ3', record=True)
OUT['closure_padded_D2'] = dict(min_slack=float(RCp['worst'][0]), at=[RCp['worst'][1], RCp['worst'][2]], ufine=[float(x) for x in RCp['ufine']],
                                ufine_room_current=[float(LEANC['BhFine'][j] / RCp['ufine'][j]) for j in range(3)],
                                slacks={'%s|%d' % k: float(v) for k, v in sorted(RCp['slack'].items())}, babs=float(RCp['babs']))
UX.K3(F, LEANC, RCp['out'], cells, 'LeanPaddedZ3')
SS2 = {}
SWC = {spec: sweep_fields(float(spec.split(':')[0]), int(spec.split(':')[1]))[3] for spec in A_.grids.split(',')}
SWC['numU_cert5_sweep_literals'] = numU_sweeps()
for zn in ZIII:
    ZSEL = zn; SS2[zn] = {}
    for spec, swd_ in SWC.items():
        Rg = run_closure(swd_, zn + spec, record=False)
        SS2[zn][spec] = dict(min_slack=float(Rg['worst'][0]), at=[Rg['worst'][1], Rg['worst'][2]], ufine=[float(x) for x in Rg['ufine']],
                             ufine_room_current_BhFine=[float(LEANC['BhFine'][j] / Rg['ufine'][j]) for j in range(3)],
                             late_level2_room=float(Rg['slack'][('late', 2)]))
OUT['notes']['zone3_study'] = SS2
ZSEL = 'current'
RC = run_closure(swd, 'Lean', record=True)
K3R = UX.K3(F, LEANC, RC['out'], cells, 'Lean')
# per-node term table for the binding centre and the late centre
def parts_dump(name):
    B, P, aux = RC['out'][name]
    return dict(B=[float(x) for x in B], terms=[{k: float(v) for k, v in P[j].items()} for j in range(3)], aux={k: (float(v) if not isinstance(v, (dict, list)) else ({str(a): float(b) for a, b in v.items()} if isinstance(v, dict) else [float(b) for b in v])) for k, v in aux.items()})
OUT['closure'] = dict(choose=A_.choose, min_slack=float(RC['worst'][0]), at=[RC['worst'][1], RC['worst'][2]], babs=float(RC['babs']),
                      slacks={'%s|%d' % k: float(v) for k, v in sorted(RC['slack'].items())}, ufine=[float(x) for x in RC['ufine']],
                      ufine_room=[float(LEANC['BhFine'][j] / RC['ufine'][j]) for j in range(3)],
                      late=parts_dump('late'), binding=parts_dump(RC['worst'][1]))
# BhFine: candidate re-raise (U-fine with the step-majorant sweeps exceeds the bhat101 BhFine) and the H6 / ray_to_cyl literals
import g_prim as GPR
BFN = [UX.dec_up(A(max(RC['ufine'][j], RCp['ufine'][j])), 6) for j in range(3)]
for j in range(3):
    UX.node('Lean|U-fine max B_%d <= candidate BhFine_new_%d' % (j, j), RC['ufine'][j], BFN[j]); UX.node('LeanPaddedZ3|U-fine max B_%d <= candidate BhFine_new_%d' % (j, j), RCp['ufine'][j], BFN[j])
H6 = {}
for nm, bf in (('BhFine_current', LEANC['BhFine']), ('BhFine_new', BFN)):
    rr = GPR.h6_rows(G.S3, [A(x) for x in bf], None)
    H6[nm] = dict(BhFine=[str(x) for x in bf], rows=[dict(id=r['id'], what=r['what'], literal=r.get('literal'), upper=r.get('upper'), room=r.get('room'), status=r['status']) for r in rr])
OUT['notes']['H6_at_BhFine'] = H6
OUT['nodes'] = UX.NODES
# the same closure in arb with the gate's code (cross-check of u_exact against g_closure)
import g_closure as GCl
I2 = G.literal_inputs([A(b) for b in LEANC['Bh']])
I2['EH'] = [A(x) for x in LEANC['Eh']]; I2['C0'] = [A(x) for x in LEANC['C0'][:2]]; I2['C1'] = [A(x) for x in LEANC['C1'][:2]]
I2['abar'] = A(ABAR); I2['bbar'] = A(ABAR)
for a_, d_ in swd.items(): I2['sw'][a_] = {k: A(v) for k, v in d_.items()}
for a_ in PHI: I2['Phi'][a_] = [A(x) for x in PHI[a_]]
I2['Phi']['late'] = I2['Phi']['56']
CRa = GCl.closure(I2, [A(b) for b in LEANC['Bh']])
OUT['notes']['crosscheck_g_closure_arb'] = dict(min_slack=lof(CRa['worst'][0]), at=[CRa['worst'][1], CRa['worst'][2]],
                                                agree_rel=abs(lof(CRa['worst'][0]) / float(RC['worst'][0]) - 1))
json.dump(dict(grid=[str(x) for x in Gd], G={k: [str(x) for x in vv] for k, vv in vq.items()}, T={k: str(x) for k, x in Tq.items()},
               per_yc={a: {k: str(x) for k, x in d.items()} for a, d in swd.items()}), open(os.path.join(os.path.dirname(A_.out), 'sweep_fields.json'), 'w'), indent=1, sort_keys=True)

# ------------------------------------------------------------------------------------------------ 6. output
OUT['fields'] = FIELDS
OUT['gate_counts'] = {s: sum(1 for r in G.ROWS if r['status'] == s) for s in sorted(set(r['status'] for r in G.ROWS))}
OUT['args'] = C.args_block(dict(argv=ARGV, head=HEAD))
json.dump(OUT, open(A_.out, 'w'), indent=1, sort_keys=True, default=str)
fails = [r['id'] for r in ROWS if r.get('status') == 'FAIL'] + [n['name'] for n in UX.NODES if n.get('ok') is False]
print('DONE min slack %.9f at %s; ufine rooms %s; fails %s' % (float(RC['worst'][0]), RC['worst'][1:], OUT['closure']['ufine_room'], fails))
print('sweep study:', json.dumps(SWEEP_STUDY, indent=0)[:3000])
print('budget:', {j: (b['n_young_top'], b['slack']) for j, b in BUD.items()}, 'alt:', ALT)
