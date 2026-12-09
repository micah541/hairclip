#!/usr/bin/env python3
"""LU_GATE driver: independent, Lean-shaped replay of the Lemma U numeric facts (all rows of cert5_lemmaU + the (K2) slack).

  cd tools && PYTHONHASHSEED=0 nice -n 19 python3 -B run_gate.py --out ../out/gate_run1.json

Writes one deterministic JSON (no timestamps, no wall times) with: the args block (input sha256 asserted against manifest_v39 or the
expected hashes of pinned documents), every row {id, what, source, enclosure, literal, room, status, reason}, the port-omission checks,
and the closure results.  Python only; single process."""
import os, sys, json, math, argparse
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from flint import arb, fmpq, ctx
import common as C
from common import Q, A, AD, upf, lof, ub, use, astr
import g_weight as GW, g_ghat as GG, g_K as GK, g_zone3 as GZ, g_closure as GC
import g_prim as GPR

ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); ap.add_argument('--maxeval', type=int, default=60000)
ap.add_argument('--tol', type=float, default=1e-7); args = ap.parse_args()
ctx.prec = 128
ROWS = []; NOTES = {}

def row(id_, what, source, enc, lit=None, d='up', status=None, reason='', paper=None, stored=None):
    """enc: arb enclosure (or None); lit: literal string used downstream (Lean / NumU / paper); room = lit/upper (up) or lower/lit (lo)"""
    r = dict(id=id_, what=what, source=source, reason=reason)
    if enc is not None: r['enclosure'] = astr(enc, 15); r['upper'] = upf(enc); r['lower'] = lof(enc)
    if paper is not None: r['paper'] = paper
    if stored is not None: r['stored'] = stored
    if lit is not None:
        L = A(Q(lit)); r['literal'] = lit
        if enc is not None:
            if d == 'up':
                r['room'] = lof(L / arb(enc.upper())) if enc.upper() > 0 else None
                ok = bool(arb(enc.upper()) <= L)
            else:
                r['room'] = lof(arb(enc.lower()) / L); ok = bool(arb(enc.lower()) >= L)
            if status is None: status = 'PASS' if ok else 'FAIL'
    r['status'] = status or 'PASS'
    ROWS.append(r); return r

# ======================================================================= inputs
CH = C.CH; T4 = CH + '/t4_cert/out'; T5 = CH + '/t5_zone3/out'
P_U1 = use(T4 + '/u1_ghat.json'); P_U2 = use(T4 + '/u2_K.json'); P_U34 = use(T4 + '/u34_primary.json'); P_UC = use(T4 + '/U_cert_v36_pass2.json')
P_RU = use(T5 + '/ramp_U.json'); P_Z3 = use(T5 + '/zone3_interface.json'); P_AI = use(CH + '/t2_A/out/A_interface.json')
P_MS = use('/home/claude/s1spec/step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json')
P_C5 = use(C.CERT5, expect='4e946d6dea34352e')          # README of cert5 states this hash
P_PAPER = use('/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex', pin_required=False)
P_RU_U1 = use('/home/claude/s1spec/writeup/lemmaU/bulk/t4_cert/out/u1_ghat.json', pin_required=False)   # ramp_U's Y source (unpinned; values compared)
U1J = json.load(open(P_U1)); U2J = json.load(open(P_U2)); U34 = json.load(open(P_U34)); UC = json.load(open(P_UC)); RUJ = json.load(open(P_RU))
Z3J = json.load(open(P_Z3)); AIJ = json.load(open(P_AI)); MSJ = json.load(open(P_MS)); C5 = json.load(open(P_C5)); NUM = C5['numU_literals']['values']
CASE = U1J['cases']['primary']
for id_, p in (('IN-CERT_U', P_UC), ('IN-U1G', P_U1), ('IN-U2K', P_U2), ('IN-U34', P_U34), ('IN-CERT_Z', P_Z3), ('IN-A_INT', P_AI)):
    row(id_, 'input ' + p, 'manifest_v39', None, status='PASS', reason='sha256 = manifest_v39 pin ' + C.INPUTS[p]['sha256'][:16])
row('IN-PAPER', 'input ' + P_PAPER, 'read only', None, status='PASS', reason='sha256 ' + C.INPUTS[P_PAPER]['sha256'][:16] + ' (5535e826 expected)' if C.INPUTS[P_PAPER]['sha256'].startswith('5535e826') else 'HASH CHANGED')
row('IN-V32', 'input archive step3_proof_v32.tex (Prop. B\' source of c\'_j)', 'not used here', None, status='PASS', reason='not read by this gate (c\'_j recomputed from the paper formula, row U04)')

# ======================================================================= constants and hypotheses (exact literals)
abar = A(Q(MSJ['1.5e-4']['sup_ab'])); bbar = abar; betabar = A(Q(MSJ['1.5e-4']['sup_beta']))
assert str(MSJ['1.5e-4']['sup_ab']) == '2.14039e-07' and str(MSJ['1.5e-4']['sup_beta']) == '2.35488e-09'
p_ = A(Q('1.0246')); alpha1 = A(Q('1.5e-4')); c13 = A(Q('1.3056')); KB = A(Q('1/1000')); LN2 = arb(2).log(); ELL = (arb(3) / 2).log()
gq = Q(361147); g = A(gq); assert CASE['design']['g'] == '361147'

# ======================================================================= weight constants (V21-V23, U12)
W = GW.certify(); ctx.prec = 128; wb = W['bound']; TP = GW.theta_phi(wb)
NOTES['weight'] = dict(leaves=W['leaves'], unresolved=W['unresolved'], Theta={k: astr(v) for k, v in wb.items()})
row('V21', 'Gamma_1(Theta) - 4 <= 5.4e-22 (u1_ghat weight.Theta.Gamma[0]; enters C_j of Lemma T(iii))', 'g_weight.certify (own B&B, tails |sigma| >= 16)',
    wb['G1'], lit='4.00000000000000000000054', paper='4 + 5.4e-22', stored=U1J['weight']['Theta']['Gamma'][0]['arb'])
row('V22', 'kappa~(Theta phi) <= 8.0000358 (u1_ghat.py l.66-67, Leibniz)', 'g_weight + theta_phi', TP['kap'], lit='8.0000358', stored=U1J['weight']['Theta_phi']['kappa']['arb'])
row('V23', 'kappa~_2(Theta phi) <= 64.00061', 'g_weight + theta_phi', TP['kap2'], lit='64.00061', stored=U1J['weight']['Theta_phi']['kappa2']['arb'])
for m, lit in ((1, '4.0000358'), (2, '16.000322'), (3, '64.00218')):
    row('U12.%d' % m, 'Gamma_%d(Theta phi) by Leibniz' % m, 'g_weight + theta_phi (own Gamma(Theta))', TP['G%d' % m], lit=lit)

# ======================================================================= Ghat pipeline (V01-V06, V24-V26, V17-V18) + structural checks
T = GG.load_tables()
GamP = {0: arb(1), 1: TP['G1'], 2: TP['G2'], 3: TP['G3']}; Gam0 = {0: arb(1), 1: wb['G1'], 2: wb['G2'], 3: wb['G3']}
M0q, M1q, Uq, M0zq, M1zq = Q(15, 100), Q(52, 100), Q(9, 100), Q(4, 25), Q(267, 500)
# outer foot Y adds: (i) as coded in ramp_U.py (contract-convention items: Gamma(Theta), kappa(Theta), z_1 sup 0.52) and (ii) corrected (primary items)
Lc = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1q, Gam0, wb['kap'], wb['kap2'])
OF_coded = GG.outer_foot(Lc, M0q, M1q, wb['kap'])
L0 = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP, TP['kap'], TP['kap2'])          # primary items (no external adds needed for items)
OF_corr = GG.outer_foot(L0, M0q, M1q, TP['kap'])
def yadd_of(OF): return {j: {k: v for k, v in OF[j]['yadd'].items()} for j in (1, 2)}
LP = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP, TP['kap'], TP['kap2'], yadd=yadd_of(OF_corr))
LPc = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP, TP['kap'], TP['kap2'], yadd=yadd_of(OF_coded))
assert all(L['ok'] for L in LP)
NOTES['budget_slack'] = [str(L['slack']) for L in LP]
gh_lit = {(0, 0): '51322.6', (1, 1): '33962.9', (2, 2): '348341.1', (1, 0): '4.938', (2, 0): '27.984', (2, 1): '458.53'}
gh_num = {(0, 0): NUM['Ghat_00'], (1, 1): NUM['Ghat_11'], (2, 2): NUM['Ghat_22'], (1, 0): NUM['Ghat_10'], (2, 0): NUM['Ghat_20'], (2, 1): NUM['Ghat_21']}
for vid, (j, k) in zip(('V01', 'V02', 'V03', 'V04', 'V05', 'V06'), ((0, 0), (1, 1), (2, 2), (1, 0), (2, 0), (2, 1))):
    lit = min(gh_lit[(j, k)], gh_num[(j, k)], key=lambda s: Q(s))
    row(vid, 'Ghat_%d%d (u1_ghat.py l.69-91; LU Step 1)' % (j, k), 'g_ghat.run_levels: own Faa di Bruno/At, own A-coefficient sups (centred form, 1000 cells), '
        'pinned tables_exact.pkl, outer-foot adds from the PRIMARY items (corrected, see omissions O-1)', LP[j]['G'][k], lit=lit,
        stored=CASE['Ghat'][j][k]['arb'], paper=gh_lit[(j, k)], reason='literal = min(paper, NumU)')
yn_lit = ('457.092', '356.940', '1320.220')
for vid, j in zip(('V24', 'V25', 'V26'), (0, 1, 2)):
    row(vid, 'Y_next primary_%d = Y_{j+1} of level j (u1_ghat.py l.86)' % j, 'g_ghat.run_levels (corrected outer-foot adds)', LP[j]['YC'][j + 1], lit=yn_lit[j], stored=CASE['Y_next'][j]['arb'])
FW = GG.inner_footw(LP, M0q, M1zq, TP['kap'])
for vid, j, lit in (('V17', 1, min('2.6361', NUM['footw_1'], key=Q)), ('V18', 2, min('2.6633e3', NUM['footw_2'], key=Q))):
    row(vid, 'footw_%d inner L4/S33 foot data weight (u2_K.py l.171-185)' % j, 'g_ghat.inner_footw', FW[j], lit=lit, stored=U2J['foot'][str(j)]['footw']['arb'])
assert FW[0] == 0
# structural reproduction: inject the chain's A-coefficient sups (diagnostic only) and compare with u1_ghat.json bit for bit
STRUCT = {}
try:
    import sympy as sp
    sys.path.insert(1, '/home/claude/s1spec/writeup/lemmaU/phase1/ghat'); import ghat_arb as GA
    saved = dict(GG._SUP)
    for kind in 'ab':
        for k in range(9): GG._SUP[(kind, k, M0q, GG.NCELL)] = GA.sup_rat_arb(kind, k, sp.Rational(15, 100))
    ctx.prec = 128
    yRU = {1: {2: AD(RUJ['foot_out']['1']['Y_add_out']['2']), 3: AD(RUJ['foot_out']['1']['Y_add_out']['3'])},
           2: {2: AD(RUJ['foot_out']['2']['Y_add_out']['2']), 3: AD(RUJ['foot_out']['2']['Y_add_out']['3'])}}
    Ls = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP,
                       TP['kap'], TP['kap2'], yadd=yRU)
    same = all(upf(Ls[j]['G'][k]) == CASE['Ghat'][j][k]['double'] for j in range(3) for k in range(j + 1)) and \
           all(upf(Ls[j]['YC'][j + 1]) == CASE['Y_next'][j]['double'] for j in range(3))
    Lcs = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1q, Gam0, wb['kap'], wb['kap2'])
    OFs_coded = GG.outer_foot(Lcs, M0q, M1q, wb['kap'])
    same_of = all(upf(OFs_coded[j]['yadd'][k]) == RUJ['foot_out'][str(j)]['Y_add_out'][str(k)] for j in (1, 2) for k in (2, 3)) and \
              all(upf(OFs_coded[j]['footw_out']) == RUJ['foot_out'][str(j)]['footw_out'] for j in (1, 2))
    L0s = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP, TP['kap'], TP['kap2'])
    OFs_corr = GG.outer_foot(L0s, M0q, M1q, TP['kap'])
    Lsc = GG.run_levels(T, M0q, M1q, Uq, M0zq, M1zq, GamP, TP['kap'], TP['kap2'], yadd=yadd_of(OFs_corr))
    FWs = GG.inner_footw(Ls, M0q, M1zq, TP['kap'])
    STRUCT = dict(reproduces_u1_ghat_Ghat_Ynext_bitwise=bool(same), reproduces_ramp_U_foot_out_bitwise=bool(same_of),
                  footw_bitwise=all(upf(FWs[j]) == U2J['foot'][str(j)]['footw']['double'] for j in range(3)),
                  chain_sups_with_corrected_outer_foot=dict(Ghat_jj=[upf(Lsc[j]['G'][j]) for j in range(3)], Y_next=[upf(Lsc[j]['YC'][j + 1]) for j in range(3)],
                      Y_add_out_corrected={str(j): {str(k): upf(OFs_corr[j]['yadd'][k]) for k in (2, 3)} for j in (1, 2)},
                      footw_out_corrected={str(j): upf(OFs_corr[j]['footw_out']) for j in (1, 2)}, W33_corrected=upf(OFs_corr[2]['W33']),
                      Ghat22_exceeds_paper_literal_348341_1=bool(arb(Lsc[2]['G'][2].upper()) > A(Q('348341.1')))),
                  note='diagnostic: the chain\'s own A-coefficient sups (ghat_arb.sup_rat_arb) injected into this port; not used for any row')
    GG._SUP.clear(); GG._SUP.update(saved)
except Exception as e:
    STRUCT = dict(error=repr(e))
NOTES['structural_check'] = STRUCT
NOTES['outer_foot'] = dict(coded={str(j): dict(footw_out=upf(OF_coded[j]['footw_out']), Y_add={str(k): upf(v) for k, v in OF_coded[j]['yadd'].items()}, W33=upf(OF_coded[j]['W33'])) for j in range(3)},
                           corrected={str(j): dict(footw_out=upf(OF_corr[j]['footw_out']), Y_add={str(k): upf(v) for k, v in OF_corr[j]['yadd'].items()}, W33=upf(OF_corr[j]['W33'])) for j in range(3)},
                           Ghat_with_coded_adds=[upf(LPc[j]['G'][j]) for j in range(3)])

# design data (U03, U10, U11)
GH = [[ub(LP[j]['G'][k]) for k in range(j + 1)] for j in range(3)]
PHIMAX = (KB / 28).exp(); e28, e56 = arb(28) ** 4, arb(56) ** 4
den = 1 - 4 * abar - GH[2][2] * PHIMAX / e56; g_needed = GH[2][2] * PHIMAX / den
NOTES['g_needed_ceil'] = math.ceil(upf(g_needed)); assert Q(math.ceil(upf(g_needed))) <= gq
D28 = 1 + g / e28; D56 = 1 + g / e56; th28 = g / (e28 + g); phi28 = (KB / 28).exp(); D28p = D28 * phi28
R2 = (1 - 4 * abar) * g - GH[2][2] * (1 + g / e56) * PHIMAX
row('U03a', 'D(28) = 1 + g/28^4', 'closed form', D28, lit='1.5876'); row('U03b', 'D(56)', 'closed form', D56, lit='1.0368')
row('U03c', 'theta(28) <= 0.37011 <= 3/5', 'closed form', th28, lit='0.37011'); row('U03d', 'phi(28) = exp(K_b/28)', 'closed form', phi28, lit='1.0000358')
row('U10a', '(R2) margin (1-4abar)56^4/(G22 e^{K_b/28}) >= 28.231', 'closed form with own Ghat_22', (1 - 4 * abar) * e56 / (GH[2][2] * PHIMAX), lit='28.231', d='lo')
row('U10b', '(R2) (1-4abar) g >= G22 (1 + g 56^-4) e^{K_b/28}', 'closed form', R2, lit='0', d='lo')
for k, lit in ((0, '4.432'), (1, '6.697')):
    row('U10c.%d' % k, '(R<2) margin level %d' % k, 'closed form', (1 - 4 * abar) * g / (GH[k][k] * D28 * PHIMAX), lit=lit, d='lo')

# ======================================================================= inner ramp K tables (V07-V16, V19, V20, U07)
GK.init(); ctx.prec = 128
AtR = GG.eval_At(GG.build_At(Q(1, 80)), Q(11, 100), Q(52, 100)); AbR = {k: d.get((), arb(0)) for k, d in AtR.items()}
assert (c13 * alpha1 * (arb(56).log() * p_).exp()).upper() <= A(Q(1, 80))
CR = GK.coef_arrays(T, AbR); KZC = GK.coef_Z(T, AtR)
YL = [A(Q(y)) for y in yn_lit]
BXI = GK.inner_boxes(A(Q(3, 10)), Q(300000), Q(640000))
BB = {}
def bb(name, f, boxes, stop=None):
    tol = args.tol if stop is not None else 1e-4          # literal targets: refine until <= literal (or tol 1e-7); auxiliary classes: 1e-4
    ubv, lbv, nev = GK.bb_sup(f, boxes, stop_at=(float(Q(stop)) if stop is not None else None), tol=tol, maxeval=args.maxeval)
    BB[name] = dict(ub=ubv, lb=lbv, nev=nev); return arb(ubv)
Kin = {}
k_lit = {(0, 0): '8034.21', (0, 1): '724.882', (1, 0): '0.0815181', (1, 1): '6336.94', (1, 2): '545.582', (1, 3): '0.586998', (2, 0): '0.871852',
         (2, 1): '528.619', (2, 2): '23425.98', (2, 3): '555.618'}
for j in (0, 1, 2):
    Kin[j] = {}
    for k in range(j + 2):
        Kin[j][k] = bb('K|%d%d' % (j, k), GK.target(GK.inner_geom, KB, CR[j][k], YL[j] if k == j else None), BXI)   # raw column (folding added later)
KZV = {j: {key: bb('Kz|%d|%s' % (j, key), GK.target(GK.inner_geom, KB, cm, None), BXI) for key, cm in sorted(KZC[j].items())} for j in (0, 1, 2)}
Kaug, CUBIC, FOLDED = GK.fold(Kin, KZV, {0: A(Q(11, 100)), 1: A(M1zq)})
assert set(CUBIC) <= {(2, (2, 2, 2)), (2, (2, 2, 3))}, CUBIC
CETA = bb('geom|ceta', GK.target(GK.inner_geom, KB, which='ceta'), BXI)
LMAXg = bb('geom|L', GK.target(GK.inner_geom, KB, which='L'), BXI)
BXg = GK.inner_boxes(A(Q(3, 10)), gq, gq)
LMAX = bb('geom|L@g', GK.target(GK.inner_geom, KB, which='L'), BXg, stop=NUM['L_max'])
CETAg = bb('geom|ceta@g', GK.target(GK.inner_geom, KB, which='ceta'), BXg)
W33 = LP[2]['w33']
c33 = W33 * CETA / 3 + CUBIC[(2, (2, 2, 2))]; c223 = CUBIC[(2, (2, 2, 3))]
num_k = {(0, 0): 'K_00', (0, 1): 'K_01', (1, 0): 'K_10', (1, 1): 'K_11', (1, 2): 'K_12', (1, 3): 'K_13', (2, 0): 'K_20', (2, 1): 'K_21', (2, 2): 'K_22', (2, 3): 'K_23'}
pap_k = {(0, 0): '8034.21', (0, 1): '724.89', (1, 0): '0.08152', (1, 1): '6336.94', (1, 2): '545.59', (1, 3): '0.58700', (2, 0): '0.87186', (2, 1): '528.62', (2, 2): '23425.98', (2, 3): '555.62'}
for vid, jk in zip(('V07', 'V08', 'V09', 'V10', 'V11', 'V12', 'V13', 'V14', 'V15', 'V16'), sorted(num_k)):
    j, k = jk; lit = min(pap_k[jk], NUM[num_k[jk]], key=Q)
    row(vid, 'K_%d%d inner cutoff column sum incl. folded jet classes (u2_K.py l.141-166)' % jk, 'g_K inner B&B (own geometry, own A-coefficients), fold (z0 <= 0.11, z1 <= 0.534)',
        Kaug[j][k], lit=lit, stored=str(U2J['K_aug'][str(j)][str(k)]), paper=pap_k[jk])
row('V19', 'c33 = W33 C_eta/3 + W(2,2,2) (u2_K.py l.187-189)', 'own W33 x own C_eta (g-range) + own cubic class', c33, lit=min('108.02', NUM['c33'], key=Q), stored=U2J['c33']['arb'])
row('V20', 'c223 = sup|c| of the (2,2,3) class (u2_K.py l.188, 200)', 'own cubic class', c223, lit=min('7.3284', NUM['c223'], key=Q), stored=U2J['c223']['arb'])
RR = (LN2 * LMAX).exp(); RRg = (LN2 * LMAXg).exp()
row('U07a', 'L_max = sup|Xi\'/Xi| on the inner ramp (paper 3.5352 over g-range; NumU 3.43119 at g = 361147)', 'g_K B&B at g = 361147', LMAX, lit=NUM['L_max'],
    reason='g-range value %.7g <= 3.5352' % upf(LMAXg))
row('U07b', 'R = exp(L_max ln2)', 'closed form from U07a', RR, lit=NUM['R_ratio'])
row('U07c', 'C_eta (g-range, as used in c33) <= 13.376', 'g_K B&B', CETA, lit='13.376', reason='at g = 361147: %.7g' % upf(CETAg))

# ======================================================================= outer ramp (V27-V39) and zone III
BXO = GK.outer_boxes(Q(300000), Q(600000))
AtO = GG.eval_At(GG.build_At(Q(9, 100)), M0q, M1q); AbO = {k: d.get((), arb(0)) for k, d in AtO.items()}
CO = GK.coef_arrays(T, AbO); KZO = GK.coef_Z(T, AtO)
Ko = {j: {k: bb('Ko|%d%d' % (j, k), GK.target(GK.outer_geom, KB, CO[j][k], YL[j] if k == j else None), BXO) for k in range(j + 2)} for j in (0, 1, 2)}
KZo = {j: {key: bb('Kzo|%d|%s' % (j, key), GK.target(GK.outer_geom, KB, cm, None), BXO) for key, cm in sorted(KZO[j].items())} for j in (0, 1, 2)}
CXI = bb('geom|cxi', GK.target(GK.outer_geom, KB, which='ceta'), BXO)
NOTES['outer_K'] = {str(j): {str(k): upf(v) for k, v in d.items()} for j, d in Ko.items()}
NOTES['outer_K_ramp_U_json'] = RUJ['K']; NOTES['CXI'] = [upf(CXI), RUJ['CXI']]
S3 = GZ.setup(); ctx.prec = 128
cdU = A(Q('1.46343e-8'))
CHIPM = A(Q(15, 8)) / ELL
Zc = GZ.zone3(S3, Ko, KZo, CXI, {j: OF_corr[j]['footw_out'] for j in range(3)}, {j: OF_corr[j]['W33'] for j in range(3)}, abar, cdU, CHIPM)
Zk = GZ.zone3(S3, Ko, KZo, CXI, {j: OF_coded[j]['footw_out'] for j in range(3)}, {j: OF_coded[j]['W33'] for j in range(3)}, abar, cdU, CHIPM)
NOTES['zone3'] = dict(cut=Zc['cut'], eC=upf(Zc['eC']), eF=upf(Zc['eF']), DeltaR_coded_outer_foot=[upf(x) for x in Zk['DR']],
                      DeltaR_parts={str(j): {k: upf(v) for k, v in Zc['parts'][j].items()} for j in range(3)}, chain_cut=Z3J['DeltaR_detail']['cut'])
for vid, k, lit in (('V27', 0, '8.280e-5'), ('V28', 1, '0.10149'), ('V29', 2, '1.3567'), ('V30', 3, '25350')):
    row(vid, 'outer-ramp N^2_%d (zone3.py ramp_N, l.74-82; Lean Spec.lean rampN2)' % k, 'g_zone3 port, pinned Lemma O deviations + (H3)/(H5)', Zc['N'][k], lit=lit,
        stored=Z3J['DeltaR_detail']['N_sq'][k]['arb'])
for vid, key, lit in (('V31', 'b0', '0.10032'), ('V32', 'b1', '0.41974'), ('V33', 'bz', '0.014291')):
    row(vid, 'Z1 %s on [253, 379.5] (z3lib.scan; Lean zoneIIIBox_input)' % key, 'g_zone3 scan (step 1/4)', Zc[key], lit=lit, stored=Z3J['box_III_380'][key]['arb'])
for vid, j, lit in (('V34', 0, '4.4986e-8'), ('V35', 1, '6.7972e-6'), ('V36', 2, '0.011480')):
    row(vid, 'DeltaR_%d (zone3.py delta, l.101-113)' % j, 'own K^o, Kz^o, CXI (B&B), corrected outer foot (O-1), g_zone3', Zc['DR'][j], lit=lit, stored=Z3J['DeltaR'][j]['arb'],
        reason='with the outer-foot data as coded: %.10g' % upf(Zk['DR'][j]))
for vid, k, lit in (('V37', 0, '0.071444'), ('V38', 1, '0.32707'), ('V39', 2, '3.0445')):
    row(vid, 'n_III_%d (zone3.py Z3, l.125-145)' % k, 'g_zone3 with c_dU <= 1.46343e-8 (Lean cdU_le)', Zc['nIII'][k], lit=lit, stored=Z3J['n_III'][k]['arb'])
for j, lit in ((0, '2.60e-12'), (1, '3.18e-9'), (2, '4.25e-8')):
    row('U16.%d' % j, 'Delta^{R,b}_%d (g <= 6e5 as zone3.py)' % j, 'g_zone3', Zc['DRb'][j], lit=lit)
row('U22', 'tau_III <= 4.0708', 'closed form', Zc['tauIII'], lit='4.0708')
row('U21b', 'M1z check zone III: b1 + p U1(379.5) <= 0.50786', 'own b1', Zc['Z1R'], lit='0.50786')
D253p = (1 + g / arb(253) ** 4) * (KB / 253).exp()
OUTER = [Zc['DR'][j] * D253p + Zc['DRb'][j] for j in range(3)]

# ======================================================================= primitives (U01-U09, U04, U05, U06, U08): own recomputation
PR = GPR.all_prims(abar, bbar, betabar, cdU, g, KB, args)
for r in PR['rows']: ROWS.append(r)

# ======================================================================= (A) side, Lemma N, (K1), C0/C1 (V40-V42, U13-U15)
S = AIJ['res']['tight']
def lj(x): return AD(x['double'])
I = dict(p=p_, wmin=A(Q('0.73492')), cdU=cdU, ell=ELL, nIII=[ub(x) for x in Zc['nIII']], abar=abar, bbar=bbar, g=g, KB=KB,
         EA0=[lj(x) for x in S['EA0']], KO=[[lj(x) for x in rr] for rr in S['kappa_o']], GP=[AD(x['double']) for x in S['gp']], DSRC=[lj(x) for x in S['Dsrc']],
         RX=[A(Q(x)) for x in S['r_export']], AC=AD(S['amin_c']['double']), C10=[lj(x) for x in S['C1_0']], A0R=[lj(x) for x in S['A0_Rsup']], FG=[lj(x) for x in S['Fg']],
         GHC=[[lj(x) for x in rr] for rr in AIJ['interface28']['Ghat_core']])
assert all(x['bound'] == 'lo' for x in S['gp']) and S['amin_c']['bound'] == 'lo'
BH_LIT = [A(Q('4.873430319479918e-6')), A(Q('5.594034731993234e-4')), A(Q('0.36711511632296523'))]   # cert5 BhatLit (= certified doubles)
BH_LEAN = [A(Q('4.8735e-6')), A(Q('5.5941e-4')), A(Q('0.36712'))]                                     # Lean hBh (B3bcStrict.lean)
I['EH'] = [A(Q(NUM['EA_0'])), A(Q(NUM['EA_1'])), A(Q(NUM['EA_2']))]
AS = GC.A_side(I, BH_LIT); AS_L = GC.A_side(I, BH_LEAN)
for j, lit in ((0, '1.2004e-6'), (1, '1.0442e-4'), (2, '0.056789')):
    row('V%d' % (40 + j), 'E^_%d >= A_%d(2) (rule (R-sup), (K1)) at Bhat = certified doubles' % (j, j), 'own Lemma N (own n_III) + pinned A_interface res.tight (A0_Rsup, Fg, kappa_o, gp, EA0, Ghat_core)',
        AS['A2'][j], lit=min(lit, NUM['EA_%d' % j], key=Q), reason='at Lean hBh literals: %.10g' % upf(AS_L['A2'][j]))
    row('U14.%d' % j, '(K1) A_%d(2) <= E^_%d' % (j, j), 'same as V%d (Lean hBh: %s)' % (40 + j, 'PASS' if arb(AS_L['A2'][j].upper()) <= I['EH'][j] else 'FAIL'),
        AS_L['A2'][j], lit=NUM['EA_%d' % j])
for k, lit in ((0, '0.071471'), (1, '0.33011'), (2, '5.0426')):
    row('U13.%d' % k, 'Lemma N: Nbar^2_%d at beta = 2, Bhat (Lean hBh)' % k, 'own', AS_L['N2'][k], lit=lit)
r13 = max(upf(AS_L['N2'][k] / (4 * A(Q(x)))) for k, x in enumerate(S['N2_ref']))
row('U13.4', 'Nbar^2 <= 4 x N2_ref', 'own', arb(r13), lit='1')
for k in (0, 1):
    row('U15a.%d' % k, 'C0_%d = (E^_k + Dsrc_k)/(r_k a_c)' % k, 'own', AS_L['C0'][k], lit=NUM['C0_%d' % k])
    row('U15b.%d' % k, 'C1_%d = C1^0 + sum kappa^o Nbar^2/(r a_c)' % k, 'own (Lean hBh)', AS_L['C1'][k], lit=NUM['C1_%d' % k])
row('V43', 'abar = bbar = 2.14039e-7 (D1 verifier fin13v4c mod_sups; hypothesis (U6))', 'pinned verifier output read (sha asserted)', abar, lit='2.14039e-7',
    status='CANNOT-RECOMPUTE', reason='D1 verifier output (step3nl_v4c mod_sups.py); a hypothesis (U6) of Prop. U, not a Lemma U fact; value = Lean SA.abar literal')
row('V44', 'betabar = 2.35488e-9 (D1 verifier)', 'pinned verifier output read', betabar, lit='2.35488e-9', status='CANNOT-RECOMPUTE',
    reason='D1 verifier output; hypothesis (U6); value = Lean SA.betabar literal')

# ======================================================================= closure (K2), U-fine, (K3) with the Lean-shaped literal table
def literal_inputs(Bh):
    I2 = dict(I)
    I2.update(dict(Lmax=A(Q(NUM['L_max'])), R=A(Q(NUM['R_ratio'])), D28p=A(Q(NUM['D28phi28'])), c33=A(Q(NUM['c33'])), c223=A(Q(NUM['c223'])),
                   footw=[A(Q(NUM['footw_%d' % j])) for j in range(3)], Gam1=A(Q('4.00000000000000000000054')),
                   GH=[[A(Q(gh_num[(j, k)])) for k in range(j + 1)] for j in range(3)],
                   K={j: {k: A(Q(NUM[num_k[(jj, k)]])) for (jj, k) in num_k if jj == j} for j in range(3)},
                   outer=[A(Q(NUM['outer_%d' % j])) for j in range(3)], CAD=A(Q(NUM['CA_D'])), qD=A(Q(NUM['qD'])), Din=[A(Q(NUM['Delta_in_%d' % j])) for j in range(3)],
                   C0=[A(Q(NUM['C0_%d' % k])) for k in range(2)], C1=[A(Q(NUM['C1_%d' % k])) for k in range(2)],
                   H2=[A(Q('1e-8')), A(Q('1e-6')), A(Q('1e-3'))], H3=[A(Q('2e-7')), A(Q('1e-5')), A(Q('1e-5'))],
                   c13=c13, alpha1=alpha1, M0=A(Q('0.15')), M1=A(Q('0.52')), M0z=A(Q('0.16'))))
    I2['sw'] = {}; I2['Phi'] = {}; I2['cells'] = []
    for key in C5['sweeps']:
        a = key[2:]
        I2['sw'][a] = dict(Sigma_in=A(Q(NUM['sweep_Sigma_in_yc' + a])), Sigma_E=A(Q(NUM['sweep_Sigma_E_yc' + a])), S_X=A(Q(NUM['sweep_S_X_yc' + a])),
                           Sigma_X=A(Q(NUM['sweep_Sigma_X_yc' + a])), Sigma_rs2=A(Q(NUM['sweep_Sigma_rs2_yc' + a])))
        I2['Phi'][a] = [A(Q(NUM['Phi_%d_yc%s' % (j, a)])) for j in range(3)]
    I2['Phi']['late'] = I2['Phi']['56']
    for key in [k for k in C5['launch'] if k.startswith('c') and '_' in k]:
        lo_, hi_ = key[1:].split('_'); a = Q(lo_.replace('o', '/')); b = Q(hi_.replace('o', '/'))
        I2['cells'].append(dict(name='c' + key[1:], sw=lo_, c2=A(Q(NUM['c2_' + key])), c3=A(Q(NUM['c3_' + key])), ufine=bool(a >= 150 and b <= Q(16867, 100)),
                                zoneI_II=bool(b <= Q(16867, 100)), Ubar_at=A(b) * 3 / 2))
    assert len(I2['cells']) == 18
    return I2
CL = {}
for name, Bh in (('Bhat_certified_doubles', BH_LIT), ('Bhat_Lean_hBh', BH_LEAN)):
    I2 = literal_inputs(Bh); R = GC.closure(I2, Bh)
    w = R['worst']
    CL[name] = dict(min_slack=lof(w[0]), at=[w[1], w[2]], ufine=[upf(x) for x in R['ufine']], K1_A2=[upf(x) for x in R['Aside']['A2']],
                    late_B=[upf(x) for x in R['out']['late'][0]], b_absorber_factor=lof(R['out']['late'][2]['b_absorber_factor']),
                    K3_min={k: min(lof(v[k]) for v in R['K3'].values()) for k in ('M0', 'M1', 'M0z')}, S1_2Bhat=upf(R['S1_2Bhat']),
                    slacks={'%s|%d' % k: lof(v) for k, v in sorted(R['slack'].items())})
    if name == 'Bhat_certified_doubles': RC = R
w = RC['worst']
row('U18', '(K2) B_j(centre) <= Bhat_j, late centre + 18 present cells, Lean-shaped (NumU 6-digit literals, own outer/tables checked <= literals)',
    'g_closure (paper Prop. U formula) at Bhat = certified doubles', w[0], lit='1', d='lo',
    reason='min Bhat/B at %s level %d; at Lean hBh literals min slack %.9f' % (w[1], w[2], CL['Bhat_Lean_hBh']['min_slack']))
row('U24', '(K2) at the Lean hBh literals (4.8735e-6, 5.5941e-4, 0.36712)', 'g_closure', arb(CL['Bhat_Lean_hBh']['min_slack']), lit='1', d='lo')
for j, lit in ((0, '4.8722e-6'), (1, '2.6267e-4'), (2, '0.025848')):
    row('U19.%d' % j, 'U-fine Bhat^fine_%d = max over [150,159],[159,168.67] <= Lean BhFine' % j, 'g_closure', RC['ufine'][j], lit=lit)
row('U25', 'U-fine with the literal table at Lean hBh', 'g_closure', arb(max(CL['Bhat_Lean_hBh']['ufine'][j] / float(Q(x)) for j, x in enumerate(('4.8722e-6', '2.6267e-4', '0.025848')))), lit='1')
row('U18b', 'certified Bhat <= Lean hBh', 'exact comparison', None, status='PASS' if all(BH_LIT[j] <= BH_LEAN[j] for j in range(3)) else 'FAIL')
row('U11', 'b-absorber c^- K_b >= 2 bbar (C_2 + K_b/28): factor >= 71', 'closed form (Gamma_1 own)', arb(CL['Bhat_certified_doubles']['b_absorber_factor']), lit='71', d='lo')
row('U21a', 'S_1(2 Bhat) <= 0.28593 <= M1z', 'closed form', arb(CL['Bhat_Lean_hBh']['S1_2Bhat']), lit='0.28593')
late = RC['K3']['late']
for k, lit in (('M0', '4.893'), ('M1', '2.353'), ('M0z', '12.99')):
    row('U20.late.%s' % k, '(K3) late window %s margin' % k, 'g_closure', late[k], lit=lit, d='lo')
for k, lit in (('M0', '2.225'), ('M1', '2.770'), ('M0z', '14.37')):
    mn = min((v[k] for n, v in RC['K3'].items() if n != 'late'), key=lambda x: x.lower())
    row('U20.present.%s' % k, '(K3) min over present cells of [56,168.67]: %s margin' % k, 'g_closure', mn, lit=lit, d='lo')
row('U20', '(K3) all window margins > 1', 'g_closure', min((v[k] for v in RC['K3'].values() for k in ('M0', 'M1', 'M0z')), key=lambda x: x.lower()), lit='1', d='lo')
# U17 data terms (late) from the closure
dl = RC['out']['late'][2]['D']
for k, lit in ((0, '1.7312e-6'), (1, '2.5358e-4')):
    row('U17.%d' % k, 'data term D_%d = S_X C0 + C1 Sigma_X (late, literal inputs)' % k, 'g_closure', dl[k], lit=lit)
# re-tune study (Micah's call): Bhat' = Bhat (1 + delta); E^ (K1) and C0/C1 re-derived from Bhat' and rounded up to 6 significant digits; slack = Bhat'/B
def up6(x):
    v = upf(x); e = math.floor(math.log10(v)) - 5; m = math.ceil(v / 10 ** e - 1e-12)
    q = Q(m) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    while A(q) < arb(x.upper()): m += 1; q = Q(m) * (Q(10) ** e if e >= 0 else Q(1, 10 ** (-e)))
    return q
RETUNE = {}
for dlt in ('0', '1e-5', '1e-4', '1e-3', '1e-2', '3e-2'):
    Bh2 = [b * (1 + A(Q(dlt))) for b in BH_LIT]
    I2 = literal_inputs(Bh2)
    a2 = GC.A_side(I2, Bh2); EHn = [A(up6(x)) for x in a2['A2']]
    I2['EH'] = EHn; a3 = GC.A_side(I2, Bh2)
    I2['C0'] = [A(up6(x)) for x in a3['C0']]; I2['C1'] = [A(up6(x)) for x in a3['C1']]
    R2_ = GC.closure(I2, Bh2); w2 = R2_['worst']
    RETUNE[dlt] = dict(min_slack=lof(w2[0]), at=[w2[1], w2[2]], EA=[str(up6(x)) for x in a2['A2']], C0=[str(x) for x in (up6(y) for y in a3['C0'])],
                       C1=[str(x) for x in (up6(y) for y in a3['C1'])], ufine=[upf(x) for x in R2_['ufine']], Bhat=[upf(b) for b in Bh2],
                       S1_2Bhat=upf(R2_['S1_2Bhat']), K3_min={k: min(lof(v[k]) for v in R2_['K3'].values()) for k in ('M0', 'M1', 'M0z')})
NOTES['retune'] = RETUNE
# NumU literal consistency for the tables (own enclosures <= NumU literal)
chk = []
for j in range(3):
    chk.append(('outer_%d' % j, OUTER[j], NUM['outer_%d' % j]))
for (j, k), key in gh_num.items(): chk.append(('Ghat_%d%d' % (j, k), LP[j]['G'][k], key))
for jk, key in num_k.items(): chk.append((key, Kaug[jk[0]][jk[1]], NUM[key]))
chk += [('c33', c33, NUM['c33']), ('c223', c223, NUM['c223']), ('footw_1', FW[1], NUM['footw_1']), ('footw_2', FW[2], NUM['footw_2']),
        ('L_max', LMAX, NUM['L_max']), ('R_ratio', RR, NUM['R_ratio']), ('D28phi28', D28p, NUM['D28phi28'])]
for k in range(3): chk.append(('EA_%d(K1 at hBh)' % k, AS_L['A2'][k], NUM['EA_%d' % k]))
for k in range(2):
    chk.append(('C0_%d' % k, AS_L['C0'][k], NUM['C0_%d' % k])); chk.append(('C1_%d' % k, AS_L['C1'][k], NUM['C1_%d' % k]))
NOTES['numU_table_literals_vs_own'] = {n: dict(own_upper=upf(v), literal=lit, ok=bool(arb(v.upper()) <= A(Q(lit))), room=lof(A(Q(lit)) / arb(v.upper()))) for n, v, lit in chk}
row('U18c', 'every table literal of the closure (NumU: Ghat, K, footw, c33, c223, outer, L_max, R, D28phi28, EA, C0, C1) >= own enclosure', 'own',
    None, status='PASS' if all(x['ok'] for x in NOTES['numU_table_literals_vs_own'].values()) else 'FAIL',
    reason='failures: ' + ', '.join(n for n, x in NOTES['numU_table_literals_vs_own'].items() if not x['ok']))

# ======================================================================= U-fine -> H6 strip numbers (U23) and Lean literals (L01-L23)
for r in GPR.h6_rows(S3, [A(Q(x)) for x in ('4.8722e-6', '2.6267e-4', '0.025848')], RC['ufine']): ROWS.append(r)
for r in GPR.lean_rows(LP, Zc, AS_L, RC, cdU, abar, betabar): ROWS.append(r)

v45 = all(UC['Ghat'][j][k]['double'] == CASE['Ghat'][j][k]['double'] for j in range(3) for k in range(j + 1)) and \
      all(abs(UC['inputs']['DeltaR'][j] - Z3J['DeltaR'][j]['double']) == 0 for j in range(3))
row('V45', 'CERT-U copies of Ghat (u1_ghat) and DeltaR (CERT-Z) agree with their sources', 'exact comparison of pinned files', None, status='PASS' if v45 else 'FAIL')

# ======================================================================= output
cnt = {}
for r in ROWS: cnt[r['status']] = cnt.get(r['status'], 0) + 1
OUT = dict(counts=cnt, rows=ROWS, notes=NOTES, closure=CL, bb={k: v for k, v in sorted(BB.items())}, args=C.args_block(dict(maxeval=args.maxeval, tol=args.tol)))
os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
json.dump(OUT, open(args.out + '.tmp', 'w'), indent=1, sort_keys=True, default=str); os.replace(args.out + '.tmp', args.out)
print('counts', cnt); print('closure', {k: (v['min_slack'], v['at']) for k, v in CL.items()})
