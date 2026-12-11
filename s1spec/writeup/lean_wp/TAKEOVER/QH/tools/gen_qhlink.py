"""QH: generate LemmaU/QHLink.lean (QLink Q, QHair, SweepCert, numUHair_QHair, NumUCanon, T_*_le lemmas)
from the installed NumUHair.lean (field list, literals, dir) and u_export.json (meaning, method).
Deterministic; run twice and compare. usage: python3 gen_qhlink.py OUT.lean"""
import hashlib, json, re, sys

REPO = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/'
EXPORT = '/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json'
src = open(REPO + 'NumUHair.lean', encoding='utf-8').read()
EX = json.load(open(EXPORT))['fields']
sha_num = hashlib.sha256(src.encode()).hexdigest()
sha_ex = hashlib.sha256(open(EXPORT, 'rb').read()).hexdigest()

# UHairTrue field order
m = re.search(r'structure UHairTrue where\n((?:  \w+ : ℝ\n)+)', src)
fields = re.findall(r'  (\w+) : ℝ', m.group(1))
assert len(fields) == 136, len(fields)
# literals + dir from NumUHair
lit, dirn = {}, {}
for f in fields:
    mu = re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (f, f), src)
    md = re.search(r'\n  %s : ([0-9.e+-]+) ≤ Q\.%s\n' % (f, f), src)
    if mu: lit[f], dirn[f] = mu.group(1), 'up'
    elif md: lit[f], dirn[f] = md.group(1), 'down'
    else: raise SystemExit('no literal for ' + f)
sweeps = re.findall(r'\n  ((?:SW|ST)_\w+) : (Sweep(?:List|Tail) .*)\n', src)
assert len(sweeps) == 8

def cell_b(name):
    a, b = name.split('_')[-2:]
    a = a.lstrip('c')
    return b.replace('o', ' / ')

ROUTE = {}  # field -> (statement, paper, script, route)
def put(f, stmt, paper, script, route): ROUTE[f] = (stmt, paper, script, route)
C = '[C] certificate premise'
for f, k, gw in (('Gamma1_Theta', 'kGam1Theta', 'GW:22–83 (B&B over σ, a; tails |σ| ≥ 16)'),
                 ('G1_Theta_phi', '(kGamThetaPhi 1)', 'GW:85–91 (Leibniz from Θ)'), ('G2_Theta_phi', '(kGamThetaPhi 2)', 'GW:85–91'),
                 ('G3_Theta_phi', '(kGamThetaPhi 3)', 'GW:85–91'), ('kap_Theta_phi', 'kKapXi', 'GW:85–91 (κ̃ + K_b/28)'),
                 ('kap2_Theta_phi', 'kKap2Xi', 'GW:85–91 (κ̃₂ + 2κ̃K_b/28 + (K_b/28)² + K_b/28)')):
    put(f, 'PwLe %s WtDom Q.%s' % (k, f), 'LU:118, 139, 295–298', gw + '; EXP:178–180',
        C + ' (W^{(k)}/W = P_k(p, q) polynomial in p, q ∈ [0,1]; a Lean proof is possible via the P_k identities, est. large)')
put('D28phi28', 'T_D28phi28 ≤ Q.D28phi28', 'LU:261, 268, 272', 'EXP:181', '[L] Lean proof: exp bounds (Real.exp_bound) on e^{−4 ln 28} = 28^{−4}, e^{K_b/28}')
put('phi28', 'T_phi28 ≤ Q.phi28', 'LU:94', 'EXP:182', '[L] Lean proof: exp(1/28000) ≤ 1.0000358 (Real.exp_bound)')
put('ell1_lo', 'Q.ell1_lo ≤ T_ell1_lo', 'LU:93', 'EXP:183', '[L] Lean proof: 0.4054651 ≤ ln 1.5 (log series lower bound)')
for k in range(9):
    for box, M in (('base', '3 / 20'), ('ramp', '11 / 100')):
        for ab in ('a', 'b'):
            f = 'F%s_%d_%s' % (ab, k, box)
            route = C + ' (1000-cell centred form of the exact rational function N_k/(1+f²)^{m+k})'
            if ab == 'a' and k == 0: route = '[L] proved for QHair here (`qlink_Fa_0_*_QHair`: |a| ≤ 1)'
            put(f, 'PwLe (kF%s %d) (Icc (-(%s)) (%s)) Q.%s' % (ab, k, M, M, f), 'LU:295, 320 (box M₀ = 0.15; ramp core box 0.11)',
                'GG:43–56 sup_ab; EXP:283', route)
put('L_max', 'PwLe kLmax InnerDomU Q.L_max', 'LU:329', 'gate_core.py:177–178 (B&B at g = 361147); EXP:192', C + ' (2D B&B over (t, w))')
put('R_ratio', 'PwLe kRatio RatioDom Q.R_ratio', 'LU:235, 329', 'gate_core.py:190 (exp(ln2 · L_max)); EXP:193',
    '[L] Lean proof from the L_max conjunct: Ξ(s₁)/Ξ(s₂) ≤ exp(L_max |s₁ − s₂|) (mean value on ln Ξ), and exp(3.43119·ln 2) ≤ 10.7868')
put('C_eta', 'PwLe kCeta InnerDom Q.C_eta', 'LU:331', 'gate_core.py:175; EXP:194', C + ' (3D B&B over (t, w, g))')
for f in fields:
    if f.startswith('Kraw_') or f.startswith('Kz_'):
        Y = '0'
        if f.startswith('Kraw_') and f[5] == f[6]: Y = 'lit_Ynext_%s' % f[5]
        put(f, 'PwLe (kK comps_%s %s) InnerDom Q.%s' % (f, Y, f), 'LU:320–326 (Step 3 column sums; Step 4 folded classes)',
            'GK:132–139, EXP:287–306 (comps literals, tol 1e-5)',
            C + ' (3D B&B with the literal comps); separate Lean obligation (unit U8): true coefficient (tables × ramp A-sup fields, GK:205–218 coef_arrays / coef_Z) ≤ each comps literal, and the kernel is monotone in the comps')
put('CA_D', 'PwLe (c2Fun 56) (Icc 28 350) Q.CA_D', 'LU:153', 'GP:94; EXP:334', C + ' (1D B&B)')
put('qD', 'T_qD ≤ Q.qD', 'LU:153', 'GP:97–101; EXP:335', C + ' (finite sum of 60 terms + geometric tail); Lean possible (W evaluations by exp bounds)')
for j in range(3):
    put('Delta_in_%d' % j, 'T_Delta_in %d ≤ Q.Delta_in_%d' % (j, j), 'LU:153', 'GP:104–107; EXP:337', C + ' (acb.integral)')
    put('deltaU_%d' % j, 'T_deltaU %d ≤ Q.deltaU_%d' % (j, j), 'LU:261', 'EXP:339–340', '[L] Lean proof: Profile.cdU_le, 56^p = exp(p ln 56) bound, Real.log_two_lt_d9')
    put('cprime_%d' % j, 'PwLe (kCprime %d) (Ioc 0 (1 / 10)) Q.cprime_%d' % (j, j), 'LU:275, 359 (v3.2 Prop. B′)', 'GP:170–200; EXP:351',
        C + ' (4000-cell centred form of the exact rational function); Lean obligation: cpF j = N_j(U)/(1+U²)^{m_j} (derivative calculus)')
put('int_W_em2s', 'T_int_W_em2s ≤ Q.int_W_em2s', 'LU:275, 359', 'GP:61–66; EXP:349', C + ' (acb.integral on [−24, 24] + analytic tails)')
put('exp_0p6', 'T_exp_0p6 ≤ Q.exp_0p6', 'LU:275', 'EXP:350', '[L] Lean proof: exp(3/5) ≤ 1.82211881 (Real.exp_bound)')
put('U1_84', 'T_U1at 84 ≤ Q.U1_84', 'LU:379 (Ū = U₁(1.5ρ)); late windows', 'EXP:363', '[L] Lean proof: rpow bound 84^p = exp(p ln 84) (log/exp bounds)')
for f in fields:
    if f.startswith('U1_c'):
        b = cell_b(f)
        put(f, 'T_U1at (3 / 2 * (%s)) ≤ Q.%s' % (b, f), 'LU:379 (Ū = U₁(1.5ρ) at the right cell end)', 'EXP:364–365',
            '[L] Lean proof: rpow bound (1.5b)^p (log/exp bounds)')
put('pU1_3795', 'T_pU1_3795 ≤ Q.pU1_3795', 'LU:250, 303 (|z₁| ≤ b₁ + pU₁(379.5λ₁))', 'EXP:369', '[L] Lean proof: rpow bound 379.5^p')
OUTER = ['outer_0', 'outer_1', 'outer_2']
launch = [f for f in fields if f.startswith('c2_') or f.startswith('c3_')]
assert len(launch) == 36
missing = [f for f in fields if f not in ROUTE and f not in OUTER and f not in launch]
assert not missing, missing
assert len(ROUTE) == 136 - 36 - 3

def esc(t): return t.replace('/-', '/ -').replace('-/', '- /')

L = []
w = L.append
w('import CWFlow.Hairclip.LemmaU.QHDefs\n')
w('/-!\n# Lemma U, unit QH: the link `QLink Q` (true ≤ field) and the canonical literal record `QHair`\n')
w('GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/QH/tools/gen_qhlink.py` from `LemmaU/NumUHair.lean` (sha256 `%s`)' % sha_num)
w('and `u_export.json` (sha256 `%s`). Do not edit by hand.\n' % sha_ex)
w('* `QLink Q`: for every meaning field of `UHairTrue` except `outer_0..2` (ambiguous, see `QH_REPORT.md`), the true')
w('  quantity of `QHDefs.lean` is `≤` the field (`≥` for the lower-bound field `ell1_lo`); supremum fields pointwise')
w('  (`PwLe`); the 36 launch fields through `LaunchLink` (`LaunchDefs.lean`).')
w('* `QHair`: the record whose fields are the `NumUHair` literals. `NumUHair QHair` then holds by `le_refl` up to the')
w('  eight sweep facts (`SweepCert`, the only non-trivial content of `NumUHair QHair`): `numUHair_QHair`.')
w('* `NumUCanon := NumUHair QHair ∧ QLink QHair`: the canonical instantiation of the free `NumU` of `LemmaU/Spec.lean`.')
w('  Note: `NumUHair QHair` alone carries only the sweep facts; the certificate content of the meaning fields is')
w('  `QLink QHair`, so the consumer theorems must take `NumUCanon` (or `NumUHair QHair` and `QLink QHair`).')
w('* Each field docstring gives the paper line (`LU:n`), the script line, and the proof route:')
w('  `[C]` = certificate premise (B&B / acb.integral in the frozen export), `[L]` = closed form provable in Lean.')
w('-/\n')
w('open Set Real MeasureTheory\n\nnoncomputable section\n\nnamespace CWFlow.Hairclip.Step3.LemmaU.NumUHair\n')
w('open CWFlow.Hairclip CWFlow.Hairclip.Step3\n')
w('/-- **The link of the `NumUHair` meaning fields to their true quantities** (generated). -/')
w('structure QLink (Q : UHairTrue) : Prop where')
w('  /-- The 36 launch fields `c₂`, `c₃` (`LaunchDefs.LaunchLink`, U12; route [C]). -/')
w('  launch : LaunchLink Q')
for f in fields:
    if f in launch or f in OUTER: continue
    stmt, paper, script, route = ROUTE[f]
    e = EX[f]
    if f == 'qD':
        w('  /-- Summability of the `q^D` series (needed for `tsum`; route [L]: `W ≤ e^{−4(σ − ℓ₁ − a_W)}`, geometric). -/')
        w('  qD_summable : Summable qDSeries')
    if f == 'int_W_em2s':
        w('  /-- Integrability of `W(σ)e^{−2σ}` on `ℝ` (needed for the Bochner integral; route [L]: two exponential tails). -/')
        w('  int_W_integrable : Integrable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ)))')
    w('  /-- %s (export: %s; %s). Paper `%s`; script `%s`. Route: %s. -/' % (esc(e['meaning']), esc(e['method']), dirn[f], paper, script, esc(route)))
    w('  %s : %s' % (f, stmt))
w('')
w('/-- **The canonical record**: every field is its `NumUHair` literal (generated). -/')
w('def QHair : UHairTrue where')
for f in fields: w('  %s := %s' % (f, lit[f]))
w('')
w('/-- The eight sweep facts of `NumUHair` (statements about fixed lists; route [C], export `sweeps`). -/')
w('structure SweepCert : Prop where')
for n, st in sweeps: w('  %s : %s' % (n, st))
w('')
w('/-- `NumUHair QHair` from the sweep facts (all meaning fields by `le_refl`). -/')
w('theorem numUHair_QHair (h : SweepCert) : NumUHair QHair where')
for f in fields: w('  %s := le_rfl' % f)
for n, _ in sweeps: w('  %s := h.%s' % (n, n))
w('')
w('theorem sweepCert_of_numUHair {Q : UHairTrue} (h : NumUHair Q) : SweepCert where')
for n, _ in sweeps: w('  %s := h.%s' % (n, n))
w('')
w('/-- **The canonical `NumU`** (to instantiate the free `NumU : Prop` of `LemmaU/Spec.lean`). -/')
w('def NumUCanon : Prop := NumUHair QHair ∧ QLink QHair\n')
w('theorem numUCanon_iff : NumUCanon ↔ SweepCert ∧ QLink QHair :=')
w('  ⟨fun h => ⟨sweepCert_of_numUHair h.1, h.2⟩, fun h => ⟨numUHair_QHair h.1, h.2⟩⟩\n')
# T_*_le lemmas
w('/-! ### From the link to the `sSup` form of the true quantities -/\n')
def dom_ne(stmt):
    if 'WtDom' in stmt: return 'wtDom_nonempty'
    if 'InnerDomU' in stmt: return 'innerDomU_nonempty'
    if 'InnerDom' in stmt: return 'innerDom_nonempty'
    if 'RatioDom' in stmt: return 'ratioDom_nonempty'
    if 'Ioc 0' in stmt: return 'cpDom_nonempty'
    if 'Icc 28 350' in stmt: return 'ca_nonempty'
    if 'Icc (-(' in stmt: return '(icc_nonempty (by norm_num))'
    raise ValueError(stmt)
for f in fields:
    if f not in ROUTE: continue
    stmt = ROUTE[f][0]
    if not stmt.startswith('PwLe'): continue
    mm = re.match(r'PwLe (\(.*?\)|\S+) (\(.*\)|\S+) Q\.%s$' % f, stmt)
    k, D = mm.group(1), mm.group(2)
    w('theorem T_%s_le {Q : UHairTrue} (h : QLink Q) : supOn %s %s ≤ Q.%s :=' % (f, k, D, f))
    w('  supOn_le_of_pwLe %s h.%s' % (dom_ne(stmt), f))
w('')
w('/-! ### Trivial links at `QHair` -/\n')
for box, M in (('base', '3 / 20'), ('ramp', '11 / 100')):
    w('theorem qlink_Fa_0_%s_QHair : PwLe (kFa 0) (Icc (-(%s)) (%s)) QHair.Fa_0_%s := fun f _ =>' % (box, M, M, box))
    w('  (kFa0_le_one f).trans (by norm_num [QHair])\n')
w('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.NumUHair.numUHair_QHair\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
w('#guard_msgs in #print axioms numUHair_QHair\n')
w('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.NumUHair.numUCanon_iff\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
w('#guard_msgs in #print axioms numUCanon_iff\n')
w('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.NumUHair.T_Kraw_22_le\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
w('#guard_msgs in #print axioms T_Kraw_22_le\n')
w('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.NumUHair.qlink_Fa_0_base_QHair\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
w('#guard_msgs in #print axioms qlink_Fa_0_base_QHair\n')
w('end CWFlow.Hairclip.Step3.LemmaU.NumUHair')
open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(L) + '\n')
# route table for the report
json.dump({f: dict(statement=v[0], paper=v[1], script=v[2], route=v[3]) for f, v in ROUTE.items()},
          open(sys.argv[1] + '.routes.json', 'w'), indent=1, ensure_ascii=False)
print('fields', len(fields), 'linked', len(ROUTE), '+ launch 36; outer not linked:', OUTER)
