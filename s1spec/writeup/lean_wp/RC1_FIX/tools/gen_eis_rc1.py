#!/usr/bin/env python3
"""WP-21-S generator, RC1_FIX revision (RC1 E-2: ZA_kU, ZB_kU added; header names this file). Original: WP21S/tools/gen_eis.py.
WP-21-S generator: EIS/Const.lean (structure EIC + eiC literals) and EIS/NumW.lean, EIS/NumT.lean (Num.EI fields
with @cert tags), plus logs/fields.tsv (field <-> file/key/raw/lit/dir/kind) for WP21S_DESIGN.md.
Single source: /home/claude/s1spec/step3nl_v4c/v4cert/out/constants_v4.json (sha256 pinned below).
Read-only on the cert tree.  run: python3 gen_eis.py  (writes into the repo EIS/ dir and ../logs/)."""
import json, hashlib, os, sys
from fractions import Fraction
CJ = '/home/claude/s1spec/step3nl_v4c/v4cert/out/constants_v4.json'
SHA = '590102ee0a6980051e244ffa94e2a90fec96cf1c7ded7c34a495d51b4e4e6fd2'
REPO = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS'
LOGS = '/home/claude/s1spec/writeup/lean_wp/RC1_FIX/logs'
assert hashlib.sha256(open(CJ, 'rb').read()).hexdigest() == SHA
C = json.load(open(CJ))['constants']
RUN = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'   # production run record (pinned in manifest_v38); env = run_v4c.sh
LEV = '0.00025'

# ---------------------------------------------------------------- the EIC fields: (lean name, constants_v4 key or None, kind, special)
rows = []   # dict(name, key, kind, file, jkey, raw, lit, dir, doc)
def lit_of(v):
    s = repr(float(v))
    if 'e' in s or 'E' in s:
        mant, ex = s.lower().split('e'); s = f"{mant}e{int(ex)}"
    return s
def add(name, key, kind, doc):
    e = C[key]
    rows.append(dict(name=name, key=key, kind=kind, file=e['source'], jkey=e['key'], raw=e['raw'], lit=lit_of(e['value']),
                     dir=e['dir'], doc=doc, value=e['value']))
def add_input(name, raw, kind, file, jkey, doc):
    rows.append(dict(name=name, key=None, kind=kind, file=file, jkey=jkey, raw=raw, lit=repr(raw), dir='exact', doc=doc, value=raw))
S = [  # scalar constants (name, key, kind, doc)
 ('MU1', 'MU1', 'c', 'level-0 Gårding lower bound μ₁ ≥ MU1 on [10.25, 60]'),
 ('MU2', 'MU2', 'c', 'level-2 Gårding lower bound μ₂ ≥ MU2 on [10.25, 60]'),
 ('E1', 'E1', 'c', 'sup |e₁| on [10.25, 60]'), ('E0', 'E0', 'c', 'sup |e₀| on [10.25, 60]'),
 ('PSI1', 'PSI1', 'c', 'sup ψ′ on [10.25, 60]'), ('two_PSI1', 'two_PSI1', 'a', '2·PSI1 (outward)'),
 ('PSI2', 'PSI2', 'c', "sup |ψ′² − ψ″| on [10.25, 60]"),
 ('KAP_IR', 'KAP_IR', 'c', "sup (|ζ′| + ψ′ζ) on IR"), ('KAP_Z1', 'KAP_Z1', 'c', "sup ψ′ on Z1 (= sup(|ζ′| + ψ′ζ))"),
 ('KAP', 'KAP', 'c', "sup (|ζ′| + ψ′ζ) on [10.25, 60]"),
 ('RWR', 'RWR', 'c', "sup (W/ρ)^{1/2} on IR"), ('KWIR', 'KWIR', 'c', "1/W(16.25)"),
 ('AF', 'AF', 'c', 'A_z ≤ a_f ρ on IR'), ('BF', 'BF', 'c', 'B_z ≤ b_f ρ on IR'),
 ('CF0', 'CF0', 'c', 'sup_IR |4ζ′|(W/ρ)^{1/2}'), ('CF1', 'CF1', 'c', 'sup_IR |6ζ″|(W/ρ)^{1/2}'),
 ('CF2', 'CF2', 'c', 'sup_IR |4ζ‴ + 2k²ζ′|(W/ρ)^{1/2}'), ('CF3', 'CF3', 'c', 'sup_IR |ζ⁗ + k²ζ″ + (7km+q/4)ζ′|(W/ρ)^{1/2}'),
 ('k4_1', 'k4_1', 'c', 'sup_IR 4|ζ′|(W/ρ)^{1/2}'), ('k4_2', 'k4_2', 'c', 'sup_IR 6|ζ″|(W/ρ)^{1/2}'),
 ('k4_3', 'k4_3', 'c', 'sup_IR 4|ζ‴|(W/ρ)^{1/2}'), ('k4_4', 'k4_4', 'c', 'sup_IR |ζ⁗|(W/ρ)^{1/2}'),
 ('k3_1', 'k3_1', 'c', 'sup_IR 3|ζ′|(W/ρ)^{1/2}'), ('k3_2', 'k3_2', 'c', 'sup_IR 3|ζ″|(W/ρ)^{1/2}'),
 ('k3_3', 'k3_3', 'c', 'sup_IR |ζ‴|(W/ρ)^{1/2}'), ('Z2i', 'Z2i', 'c', 'sup_IR |ζ″|'),
 ('T0', 'T0', 'c', 'transport T₈ level 0'), ('T2', 'T2', 'c', 'transport T₈ level 2'),
 ('TC0', 'TC0', 'c', 'T₉ on IR, level 0'), ('TC2', 'TC2', 'c', 'T₉ on IR, level 2'), ('Q2B', 'Q2B', 'c', "sup |(q″, (cos θ)″)|"),
 ('NAB', 'NAB', 'c', "‖ζ(A₁(u₀)′, B₁(u₀)′)‖_W/|α|"), ('NP3', 'NP3', 'c', "‖ζψ̂₃′‖_W"), ('NH2', 'NH2', 'c', "‖ζĥ₂′‖_W"),
 ('NP12', 'NP12', 'c', "‖ζ(ψ₁′, ψ₂′)‖_W"), ('C0P', 'C0P', 'c', "‖ζc₀′‖_W"), ('C0Hb', 'C0Hb', 'c', "Hardy integral of c₀′ on [34.25, 57]"),
 ('FNW0', 'FNW0', 'c', '‖Φ_F‖_W, α-coefficient'), ('FNW1', 'FNW1', 'c', '‖Φ_F‖_W, α²'), ('FNW2', 'FNW2', 'c', '‖Φ_F‖_W, |α|³'),
 ('FNWd0', 'FNWd0', 'c', "‖ζΦ_F′‖_W, α"), ('FNWd1', 'FNWd1', 'c', "‖ζΦ_F′‖_W, α²"), ('FNWd2', 'FNWd2', 'c', "‖ζΦ_F′‖_W, |α|³"),
 ('FN0', 'FN0', 'c', '‖χΦ_F‖_ρ, α'), ('FN1', 'FN1', 'c', '‖χΦ_F‖_ρ, α²'), ('C3', 'C3', 'c', '‖χΦ_F‖_ρ, |α|³'),
 ('CAB0', 'CAB0', 'lemma', 'modulation (a,b): lead'), ('CAB0_dlead', 'CAB0_dlead', 'lemma', 'modulation (a,b): dlead'),
 ('MAB', 'MAB', 'lemma', 'modulation (a,b): |α| A'), ('QAB', 'QAB', 'lemma', 'modulation (a,b): Q'), ('PHIAB', 'PHIAB', 'lemma', 'modulation (a,b): Fn'),
 ('BETA0', 'BETA0', 'lemma', 'modulation β: lead'), ('BETA0_dlead', 'BETA0_dlead', 'lemma', 'modulation β: dlead'),
 ('BETA1', 'BETA1', 'lemma', 'modulation β: |α| A'), ('QB', 'QB', 'lemma', 'modulation β: Q'), ('BETAF', 'BETAF', 'lemma', 'modulation β: Fn'),
] + [(f'SF_{c}_{r}', f'SF_{c}_{r}', 'lemma', f'U-3 strip form, {c}, {r}') for c in ('ab', 'beta') for r in ('0', 'al', '1', '2', '3')] + [
 ('PHI34', 'PHI34', 'c', 'Φ(34.25) (coupling bnb)'), ('PHI34_c4', 'PHI34_c4', 'c', 'Φ(34.25) (C4 upper sum)'),
 ('KW', 'KW', 'sob', '1/W on [16.25, 34.25] (K_W_region[30,34.25])'), ('PSI1W', 'PSI1W', 'sob', 'sup ψ′ on [10.25, 60] (Sobolev)'),
 ('C1W', 'C1W', 'sob', '½ sup(ψ′² − ψ″)₊ (W-interpolation)'), ('c1', 'c1', 'sob', '½ sup(φ′² − φ″)₊ on [0, 34.25] (ρ-interpolation)'),
 ('PHX', 'PHX', 'sob', 'sup φ′ on [0, 34.25]'), ('K12', 'K12', 'sob', '1/ρ on [0, 12]'),
 ('KREG01', 'KREG[0,1]', 'sob', '1/ρ on [0,1]'), ('KREG12', 'KREG[1,2]', 'sob', '1/ρ on [1,2]'), ('KREG24', 'KREG[2,4]', 'sob', '1/ρ on [2,4]'),
 ('KREG48', 'KREG[4,8]', 'sob', '1/ρ on [4,8]'), ('KREG812', 'KREG[8,12]', 'sob', '1/ρ on [8,12]'),
]
for n, k, kd, d in S: add(n, k, kd, d)
TKEYS_IR = ['c', 'c_a', 'c_b'] + [f'{d}{s}' for d in ('d010', 'd100', 'd200', 'd110', 'd300') for s in ('', '_a', '_b')] + ['A0', 'A1', 'B0', 'B1', 'EA0', 'EA1', 'DQ0', 'DQ1', 'kU']
TKEYS_F = [k for k in TKEYS_IR if k not in ('A0', 'B0', 'EA1')]   # RC1 E-2: kU kept (ZA_kU, ZB_kU)
for z, keys in (('IR', TKEYS_IR), ('ZA', TKEYS_F), ('ZB', TKEYS_F)):
    for t in keys: add(f'{z}_{t}', f'TQ[{LEV}][{z}][{t}]', 'c', f'zone {z}, {t}')
for h in ('hA0', 'HA0', 'hB0', 'HB0', 'hEA1', 'HEA1'): add(h, f'HD[{LEV}][{h}]', 'c', f'Hardy integral {h} on Z1')
add('QUF', f'QUF[{LEV}]', 'derived', '1/(1 − kU_IR) (Q_u, C_u factor on IR)')
add_input('S0V', 0.0153, 'input', RUN, 'args/env/S0V', '(B-e) sup|w′| on [34.25, 60], from Lemma S(A) (I2)')
add_input('S1V', 0.6, 'input', RUN, 'args/env/S1V', '(B-e) sup y|w″| on [34.25, 60], from Lemma S(A) (I2)')
add_input('FLUX0', 1.64e-20, 'input', RUN, 'args/env/FLUX0', "(I3′) FLUX0, flux lemma v2")
add_input('FLUX2', 8.0e-20, 'input', RUN, 'args/env/FLUX2', "(I3′) FLUX2, flux lemma v2")
R = {r['name']: r for r in rows}
# -------- safe-side check in exact rationals
for r in rows:
    L, raw = Fraction(r['lit']), Fraction(r['raw'])
    if r['dir'] == 'up': assert L >= raw, r
    elif r['dir'] == 'down': assert L <= raw, r
    else: assert L == Fraction(repr(r["raw"])), r   # exact: decimal input (env string)
    assert float(r['lit']) == float(r['value']), r
def q(s):
    s = str(s).replace('/-', '/%2D').replace('-/', '%2D/')   # a Lean docstring may not contain the comment brackets
    return f'"{s}"' if ' ' in s else s
def tag(n):
    r = R[n]; return f"@cert file={q(r['file'])} key={q(r['jkey'])} raw={r['raw']!r} lit={r['lit']} dir={r['dir']} kind={r['kind']}"

# ================================================================ Const.lean
hdr = lambda title, body: f"""import CWFlow.Hairclip.EIS.Defs

/-!
# WP-21-S: {title}

GENERATED by `writeup/lean_wp/RC1_FIX/tools/gen_eis_rc1.py` (RC1 fix revision of `WP21S/tools/gen_eis.py`) from
`s1spec/step3nl_v4c/v4cert/out/constants_v4.json` (sha256 `{SHA[:16]}…`, pinned in
`step4/p2/out_v38/FINAL_manifest_v38.json`). Do not edit by hand; rerun the generator.
{body}
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp

"""
L = [hdr('the constants of the `E_I` block (`EIC`, `eiC`)', """
`EIC` is the record of every constant the `E_I` lemma (`ei_lemma_v4c_v44.tex`, Table `EI:tab:const`) and its
interfaces use, at the `α`-level `2.5·10⁻⁴`. `eiC` holds the verifier's values: for each entry the `value` of
`constants_v4.json` (the raw certified number rounded outward by one ulp, `dir`), written as the shortest decimal that
reads back to that double (so on the safe side of `raw`; checked in exact rationals by the generator). The inputs
`S0V, S1V, FLUX0, FLUX2` are the production environment of `step3nl_v4c/verifier/run_v4c.sh`.
The meaning of each entry is a field of `NumEI` (`NumW.lean`, `NumT.lean`), not of this file.""")]
tabs = [r for r in rows if r['name'].startswith(('IR_', 'ZA_', 'ZB_')) or r['name'] in ('hA0', 'HA0', 'hB0', 'HB0', 'hEA1', 'HEA1', 'QUF')]
scal = [r for r in rows if r not in tabs]
def fld(r): return f"  /-- {r['doc']}\n    {tag(r['name'])} -/\n  {r['name']} : ℝ"
for fname, sname, rs, what in (('ConstS.lean', 'EICs', scal, 'scalar constants, modulation-lemma constants, Sobolev constants, inputs'),
                               ('ConstT.lean', 'EICt', tabs, 'the stage-C2 zone tables (`TQ[0.00025][zone][key]`), the Hardy integrals (`HD`), `QUF`')):
    LL = [hdr(f'the constants of the `E_I` block, part `{sname}` ({what})', """
Every entry carries its `@cert` tag (tag grammar: `PLAN_CORE_v2.md` AT-core; a slash followed by a minus sign in a key is written `/%2D`, since Lean reads it as a comment opener).
Literals: `Const.lean` (`eiC`). Meanings: `NumW.lean`, `NumT.lean` (kind `c`, `sob`), `Hyp.lean` (`ModBounds`: kind
`lemma`; `BeBox`, `I3p`: kind `input`; `EIArith`: kinds `a`, `derived`).""")]
    LL.append(f"/-- The constants of the `E_I` block, part `{sname}`. -/\nstructure {sname} where")
    LL += [fld(r) for r in rs]
    LL.append("\nend CWFlow.Hairclip.EIS\n")
    open(os.path.join(REPO, fname), 'w').write("\n".join(LL))
L.append("/-- **The constants of the `E_I` block** (fields with tags: `ConstS.lean`, `ConstT.lean`). -/\nstructure EIC extends EICs, EICt")
L.append("\n/-- **The verifier's values** (`fin13v4c`, `constants_v4.json` `value`, `α`-level `2.5·10⁻⁴`). -/\ndef eiC : EIC where")
for r in rows: L.append(f"  {r['name']} := {r['lit']}  -- {r['key'] or r['jkey']} {r['dir']}")
L.append("\nend CWFlow.Hairclip.EIS\n")
open(os.path.join(REPO, 'Const.lean'), 'w').write("\n".join(L).replace("import CWFlow.Hairclip.EIS.Defs", "import CWFlow.Hairclip.EIS.ConstS\nimport CWFlow.Hairclip.EIS.ConstT"))

# ================================================================ Num fields
IR, ZA, ZB, G, Z1, OR = 'Icc xIR0 xIR1', 'Icc xIR1 34.25', 'Icc 34.25 xOR1', 'Icc xIR0 xOR1', 'Icc xIR1 xOR0', 'Icc xOR0 xOR1'
def F(name, stmt, tags, doc):
    t = "\n  ".join(tags)
    return f"  /-- {doc}\n  {t} -/\n  {name} : {stmt}"
W = []   # NumW: weight, cutoff, Garding, transport, Sobolev  (structure NumEIW (S) (C))
W.append(F('MU1', f'∀ x ∈ {G}, C.MU1 ≤ mu1Hair S x', [tag('MU1')], "`μ₁ ≥ MU1` (`ei:129`; K6 `mu1Hair`). V-1 (R_K6 §5): certified on `[10.25 + δ, 60]`, `δ ≤ 9.4e-10`, pending the sliver stage."))
W.append(F('MU2', f'∀ x ∈ {G}, C.MU2 ≤ mu2Hair S x', [tag('MU2')], "`μ₂ ≥ MU2` (`ei:129` level 2; `int_garding.py` `mu2 = forms(a2, c1t, c0t)`). V-1 note as MU1."))
W.append(F('E1', f'∀ x ∈ {G}, |e1Hair S x| ≤ C.E1', [tag('E1')], "`|e₁| ≤ E1` (`int_garding.py` `e1`). V-1 note as MU1."))
W.append(F('E0', f'∀ x ∈ {G}, |e0Hair2 S x| ≤ C.E0', [tag('E0')], "`|e₀| ≤ E0` (`int_garding.py` `e0 = D²(a₀)`). V-1 note as MU1."))
W.append(F('PSI1', f'∀ x ∈ {G}, dpsi x ≤ C.PSI1', [tag('PSI1')], "`ψ′ ≤ PSI1` (`c1_cut_sups.py:79`, `sup ψ′`; `ψ′ ≥ 0` is K6 `dpsi_nonneg`)."))
W.append(F('PSI2', f'∀ x ∈ {G}, |dpsi x ^ 2 - psiP2 x| ≤ C.PSI2', [tag('PSI2')], "`|ψ′² − ψ″| ≤ PSI2` (`c1_cut_sups.py:81`)."))
W.append(F('KAP_IR', f'∀ x ∈ {IR}, |zj 1 x| + dpsi x * zeta x ≤ C.KAP_IR', [tag('KAP_IR')], "`κ_IR` (`c1_cut_sups.py:86`), so `‖ζv′ + (ζ′ − ψ′ζ)v‖_{W,IR} ≤ V₁ + κ_IR V₀`."))
W.append(F('KAP_Z1', f'∀ x ∈ {Z1}, |zj 1 x| + dpsi x * zeta x ≤ C.KAP_Z1', [tag('KAP_Z1')], "`κ_{Z1}` (`c1_cut_sups.py:87` certifies `sup ψ′` on Z1, where `ζ = 1`, `ζ′ = 0`)."))
W.append(F('KAP', f'∀ x ∈ {G}, |zj 1 x| + dpsi x * zeta x ≤ C.KAP', [tag('KAP')], "`κ = max(κ_IR, κ_{Z1}, κ_OR)` (`c1_cut_sups.py:89`)."))
W.append(F('RWR', f'∀ x ∈ {IR}, sqWR x ≤ C.RWR', [tag('RWR')], "`r_{Wρ} = sup_IR (W/ρ)^{1/2}` (`c1_cut_sups.py:82`)."))
W.append(F('KWIR', f'(wW xIR1)⁻¹ ≤ C.KWIR', [tag('KWIR')], "`K_{W,IR} = 1/W(16.25)` (`c1_cut_sups.py:83`, exact `(1 + 16.25²)²`)."))
W.append(F('AF', f'∀ x ∈ {IR}, AzHair S x ≤ C.AF * rho x', [tag('AF')], "`A_z ≤ a_f ρ` on IR (K6 `T2IR.AF`)."))
W.append(F('BF', f'∀ x ∈ {IR}, BzHair x ≤ C.BF * rho x', [tag('BF')], "`B_z ≤ b_f ρ` on IR (K6 `T2IR.BF`)."))
for j, n in ((3, 'CF0'), (2, 'CF1'), (1, 'CF2'), (0, 'CF3')):
    W.append(F(n, f'∀ x ∈ {IR}, |commCoef S {j} x| * sqWR x ≤ C.{n}', [tag(n)], f"`c_{j}` = `{n}` (`run_coup.py:76`, `coef_{j}` of `coup_common.py:84`)."))
for j, b in ((1, 4), (2, 6), (3, 4), (4, 1)):
    W.append(F(f'k4_{j}', f'∀ x ∈ {IR}, {b} * |zj {j} x| * sqWR x ≤ C.k4_{j}', [tag(f'k4_{j}')], f"`k_{{4{j}}}` (`c1_cut_sups.py:99`, binomial {b})."))
for j, b in ((1, 3), (2, 3), (3, 1)):
    W.append(F(f'k3_{j}', f'∀ x ∈ {IR}, {b} * |zj {j} x| * sqWR x ≤ C.k3_{j}', [tag(f'k3_{j}')], f"`k_{{3{j}}}` (`c1_cut_sups.py:100`, binomial {b})."))
W.append(F('Z2i', f'∀ x ∈ {IR}, |zj 2 x| ≤ C.Z2i', [tag('Z2i')], "`Z_{2i} = sup_IR |ζ″|` (`c1_cut_sups.py:93`)."))
W.append(F('T0', f'∀ x ∈ {G}, Real.sqrt ((dpsi x * S.q x / 2 + (1 + S.k x * S.p x) / 2 - 1) ^ 2 + (dpsi x / 2 + |S.k x| / 2) ^ 2) ≤ C.T0',
           [tag('T0')], "`T₀` (`c1_cut_sups.py:104–108`, level 0: `(ψ′q/2 + q′/2 − 1, ψ′/2 + |k|/2)`, `q′ = 1 + kp`)."))
W.append(F('T2', f'∀ x ∈ {G}, Real.sqrt ((dpsi x * S.q x / 2 + 5 * (1 + S.k x * S.p x) / 2 - 1) ^ 2 + (dpsi x / 2 + 5 * |S.k x| / 2) ^ 2) ≤ C.T2',
           [tag('T2')], "`T₂` (`c1_cut_sups.py:104–108`, level 2: `(ψ′q/2 + 5q′/2 − 1, ψ′/2 + 5|k|/2)`)."))
W.append(F('TC0', f'∀ x ∈ {IR}, Real.sqrt (S.q x ^ 2 + 1) * zeta x * |zj 1 x| * (wW x / rho x) ≤ C.TC0', [tag('TC0')], "`T_{C0}` (`c1_cut_sups.py:111`)."))
W.append(F('TC2', f'∀ x ∈ {IR}, Real.sqrt (S.q x ^ 2 + 1) * |zj 1 x| * sqWR x ≤ C.TC2', [tag('TC2')], "`T_{C2}` (`c1_cut_sups.py:112`)."))
W.append(F('Q2B', f'∀ x ∈ {G}, Real.sqrt ((S.m x * S.p x - S.k x ^ 2 * S.q x) ^ 2 + (-(S.m x * GraphOp.sinTh S x) - S.k x ^ 2 * GraphOp.cosTh S x) ^ 2) ≤ C.Q2B',
           [tag('Q2B')], "`Q_{2B} = sup |(q″, (cos θ)″)|`, `q″ = mp − k²q`, `(cos θ)″ = −m sin θ − k² cos θ` (`c1_cut_sups.py:114–116`)."))
W.append(F('PHI34', f'PhiH 34.25 ≤ C.PHI34', [tag('PHI34')], "`Φ(34.25) ≤ PHI34` (`run_coup.py:51`)."))
W.append(F('PHI34_c4', f'PhiH 34.25 ≤ C.PHI34_c4', [tag('PHI34_c4')], "`Φ(34.25) ≤ PHI34_c4` (`c4_hardy.py`; the verifier uses `min(PHI34, PHI34_c4)`)."))
W.append(F('KW', f'∀ x ∈ {ZA}, (wW x)⁻¹ ≤ C.KW', [tag('KW')], "`K_W`: `1/W ≤ KW` on `[16.25, 34.25]` (`sob_constants_P2.json` `K_W_region[30,34.25] = e^{ψ(34.25)}`; `1/W` increasing)."))
W.append(F('PSI1W', f'∀ x ∈ {G}, dpsi x ≤ C.PSI1W', [tag('PSI1W')], "`Ψ_{1W} = sup ψ′` on `[10.25, 60]` (`SOB_NOTES.md` (I2_W))."))
W.append(F('C1W', f'∀ x ∈ {G}, dpsi x ^ 2 - psiP2 x ≤ 2 * C.C1W', [tag('C1W')], "`c_{1W} = ½ sup(ψ′² − ψ″)₊` (`SOB_NOTES.md` (I1_W); certified on `[6, 60]`)."))
W.append(F('c1', f'∀ x ∈ Icc 0 34.25, dphi x ^ 2 - dphi2 x ≤ 2 * C.c1', [tag('c1')], "`c₁ = ½ sup(φ′² − φ″)₊` on `[0, 34.25]` (`SOB_NOTES.md` (I1))."))
W.append(F('PHX', f'∀ x ∈ Icc 0 34.25, dphi x ≤ C.PHX', [tag('PHX')], "`Φ₁(X) = sup φ′ = φ′(34.25)` (`SOB_NOTES.md` (I2))."))
W.append(F('K12', f'∀ x ∈ Icc 0 12, (rho x)⁻¹ ≤ C.K12', [tag('K12')], "`K_{12} = e^{φ(12)}` (`SOB_NOTES.md` (I4))."))
for n, a, b in (('KREG01', 0, 1), ('KREG12', 1, 2), ('KREG24', 2, 4), ('KREG48', 4, 8), ('KREG812', 8, 12)):
    W.append(F(n, f'∀ x ∈ Icc {a} {b}, (rho x)⁻¹ ≤ C.{n}', [tag(n)], f"`K_ρ[{a},{b}] = e^{{φ({b})}}` (`SOB_NOTES.md` (I2))."))

T = []   # NumT: zone tables, Hardy, modulation norms, forcing  (structure NumEIT (S) (D) (B) (C))
FN = dict(c='cC', d010='d010C', d100='d100C', d200='d200C', d110='d110C', d300='d300C')
def expr(t):
    if t in FN: return f'|atB S D {FN[t]} α x ω0 ω1|', False
    if t.endswith('_a') and t[:-2] in FN: return f'|atBa S D {FN[t[:-2]]} α x ω0 ω1|', False
    if t.endswith('_b') and t[:-2] in FN: return f'|atBb S D {FN[t[:-2]]} α x ω0 ω1|', False
    return dict(A0=('|atB S D A0C α x ω0 ω1|', False), A1=('|atB S D A1C α x ω0 ω1|', False), B0=('|atB0 S D α x ω0 ω1|', True),
                B1=('|atB1 S D α x ω0 ω1|', True), kU=('atKU S D α x ω0', False), DQ0=('atDQ0 S D α x ω0', False),
                DQ1=('atDQ1 S D α x ω0 ω1', False), EA0=('atEA0 S D α x ω0', False), EA1=('atEA1 S D α x ω0 ω1', False))[t]
ZN = dict(IR=(IR, 'BoxIR α ω0 ω1', '[10.25,16.25], box 1e-3'), ZA=(ZA, 'BoxF x α ω0 ω1', '[16.25,34.25]'), ZB=(ZB, 'BoxF x α ω0 ω1', '[34.25,60]'))
for z, keys in (('IR', TKEYS_IR), ('ZA', TKEYS_F), ('ZB', TKEYS_F)):
    dom, box, dd = ZN[z]
    for t in keys:
        e, nb = expr(t)
        nB = 'x ∉ B → ' if nb else ''
        v1 = ' V-1 note (R_K6 §5) applies on IR.' if z == 'IR' else ''
        if t == 'kU' and z != 'IR':
            v1 = (' RC1 E-2: gives `1 − ku₀ ≠ 0` (`ω₀ = 0`) and `|ku| < 1` for `u = u₀ + w` in the box (`KUBox`, derived in'
                  ' `KUDerive.lean`). V-1 extended (RC1 §2.4) applies at ' + ('16.25 and 26.' if z == 'ZA' else '34.25.'))
        T.append(F(f'{z}_{t}', f'∀ x ∈ {dom}, {nB}∀ α ω0 ω1 : ℝ, {box} → {e} ≤ C.{z}_{t}', [tag(f'{z}_{t}')],
                   f"Stage C2 table, zone {z} = {dd}, `{t}` (`c2_t3d.py`, sup of |·| over zone × box).{v1}"))
for f_, h, H, e, nb in (('A0', 'hA0', 'HA0', '|atB S D A0C α x ω0 ω1|', False), ('B0', 'hB0', 'HB0', '|atB0 S D α x ω0 ω1|', True),
                        ('EA1', 'hEA1', 'HEA1', 'atEA1 S D α x ω0 ω1', False)):
    nB = 'x ∉ B → ' if nb else ''
    st = (f'∃ f : ℝ → ℝ, (∀ x ∈ {Z1}, {nB}∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → {e} ≤ f x) ∧\n'
          f'      IntervalIntegrable (fun x => wW x * f x ^ 2) volume xIR1 xOR0 ∧\n'
          f'      IntervalIntegrable (fun x => wW x * f x ^ 2 * PhiH x) volume xIR1 xOR0 ∧\n'
          f'      (∫ x in xIR1..xOR0, wW x * f x ^ 2) ≤ C.{h} ^ 2 ∧ (∫ x in xIR1..xOR0, wW x * f x ^ 2 * PhiH x) ≤ C.{H} ^ 2')
    T.append(F(f'hd_{f_}', st, [tag(h), tag(H)], f"Hardy pair `h_{{{f_}}}, H_{{{f_}}}` on Z1 (`c4_hardy.py:3–5`): `f` = the per-box sup of `{f_}` (`c2_t3d_boxes.json`)."))
T.append(F('C0Hb', f'Real.sqrt (∫ x in (34.25 : ℝ)..xOR0, wW x * c0x\' S x ^ 2 * (PhiH x - PhiH 34.25)) ≤ C.C0Hb', [tag('C0Hb')], "`C_{0Hb}` (`c4_hardy.py:46–58`)."))
T.append(F('C0P', f'Real.sqrt (∫ x in xIR0..xOR1, wW x * (zeta x * c0x\' S x) ^ 2) ≤ C.C0P', [tag('C0P')], "`C_{0P} = ‖ζc₀′‖_W` (`c3_modx.py:35`)."))
T.append(F('NP3', f'Real.sqrt (∫ x in xIR0..xOR1, wW x * (zeta x * deriv D.psi3 x) ^ 2) ≤ C.NP3', [tag('NP3')], "`N_{P3} = ‖ζψ̂₃′‖_W` (`c3_modx.py`)."))
T.append(F('NH2', f'Real.sqrt (∫ x in xIR0..xOR1, wW x * (zeta x * deriv D.h2 x) ^ 2) ≤ C.NH2', [tag('NH2')], "`N_{H2} = ‖ζĥ₂′‖_W` (`c3_modx.py`)."))
T.append(F('NP12', 'Real.sqrt ((∫ x in xIR0..xOR1, wW x * (zeta x * deriv S.p x) ^ 2)\n      + (∫ x in xIR0..xOR1, wW x * (zeta x * deriv (psi2 S) x) ^ 2)) ≤ C.NP12',
           [tag('NP12')], "`N_{P12} = ‖ζ(ψ₁′, ψ₂′)‖_W`, `ψ₁ = p`, `ψ₂ = ⟪1, ν⟫` (`c3_modx.py:33`)."))
T.append(F('NAB', 'm∀ α : ℝ, |α| ≤ 1e-3 → Real.sqrt ((∫ x in xIR0..xOR1, wW x * (zeta x *\n        deriv (fun y => GraphOp.A1 (S.k y) (S.q y) (u0 D α y) (deriv (u0 D α) y)) x) ^ 2)\n      + (∫ x in xIR0..xOR1, wW x * (zeta x *\n        deriv (fun y => GraphOp.B1 (S.k y) (GraphOp.cosTh S y) (u0 D α y) (deriv (u0 D α) y)) x) ^ 2)) ≤ C.NAB * |α|'[1:],
           [tag('NAB')], "`N_{AB}`: `‖ζ(A₁(u₀)′, B₁(u₀)′)‖_W ≤ N_{AB}|α|` for `|α| ≤ 10⁻³` (`c3_modx.py:4, 31–32`)."))
T.append(F('FN', f'∀ α : ℝ, |α| ≤ 2.5e-4 → Real.sqrt (normRhoSq S (fun x => S.chi x * PhiF S D α x))\n      ≤ C.FN0 * |α| + C.FN1 * α ^ 2 + C.C3 * |α| ^ 3', [tag('FN0'), tag('FN1'), tag('C3')],
           "`F_n(α)`: `‖χΦ_F‖_ρ ≤ FN0|α| + FN1α² + C3|α|³` (`ei:85`; composite: S2 `r_half` of `ψ̃₃`, `h̃₂` residuals, S3 cubic remainder; identity `Φ_F = αR_ψ + α²R_h + (N₀(u₀) − α²Q₂(ψ̃₃))` [hand])."))
T.append(F('FNW', f'∀ α : ℝ, |α| ≤ 2.5e-4 → Real.sqrt (∫ x in xIR0..xOR1, wW x * PhiF S D α x ^ 2)\n      ≤ C.FNW0 * |α| + C.FNW1 * α ^ 2 + C.FNW2 * |α| ^ 3', [tag('FNW0'), tag('FNW1'), tag('FNW2')],
           "`F_{nW}(α)`: `‖Φ_F‖_{W,[10.25,60]}` (`ei:136`, level 0 after (I10); `int_constants_v3.json` `R=60`; composite as FN)."))
T.append(F('FNWd', f'∀ α : ℝ, |α| ≤ 2.5e-4 → Real.sqrt (∫ x in xIR0..xOR1, wW x * (zeta x * deriv (PhiF S D α) x) ^ 2)\n      ≤ C.FNWd0 * |α| + C.FNWd1 * α ^ 2 + C.FNWd2 * |α| ^ 3',
           [tag('FNWd0'), tag('FNWd1'), tag('FNWd2')], "`F^{(2)}_{nW}(α)`: `‖ζΦ_F′‖_W` (`ei:136`, level 2; composite as FN)."))

def write(fname, title, body, sname, params, fields, doc):
    out = [hdr(title, body), f"/-- {doc} -/\nstructure {sname} {params} : Prop where"] + fields + ["\nend CWFlow.Hairclip.EIS\n"]
    s = "\n".join(out).replace("import CWFlow.Hairclip.EIS.Defs", "import CWFlow.Hairclip.EIS.Const")
    open(os.path.join(REPO, fname), 'w').write(s)
write('NumW.lean', '`Num.EI`, part W (weight, cutoff, Gårding, transport, Sobolev)', """
Fields of the numerical interface of the `E_I` lemma that are statements about the profile `S` and the explicit
weight and cutoff only. One field, one inequality, one certificate (PLAN §4). Tag grammar
`@cert file= key= raw= lit= dir= kind=` (`PLAN_CORE_v2.md` AT-core); `lit` is the literal of `eiC`; `kind`:
`c` pointwise certificate, `a` closed arithmetic, `sob` Sobolev-type pointwise constant, `lemma` modulation lemma,
`input` bootstrap input, `derived` arithmetic of other entries. Field names are the `constants_v4.json` names.""",
      'NumEIW', '(S : Shrinker) (C : EIC)', W, '**`Num.EI`, part W.**')
write('NumT.lean', '`Num.EI`, part T (zone tables, Hardy integrals, modulation norms, forcing)', """
Fields that also involve the slow-manifold data `D` (through `u₀ = αψ̂₃ + α²ĥ₂`) and the breakpoint set `B` of the
piecewise-`C⁵` functions `ψ̂₃, ĥ₂` (`B₀`, `B₁` use `u₀^{(5)}`). Same conventions as `NumW.lean`.""",
      'NumEIT', '(S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC)', T, '**`Num.EI`, part T.**')

# ---------------- records
with open(os.path.join(LOGS, 'fields.tsv'), 'w') as f:
    f.write('lean_field\tconstants_v4_key\tkind\tfile\tkey\traw\tlit\tdir\tdoc\n')
    for r in rows: f.write(f"{r['name']}\t{r['key']}\t{r['kind']}\t{r['file']}\t{r['jkey']}\t{r['raw']!r}\t{r['lit']}\t{r['dir']}\t{r['doc']}\n")
print(len(rows), 'EIC fields;', len(W), 'NumEIW fields;', len(T), 'NumEIT fields; safe-side check in exact rationals: PASS')
