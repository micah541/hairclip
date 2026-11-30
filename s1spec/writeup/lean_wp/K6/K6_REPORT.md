# K6 gate report (E_I level-0 T₁ + T₃ + T₂, and Lemma D level 0)

25 Nov 2026. Agent: Opus. Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`, new files only in
`CWFlow/Hairclip/K6/` (17 files), no commit, no edit of any existing file. Labels: [Lean] = kernel-checked here;
[cert] = a `NumK6` field with `@cert` tag; [hand]; [est].

**STATUS: GATE PASSED for the two items.** All 17 files compile (final clean recompile in dependency order, run F, 2026-11-25T07:09); 12 headline
theorems guarded by `#guard_msgs in #print axioms` = `[propext, Classical.choice, Quot.sound]`; no text/verifier mismatch;
about 1.5 agent-hours, 1,689 lines. The theorems are stated for every `v` of the U-1 class; the link from the Lean flow's
chart to that class is not part of K6 (section 5).

## 1. What is proved

Generic statements (`K6/EIStatement.lean`, `K6/LemmaDStatement.lean`, statement-first per PLAN R5) and their proofs:

| Theorem (file) | Text | Content |
|---|---|---|
| `t1_level0` (T1) | `ei_lemma_v4c_v44.tex:129` (i) level 0 | `⟨v, −v⁗+a₂v″+a₁v′+a₀v⟩_W ≤ −½V₂² − ∫Wμ v²`, `μ = mu1Form` = `forms(a2,a1,a0)` of `agent_int/v2/int_garding.py`, any weight `W=e^{−ψ}` (ψ′ ∈ C³), any `v` of the U-1 class (C³, `v⁗` off a finite set) with `v=v′=0` at the ends |
| `t1_level0_mu` (T1) | `ei:95` | with `μ ≥ MU` on `[a,b]`: `≤ −MU V₀² − ½V₂²` |
| `t3_level0` (T3) | `ei:131` (iii) level 0, (I1) | `⟨v,(cv‴)′⟩_W ≤ c̄V₂² + (C₁+2Ψ₁c̄)V₁V₂ + (Ψ₁C₁+Ψ₂c̄)V₀V₂` |
| `t2_identity` (T2) | `ei:130` (ii); `agent_coup/verify_identity.py` | `−⟨ζg,[L₁,ζ]g⟩_W = ∫(A_z g² + B_z g′²)` when `ζ′=ζ″=ζ‴=0` at the ends |
| `lemmaD` (LemmaD) | `lemmaU_v44.tex:173–190` | Lemma D, window form, any level `k` (D1 a.e., D2, D3 ⇒ `∫x ≤ C0 + C1 T`) |

Hair-clip instances (the real `W`, `ζ`, `S₁` data of WP-8, the certified numbers as `NumK6` fields):

| Theorem | Statement |
|---|---|
| `t1_hair` (HairT13) | `⟨v, L₁v⟩_W ≤ −0.1555226466184065·V₀² − ½V₂²` on `[10.25, 60]` (`L₁ = −∂⁴ − k²∂² − (7km+q/4)∂ + e₀`) |
| `t3_hair` (HairT13) | T₃ with `Ψ₁ = 1.3048713258470932`, `2Ψ₁ = 2.6097426516941864`, `Ψ₂ = 1.6954376780660845`, for any `C¹` coefficient with `|c| ≤ c̄`, `|c′| ≤ C₁` |
| `t3_state` (CLink) | T₃ for the state's `c = 1 − J⁻⁴` at `U = u₀ + w`: from (B-a)–(B-d) and `|w″| ≤ s_{g1}` derives `c ∈ C¹`, `c′ = c^a + c^b w″`, `c̄ = c^G = 0.0033654761100478945`, `C₁ = 6.164049716517186e-05 + 0.1651209793053568·s_{g1}` (stage-C2 tables) |
| `t2_IR_hair_le` (HairT2) | `−⟨ζg,[L₁,ζ]g⟩_{W,IR} ≤ 0.06955503763448807·∫_IR ρg² + 0.03935891543587019·∫_IR ρg′²` |
| `t2_IR_shape` (ShapeLink) | the same `≤ a_f W₁² + b_f B²` (WP-8 `shapeRhoSq`) when `g, g′ = w̃′, w̃″` on IR |
| `ei_level0_T123` (HairT13) | the sum `⟨v,L₁v⟩_W + ⟨v,(cv‴)′⟩_W + (−⟨v,[L₁,ζ]g⟩_{W,IR})` ≤ the `ei:95`/`ei:100` level-0 terms |
| `lemmaD_level0` (LemmaD) | Lemma D at `k=0` with `r₀ = 1249/1000`, `a_c = (1+0.11²)⁻²`: `∫_{τa}^{τa+T} X₀′ ≤ 1.1328e-6 + 1.5226e-9·T` |

All headline theorems: `#guard_msgs in #print axioms` = `[propext, Classical.choice, Quot.sound]`; token scan 0
(no `sorry/axiom/native_decide/implemented_by/maxHeartbeats/admit/unsafe`); lint `heavy=[]`, ≤ 2,874 MB each.

Note on "on Z₁": T₁ and T₃ are global identities on `[10.25, 60]` (the text's zone rule keeps `c = 1 − J⁻⁴` global,
`ei:131`, so no boundary term at 16.25 or 57); T₂ is supported on IR ∪ OR, its OR part is in `K₀^OR` (`ei:79`), so the
level-0 T₂ statement is the IR part. This is exactly the text's split.

## 2. Numerical constants

Fields (`K6/NumericsK6.lean`, `K6/NumericsK6C.lean`), every one a bound on an explicit Lean expression in `Shrinker`
data, the explicit `W`/`ζ` of WP-8 and `SlowData`, with `@cert` file/key/value (all decimals = the `dir`-rounded
`value` of `step3nl_v4c/v4cert/out/constants_v4.json`, sha256 590102ee…):

| Field | Expression | Value | Certificate |
|---|---|---|---|
| `Garding.MU1` | `μ₁(x)` (`mu1Hair`), `x ∈ [10.25,60]` | ≥ 0.1555226466184065 | `agent_int/v2/v2_T4_P2_0.25.json` |
| `WeightSups.PSI1/PSI2` | `ψ′ ≤ ·`, `|ψ′² − ψ″| ≤ ·` | 1.3048713258470932, 1.6954376780660845 | `v4cert/out/c1_cut_sups.json` |
| `T2IR.AF/BF` | `A_z ≤ a_f ρ`, `B_z ≤ b_f ρ` on IR | 0.06955503763448807, 0.03935891543587019 | `agent_coup/coupling_constants.json` |
| `CTables.IR/ZA/ZB` | `|c|, |c^a|, |c^b|` over zone × box | 9 values | `v4cert/out/c2_t3d.json` |
| `LemmaD0.*` | `Ê₀, D₀^src, F₀², γ′₀, coup₀, oh₀, D₀^s` | see file | `fix13_v37chain/t2_A/out/A_interface.json`, `t4_cert/out/U_cert_v36_pass2.json` |

Closed arithmetic by `norm_num` [Lean]: `two_PSI1_const`, `ac_const` (`a_c ≥ 0.976232249400863`), `oh0_const`,
`lemmaD0_constants` (`C0₀ ≤ 1.1328e-6`, `C1₀ ≤ 1.5226e-9`), and the zone maxima in `coef_bounds`.
`ψ′ ≥ 0` is proved (`dpsi_nonneg`), not assumed; `ψ′ ∈ C³` (`contDiff_dpsi`, via `S₇ ∈ C³`) is proved.

## 3. Text ↔ verifier check (mismatches)

**No text ↔ verifier mismatch found in the K6 items.** Checked: `ei:95,100,129–131` against `rhs_iv.py:144,158–159,365`
and `constants_v4.json` (MU1, AF, BF, PSI1, two_PSI1, PSI2, TQ[0.00025][*][c, c_a, c_b]); the T₁ form `μ₁` against
`int_garding.py` (`forms(a2,a1,a0)`, `a2=−k²`, `a1=−(7km+q/4)`, `a0=−8m²−(5/2)kp`); T₂ (`A_z`, `B_z`) against
`verify_identity.py` and `run_coup.py:56–66` (`a_f = sup pos(A_z/ρ)`); the C2 boxes against `c2_t3d.py:144–149`;
Lemma D against `lemmaU_v44.tex:173–197`, `lemmaS_A_v44.tex:317–323` and the chain JSONs (C0₀, C1₀ reproduce
`U` `supersolution.C0[0]`, `C1[0]`). Three flux identities re-derived and checked in sympy (`tools/flux_check.py`).

Remarks (not defects):
- R1. Lemma D: `lemmaS_A_v44.tex:320` writes `C0_k = (Ê_k + D^c_k)/(r_k a_c)`, `lemmaU_v44.tex:186` writes `D^src_k`; the
  certified `C0₀ = 1.13274…e-6` is the `D^src` form (`A_interface` `C0_rule`). Both are valid bounds (`D^c ≤ D^src`); the
  Lean theorem proves the `D^src` form, i.e. the number actually used.
- R2. `coup₀` and `κᵒ₀₂` are stored as denormals (`1e-323`, `1.5e-323`) instead of `0`; harmless, bounded by `10⁻²⁰` in
  Lean (`norm_num` cannot evaluate `15e-324`; a records nit for the chain scripts).
- R3. `μ₁` depends on `a₂` only through `A²`: the `a₂′, a₂″` terms of `forms()` cancel exactly (the Lean flux has no `a₂`).
- R4. `PSI1` is `sup ψ′`, not `sup|ψ′|` (`c1_cut_sups.py:81`); the text uses it as a bound of `|ψ′|`. Valid because
  `ψ′ ≥ 0` on `x ≥ 0`, now proved in Lean (`dpsi_nonneg`), not just asserted.
- R5. My own statement defect, found by the proof: the first `T1_level0_statement` read
  `−½ ∫ W v″² − ∫ …` without parentheses, which Lean parses as `−½ ∫ (W v″² − ∫ …)` (an `∫` body absorbs a following
  `−`). The proof failed, the statement was fixed (log 06:29). Every `∫ … ± …` in K6 statements is now parenthesised.
  This is a fidelity risk for every future statement file; a lint for it is cheap.

## 4. Hours, lines, scaling

Clock: start 05:59, all 17 files compiling 07:10, final clean recompile and records by about 07:30 (log). **About 1.5
agent-hours** wall-clock, of which roughly 0.4 h was waiting for the compile lock / free commit (other jobs on the
machine). Against the gate budget of 40 h: 0.04 ×.

Lines: **1,689** Lean lines in 17 new files (statements 206, numerics fields 140, generic proofs incl. Lemma D 397,
hair-clip instances and links 823, toolkit 126). About 1,100 lines/h, i.e. in the K5 regime (370–1,400 lines/h), not in the 150 lines/h planned
for the core.

Does inequality work scale like the identities? **For these items, yes, and for a structural reason:** every
integration by parts was written as one *flux identity* (`integral_eq_of_flux`: find `R` with `R′ = f − g` in sympy,
check `R′` in Lean by derivative combinators + one `ring`), and every inequality step after that is pointwise
(Young, `|κ| ≤ K`, one weighted Cauchy–Schwarz lemma). The inequality part cost no more than the identity part.
Friction was all mechanical (13 compile rounds): `∫` precedence, `+/-` opening nested comments in docstrings, Pi-valued
`HasDerivAt.mul` needing `Pi.mul_apply` before `ring`, `norm_num` on denormal decimals, ambiguous `integral_*` names.
No heartbeat problem; every file compiles in 15–25 s.

Caveat for extrapolation [est]: T₁/T₂/T₃ at level 0 are the cleanest terms of the E_I lemma. The bulk of WP-21 is T₅
(12-monomial `N_low′`, zone sups, the radial-degree bookkeeping), T₈–T₁₂ (modulation coefficients `AB`, `BT`), level 2,
and the derived sups (`s_Z`, `s_{g1}`, `S_{1z}` …, each a Sobolev lemma on a zone): many more fields and pointwise
algebra per term. I would now put WP-21 at 3–6k lines and 15–40 h [est], below the plan's 7.5–15k / 50–100 h, and keep
the K5 verdict's caution that the risk is in fidelity (fields, boxes, derived sups) rather than in proof engineering.

## 5. Not done / open

1. **Regularity link to the flow** (not attempted): that the chart's `v = ζw′` lies in `Jet4` on `[10.25, 60]`
   (U-1 class) needs `SlowData` with piecewise-`C⁵` `ψ̂₃, ĥ₂` (K5 limit 2) and U-1 itself (WP-19). All K6 theorems are
   stated for every `v` of the U-1 class, so this is a pure instantiation step.
2. In `t2_IR_shape`: `w̃′ = g`, `w̃″ = g′` on IR and integrability of `ρ(w̃^{(j)})²` on `[0, 32 − σ_tip]` are hypotheses
   (true since `χ = 1` near IR and `χ ∈ C³`; the `χ` smoothness lemma is not in the tree). `σ_tip ≤ 15.75` is a hypothesis
   (certified `σ_tip ≈ −2.249`).
3. In `t3_state`: `|w″| ≤ s_{g1}` on `[10.25, 60]` is a hypothesis; deriving `s_{g1}` from the verifier variables
   (`s_Z`, `S_{2r}` by weighted Sobolev, `ei:42`) belongs to WP-18/21.
4. Lemma D: (D1)–(D3) are hypotheses, as in the text; (D1) at `k = 0` is (A)'s level-0 inequality (WP-23), (D2) the
   window lemma. Only the integration step and the numbers are proved here.
5. `NumK6` fields are checked by hand against the JSONs (values, keys, rounding direction), not by a tool
   (`numerics_table.py` does not exist yet). `Garding.MU1`, `T2IR`, `CTables` are pointwise statements over an interval
   (and a box) of explicit expressions; they are what the scripts' branch-and-bound certify, but the Lean expression and
   the script's expression are matched by reading only (and, for `A_z`, `B_z`, `μ₁`, by the sympy identities).
6. Not reviewed by anyone else; raw per-file compiles only (no `lake build`); `#guard_msgs` axiom guards are in the
   files. No commit (task rule).

## 6. Records

Log `K6_LOG.md` (timestamps); compile logs `logs/raw_<File>_<run>.log` (lint line, token scan, sha256 at start and
end, Lean output, rc); sympy checks of the three flux identities `tools/flux_check.py`, G-jet closed forms
`tools/gjets.py`; snapshot `snap/` with `SHA256SUMS`.
