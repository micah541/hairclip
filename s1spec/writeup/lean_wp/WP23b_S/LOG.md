# WP23b_S: statement layer of (D1) level 2 (unit S of DESIGN_L2) — log

Start 2026-11-27 23:50 PT. Records here; new Lean files only in `Hairclip/SAD1/`. Compile only via `lean_bridge/tools/lq.sh <file> 4000`
(through `tools/compile.sh`, which also runs import_closure, int_lint, int_plus_lint, a token scan and logs sha256 at start/end).
Nothing existing was edited. No lake build, no commit. Step 3 and (D1) are not closed by this.

Inputs: design `WP23b_DESIGN/DESIGN_L2.md` §1, §4; export `s1spec/step3nl_v4c_d1export_L2/out/d1_export_L2.json` (sha256 752798be…,
67 fields, not pinned), tree `out/d1_tree_L2_v4.json`; level-1 mirror `D1_L1/` (Asm1Stmt, PW1Spec, gen_q1.py), `NUMD1/` (gen_numd1.py);
chain `fix13_v37chain/t2_A/rigor/` (read-only: weights_t2.py, weights_exact.classify_x via arlib, assembly_rep.py, outer_L2.py, ramp_rep.py).

## Files (all new, `CWFlow/Hairclip/SAD1/`)

| file | how | content |
|---|---|---|
| `NumD1L2Basis.lean` | generated (`tools/gen_numd1L2.py`) | bases `BR, BR3, BO, BOE, BO3` (all keys of the level-2 comps), `auxE1`, `auxTh2`; log 2 symbolic |
| `NumD1L2Comps.lean` | generated | 66 coefficient lists verbatim (comps_sha256 in docstrings, re-checked) |
| `NumD1L2.lean` | generated | predicates `RampTab2, RampQ2, RampYoung2, RampPlain2, OuterT2b, OuterT3b, OuterEnv`, `Yz2`; structures `NumFabL2`(24) `NumRamp2`(25) `NumRampAux2`(3) `NumZone2`(1) `NumOuter2`(13) `NumForc2`(1), `NumD1L2`; 67 @cert tags |
| `NumD1L2Link.lean` | hand | bases = level-0/1 bases on common keys; quotient identities (`BR = t³BR3`, `BO = t(1−t)⁴BOE`, `BO = (1−t)³BO3`); `rampTab2/Q2/Young2_link` (→ `htab` of `ConvRampStatementT`), `rampPlain2_link`, `outerEnv_link` (`|w| ≤ K e`), `prof_major2` |
| `DivAlg2.lean` | generated (`tools/gen_divalg2.py` = WP23a_L generator with `j = 2` filter, inputs `divAlg_L012.lean.txt`, `divform_L012.json`) | `T_2_i, CZ_2_i, Phi_2_i, DPhi_2_i`, `divAlg_2_i`, `idAlg_2_i`, `hasDerivAt_Phi_2_i`, `divForm_2_i` (proved, `ring`/`fun_prop`) — needed because `PW2` is stated in `CZ_2_i` |
| `PW2Q.lean` | generated (`tools/gen_q2.py`, mirror of D1_L1 gen_q1.py) | `baseQ2` (41 terms), `cutQ2` (36), `bQ2, cQ2, Qs2`; sympy check `Σ CZ_2_i = εΞ baseQ2 + εω cutQ2` exact |
| `PW2W.lean` | generated (`tools/gen_pw2w.py`) | level-2 class weights `W2X, W3X, WsX` (X = C, S, O) as rational combinations of `PW0.FaX k, FbX k` (k ≤ 3), from `classify_x` with the symbolic A-table; = chain arb weights to ≤ 2e-14 rel |
| `Asm2Stmt.lean` | hand | `Gh22`, `gp2_arith` (proved), `coup2_eq` (proved), `xterm2`, **`PW2`**, **`Src2`**, **`src2`** (+ weights `Fq20..Fy24`, `Ktop`, `Ky24`, `W33`, `footw2`, `Kphi`, `rampC3`), specs **`LevelBound2Spec`**, **`Forcing2Spec`** |
| `Asm2Main.lean` | hand | **`d1_level2`**, **`SA_level_atT_2_of`**, **`SA_level_atT_2_of_PW2`** (proved; reduction of `SA_level_atT SAlit 2`) |
| `PW2Spec.lean` | hand | `W2f, W3f, Wsf`, the six halves `halfY2, halfY3, halfU` (+ constants), specs **`SumSpec2, BaseSpec2, L4Spec2, S33Spec, CutRampSpec2, PhiSpec, CutOutSpec2`**, `Kcls` |

## The reduction (proved, Asm2Main.lean)

`SA_level_atT_2_of_PW2 : LevelBound2Spec → Forcing2Spec → NumD1 → NumD1L2 → (∀ SAHypT, Src2 B τ' (src2 B)) →
 (∀ SAHypT, PW2 B τ' N2 (src2 B)) → SA_level_atT SAlit 2`. Proof = Asm1Main pattern: `level bound + gp2_arith + PW2` by linarith,
then `SA_level_atT_of_D1`. Arithmetic: `gp2 ≤ (1/4 − ā − ā/14) − 3ā/14 − ā/14 − 28⁻⁴Ĝ22`, room 1.18e-10 abs (0.99 pad), `norm_num`.
Who proves what (DESIGN_L2 §4): unit A: `LevelBound2Spec`, `Forcing2Spec`, `Src2 (src2 B)` (with D2's `PhiSpec`); unit M: `PW2 (src2 B)`
from B (`SumSpec2`, `BaseSpec2` ×regions), C1 (`L4Spec2`), C2 (`S33Spec`), D1 (`CutRampSpec2`), D3 (`CutOutSpec2`).

## Design choices (for the statement review)

1. `PW2` LHS = inflow `c̄∫ω rem₁ z₂²` + `Σ_i ∫CZ_{2,i}` + `xterm2`; RHS = `28⁻⁴Ĝ22 E₂ + (ā/14)E₂ − r₂a_cX₂ + 𝔰 + coup₂ + oh₂`.
   The transport in `LevelBound2Spec` takes only `|1−2j|ā/14 = 3ā/14`; the chain's fourth `ā/14` (`(|1−2j|+1)b̄/14`, `SA:121, 206`
   "the cross term by AM–GM") is handed to `PW2` explicitly as `(ā/14)E₂`, and the cross term itself is on the LHS (`xterm2`,
   majorised with `|b| ≤ ā`, `|cθ| ≤ 1`, `c_ss = −b cθ e^{−s}`). See finding F-1.
2. `src2` = the chain's level-2 parts exactly (`assembly_rep.py:140–213`, TOP_MODE[2] = 'IBP'): inflow, q₀..q₂ (with the Ĝ/Y_C
   extras), top Young (δ 0.3236) + top2, (2,2) data, (2,3) data (CS form `rampCS2`), (2,4) Young (δ 0.0019, the route the chain
   selects), cubic `Kphi ∫εω|z₂|³`, foot `footw₂∫εω z₂²`. `Kphi·Φ.d` = sum of the tree's Φ-handled class costs + S33 part, rel 6.6e-14
   (FC-E). All Lean weights use the export literals verbatim (FC-D).
3. Specs carry derived constants as parameters (as PW1Spec): `BaseSpec2 (ylo yhi YC0..YC3 U W2 W3 Ws)`, `L4Spec2 (LY2 LY3 LU fw of)`,
   `S33Spec (LS2 LS3 LSU fw of)`, `PhiSpec (PhiD PhiC PhiS)`, `CutOutSpec2 (k0 k1 k2 dl)`. Fixed: the class weights (PW2W), the
   piecewise `W2f, W3f` (core < ln 60 ≤ seg < ln 350 ≤ O, as `PW1.W1f`), `Wsf` (adds the `[50,60]` C¹ rise of `weights_t2.py:243–245`),
   the halves, `Kcls`, the Young δ's, the ramp and outer forms. `fw` of L4 and S33 must sum to ≤ `footw2`; the two `of` and
   `CutOutSpec2`'s `k2` feed `kap22` (unit M checks).
4. `CutRampSpec2` bounds all of `∫_ramp cQ2`, incl. the jet classes (2,2,2)/(2,2,3) as `Kcls∫εω|z₂|³` (so D1 and D2 do not split cQ2);
   `PhiSpec` is the Lemma Φ source bound of `τ ↦ ∫_ramp εω|z₂|³` (consumed in Src2). `CutOutSpec2` is stated in final diagonal form
   (`k_i ∫_O z_i²` + reserve `δ a_O ∫_O Θz₄²`); the Lemma P(i) point term at 350 is inside D3's proof (sign, risk 3).
5. NumD1L2 statements: F1 orders 4–6 as `|iteratedDeriv k coefA p|`, `|iteratedDeriv k coefB p|` on the four boxes; ramp/outer as the
   NumD1 predicates on the level-2 bases; plain sups (`sup_w`, `sup_dw`) as `RampPlain2` (per εω); envelope constants as `OuterEnv`
   (`DoE = Do/(t(1−t)⁴)`, `outerEnv_link` gives `|w| ≤ K e`); `Yz2` has the level-2 `Bf, Cf` columns; HS, e1, e²/θ*, θQ, θ″ as written
   in the export functions; Feps2_2 as levels 0/1. Cert tags: export's with `file=s1spec/...` (numerics_table resolves it first).

## The six outer-foot base halves on side b of [250, 350] (hand derivation; reviewer to check)

Setting (level 2, `n = 4`, `κ = 5`): piece `P₂ = [250, 700]`, weight `φ₂ = χ₂Θ`, `χ₂ = sin²(π/2·S(t))`, `t = ln(y/250)/ln(7/5)`
(`χ₂ = 1` on O), `q := |χ₂′|/√χ₂ ≤ π S′(t)/ln(7/5) = 2|θ′|` (Lean `qB = 2|PW1.thd|`). The outer cutoff `η_o² = (1 − S(t_o))²`,
`t_o = ln(y/350)/ln 2`, lives on O = [350, 700]; its part of `Θ′` is `εω(η_o²)′`, `h_f² := (εω(η_o²)′)²/Θ = 4εωη_o′²`,
`h_s² := εω((η_o²)″ − 5(η_o²)′)²/η_o²` (`weights_t2.py:161–171`; fields HF, HS). Lemma L(iii): one constant per product per piece,
fixed at the reference region O; the region data (here SEGMENT on side b: `W2S, W3S, WsS`, `M₁ = sup|z₁| = 61/100`) enter as
multipliers. Sup bound on the piece (FTC from `y = 250`, where `φ₂ = 0`, with `|z₁| ≤ M₁(s)` pointwise):
`X₂ := sup_{P₂} √φ₂|z₂| ≤ ‖M₁(3√χ₂ z₃ + (κ√χ₂ + q)z₂)‖_Θ + Z₁‖h_f z₂‖`, `Z₁ = 1166/1000 ≥ M₁` on P₂ (`weights_t2.py:107, 190–191`).

(H1), (H2) L⁴ groups `r = 2, 3`. The foot of the localised L⁴ identity is `∫εω(η_o²)′ W_r z₁ z₂ z_r`, `|·| ≤ Z₁‖h_f z₂‖‖W_r z_r‖_{φ₂}`;
AM-GM with `μ_r` (fixed at O): `≤ Z₁/2(μ_r‖W_r z_r‖²_{φ₂} + ‖h_f z₂‖²/μ_r)`. Base half on side b: `Z₁/2·μ_r·χ₂·W_{r,S}²` added to the
`Θz_r²` coefficient (`r = 2` → z₂², `r = 3` → z₃²); data half `Z₁HF/(2μ_r)` → `of·N̄₂²`. (If the Cauchy–Schwarz is taken over the
support of `h_f` only — O — the half on [250, 350] is not needed; adding it is a valid majorant either way. DESIGN_L2 §1 / R_L1 F-2
take the `φ₂`-norm over P₂.)

(H3) S33 `g`-product. The S33 identity on P₂, `∫Θχ w|z₂|z₃² ≤ ½X_χ(‖(κ√χ+q)w z₃‖ + ‖√χ w z₄‖)` (`weights_t2.py` header (c), `:112–124`),
with the `h_f` part of `X₂`: `½Z₁‖h_f z₂‖‖g z₃‖_Θ`, `g = (κ√χ₂ + q)w`; AM-GM with `μ_g`: base half `Z₁/4·μ_g·((κ√χ₂ + q)·WsS)²` → z₃².

(H4) S33 `z₄`-product `½Z₁‖h_f z₂‖‖√χ₂ w z₄‖` by Young with `δ_F = (1/100)a_O/w_O²`: usage `δ_F·χ₂·WsS²` (units Θz₄²), data
`(Z₁/2)²HF/(4δ_F)`. On O this is the `FOOT_RES = 1/100` reserve (`δ_F w_O² = a_O/100`); on [250, 350] there is no reserve: the usage
goes to the zone budget (export: ≤ 0.00195 a_s, `zones.chi_250_350_seg_halves.z4_half_over_amin`).

(H5), (H6) S33 `h_s` products. The S33 outer foot `(1/6)∫|(εω(η_o²)′)′|w|z₂|³ ≤ (w_O/6)‖h_s z₂‖·X₂` (`w = w_O`: `h_s` lives on O),
with `X₂`'s first part `‖M₁(3√χ₂z₃ + (κ√χ₂ + q)z₂)‖`: write `M₁ = Z₁·(M₁/Z₁)`; products `c₃‖(M₁/Z₁)√χ₂ z₃‖‖h_s z₂‖`,
`c₃ = (w_O/6)·3·Z₁`, and `c₂‖(M₁/Z₁)(√χ₂ + q/κ)z₂‖‖h_s z₂‖`, `c₂ = (w_O/6)·κ·Z₁`; AM-GM with `μ₃, μ₂` (fixed at O):
base halves (H5) `c₃/2·μ₃·χ₂·(M₁/Z₁)²` → z₃², (H6) `c₂/2·μ₂·(√χ₂ + q/κ)²·(M₁/Z₁)²` → z₂²; data halves `c_kHS/(2μ_k)`; the
`h_f` part of `X₂` gives the pure datum `(w_O/6)Z₁√(HS·HF)`.

Regression: at `χ₂ = 1, q = 0` with O data these are the chain's O additions (`weights_t2.py:194–203`; DESIGN_L2 §1: < 1e-40).
Lean (`PW2Spec.halfY2, halfY3, halfU`) vs the export's `l2tree.halves()` (`X2:308–316`) at 4 sample `(χ, q)`: (H1)–(H4) identical;
(H5), (H6) Lean uses the AM-GM form `c_k μ_k/2` (μ the exported rational), the export `(YC_O[k] + 1)/2` (`μ_k = ratpt((YC_O[k]+1)/c_k)`):
Lean ≤ export, rel ≤ 1.7e-13 (FC-F). So the F3 field (certified with the export form) majorises the Lean halves.

## Findings

- **F-1 (candidate gap, level 2 only, small but outside the pad):** the `c_ss` cross term of the level-2 energy identity
  (`SA:206`: `−[j=2]2∫ωη_A²c_ss z₁z₂`) is bounded in the text "by AM–GM" with the loss counted as the `+1` of `(|1−2j|+1)b̄/14`. AM-GM
  `2|c_ss||z₁z₂| ≤ (b̄/14)(z₂² + z₁²)` covers the `z₂²` half only; the `z₁²` half, `(ā/14)E^A_1 = 1.5289e-8·E^A_1`, appears in no chain
  constant: it would have to sit in `coup₂ = G21·28⁻⁴E₁`, i.e. `G21` would need `+0.009397` (rel 7.9e-5 ≫ the 1e-9 pad;
  `G21 = 118.552128707`). `PW2` states the cross term exactly (LHS `xterm2`, RHS `(ā/14)E₂`); with `SAlit` as is, `PW2` is probably
  **not provable** unless the `z₁` half is absorbed elsewhere (I found no other slack: `gp2` room 1.2e-10, retained `r₂` room 1e-6 a_c on
  `X₂`, which cannot control `E₁`). Decision for review/Micah: e.g. raise `G21` (and rerun the (A) chain), or another bound of
  `∫Ξe^{−s}|z₁z₂|`.
- **F-2 (design, level 2, S33 on the segment route):** the S33 identity differentiates its weight (`g = (κ√χ + q)w + √χ w′`, `S33p`,
  `weights_t2.py:113`), which is why the chain puts a C¹ rise on [50, 60]. On P₂ the segment route (DESIGN_L2 §1, the F3 field) uses
  `w = WsS = 8.00` on side b of [250, 350] and `w = WsO = 14.81` on O: a jump at 350 inside P₂ (`χ₂ = 1` there), i.e. an IBP point term
  `−Δw·√φ₂ z₂z₃(350)` of indefinite sign, not in the chain (whose O route had `w_O` on all of P₂). `S33Spec` as stated (weight `Wsf`,
  jump at 350) is the bound the assembly needs and is not affected as a statement, but its proof with the F3 field as exported is in
  doubt: with `w_O` on side b, (H3) alone rises by 4323 (sup over t, float probe `tools/probe_h3.py`) against the F3 room 2866 (5170.28 vs
  Ỹ_O 8036.31); a C¹ rise `WsS → WsO` on [250, 350] adds the `√χ w′` term to `g` and was not evaluated. Recommend: decide the side-b S33
  weight in the review, then a certified recheck of the [250, 350] zone (and re-export of F3) before fork C2 starts. L⁴ groups are not
  affected (their localisation does not differentiate `W`, as at level 1).
- **F-3 (minor, records):** the export's cert tags read `file=step3nl_v4c_d1export_L2/...` (no `s1spec/`); numerics_table resolves it via
  its fallback. The Lean tags use `file=s1spec/...` (`gen_numd1L2.py` rewrites the prefix only). The export stage and this unit's
  generators are unpinned (all 67 rows `N`).
- **F-4 (note):** `xterm2` and the `(ā/14)E₂` hand-over make `PW2` slightly weaker than "chain-faithful" (the chain silently counted
  the cross term); the transport in `LevelBound2Spec` needs `|k| = 3`, while `Cut.transport_le` assumes `|k| ≤ 1` — unit A must restate it
  (the bound itself only needs `ā + 4ā/14 ≤ 1/4`).

## Checks

- Generators: `gen_numd1L2.py` (export sha asserted, 67 comps_sha256 re-checked, basis = chain lambdified at 9 points rel < 1e-40 for 23
  basis functions + 2 aux), `gen_divalg2.py` (sympy: T = CZ + DΦ, DΦ = D(Φ), T definition; 3 blocks), `gen_q2.py` (exact split),
  `gen_pw2w.py` (weights vs chain arb). **Second runs byte-identical** (sha256 -c, logs `*_run2/3.log`).
- `tools/fc_l2.py` (`out/fc_l2.json`, `logs/fc_l2_run1.log`): **239 checks, 0 fail** — FC-A lists/sha (67+66), FC-B literal + tag per field,
  FC-C shape sanity (Lean field function parsed back, 2001 points: max ≤ lit and ≥ 0.9 raw for every field with a function), FC-D
  literals vs export/tree, FC-E `Kphi`, FC-F halves.
- `numerics_table.py --strict --lean-dir SAD1` (`logs/numtab_1.log`): 148 rows, **148 OK, 0 FAIL, 0 UNREADABLE** (67 new, all unpinned).
- Lints (per file in `compile.sh`): int_lint 0, int_plus_lint 0, token scan 0 (no sorry/axiom/native_decide/implemented_by/maxHeartbeats/
  admit), import closure heavy=[] (≤ 2.95 GB), no bare `import Mathlib`.

## Compiles

First runs: NumD1L2Basis rc=0 (190 s incl. queue); NumD1L2Comps rc=0; NumD1L2 run 1 rc=1 (`rhoR` ambiguous → `NumD1.rhoR`;
dupNamespace warning → `set_option`), run 2 rc=0; DivAlg2 rc=0; PW2Q rc=0; PW2W run 1 rc=1 (`+/-` of an arb string opened a nested comment
in a docstring → generator prints floats), run 2 rc=0; Asm2Stmt rc=0; Asm2Main rc=0; PW2Spec rc=0; NumD1L2Link run 1 rc=1 (`simp only`
did not unfold the matcher bases → `show … ; unfold …; ring`), run 2 rc=0. Final pass: see below.

Final pass (`tools/pass.sh F`, `logs/final_pass.log`, dependency order, lq.sh 4000): **10/10 rc=0, 0 errors**; warnings only in PW2Q
(8 unused-variable warnings: `cutQ2` keeps the uniform jet signature, `a*_3` unused). All `#guard_msgs` axiom guards (Asm2Stmt 2, Asm2Main 3,
NumD1L2Link 4, DivAlg2 5) = [propext, Classical.choice, Quot.sound]. `#print`/`#check` outputs for the review: `logs/prints_{Asm2Stmt,
Asm2Main,PW2Spec,NumD1L2Link}.txt` (pp.parens). Snapshot `snap/*.lean` + `snap/SHA256SUMS`; records `SHA256SUMS`. No lean.exe left
running, no lock. No existing file edited; no lake build; no commit.

## Final report

1. Delivered (all compile rc=0, light, no sorry/axiom): NumD1L2Basis/Comps/NumD1L2 (generated from d1_export_L2.json 752798be, 67
   fields, regen byte-identical, numerics_table --strict 148 OK/0 FAIL), NumD1L2Link (links), DivAlg2 + PW2Q + PW2W (generated
   level-2 divergence forms, quadratic forms, class weights; needed by the statements), Asm2Stmt (PW2, Src2, src2, LevelBound2Spec,
   Forcing2Spec, gp2_arith, coup2_eq), PW2Spec (SumSpec2, BaseSpec2, L4Spec2, S33Spec, CutRampSpec2, PhiSpec, CutOutSpec2, the six
   halves), Asm2Main (**SA_level_atT_2_of_PW2 proved**: SA_level_atT SAlit 2 from the two A-specs + NumD1 + NumD1L2 + Src2(src2) + PW2(src2)).
2. Checks: fc_l2.py 239/0; halves Lean vs export ≤ 1.7e-13 rel (Lean ≤ export); Kphi·Φ = tree costs (6.6e-14).
3. Findings: **F-1** z₁² half of the c_ss cross term not in any chain constant ((ā/14)E₁; G21 would need +0.0094) → PW2 likely unprovable
   with SAlit as is; **F-2** S33 weight jumps at 350 on the segment route (IBP point term), F3 field's side-b S33 halves use w_S → recheck
   before fork C2 (w_O alone exceeds F3 room); F-3 cert-tag prefix; F-4 transport_le |k| ≤ 1 restatement for unit A.
4. Owed: Fable statement review (before forks); decisions on F-1, F-2; pinning of the export + generators.
