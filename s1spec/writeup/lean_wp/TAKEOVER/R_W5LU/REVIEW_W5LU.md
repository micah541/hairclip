# R_W5LU: adversarial read-only review of M5 (`PUBase*`), `PURRatio`, `PULaunch2`

Reviewer: Claude Code (Opus), 2026-12-12. Read-only. No Lean compile (another agent holds the compile lock), no git, and no
edit to any file except this one. Scratch reruns of the python tools ran in a private mirror under `/tmp/claude-1000/…`
(`python3 -I`, `nice 19`, peak RSS 15 MB).

Scope (repo `lean/CWFlow/Hairclip/LemmaU/`, all untracked): PUBaseRate, PUBaseNorm, PUBaseAlg, PUBasePt, PUBaseW33,
PUBaseGen, PUBaseWt, PUBaseGlob, PUBaseDag, PUBaseScal, PUBase, PURRatio, PULaunch2 (13 files, 6277 lines).

## Verdict summary

| File | Verdict |
|---|---|
| PUBase (`baseSpec_of_inputs`, unit M5) | **OK WITH FIXES** (records and build only) |
| PUBaseRate, PUBaseNorm, PUBasePt, PUBaseW33, PUBaseGen, PUBaseWt, PUBaseGlob, PUBaseScal | OK |
| PUBaseAlg (generated) | OK. The generator rerun is byte-identical. |
| PUBaseDag (generated) | OK WITH FIXES. It matches the generator except for line endings (CRLF). |
| PURRatio | OK WITH FIXES (wiring) |
| PULaunch2 | OK WITH FIXES (M8b is still partial: no dispatcher and no UReg) |

**Nothing is BLOCKING.** No statement is false, vacuous or weakened, and there is no circularity.

## (1) The final theorems prove the committed specs exactly

- `PUSpec.lean` sha `ccf039ba…` and `PUTerms.lean` sha `0a95878d…` match the hashes recorded in HK9/LU_PUS and reviewed in
  R_PUS/R_PUT. The new files contain no shadowing `def BaseSpec`, `LaunchSpec`, `puTerms` or `puLit` (grep).
- `baseSpec_of_inputs … : BaseSpec B ρ τρ σ (puTerms puLit B ρ cθ) j` (PUBase.lean:696) uses the committed
  `PU.BaseSpec` (PUSpec.lean:273) unchanged.
  - `baseSpec_of_inputs_P` gives the same result for any `P` with `0 ≤ footw 0`, `lit_footw_1 ≤ footw 1` and
    `lit_footw_2 ≤ footw 2`. That covers `puTermsU U` (PUFix) when `U.P` dominates the literals.
- `launchSpec_late … : LaunchSpec uLit_late B (56 * B.lam τρ) τρ` and `launchSpec_present … : LaunchSpec U B ρ B.τ₁` both
  use the committed `PU.LaunchSpec` (PUSpec.lean:242).
- `R_ratio_of_L_max : PwLe kLmax InnerDomU QHair.L_max → PwLe kRatio RatioDom QHair.R_ratio`. This is exactly the
  `QLink.R_ratio` conjunct type (QHLink.lean:126).
- Step 2 (`baseSpec_of_core`, PUBaseRate) checked by hand:
  - `retS j = (1−4ā)g − GhL j j·D28pL` holds by `rfl`.
  - `DU ≤ 1 + g/28⁴ = 1.5875595… ≤ D28pL = 1.58762`, recomputed independently.
  - The φ(28) factor of `D28phi28` is pure slack here, because φ already sits inside `fW` in both `dCoup` and `dDamp`.
  - Level 2 splits at ln 56 (χ = 1 on the inner ramp, so the bracket is `≤ dRs`). Beyond ln 56 it uses
    `R2_PU` with φ(28) ≥ 1.
  - Cross terms are bounded through `GhL j k` and `dCoup ≥ 0`.

  This matches LU:317.

## (2) Premises: listed, satisfiable, and who produces each

`baseSpec_of_inputs` has these premises:

| Premise | Producer |
|---|---|
| `hBS : Step3.BS … σ` | Antecedent of `uCrude_statement`/`uFine_statement` (Spec.lean:182) |
| `hIn : UInputs B K σ` | Same antecedent |
| `hQ : QLink QHair` | `NumUCanonO` (the `NumU` of `uCrudeHolds`) |
| `hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787` | `PUBridge.uBoxBh_of_hairKEq` (values = `Glue.hairK.Bh`, HairConsts.lean:56) |
| `hτρ : τ₁ ≤ τρ` and `hL : ∀ t ∈ Ioo τρ σ, Launched … t ρ` | `L2.launchTime_exists` from `Launched … τ ρ`, the antecedent of the U statements |

So M5 is discharged entirely from the hypotheses of the Prop U target statements. No internal hypothesis survives:
- `BGL.GlobHyp` is discharged by `globHyp_of_inputs`, through `uBox`, `uBox_zone3_Z1R` (Z1R 0.508289 ≤ 0.52) and
  `vsl_contDiffOn`;
- `BA.BasePtHyp` is discharged by `basePtHyp_of_inputs`;
- integrability comes from `qGen_XBase_integrable` and `rhsB_continuousOn`;
- `*_true_le_lit` comes from `QLink` and `PE.eval_mono`.

`UInputs` still contains `zoneIIIBox_input` and `rampNorms_input`. Their producers are open at the endgame level (D5A), but
for M5 they arrive as the statement's own antecedents, which is correct.

The only `QLink` conjuncts used are:
- in M5: `Fa_k_base`, `Fb_k_base` (k ≤ 8), `G1..3_Theta_phi`, `kap_Theta_phi`, `kap2_Theta_phi`;
- in PULaunch2: `CA_D`, `qD`, `qD_summable`, `Delta_in_0..2`.

All are `[C]` certificate rows reviewed in R_QH, except `qD_summable`, which is route `[L]` (see PL-3).

`launchSpec_late` has premises `hBS`, `hIn`, `hQ`, `hK : HairKEq K` and `τρ ∈ Icc τ₁ σ`, all from the U-statement
antecedents. `launchSpec_present` takes four `UInputs` conjuncts, a cell `ρ/λ₁ ∈ [a,b]`, `c2True ≤ c2`, `c3True ≤ c3`
and `launchPresent c2 c3 j ≤ U.c.launch j`; these come from the cell data of the M9 assembly.

## (3) Numeric literals

- **No numeric premise in any final theorem except `hBh`**, which equals `hairK` exactly. All other numbers are proved by
  `norm_num` in-kernel, or are `NumUHair`/`QHair` certificate fields (pinned in v40 `uexport`).
- New in-file constants are all kernel-proved consequences of `uBox` or exact closed forms:
  - 3/20, 52/100, 9/100 (base box);
  - 4/25, 267/500 (lows);
  - a_min = 160000/167281 = (409/400)⁻²;
  - η′ ≤ (15/8)/ln 2;
  - |χ′| ≤ chipO.
- Independent reruns:
  - `tools/pre_base.py` reruns: PASS, and `out/pre_base.json` is byte-identical. The tightest rooms are Ĝ₂₂ 1.951e-10,
    Ĝ₂₁ 3.08e-10, footw_out_2 1.13e-12 and W33 1.25e-12. Budgets are 83/50, 87/50 and 49/25 (reserve 1/25). There are
    60/60 route = DAG identities.
  - Cross-check of `lit_Ghat_*` against `/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json`: they are the `up`
    roundings of the arb balls (for example Ĝ₀₀ 51321.68880567772 → 5.13216889e4; Ĝ₁₁ 33960.03934848741 → 3.39600394e4).
- PURRatio, rechecked with mpmath (40 digits) and exact fractions:
  - 3.43119 · 0.6931471808 = 2.3783196753 ≤ 4 · 0.59458 = 2.37832 (room 3.2e-7);
  - e^0.59458 = 1.8122696319 ≤ 1.81227 (room 3.7e-7);
  - 1.81227⁴ = 10.786774631 ≤ 10.7868;
  - true exp(L_max ln 2) = 10.7867623550. The rooms are thin but valid, and they are kernel-checked anyway.
- PULaunch2: `T_qD` (certified as D(350)φ(350)·Σ W/w_min) is larger than the Lean need Σ W/w_min, because Dφ ≥ 1 (the Dφ
  factors cancel in Ψ_ρ/Ψ_ρ′). That direction is safe.

## (4) Forbidden tokens and axioms

- grep over all 13 files for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`,
  `maxRecDepth`, `opaque`, `unsafe`, `extern`, `decide` and `#exit` finds nothing.
- `set_option` uses: `pp.parens` (print only), `linter.unusedVariables false` (PUBaseAlg), and `hygiene false` on the
  `nn_tac` macro (PUBaseAlg:31; harmless, already noted in the LU_M5 log).
- Every `#guard_msgs` axiom line in the 13 files is `[propext, Classical.choice, Quot.sound]`. There are 43 guard blocks.
  The final theorems `baseCore_of_inputs`, `baseSpec_of_inputs_P`, `baseSpec_of_inputs`, `R_ratio_of_L_max`,
  `launchSpec_late`, `energy_late_le` and `launchSpec_present` are all guarded.
- Compile evidence (indirect, since I did not compile):
  - every `.olean` is newer than its source;
  - all direct dependencies have oleans older than their dependants, with the two exceptions in B-1;
  - the last error-bearing `hc_tools/out_*.txt` for each file predates the final source edit;
  - `hc_tools/last_run.log`: PUBase rc=0, 16:21Z.

## (5) Circularity

- None of the 13 files references `PropULevel`, `uCrude*`, `uFine*`, `ConvSpec`, `CubicSpec`, `InnerSpec`,
  `propU_of_specs` or `improve_statement`.
- M5 and launch (b) use only bootstrap assumptions on `[τ₁, σ]`:
  - `uBox` uses the 2B̂ box from BS;
  - `energy_late_le` uses `MemB3Ua` at τρ (the neighbours' 2B̂, the paper's B̂′ = 2B̂) and `saData_input`/Lemma dU.

  Prop U improves those bounds and does not assume them.
- Importers of the new files: `PUBase` imports PULaunch2; `PUReg` (new, out of scope) imports PULaunch2. Nothing committed
  imports them.

## Findings

### PUBase / M5 package

- **B-1 (build).** The `PUAJets` and `PUInner` oleans were rebuilt at 07:23/07:25 with unchanged sources, after the
  `PUBaseAlg` (23:50) and `PUBaseWt` (00:16) oleans were built. The per-file raw compiles are therefore not one
  consistent build. None of the 13 files is in any `All*.lean`. Fix: before commit, aggregate them (All12) and run
  `lake build` once.
- **B-2 (import).** `PUBase` imports `PULaunch2` but uses nothing from it (no `L2.*` reference; `rho_ge56_of_launched`
  comes from WJ). This couples finished M5 to the still-partial M8b. Drop the import, or confirm it on rebuild.
- **B-3 (records).** `LU_M5/REPORT.md` says "11 files". Its file descriptions are partly off: PUBaseGen is described as
  "cs_w etc.", but it holds `l4_bnd`, `s33_bnd` and `interp_bnd`. The report has no compile logs and no source hashes.
  Add a sha table and the per-file rc logs, as other units do.
- **B-4 (generated file).** The on-disk `PUBaseDag.lean` has CRLF line endings: the generator was run with Windows
  python. A rerun on Linux gives LF and is byte-identical after stripping `\r`. `PUBaseAlg.lean` and `base_items.json`
  rerun byte-identical outright. Normalise to LF (or record the convention) so hash checks don't flap. The repo has
  `autocrlf=false`.
- **B-5 (note, no action).** The A-jet and Γ bounds use the true sups (`FaT`/`FbT`/`GT`/`kapT`/`kap2T` = `supOn` over the
  QLink domains), and they are bounded by `le_csSup` with the QLink bounds. The junk value 0 cannot arise. This is the
  design the pre-check required (outer W33Out/footwOut identity). `w33_items` closes R_PUT F-1. R_PUT F-2 (integrability)
  is closed by `qGen_XBase_integrable` and `rhsB_continuousOn`.

### PURRatio

- **R-1 (wiring).** The theorem proves the conjunct type, but `QLink.R_ratio` is still a structure field. `PUCubic`
  (lines 77–78) still reads `hQ.R_ratio`, so the certificate obligation has not actually disappeared. To close R_W4LU
  F-1 for real, do one of:
  - (a) add a `QLink` constructor or wrapper whose R_ratio field is filled by `R_ratio_of_L_max hQ.L_max`;
  - (b) switch PUCubic to `R_ratio_of_L_max hQ.L_max`;
  - (c) mark the QHLink:125 route as discharged in the ledger and the `numerics_table` kind.

### PULaunch2 (M8b unit 1 done; unit 2 not)

- **PL-1 (completeness).** `launchSpec_late` is done (Lemma launch (b), late centres, `uLit_late`), and
  `launchSpec_present` is done (cell form). Two pieces are still missing:
  - a dispatcher for M9: from `Launched … τ ρ`, get `τρ` (`launchTime_exists`), choose the case (late gives
    `uLit_late`; present gives the cell `U` with a `ρ/λ₁ ∈ [a,b]` cover of `[56, 253]`), and output `LaunchSpec U B ρ τρ`
    plus `hL` for M5/M6;
  - the UReg producer (unit 2 per LU_M8B/LOG.md; `PUReg.lean` is out of scope and was written at 08:23).

  The file header does not say it is partial; add that.
- **PL-2.** Late centres use the single fixed cell `uLit_late`, and ConvU (line 1205) and PUArith (`centreB_le_Bh_late`)
  are on the same `U`. They are consistent. Confirm at M9 that every late centre is routed to `uLit_late`, including
  centres with ρ = 56λ(τρ) and ρ < 56λ₁. Present centres must use cell `U`s whose `launch` field dominates
  `launchPresent`.
- **PL-3.** `QLink.qD_summable` is route `[L]` (geometric W tail) but is still a premise. A short Lean proof
  (W ≤ e^{−4(σ−ℓ₁−a_W)}) would remove one non-certificate conjunct from `QLink`.
- **PL-4 (cosmetic).** `push_neg` deprecation warnings (lines 45, 308).
- **PL-5 (verified, no action).** Region II pieces use the clamped neighbour centre ρ′ = λe^{min(lo, T−ℓ₁)} ≤ 253λ₁
  (ℓ₁ = ln(379.5/253)), so every neighbour is genuinely launched (`launched_of_ge`). It uses w_min on s−c ∈ [0, ℓ₁] and
  W antitone on [ℓ₁/2, ∞).

## Suggested order

1. B-2: drop the unused import.
2. B-4: normalise PUBaseDag to LF.
3. B-1: aggregate and run one `lake build`.
4. B-3: update the records.
5. R-1: wire `R_ratio_of_L_max` into a QLink wrapper or PUCubic.
6. PL-1: write the dispatcher together with the UReg producer (M8b unit 2).
7. PL-3 (optional).
