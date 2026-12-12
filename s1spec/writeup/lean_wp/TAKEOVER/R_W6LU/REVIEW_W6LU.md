# R_W6LU: adversarial read-only review of LU_M8B (PUReg, PULaunchGlue, PULaunchDispatch, PUQLinkR, B-2/B-4)

Reviewer: Claude Code (Opus), 2026-12-12. Read-only. No Lean compile, no git, and no edit to any file except this one.
Scratch reruns ran under `/tmp/claude-1000/s/232534144914/scratchpad/` (`python3 -I`, `nice 19`, peak RSS 18 MB).

Scope (repo `lean/CWFlow/Hairclip/LemmaU/`, all untracked). The sha256 of every file equals the LU_M8B/REPORT.md table:

| File | sha256 (prefix) |
|---|---|
| PUReg | 1734cdcd |
| PULaunchGlue | 283d98ab |
| PULaunchDispatch | fd7898c7 |
| PUQLinkR | df3c4881 |
| PUBase | 7fe6cadf |
| PUBaseDag | 562c2cd3 |
| PULaunch2 | 4ced888b |
| PUReg_pre (in records) | f929ebba |

`git status` shows no committed Lean file modified. PUSpec, QHLink and PUCubic are tracked and unchanged. The only
` M` entries are numerics_table.py and its test, which are the earlier pin-v40 edits.

## Verdict summary

| File | Verdict |
|---|---|
| PUReg | **OK** |
| PULaunchGlue | **OK** |
| PULaunchDispatch | **OK** (generator rerun byte-identical; one nit) |
| PUQLinkR | **OK WITH FIXES** (Q-1: the R-1 "discharge" is only an interface; ledger claim premature) |
| PUBase (B-2) | **OK** (records/build item O-1) |
| PUBaseDag (B-4) | **OK** (generator rerun byte-identical, LF) |

**Nothing is BLOCKING.** No statement is false, vacuous or weakened, and there is no circularity.

## 1. PUReg: only proofs changed

- I extracted every declaration header (up to `:=`) from `PUReg_pre.lean` and `PUReg.lean` and compared them, ignoring
  whitespace. Both files have the same 29 declarations. There are only two header differences, both in `private`
  helpers:
  - `inner_subset_SuppRgn` drops an unused implicit `{τ₁}`. It was never referenced, because the statement uses `B.τ₁`.
  - `supTop_eq_outLo_add` gains the missing binder `{B : BSData}`. Without it, the original would be an autoImplicit
    error under `autoImplicit=false`.

  All exported headers are identical: `continuousOn_integral_of_continuousOn`, `continuousOn_integral_moving`,
  `zU_joint_continuousOn`, `Zo_continuousOn`, `uReg_of_inputs`, `uReg_of_uInputs`, `outerTimeHyp_of_inputs`,
  `outerTimeHyp_of_uInputs` and `outerPtHyp_of_inputs`.
- The full textual diff (93 lines) contains only:
  - proof edits: subset-application arity, `Metric.isOpen_ball`, the `WU` continuity route via `Continuous.inv₀` +
    `fun_prop`, `Zo` shift via `integral_comp_add_right`, and `Continuous.max ∘ snd`;
  - 3 added axiom guards.
- **Conclusions are the committed spec types.**
  - `UReg B ρ τρ σ (PUE.edSide P B ρ cθ (oPU B) (phiPU B ρ))` (PUSpec.lean:182). The side is the same
    `edSide`/`oPU`/`phiPU` used by:
    - `PUE.energyId` (PUEnergyId:359–371);
    - M7 (`PUOuterTime`:352 requires `Sd.o = oPU B`, `PUOuterPt`:717);
    - M3 (`PUBridge.phiPU`).

    All 26 fields are filled, including `E_cont` at `τρ = τ₁` (`zU_joint_continuousOn` splits `τ₁ = σ` / `τ₁ < σ`).
  - `OuterTimeHyp B τρ σ` and `OuterPtHyp B ρ t` (PUOuterPt.lean:96) are filled field by field.
    - The `box` field: `uBox_zone3` gives 0.014306 = `bzP`, and `uBox_zone3_Z1R` gives 0.508289 = `z1P`
      (PUOuterDefs:50,53). Both are equal to the targets and closed by `norm_num` (the patched Spec values).
- **Premises and their producers.**

  | Premise | Producer |
  |---|---|
  | `lamPos/frame/modAB/smooth/rampNorms_input B σ` | `UInputs` conjuncts 5, 6, 7, 9, 13 (the `_of_uInputs` forms destructure them correctly) |
  | `SlopeOn B σ cθ` | `VEqZ.slopeOn_of_input` (from `slopeEq_input`, UInputs conjunct 10) |
  | `QLink QHair`, `QLinkOuter QoHair` | `NumUCanonO` |
  | `τ₁ ≤ τρ ≤ σ` | dispatcher (`τρ ∈ [τ₁, τ]`, `τ ≤ σ`) |
  | `0 < ρ` | `Launched.1` |
  | `Launched … t ρ` for OuterPtHyp | dispatcher persistence |

  No premise is contradictory (all are trajectory inputs of the Prop U antecedent), and `P : PUConsts` is free.
- Warnings only: `hF`, `hab` unused at PUReg.lean:429. This is cosmetic.

## 2. PULaunchGlue

- `launchSpec_of_launched_late` is a correct case analysis on `L2.launchTime_exists`. The present disjunct is refuted by
  `hlate`. It then rewrites `ρ = 56λ(τρ)` into `L2.launchSpec_late` (R_W5LU-reviewed), with `τρ ∈ [τ₁, σ]` from
  `τρ ≤ τ ≤ σ`.
- The conclusion uses the committed `LaunchSpec` (PUSpec:242).
- `launchTime_present` is the definition of `Launched` (Defs2Far:253) with the left disjunct.
- Premises: BS, UInputs, QLink, HairKEq (rfl at bsConsts) and the Launched antecedent, all from the U statements.

## 3. PULaunchDispatch

- **Generated-file check.** I ran `gen_dispatch.py` into scratch, and `cmp` reports the output IDENTICAL to the on-disk
  file. The file is LF and UTF-8.
- **Cells = Launch.launch_holds cuts.** The cuts are 56 | 60 | 64 | 70 | 76 | 84 | 92 | 100 | 110 | 120 | 130 | 140 |
  150 | 159 | 168.67 | 185 | 200 | 220 | 253.
  - 18 cells, contiguous and closed, exactly as in Launch.lean:352–410 (`gen_launch.py` order).
  - The dispatch uses the same `le_or_gt` chain, so ties go to the lower cell, as in `launch_holds`.
  - Range: from `56λ₁ ≤ ρ` (`hp`) to `ρ ≤ rChiλ₁ = 253λ₁` (`Launched.2.1`), so `ρ/λ₁ ∈ [56, 253]` with no gap.
- **Late centres.** The `¬(56λ₁ ≤ ρ)` branch always gives `U = uLit_late` (`launchSpec_of_launched_late`). The case
  `ρ = 56λ(τρ)` with `λ(τρ) = λ₁` lands in the present branch with `τρ = τ₁`, which is consistent. So every centre with
  `ρ < 56λ₁` goes through `uLit_late`, the `U` of `ConvU` and `PUArith.centreB_le_Bh_late` (R_W5LU PL-2 satisfied).
- **Present cells.** `uLit_c…` are the PUArithLit records (lines 698–1038), and these are the same names
  `centreB_le_Bh_all` uses. The per-cell bounds `launch_le_c…_j : launchPresent QHair.c2_c… QHair.c3_c… j ≤ literal`
  are existing kernel `norm_num` facts. No new number appears.
- The `obtain ⟨q2_0, …, q3_17⟩ := hQ.launch` order is the `LaunchLink` field order. This is type-checked: each `q` must
  have type `c2True a b ≤ QHair.c2_c…` for the matching `(a, b)`.
- **Nit D-1.** `h1`, `h2`, `h3` are conjuncts 1, 3 and 4 of `UInputs`, and `smooth_input B B.τ₁` follows from
  `smooth_input B σ` by `ContDiffOn.mono`. `launch_dispatch` takes them separately even though it already takes `hIn`. A
  short `launch_dispatch_U` wrapper would remove four redundant premises at M9. This is optional.
- The 18 `launchSpec_c…` lemmas have no individual guards. They are covered transitively by the guards on
  `launchSpec_presentCell` and `launch_dispatch`.

## 4. PUQLinkR

- **`qD_summable_holds` is sound.**
  - `WU σ = (e^{−4(σ+3/10)} + 1 + e^{4(σ−ℓ₁−3/10)})⁻¹ ≤ e^{−4(σ−ℓ₁−3/10)}`, by `inv_anti₀` since the denominator is at
    least `e^{4(σ−ℓ₁−3/10)}`.
  - `qDSeries i = WU(ln(350/56) + iℓ₁)` (QHDefs:189). It is bounded by `C·r^i`, with `r = e^{−4ℓ₁} < 1` (since
    `ℓ₁ = ln 1.5 > 0`) and `C = e^{−4(ln(350/56) − ℓ₁ − 3/10)}`.
  - The exponent identity is closed by `ring`. Nonnegativity comes from `WU_pos`.
  - No literal is involved, and the conclusion is exactly the `QLink.qD_summable` field type (QHLink:172).
- **Q-1 (OK WITH FIXES, records/interface).**
  - `qLink_hair_of hL h := h (R_ratio_of_L_max hL) qD_summable_holds`, where
    `h : R_ratio-type → Summable qDSeries → QLink QHair`. This is a correct but pass-through interface: any `h` can
    ignore its arguments (for example `fun _ _ => hQ`), so the theorem by itself discharges nothing.
  - The two conjuncts stop being certificate obligations only when both of these hold:
    - (a) the top-level certificate premise (HairclipMain `Certs` / the `NumU` given to `uCrude/uFine`) is a type
      **without** `R_ratio` and `qD_summable`;
    - (b) M9/HairclipMain instantiates `h` with the `QLink` anonymous constructor that places these two arguments in
      those fields.
  - Until then, the LU_M8B REPORT ledger line "mark QHLink:125/:172 as [L] discharged" is premature: `NumUCanonO` still
    contains the full `QLink`.
  - Fix:
    - add a structure `QLinkC Q` that has all `QLink` fields except `R_ratio`/`qD_summable` (or reuse a generator);
    - prove `QLinkC QHair → QLink QHair` (and `NumUCanonOC → NumUCanonO`) by the constructor;
    - use `QLinkC` in the final certificate premise;
    - update the ledger only then.

    This fits in about 40 lines plus a generated field list.
- `numUCanonO_of` is likewise correct, and it inherits Q-1.

## 5. B-2 / B-4

- **B-2.** `PUBase.lean` imports only `PUBaseGlob`, `PUBaseScal`, `PUBaseRate`, `PUEnergyId`, `PUGlue1` and `UBox`. It
  has zero `L2.` references. Done.
- **B-4.** I reran `gen_base_dag.py` (scratch copy, with `REPO` and `OUT_LEAN` redirected) on Linux, and `cmp` reports
  the output IDENTICAL to the on-disk `PUBaseDag.lean`: 1401 lines, LF, no `\r`. Done.
- **O-1 (build/records).** The per-file compile order leaves stale dependants. The `PUBaseDag.olean` (09:06:25) is
  newer than its importer `PUBaseScal.olean` (08:12:26) and than `PUBase.olean` (09:05:32), because log c7 compiled
  PUBase before c8 compiled PUBaseDag.
  - The content change was line endings only, so it is semantically harmless.
  - But the raw per-file oleans are again not one consistent build (R_W5LU B-1, still open).
  - The aggregator (All12, covering these files plus PUBase*, PUReg, PULaunch*, PUQLinkR, PURRatio) and one `lake build`
    are required before commit.

## 6. Forbidden tokens, axioms, circularity

- I grepped the 6 files plus PULaunch2 for `sorry`, `admit`, `axiom ` (outside `#print`), `native_decide`,
  `implemented_by`, `maxHeartbeats`, `maxRecDepth`, `set_option`, `opaque`, `unsafe`, `extern`, `decide`, `#exit` and
  `autoImplicit`. There are no hits.
- Guard counts are 6, 1, 2, 3, 3, 5 and 6 (PUReg, Glue, Dispatch, QLinkR, PUBase, PUBaseDag, PULaunch2). Every
  `depends on axioms` line is `[propext, Classical.choice, Quot.sound]`.
- Compile evidence (indirect): `LU_M8B/logs` `f_*` and `c3`, `c4`, `c6`–`c8`, `c11`, `c13` show rc=0. Every new olean is
  newer than its source. The only warnings are unused variables and the `push_neg` deprecation.
- **Circularity.** None of the four new files references `PropULevel`, `uCrude*`, `uFine*`, `propU_of_specs`,
  `improve_statement`, `ConvSpec`, `CubicSpec` or `InnerSpec`.
  - PUQLinkR reaches PUCubic only through `PURRatio`'s import, and it uses only `R_ratio_of_L_max`.
  - The UReg/OuterTime/OuterPt producers use only `[τ₁, σ]` trajectory inputs and certificate records, never a Prop U
    conclusion.
- No new numeric literal: the only decimals in the new files are 379.5 (supTop definition) and the box constants
  checked above. So no exact recheck was needed.

## Findings list

1. **Q-1** (PUQLinkR, OK WITH FIXES): the R-1 wrapper is pass-through. The conjuncts are discharged only once the final
   certificate premise omits them (`QLinkC`). Fix the ledger claim in LU_M8B/REPORT.md.
2. **O-1** (build): stale `PUBaseScal`/`PUBase` oleans relative to `PUBaseDag`. Needs the All12 aggregator plus one
   `lake build` before commit (R_W5LU B-1).
3. **D-1** (nit): `launch_dispatch` takes `h1`, `h2`, `h3`, `hsm(τ₁)` although all follow from `hIn`. Add an optional
   wrapper.
4. **R-1** (cosmetic): unused `hF`, `hab` at PUReg:429; `push_neg` deprecations in PULaunch2:49,312.
5. **Records**: REPORT says PULaunchDispatch has 317 lines; the generator emits 300 list entries, and the file is
   correct. R_W5LU B-3 (LU_M5 records) is still open.
