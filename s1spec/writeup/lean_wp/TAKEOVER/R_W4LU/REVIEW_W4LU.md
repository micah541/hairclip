# R_W4LU: adversarial read-only review of PUCubicCore / PUCubicTime / PUCubic / PUGlue1 (Dec 12 2026)

Reviewer: Opus, read-only. Nothing compiled and no Lean file edited. Check script: `check_w4lu.py`, with output in
`check_w4lu.out` (mpmath, 40 digits; the sampling rows are informational only).

Files reviewed. Each hash equals the one in its record (LU_CUBIC/REPORT.md, LU_GLUE1/REPORT.md):

| file | sha256 | verdict |
|---|---|---|
| LemmaU/PUCubicCore.lean | 87efdad0… | **OK** |
| LemmaU/PUCubicTime.lean | 46d97e98… | **OK** (N-1) |
| LemmaU/PUCubic.lean | 9c62eec3… | **OK WITH FIXES** (F-1 producer owed, N-2) |
| LemmaU/PUGlue1.lean | 73eeef56… | **OK** (N-3) |

No BLOCKING finding. No false or vacuous statement was found, and no junk-value device is used unsoundly.

## (1) Conclusions match the consumer types (token level)
- `cubicSpec_of … : CubicSpec U B ρ τρ σ` is the predicate `PUSpec.CubicSpec`, unchanged (PUSpec.lean:223–227). That is
  exactly the type of `hS` in `PUAssembly.propU_of_specs` (PUAssembly.lean:357). `U.P2`, `U.JF`, `U.JG` and `U.X3` are the
  `UData` definitions (PUForm.lean:230–239). The time conclusions of `time_s33`/`time_t223` are instantiated with the same
  expressions, and `hJG` is proved from the definition `JG := 2(X3 + Lmax² JF/4)`.
- `outerBox_of_inputs` concludes `∀ s ∈ Ioo (outLo B t) (supTop B t), ∃ I, IsOpen I ∧ s ∈ I ∧ ContDiffOn ℝ ∞ (Vsl B t) I ∧
  |Vsl| ≤ 3/20 ∧ |deriv Vsl| ≤ 52/100 ∧ |U1s| ≤ 9/100`. This is character-identical to the `hbox` binder of
  `OC.outerCoefPt_of_box` (PUOuterCoef.lean:175–177).
- `innerHyps_of_inputs … : InnerHyps B ρ τρ σ` is the exact type taken by `OC.innerSpec_puTerms` (PUInner.lean:236, 241).
  `innerPtHyp_of_inputs` builds every field of `InnerPtHyp` (PUInner.lean:29–37): h1, hl, hle, hρ56, hv, and box with
  `11/100, 52/100, 1/80, 11/100, 267/500`.

## (2) Premises, soundness, and the Cauchy–Schwarz-twice substitute
**Junk values.** Every integral in the four files is of a function that is continuous on a compact interval: Ξ is C^∞,
`z_k` is continuous from C³ of the slice, and `dRamp`/`dS33`/`dT223` are continuous by `UReg`. So the integrals are
genuine. Every `√` argument is proved ≥ 0 before use: `A, B₁, F ≥ 0` pointwise; `JF ≥ 0` from `0 ≤ ∫A ≤ JF`; `JG ≥ 0` from
`2X3 + L²JF/2 ≤ JG`; `X3 ≥ ∫C ≥ 0`; `P2 ≥ 0` from `R ≥ 0`, `D28pL ≥ 1`, `Ek ≥ 0` (the shell integral). The only
`deriv` (`deriv XiT`, `deriv Ξ` in `lemmaS_data`) is taken of a C^∞/C¹ function, so it is the true derivative. There is no
`sSup` and no division by a possibly-zero quantity: `Ξ > 0` and `ln 2 > 0`, and `kRatio`'s denominator `XiIn > 0`.

**CS twice versus Hölder (4/3, 4).** The bound is the **same**, not weaker:
`∫√A√(√A√B₁) ≤ √(∫A)·√(∫√A√B₁) ≤ √J_F·√(√J_F√J_G) = J_F^{3/4} J_G^{1/4}`. This is exactly Hölder's
`(∫A)^{3/4}(∫B₁)^{1/4}`, because the pointwise integrand `√A√(√A√B₁) = A^{3/4}B₁^{1/4}` is the same. The identity is
`sqrt_quarter_eq` (proved), and the script checks it numerically on 2000 random step data.

**The pointwise Lemma S** (`cubic_pt`, `quartic_pt`) matches lemmaU_v44.tex `lem:S` (l.235–245). `G₁ = √Ξ(u′ + Ξ′/(2Ξ)u)`.
`G₁² ≤ 2Ξu′² + (L²/2)Ξu²` is valid because |Ξ′/(2Ξ)| ≤ L/2. The hypothesis "A ≤ PΞ(x) for every x ∈ I" is the text's
`‖G‖² ≤ P inf Ξ`, and `A/√m ≤ √P√A` follows from `A²/m ≤ PA`.

**The P-bound** (`P_bound`) has three steps:
- `Ξ(s) ≤ RΞ(x)`, from the `R_ratio` conjunct;
- `z₂² ≤ 2ωz₂²`, since `ω = 28/eˢ ≥ ½` on I;
- `∫ωz₂² ≤ E^k_2`, from `ConvGeom.shell_v_le_Ek`, a committed and proved theorem.

This gives `A ≤ 2R·Ek·Ξ(x)`. The extra factor `D28pL = 1.58762 ≥ 1` is pure slack, matching the text's "conservative"
remark (l.329), so the Lean bound is **identical to the text's P₂** and not stronger.

**Truth of the remaining premises for the real trajectory:**
- `CubicHyp` is discharged by `cubicHyp_of_inputs` from `Spec` inputs that `convSpec_of_cell` already takes, plus three
  more: `hEh` (the (A) bound at level 2 on `[τ₁, σ]`), `hdU` (a certificate), and `56λ(τρ) ≤ ρ`. The last is true for
  launched centres: for late ones `ρ = 56λ(τρ)`, and for present ones `ρ ≥ 56λ₁ ≥ 56λ(τρ)`. None of these is vacuous.
  The C³ field comes from `vsl_contDiffOn` on `Ioo(ln14, ln Ymax) ⊃ [ln28, ln56]`, because `Ymax ≥ 700`.
- `UReg` (continuity and nonnegativity of the densities, `τρ ≤ σ`) was already an input of `propU_of_specs`.
- `innerHyps_of_inputs` needs `BS`, `UInputs`, `τ₁ ≤ τρ` and `Launched … t ρ` for every `t ∈ (τρ, σ)`. All are true for the
  centre family: `Launched` is monotone in t for `ρ = 56λ(τρ′)`, `τρ′ ≤ t`.
- `outerBox_of_inputs` uses `zoneIIIBox_input`, which is an **open premise of the chain** (D5A ZoneIIIData). Its value is
  the padded `|f| ≤ 0.10032 ≤ 3/20`, `|fD| ≤ 0.42016 ≤ 0.52` (Spec.lean:139–141). The range covers the outer ramp
  `253λ₁ ≤ λy ≤ 379.5λ₁` exactly as `Ioo(outLo, supTop)` needs (`rChi = 253`). `U1s_abs_le` is proved.

## (3) Circularity: CubicSpec ← ConvSpec
There is none. `convSpec_of_cell` (ConvU.lean:804–) takes the following premises: the `Spec` inputs; the (A) data
`energyA(vA) ≤ Ê_j` and the window bound `hXA` (C0/C1); certificates (`T_deltaU`, `SweepCert`, the sweep lists and their
sums); and continuity of `dInfl`/`dRamp`/`dRs`. It does not take `CubicSpec`, any `EU` (Lemma U energy) bound, `uCrude` or
`uFine`. Neither ConvU.lean nor ConvGeom.lean mentions Cubic or PropU. PUCubic imports ConvGeom only (not ConvU), so there
is no import cycle. In assembly, ConvSpec is produced once and CubicSpec is derived from it. Both go into
`propU_of_specs`. The (A) data come from S(A) under the bootstrap (first touch), not from Prop U.

## (4) QLink conjuncts `L_max`, `R_ratio`
- `L_max : PwLe kLmax InnerDomU`, with `kLmax (s,w) = |deriv(XiIn w gU) s / XiIn w gU s|` on `s ∈ [ln28, ln56]`, `w ≥ 0`.
  `XiT_L` instantiates it at `w = ln(ρ/λ) − ln56 ≥ 0` (`w_nonneg` from `56λ ≤ ρ`). Direction and domain are right.
  `XiT_eq` identifies Ξ = εΘφ at production `g = 361147` with `XiIn`. The certified B&B (gate_core `LMAX`, g_K
  `inner_boxes`) covers `t ∈ [0,1]`, i.e. s over the closed inner ramp, and `w ∈ [0, ∞)` via the unbounded box `(16, None)`.
  It includes the φ′/φ term (`be`). Informational sampling gives max 3.431185 against the cert 3.4311881 (literal 3.43119).
- `R_ratio : PwLe kRatio RatioDom`, with `Ξ(s₁)/Ξ(s₂) ≤ R` for `w ≥ 0` and `s₁, s₂ ∈ I`. It is used as `Ξ(s) ≤ RΞ(x)`.
  This is the correct direction (sup/inf), and the denominator is positive. Sampled sup/inf is ≤ 5.73, so there is large
  room against 10.7868.

## (5) Forbidden tokens and guards
- grep for `sorry|admit|axiom|native_decide|maxHeartbeats|set_option|implemented_by|unsafe|opaque|extern|ofReduceBool` over
  the four files and ConvGeom.lean: **0 hits**.
- Guards are all `[propext, Classical.choice, Quot.sound]`:
  - Core: `int_sqrt_mul_sqrt_le`, `cubic_pt`, `quartic_pt`.
  - Time: `time_s33`, `time_t223`.
  - Cubic: `cubicSpec_of`, `cubicHyp_of_inputs`.
  - Glue1: `outerBox_of_inputs`, `innerHyps_of_inputs`.
- The unguarded helpers (`lemmaS_data`, `time_AB`, `P_bound`, `pt_*`, `deriv_Vsl_eq_fD`, `innerPtHyp_of_inputs`) are all
  dependencies of guarded theorems.

## Findings
- **F-1 (PUCubic.lean:65–82; QHLink.lean:125–126): producer owed for the `R_ratio` conjunct.** Its route is [L], a Lean
  proof from `L_max` (MVT on ln Ξ over a length-ln 2 interval), not a certified row. That proof also needs
  `exp(3.43119·ln 2) = 10.786762 ≤ 10.7868`, which has relative room only **3.49e-6** (check (a)). It needs `ln 2` and
  `exp` enclosures to about 1e-7, so Mathlib's `log_two_gt_d9`/`lt_d9` plus a short exp series suffice. Not blocking,
  because it is a QLink certificate premise like the other 96 fields, but write it before QLink is discharged.
- **N-1 (PUCubicTime.lean:27, ~59): unused hypotheses.** `hG` in `sqrt_quarter_eq` and `hP0` in `time_s33` are unused, as
  the report says. Harmless.
- **N-2 (text, lemmaU_v44.tex:329).** The text quotes the g-range values `L_max ≤ 3.5352` and `R ≤ 11.593`. Lean uses the
  production-g literals 3.43119 and 10.7868; both are valid because Ξ in Lemma U is at `g = 361147`. The text proof of
  `lem:S` (l.245) says "Hölder (4/3,4)", and Lean uses CS twice; the bound is identical. Optional text sentence for the
  text round.
- **N-3 (PUGlue1.lean:59–87).** `outerBox_of_inputs` is per time t. The ∀ t quantifier and `hle` (`lam_le_lam1`) are left
  to the caller, as the report states. Its premise `zoneIIIBox_input` remains an open chain premise (D5A).

## Producers owed (from these files)
1. `QLink QHair` (only `L_max` [cert row] and `R_ratio` [L, F-1] are used here).
2. `UReg B ρ τρ σ Sd` (continuity/nonnegativity of `dRamp 2,3`, `dS33`, `dT223`), already owed for `propU_of_specs`.
3. `ConvSpec`, via `convSpec_of_cell` (proved modulo its own certificate and (A) premises).
4. `hEh` at level 2 on `[τ₁, σ]` and `56λ(τρ) ≤ ρ`, from the launch geometry of the centre family.
5. `Launched … t ρ` on `(τρ, σ)` for `innerHyps_of_inputs`.
6. `zoneIIIBox_input` (open, D5A) for `outerBox_of_inputs`.
7. Aggregation, `lake build`, and commit (not done; Micah's call).
