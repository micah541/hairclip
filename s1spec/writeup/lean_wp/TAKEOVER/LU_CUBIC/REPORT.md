# LU_CUBIC report: `CubicSpec` (M6a, second half), Dec 12 2026

**Status: `CubicSpec` is proved** (no change to the spec in `PUSpec.lean`), modulo the premises listed below.
Files are new and untracked, and each was compiled with `lq_hc.sh` (rc=0, guards `[propext, Classical.choice, Quot.sound]`):

| file | sha256 | contents |
|---|---|---|
| `LemmaU/PUCubicCore.lean` | 87efdad0… | `int_sqrt_mul_sqrt_le` (time Cauchy–Schwarz), `lemmaS_data`, `cubic_pt`, `quartic_pt` (Lemma S at one time with `A ≤ PΞ(x)`; reuses `Toolkit2.cubic_le_text/quartic_le`) |
| `LemmaU/PUCubicTime.lean` | 46d97e98… | `sqrt_quarter_eq`, `time_AB`, `time_s33`, `time_t223` (abstract time integration; Cauchy–Schwarz twice replaces Hölder (4/3,4)) |
| `LemmaU/PUCubic.lean` | 9c62eec3… | `XiT` (= `XiIn w gU`, `w = ln(ρ/λ) − ln 56`), `XiT_L`, `XiT_ratio`, `P_bound`, `pt_s33`, `pt_t223`, `CubicHyp`, **`cubicSpec_of`**, **`cubicHyp_of_inputs`** |

Main theorems:
```
cubicSpec_of (hQ : QLink QHair) (hU : U.P = puLit) (hR : UReg B ρ τρ σ Sd) (hC : ConvSpec U B ρ τρ σ)
  (H : CubicHyp U B ρ τρ σ) : CubicSpec U B ρ τρ σ
cubicHyp_of_inputs (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
  (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) (hτρ : B.τ₁ ≤ τρ) (h56 : 56 * B.lam τρ ≤ ρ)
  (hEh : ∀ t ∈ Icc B.τ₁ σ, energyA (B.vA t) 2 ≤ U.Eh 2) (hdU : T_deltaU 2 ≤ U.P.dU 2) : CubicHyp U B ρ τρ σ
```
`CubicHyp` holds the per-time premises on `[τρ, σ]`: `0 < λ`, `56λ ≤ ρ`; `C³` of `s ↦ v(t, eˢ)` on `[ln 28, ln 56]`; and
`∫_I (28/eˢ) z₂² ≤ E^k_2`. `cubicHyp_of_inputs` derives them from the `Spec` inputs: frame via `lam_antitoneOn`,
`C³` via `PUE.vsl_contDiffOn`, and the shell bound via `ConvGeom.shell_v_le_Ek`.

## Premises that remain open (none new in kind)
- `QLink QHair`: only the `L_max` and `R_ratio` conjuncts are used. It is a certificate premise, as for InnerSpec.
- `U.P = puLit`: the canonical data.
- `UReg`: continuity and nonnegativity of `dRamp 2, 3`, `dS33`, `dT223`, and `τρ ≤ σ`. It is already an input of `propU_of_specs`.
- `ConvSpec` (M6b): `rampE` at `k = 2` and `ramp3X`.
- The inputs of `cubicHyp_of_inputs`. These are the same `Spec` inputs and (A) data that `convSpec_of_cell` takes, plus
  `56λ(τρ) ≤ ρ`, which is the launch geometry (`y_c ≥ 56`).

## Pre-check
`tools/pre_cubic.py` (exact fractions) passes; the output is in `pre_cubic.out`. The only new numeric facts are `D28pL ≥ 1`,
`28/eˢ ≥ ½` on `I`, `ln56 − ln28 = ln2` and `R_ratio ≥ 0`. All other steps relate abstract quantities, so no node can fail.

## Notes
- The text's `R ≤ 11.593` and `L_max ≤ 3.5352` are the older values; Lean uses the `QHair` literals 10.7868 and 3.43119.
  The factor `D28pL` in `P₂` is conservative, as the text says.
- PUCubicTime has two harmless unused-variable warnings: `hG` in `sqrt_quarter_eq` and `hP0` in `time_s33`.
- Incident: a scratch compile with `import Mathlib` was stopped, which left orphaned processes and a stale compile lock.
  I killed only my own processes and removed the lock (LOG.md). The M5 prover's queued compile then ran normally.
- Not done: aggregation into an `All*` file, review, and commit.
