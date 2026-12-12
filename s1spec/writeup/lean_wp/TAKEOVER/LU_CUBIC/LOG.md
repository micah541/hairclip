# LU_CUBIC log (unit CubicSpec, second half of M6a)

Target: `PU.CubicSpec U B ρ τρ σ` (`LemmaU/PUSpec.lean:223`), consumed by `PUAssembly.propU_of_specs`
(`int_cubD_le`). Text: `lemmaU_v44.tex:235-245` (Lemma S), `:326-329` (Step 4 and its application).

## Design (2026-12-11)

Proof route (text, made exact):
* per time `t`: `Ξ_t(s) = ε(s)Θφ(t,s) = XiIn w gU s`, `w = ln(ρ/λ(t)) − ln 56 ≥ 0` (`WJ.ThPhi_eq_ThPhiIn`), `u = z₂`,
  `u′ = z₃`, `I = [ln 28, ln 56]`, `ℓ = ln 2`.
  `A(t) = dRamp 2 t = ∫_I Ξz₂²`, `C(t) = dRamp 3 t = ∫_I Ξz₃²`, `B₁(t) = 2C + (L²/2)A` (`≥ ‖G′‖²`, `Toolkit2.sq_G1_le`).
* P-bound: for every `x ∈ I`, `A ≤ R Ξ(x) ∫_I z₂² ≤ R Ξ(x) · 2∫_I ω z₂² ≤ 2R·D28pL·E^k_2 · Ξ(x) = P₂ Ξ(x)`
  (`Ξ(s) ≤ RΞ(x)` from QLink `R_ratio`; `ω = 28/e^s ≥ 1/2` on `I`; `D28pL ≥ 1`, conservative as in the text).
* spatial Lemma S (`Toolkit2.cubic_le_text`, `quartic_le`, with `m = min_I Ξ` and `A ≤ P m`):
  `dS33 t ≤ √P₂ (A/√ℓ + √2 √A √(√A √B₁))`, `∫_I Ξz₂⁴ ≤ P₂(A/ℓ + 2√(A B₁))`.
* `dT223 t ≤ √(∫Ξz₂⁴) √C` (weighted Cauchy–Schwarz `Toolkit.integral_W_abs_mul_le_of_ii`, `f = z₂²`, `g = z₃`).
* time: Cauchy–Schwarz `∫√f√g ≤ √∫f √∫g` (twice for S33, once for T223; this replaces Hölder (4/3,4) of the text:
  `√JF √(√JF √JG) = (JF³JG)^{1/4}`), then `∫A ≤ J_F` (ConvSpec.rampE k=2), `∫C ≤ 𝒳₃` (ConvSpec.ramp3X),
  `∫B₁ ≤ 2𝒳₃ + L²J_F/2 = J_G`.

### Premise interface

| premise | says | producer |
|---|---|---|
| `hQ : QLink QHair` | pointwise `L_max`, `R_ratio` on the inner ramp (`InnerDomU`, `RatioDom`) | certificate premise (`NumUCanon`), as for InnerSpec |
| `hU : U.P = puLit` | `L_max`, `R` fields are the `QHair` literals | definitional at the canonical data (as InnerSpec) |
| `hR : UReg B ρ τρ σ Sd` | `τρ ≤ σ`, continuity of `dRamp 2,3`, `dS33`, `dT223` on `[τρ,σ]` | already an input of `propU_of_specs` (owed: M1/M2/M4b regularity) |
| `hC : ConvSpec U B ρ τρ σ` | `∫dRamp₂ ≤ J E^k_2`, `∫dRamp₃ ≤ 𝒳₃` | M6b (`ConvU.convSpec_of_cell`, per cell) |
| `CubicHyp.frame` | `∀ t ∈ [τρ,σ]`, `0 < λ(t)`, `56λ(t) ≤ ρ` | owed trajectory premise (same as `InnerPtHyp.hl/hρ56`) |
| `CubicHyp.hv` | `∀ t ∈ [τρ,σ]`, `v(t,e^s)` is `C³` at each `s ∈ [ln28, ln56]` | owed (same as `InnerPtHyp.hv`) |
| `CubicHyp.shell` | `∀ t ∈ [τρ,σ]`, `∫_I (28/e^s) z₂² ≤ E^k_2` | `ConvGeom.shell_v_le_Ek` (wrapper `cubicShell_of_conv`, premises as `convSpec_of_cell`) |

Only committed modules are imported (no dependence on the untracked LU_W3 / LU_M5 files).

### New numeric inequalities (pre-check `tools/pre_cubic.py`)
* `D28pL = 1.58762 ≥ 1`; `28/e^s ≥ 1/2` on `[ln 28, ln 56]` (i.e. `28/56 = 1/2`); `ln 56 − ln 28 = ln 2`;
  `R_ratio = 10.7868 ≥ 0`. Nothing else: all other steps are inequalities between abstract quantities.

### Files
* `PUCubicCore.lean`: generic `int_sqrt_mul_sqrt_le` (time CS), `cubic_pt`, `quartic_pt` (Lemma S with `A ≤ PΞ`).
* `PUCubic.lean`: `CubicHyp`, the Ξ bridge, `cubicSpec_of`, `cubicShell_of_conv`.

## Progress
- PUCubicCore.lean compiled rc=0 (core2.log): int_sqrt_mul_sqrt_le, lemmaS_data, cubic_pt, quartic_pt; 3 guards std.
- PUCubicTime.lean compiled rc=0 (time1.log): sqrt_quarter_eq, time_AB, time_s33, time_t223.
- PUCubic.lean: cub1 (pt_t223 whnf timeout: defeq of integrals vs dRamp; fixed by explicit rfl equalities and
  rewriting), cub2/cub3 (ContDiffAt 3 ≤ ∞ cast; fixed via ∀ k : ℕ then exact_mod_cast).
- INCIDENT (00:03): a scratch test with `import Mathlib` was stopped; its cmd.exe-spawned python/lean were orphaned and
  left a stale compile.lock dir. I killed my own three processes (rawlean_hc.py PUCubicScratch + 2 lean.exe), removed
  the scratch file/oleans and the stale lock; the M5 prover's queued PUBaseGen compile then started normally.
- PUCubic.lean compiled rc=0 (cub4.log, 0 warnings): XiT bridge, P_bound, pt_s33, pt_t223, CubicHyp, cubicSpec_of,
  cubicHyp_of_inputs; guards std. Hashes in REPORT.md. DONE.
