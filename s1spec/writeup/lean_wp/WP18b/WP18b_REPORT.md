# WP-18b report: Toolkit II (26 Nov 2026)

Status: **delivered.** 6 new files in `CWFlow/Hairclip/Toolkit2/` (849 lines). Each compiles with `lq.sh … 4000`,
one at a time; the final run F (`logs/raw_*_F.log`) is in dependency order, with rc=0.
- No sorry, axiom, native_decide, implemented_by or maxHeartbeats.
- Every theorem used downstream has a `#guard_msgs` axiom guard; all of them give [propext, Classical.choice, Quot.sound].
- Import lint: heavy=[], at most 2876 MB (closure of `CWFlow.Hairclip.Prelude`). int_lint: 0 hits.
- `numerics_table.py --strict --require-pin`: 0 rows. The package is pure analysis and has no constants.

No existing file was edited and nothing was committed. Hashes are in `snap/SHA256SUMS`; the log is `WP18b_LOG.md`.
About 0.4 agent-h (21:31–21:48 for the five files, then the final run). Plan: 1.5–3k lines, 5–10 h.

## Contents (namespace `CWFlow.Hairclip.Toolkit2`)
| File | Lemmas | Text (`LU:` = `lemmaU_v44.tex`, `SA:` = `lemmaS_A_v44.tex`, in `fix27_texts_v44/`) |
|---|---|---|
| Integrate | `sub_le_integral_of_deriv_le` (FTC-2 as inequality); `window_integral_le` (H-J-W / Lemma D integration: `L′ + c x ≤ g` ⇒ `∫x ≤ (L̄ + ∫g)/c`); `integral_exp_decay(_le)`; `le_damped_of_deriv` (variation of constants); `le_of_le_add_two_mul_sqrt` (quadratic step); `integral_damped_add_const_le`; **`rsup_bound`** (generic (R-sup)) | `LU:167, 186`; `SA:183, 300–308` |
| Comparison | `hasDerivAt_primitive_of_continuousOn`, `continuousOn_primitive_of_continuousOn`; `cmp_eps` (first touch, ε > 0); **`cmp`** (Lemma comparison) | `LU:235` (lem:cmp) |
| WindowSobolev | `exists_sq_le_mean`; `sq_sub_sq_eq_integral`; **`sq_le_mean_add`** (`G² ≤ ‖G‖²/ℓ + 2‖G‖‖G′‖`); `sq_le_of_energy`, **`abs_le_of_energy`** (bounds form, = `S₀(B)`, `S^v_k`); `hasDerivAt_sqrt_mul` (`G′ = Ξ^{1/2}(u′ + ½(Ξ′/Ξ)u)`); `sq_G1_le` (`G′² ≤ 2Ξu′² + (L²/2)Ξu²`) | `LU:240` (lem:S, first part), `LU:374` (lem:W, analytic core), `SA:108, 331` |
| SupFree | `cubic_le` (`∫Ξ|u|³ ≤ B₀S/√m`), `cubic_le_text` (the text's form `m^{−1/2}(N³/√ℓ + √2N^{5/2}N′^{1/2})`), `quartic_le` (`∫Ξu⁴ ≤ B₀S²/m`) | `LU:239–245` (lem:S) |
| LayerCake | **`layer_cake`** (`∫₀^{T*} m x ≤ m(0)C₀ + C₁∫m`), `layer_cake_shift`, `expDecay_ac`, **`exp_window_le`** (Corollary A:cor:exp: `∫e^{−γ(b−σ)}V ≤ J + s/γ`) | `LU:195` (cor:abel), `SA:184–188` |
| All | index | – |

## Deviations from the text (for the reviewer)
1. **Comparison (`cmp`).** The text assumes `y` is AC and `h, σ, φ` are integrable. Here `y` is continuous on `[τ₀, τ]` with a derivative at every interior point, and `h, σ, φ` are *continuous*. The first-touch argument then runs pointwise. The Lemma U densities are integrals of the smooth flow (U-1); WP-25 must check that they are continuous in τ.
2. **Layer cake.** The text uses Tonelli for any nonincreasing `m ≥ 0` and `x ≥ 0`. Here the proof is two AC integrations by parts (Mathlib `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`).
   - `m` must be AC with `m′ ≤ 0` inside. In exchange, `x ≥ 0` and `C₁ ≥ 0` are not needed.
   - `e^{−γT}` (A:cor:exp) satisfies this.
   - **Open for WP-25:** the sweep weights `m̄_{y_c}(c⁻T)` (`LU:222`) are sups and need not be AC. Either show they are AC, or add the Tonelli version.
3. **Window Sobolev, Lemma S.**
   - Stated with energy bounds `∫G² ≤ B₀`, `∫G′² ≤ B₁` and `S = (B₀/ℓ + 2√(B₀B₁))^{1/2}`. `cubic_le_text` recovers the text's cubic form.
   - The hypothesis `sup Ξ ≤ R_Ξ inf Ξ` is not used.
   - `lem:W` itself, with the objects of Lemma U (`E^ρ_j`, `w_min`, `χ`, `Dφ`) and the covering, stays in WP-25. Only its analytic core is here.
4. `G` is `C¹` on the closed interval: continuous with a continuous derivative inside. No `C^{1,1}` or jump class is needed here.

## Fidelity table
There are no constants. Every lemma is checked against its text line in the table above. Every hypothesis is visible in the statement; there are no junk divisions: `Ξ > 0` and `m > 0` are explicit, and `γ > 0`, `c > 0` sit before any division.
