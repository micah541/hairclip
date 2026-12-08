import CWFlow.Hairclip.Prelude

/-!
# Far/energy M9: curve diffusion decreases length

**STATUS: COMPILED 2026-12-08 (`PROGRESS_LOG.md` §57)**, no errors or warnings; all axiom guards pass.

`SCOPE_FAR_ENERGY.md` §4, module M9 (planned `FarEnergy/LengthPt.lean` + `LengthDecr.lean`; placed in `Glue/`).

For a curve diffusion flow `IsCDF I γ` (`I` open, `γ` smooth on `I × ℝ`, `2π`-periodic, regular,
`∂ₜγ = −κ_ss N`), the length `L(t) = ∫₀^{2π} |∂θγ(t, θ)| dθ` satisfies

* `hasDerivAt_flowLength`: `L′(t) = −∫ κ_s² ds = −energy1 (γ(t, ·))`;
* `flowLength_antitone` (main): `[s, t] ⊆ I`, `s ≤ t` ⇒ `L(t) ≤ L(s)`;
* `length_le_ordConn`: the same with `I` order-connected and `s, t ∈ I`.

Ingredients, all already in the tree (light imports via `CWFlow.Hairclip.Prelude`):
`hasDerivAt_integral_of_contDiffOn` (differentiation under the integral), `pt_cSpd` ((E1) `∂ₜ v = −κ V v`, which
uses the symmetry of mixed partials `pt_pθ`), and `integral_dS_mul` (periodic integration by parts).
Pure trajectory fact, proved; no hypothesis beyond `IsCDF` and the time interval.
-/

open Set Function Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.FlowLength

open CWFlow.Curve

/-- The length of the time-`t` slice over one period. -/
def flowLength (γ : ℝ × ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun x => γ (t, x)) θ‖

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

/-- Differentiation under the integral: `L′(t) = ∫ ∂ₜ v`. -/
theorem hasDerivAt_flowLength_pt (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (flowLength γ) (∫ θ in (0 : ℝ)..2 * π, pt (cSpd γ) (t, θ)) t :=
  hasDerivAt_integral_of_contDiffOn hγ.isOpen (contDiffOn_cSpd hγ.isOpen hγ.smooth hγ.reg') ht 0 (2 * π)

/-- Pointwise: `∂ₜ v = κ · κ_ss · v` along curve diffusion (from (E1) with `V = −κ_ss`). -/
theorem pt_cSpd_eq (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    pt (cSpd γ) (t, θ) = curv (fun x => γ (t, x)) θ *
      dS (fun x => γ (t, x)) (dS (fun x => γ (t, x)) (curv (fun x => γ (t, x)))) θ *
        ‖deriv (fun x => γ (t, x)) θ‖ := by
  rw [pt_cSpd hγ.isOpen hγ.smooth hγ.reg' hγ.contDiffOn_nspd hγ.pt_eq ht]
  show -(cKap γ (t, θ) * -cDs γ (cDs γ (cKap γ)) (t, θ) * cSpd γ (t, θ)) =
    cKap γ (t, θ) * cDs γ (cDs γ (cKap γ)) (t, θ) * cSpd γ (t, θ)
  ring

/-- Periodic integration by parts: `∫ κ κ_ss ds = −∫ κ_s² ds`. -/
theorem integral_curv_kss (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) :
    ∫ θ in (0 : ℝ)..2 * π, curv (fun x => γ (t, x)) θ *
      dS (fun x => γ (t, x)) (dS (fun x => γ (t, x)) (curv (fun x => γ (t, x)))) θ *
        ‖deriv (fun x => γ (t, x)) θ‖ = -energy1 (fun x => γ (t, x)) := by
  set c : ℝ → ℂ := fun x => γ (t, x) with hcdef
  have hc : ContDiff ℝ ∞ c := hγ.slice_contDiff ht
  have hreg : ∀ θ, deriv c θ ≠ 0 := hγ.reg t ht
  have hcp : Periodic c (2 * π) := hγ.slice_periodic t
  have hk := contDiff_curv hc hreg
  have hk1 := contDiff_dS hc hreg hk
  have pk := periodic_curv hc hreg hcp
  have pk1 := periodic_dS hc hreg hcp pk
  have e := integral_dS_mul hc hreg hcp hk hk1 pk pk1
  have e2 : (∫ x in (0 : ℝ)..(2 * π), dS c (curv c) x * dS c (curv c) x * ‖deriv c x‖) = energy1 c := by
    unfold energy1
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [e2] at e
  linarith

/-- **`L′(t) = −∫ κ_s² ds`** along a curve diffusion flow. -/
theorem hasDerivAt_flowLength (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (flowLength γ) (-energy1 (fun x => γ (t, x))) t := by
  refine (hasDerivAt_flowLength_pt hγ ht).congr_deriv ?_
  rw [← integral_curv_kss hγ ht]
  exact intervalIntegral.integral_congr fun θ _ => pt_cSpd_eq hγ ht θ

theorem energy1_nonneg (c : ℝ → ℂ) : 0 ≤ energy1 c :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

/-- **Length decrease (M9).** Along a curve diffusion flow, `L(t) ≤ L(s)` for `s ≤ t`, `[s, t] ⊆ I`. -/
theorem flowLength_antitone (hγ : IsCDF I γ) {s t : ℝ} (hsub : Icc s t ⊆ I) (hst : s ≤ t) :
    (∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun x => γ (t, x)) θ‖) ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun x => γ (s, x)) θ‖ := by
  have hD : ∀ x ∈ Icc s t, HasDerivAt (flowLength γ) (-energy1 (fun y => γ (x, y))) x :=
    fun x hx => hasDerivAt_flowLength hγ (hsub hx)
  have hanti : AntitoneOn (flowLength γ) (Icc s t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hD x (interior_subset hx)).deriv]
        exact neg_nonpos.2 (energy1_nonneg _))
  exact hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

/-- Variant for an order-connected time set (e.g. an open interval). -/
theorem length_le_ordConn (hγ : IsCDF I γ) (hI : I.OrdConnected) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun x => γ (t, x)) θ‖) ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun x => γ (s, x)) θ‖ :=
  flowLength_antitone hγ (hI.out hs ht) hst

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FlowLength.hasDerivAt_flowLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_flowLength

/-- info: 'CWFlow.Hairclip.Glue.FlowLength.flowLength_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowLength_antitone

/-- info: 'CWFlow.Hairclip.Glue.FlowLength.length_le_ordConn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length_le_ordConn

end CWFlow.Hairclip.Glue.FlowLength
