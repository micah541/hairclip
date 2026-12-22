import CWFlow.Hairclip.Main.Statement

/-!
# Step-4 hand-off at the true tip parameter `π` (unit TIPPI, light)

**Why `π`.** For `γ(t, θ) = Φ t (e^{iθ})` with `Φ 0 = F0 b2 hcl`, the reflection `θ ↦ -θ` fixes the two axis points
`θ = 0` and `θ = π` (mod `2π`). The tip that shrinks to `S₁` is the one at `θ = π`: step 4 uses `α = π - s x`
(`s1spec/step4/p2/switch.py:121`), and `θ = 0` is the far end of the clip.

`Main.Step4HandOff` (`Main/Statement.lean`) fixes the tip parameter `0`. For the real clip that premise is FALSE: near
`θ = 0` the curvature stays of order one, while the hand-off asks for an `S₁`-shaped arc of scale `λ₁ ≤ 6.75e-5` there
(argument by hand from the step-4 enclosures, `TAKEOVER/C1_AUDIT/C1_AUDIT.md` §2; not a Lean theorem). `Step4HandOffPi`
below is the same proposition with `π` in place of `0`, in `H6` and in `HandOffWith`; nothing else is changed.

**Orientation.** With the tip at `π`, the arm `x > 0` of `S₁` (tangent `-i` at the tip) is followed by the clip with `θ`
DEcreasing from `π` (the clip has tangent `+i` there: `C1.theta0 b2 π = π/2`). `IsTipChart`, `IsRayChart` ask only that
`θ`, `ϑ` be injective with nonzero derivative, and `IsCharts.dir` only that both run the same way, so this is allowed.
`HandOffWith.far_end` then selects `θend = π - π = 0`.

The two lemmas `SymAbout.zero_to_pi`, `H6.zero_to_pi` transport the reflection symmetry from `0` to `π`.
-/

open Set Real
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- Reflection symmetry about `0` and `2π`-periodicity in `θ` give reflection symmetry about `π`. -/
theorem SymAbout.zero_to_pi {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : U1.SymAbout I γ 0)
    (hper : ∀ s ∈ I, ∀ θ : ℝ, γ (s, θ + 2 * π) = γ (s, θ)) : U1.SymAbout I γ π := by
  intro s hs θ
  have h1 := h s hs (π + θ)
  rw [zero_add] at h1
  rw [← h1, ← hper s hs (0 - (π + θ))]
  congr 2
  ring

/-- `(H6)` at tip parameter `0` gives `(H6)` at tip parameter `π`. -/
theorem H6.zero_to_pi {c : ℝ → ℂ} (h : Step3.H6 c 0) : Step3.H6 c π where
  smooth := h.smooth
  periodic := h.periodic
  immersed := h.immersed
  sym θ := by
    rw [← h.sym_zero θ, ← h.periodic (-θ)]
    congr 1
    ring

/-- `Main.Step4HandOff` with the tip parameter `π` (the true tip of the clip) in place of `0`. -/
def Step4HandOffPi (S : Shrinker) (D : SlowData6) (Tstar : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop :=
  ∃ (P₁ : FramePt) (u θ h ϑ : ℝ → ℝ) (θend : ℝ),
    0 < P₁.t ∧ ENNReal.ofReal P₁.t < Tstar ∧ P₁.lam ≤ 6.75e-5 ∧
    Zone3V2.HandOffFar ϑ θend ∧
    (Step3.H6 (fun θ' => γ (P₁.t, θ')) π → HandOffWith S D.toSlowData γ π P₁ u θ h ϑ θend)

/-- The far end selected by `far_end` when the arm runs with decreasing parameter from the tip `π`: `θend = 0`. -/
theorem far_end_pi_of_decreasing {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {P₁ : FramePt}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (H : HandOffWith S D γ π P₁ u θ h ϑ θend) (hdec : θ XS < θ 0) : θend = 0 := by
  obtain ⟨h1 | h1, h2⟩ := H.far_end
  · exfalso
    rw [h1] at h2
    nlinarith [Real.pi_pos]
  · rw [h1]; ring

/-- Consistency check: the condition `far_end` at tip `π` is satisfied by `θend = 0` for a decreasing arm. -/
theorem far_end_pi_zero {θ : ℝ → ℝ} (hdec : θ XS ≤ θ 0) :
    ((0 : ℝ) = π + π ∨ (0 : ℝ) = π - π) ∧ 0 ≤ (0 - π) * (θ XS - θ 0) :=
  ⟨Or.inr (by ring), by nlinarith [Real.pi_pos]⟩

/-- The initial tangent angle of the clip at the tip parameter `π` is `π/2` (tangent `+i`), for every `b₂`; at the tip
`S₁` has tangent `-i` (`Shrinker.tip_tangent`), so the `x > 0` arm runs with decreasing `θ`. -/
theorem theta0_pi (b2 : ℝ) : C1.theta0 b2 π = π / 2 := by
  have h := C1.theta0_neg b2 π
  have h2 := C1.theta0_add_two_pi b2 (-π)
  rw [show -π + 2 * π = π by ring] at h2
  linarith

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Main.SymAbout.zero_to_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SymAbout.zero_to_pi

/-- info: 'CWFlow.Hairclip.Main.H6.zero_to_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms H6.zero_to_pi

/-- info: 'CWFlow.Hairclip.Main.theta0_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta0_pi

/-- info: 'CWFlow.Hairclip.Main.far_end_pi_of_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_end_pi_of_decreasing

end CWFlow.Hairclip.Main
