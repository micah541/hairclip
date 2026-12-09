import CWFlow.Hairclip.Zone3V2.StatementsC
import CWFlow.Hairclip.Glue.Zone3CoverLate

/-!
# Z4 (v2c): the premise `hϑc` is discharged for `bsCanon`

`hϑc_bsCanon`: under the standard global premises of the `bsCanon` glue (`Num.TipS`, `SigmaTipBox`, `SymAbout`,
the `modulation_bc` solution clause) and `BS σ`, the ray parametrisation of `bsCanon` is jointly continuous on
`regionV τ₁ σ 14 Ymax`. For `σ > τ₁` this is `Glue.contOn_ϑ_bsOfMod` (with `a ≤ ¼` from (F2) in `BS σ`); for
`σ = τ₁` the region is the single slice `{τ₁} × [14, Ymax τ₁]`, where `ϑ(τ₁, ·)` is the (C¹) ray chart of `MemReg`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Glue

theorem hϑc_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ContinuousOn (fun p : ℝ × ℝ => (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ p)
      (regionV (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ yG0
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hτ₁ : B.τ₁ = τ₁ := rfl
  rcases hσ.lt_or_eq with hlt | heq
  · have hw := hsol_window hτm hsol hστ
    exact contOn_ϑ_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hlt hw
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
  · subst heq
    have hreg := (hBS B.τ₁ ⟨le_rfl, le_rfl⟩).1.2.1.ray
    have hc : ContinuousOn (fun y => B.ϑ (B.τ₁, y)) (Icc yG0 (B.Ymax B.τ₁)) :=
      hreg.ϑ_contDiffOn.continuousOn
    refine (hc.comp continuousOn_snd fun p hp => ?_).congr fun p hp => ?_
    · have h1 : p.1 = B.τ₁ := le_antisymm hp.1.2 hp.1.1
      have h2 := hp.2
      rw [h1] at h2
      exact h2
    · have h1 : p.1 = B.τ₁ := le_antisymm hp.1.2 hp.1.1
      show B.ϑ p = B.ϑ (B.τ₁, p.2)
      rw [← h1]

/-- info: 'CWFlow.Hairclip.Zone3V2.hϑc_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hϑc_bsCanon

end CWFlow.Hairclip.Zone3V2
