import CWFlow.Curve.CircleChart

/-!
# Joint smoothness of the lift `(t, θ) ↦ F(t, e^{iθ})` on `[0, T] × ℝ` (unit CERT4S)
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve

theorem contDiffOn_lift {F : ℝ × Circle → ℂ} {T : ℝ}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1)) 𝓘(ℝ, ℂ) ∞ F (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F (q.1, Circle.exp q.2)) (Icc 0 T ×ˢ univ) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1)) ∞
      (fun q : ℝ × ℝ => (q.1, Circle.exp q.2)) :=
    contMDiff_fst.prodMk (contMDiff_circleExp.comp contMDiff_snd)
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × ℝ => F (q.1, Circle.exp q.2))
      (Icc 0 T ×ˢ (univ : Set ℝ)) := h.comp h1.contMDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact contMDiffOn_iff_contDiffOn.1 h2

/-- info: 'CWFlow.Hairclip.Cert4Split.contDiffOn_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_lift

end CWFlow.Hairclip.Cert4Split
