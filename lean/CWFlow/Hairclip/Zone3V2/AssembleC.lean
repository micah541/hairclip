import CWFlow.Hairclip.Zone3V2.StatementsC
import CWFlow.Hairclip.Zone3V2.Assemble

/-!
# Zone III v2c: the B4 closure consumer with the v2c Z4 statement

`memB4_closure_v2c` = `memB4_closure_v2` with `ufineStrip2c_statement` in place of `ufineStrip2_statement`, hence
one more premise `hϑc` (joint continuity of `B.ϑ` on `regionV B.τ₁ τ' 14 B.Ymax`). `Assemble.lean` is not edited.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6 M1

/-- **The v2c B4 closure** (conditional on the statements Z4 (v2c), Z5 cone, Z5 far). -/
theorem memB4_closure_v2c (hZ4 : ufineStrip2c_statement) (hZ5c : h6GeomCone_v2_statement)
    (hZ5f : h6GeomFar_v2_statement)
    {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
    (hγ : IsCDF I γ) (hsym : U1.SymAbout I γ θ₀) (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (hP : PathData S γ θ₀ B τ')
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ' yG0 B.Ymax))
    (hα : |B.alpha B.τ₁| ≤ alpha1)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hend : B.θend = θ₀ + π ∨ B.θend = θ₀ - π)
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    (hB4 : MemB4 γ B τ') (hax : AxisAngles (B.f B.τ₁)) (hreg : StripReg B τ') (hU : UFine B Bf τ') :
    OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t) coneSlopeLit coneK2Lit coneK3Lit ∧
      OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t) farSlopeLit farK2Lit farK3Lit ∧
      (coneSlopeLit * 1.53 ≤ 1 / 4 ∧ coneK2Lit * 2.54 ≤ coneFam.K ∧ coneK3Lit * 2.38 ≤ coneFam.K ∧
        farSlopeLit * 2.85 ≤ 1 / 4 ∧ farK2Lit * 2.28 ≤ farFam.K ∧ farK3Lit * 1.80 ≤ farFam.K) ∧
      MemB4 γ B τ' := by
  have hUS := hZ4 S I γ θ₀ B τ' hγ hI hP hϑc hα h5 hB4 hax hreg hU
  have hc := hZ5c S I γ θ₀ B τ' sSLit kSLit nSLit hγ hsym hI hP h5 hend hB4 hax
    (by norm_num [sSLit]) (by norm_num [kSLit]) (by norm_num [nSLit]) hUS
  have hf := hZ5f S I γ θ₀ B τ' sSLit kSLit nSLit hγ hsym hI hP h5 hend hfar hB4 hax
    (by norm_num [sSLit]) (by norm_num [kSLit]) (by norm_num [nSLit]) hUS
  obtain ⟨⟨c1, c2, c3⟩, ⟨f1, f2, f3⟩⟩ := h6_numbers_v2
  have hc' := hc.mono c1 c2 (Real.sqrt_nonneg _) c3
  have hf' := hf.mono f1 f2 (Real.sqrt_nonneg _) f3
  obtain ⟨⟨k1, k2, k3, k4⟩, ⟨l1, l2, l3, l4⟩⟩ := h6_consumed_v2
  exact ⟨hc', hf', h6_strict_v2, hc'.oApriori k1 k2 k3 k4, hf'.oApriori l1 l2 l3 l4⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.memB4_closure_v2c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closure_v2c

end CWFlow.Hairclip.Zone3V2
