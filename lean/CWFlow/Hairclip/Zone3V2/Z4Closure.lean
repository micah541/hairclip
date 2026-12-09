import CWFlow.Hairclip.Zone3V2.Z4Main
import CWFlow.Hairclip.Zone3V2.AssembleC

/-!
# Z4 (v2c) in the B4 closure

`memB4_closure_v2c_Z4`: `memB4_closure_v2c` with the Z4 hypothesis discharged by `Z4.ufineStrip2c_holds`; it is
conditional only on the two Z5 statements (cone, far).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6

theorem memB4_closure_v2c_Z4 (hZ5c : h6GeomCone_v2_statement) (hZ5f : h6GeomFar_v2_statement)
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
      MemB4 γ B τ' :=
  memB4_closure_v2c Z4.ufineStrip2c_holds hZ5c hZ5f hγ hsym hI hP hϑc hα h5 hend hfar hB4 hax hreg hU

/-- info: 'CWFlow.Hairclip.Zone3V2.memB4_closure_v2c_Z4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closure_v2c_Z4

end CWFlow.Hairclip.Zone3V2
