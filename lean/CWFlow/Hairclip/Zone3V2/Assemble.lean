import CWFlow.Hairclip.Zone3V2.Statements
import CWFlow.Hairclip.M1FrameLaw

/-!
# Zone III v2: the B4 closure consumer

`memB4_closure_v2` is the v2 replacement of `Zone3/Assemble.memB4_closure_of_bs`: it consumes the statements
`ufineStrip2_statement` (Z4), `h6GeomCone_v2_statement` and `h6GeomFar_v2_statement` (Z5) **as hypotheses** (they are `Prop`s, not axioms) and
N1/N5 (`h6_numbers_v2`, `h6_strict_v2`, `h6_consumed_v2`), and returns `OBounds` with the literal constants
cone `(0.163, 0.07074, 0.07549)`, far `(0.08756, 0.1315, 0.1662)`, the margin factors, and `MemB4 γ B τ'`.
`horizon_of_frameLaw'` is a copy of `Zone3.horizon_of_frameLaw` (that file imports the do-not-use `LemmaU/Closure`);
since v2b (no `Horizon` premise in Z5) it is no longer used by the closure, and kept as a proved helper.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6 M1

/-- Copy of `Zone3.horizon_of_frameLaw`: from the frame law on `[τ₁, τ']`, `λ > 0` and `|a| ≤ ā ≤ 2.14039·10⁻⁷`,
`t₁ ≤ t(τ')` and the horizon. -/
theorem horizon_of_frameLaw' {B : BSData} {τ' abar : ℝ} (hτ : B.τ₁ ≤ τ')
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7) :
    B.t1 ≤ (B.P τ').t ∧ Horizon B.lam1 abar B.t1 ((B.P τ').t) := by
  have h1 : B.τ₁ ∈ Icc B.τ₁ τ' := ⟨le_rfl, hτ⟩
  have h2 : τ' ∈ Icc B.τ₁ τ' := ⟨hτ, le_rfl⟩
  have hIccOrd : (Icc B.τ₁ τ').OrdConnected := ordConnected_Icc
  have ht_mono : MonotoneOn (fun σ => (B.P σ).t) (Icc B.τ₁ τ') :=
    monotoneOn_of_hasDerivWithinAt hIccOrd
      (fun τ hτ' => (hFL τ hτ').t_deriv.hasDerivWithinAt)
      (fun τ hτ' => pow_nonneg (hlam τ hτ').le 4)
  have htt : B.t1 ≤ (B.P τ').t := ht_mono h1 h2 hτ
  have habar0 : 0 ≤ abar := (abs_nonneg _).trans (ha B.τ₁ h1)
  have h14 : 0 < 1 - 4 * abar := by linarith
  have hd : ∀ x ∈ Icc B.τ₁ τ', HasDerivWithinAt (fun σ => B.lam σ ^ 4 + (1 - 4 * abar) * (B.P σ).t)
      (4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 * abar) * B.lam x ^ 4)
      (Icc B.τ₁ τ') x := fun x hx =>
    (((hFL x hx).lam_deriv.hasDerivWithinAt.pow 4).add
      ((hFL x hx).t_deriv.hasDerivWithinAt.const_mul (1 - 4 * abar))).congr_deriv
      (by rw [show (4 : ℕ) - 1 = 3 from rfl]; push_cast; ring)
  have hAnti : AntitoneOn (fun σ => B.lam σ ^ 4 + (1 - 4 * abar) * (B.P σ).t) (Icc B.τ₁ τ') :=
    antitoneOn_of_hasDerivWithinAt hIccOrd hd fun x hx => by
      have ha_le : B.a x ≤ abar := (le_abs_self _).trans (ha x hx)
      have hl4 : 0 < B.lam x ^ 4 := pow_pos (hlam x hx) 4
      have e : 4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 * abar) * B.lam x ^ 4 =
          4 * B.lam x ^ 4 * (B.a x - abar) := by ring
      rw [e]
      nlinarith
  have hdrop := hAnti h1 h2 hτ
  simp only at hdrop
  have hlamτ'_nonneg : 0 ≤ B.lam τ' ^ 4 := pow_nonneg (hlam τ' h2).le 4
  have hdrop' : B.lam τ' ^ 4 + (1 - 4 * abar) * (B.P τ').t ≤
      B.lam1 ^ 4 + (1 - 4 * abar) * B.t1 := hdrop
  have hHorizon : (B.P τ').t - B.t1 ≤ B.lam1 ^ 4 / (1 - 4 * abar) :=
    (le_div_iff₀ h14).2 (by linarith)
  exact ⟨htt, ⟨hlam B.τ₁ h1, habar0, habar, hHorizon⟩⟩

/-- **The v2 B4 closure** (conditional on the statements Z4, Z5 cone, Z5 far, which are hypotheses here).

v2b: no `|a| ≤ ā ≤ 2.14039·10⁻⁷` premise (review R_ZS G-2; the deviations come from (F2) inside Z5); the far-order
premise `hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend` (G-1, pending Micah's decision) is passed to the far part only. -/
theorem memB4_closure_v2 (hZ4 : ufineStrip2_statement) (hZ5c : h6GeomCone_v2_statement)
    (hZ5f : h6GeomFar_v2_statement)
    {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
    (hγ : IsCDF I γ) (hsym : U1.SymAbout I γ θ₀) (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (hP : PathData S γ θ₀ B τ')
    (hα : |B.alpha B.τ₁| ≤ alpha1)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hend : B.θend = θ₀ + π ∨ B.θend = θ₀ - π)
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    (hB4 : MemB4 γ B τ') (hax : AxisAngles (B.f B.τ₁)) (hreg : StripReg B τ') (hU : UFine B Bf τ') :
    OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t) coneSlopeLit coneK2Lit coneK3Lit ∧
      OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t) farSlopeLit farK2Lit farK3Lit ∧
      (coneSlopeLit * 1.53 ≤ 1 / 4 ∧ coneK2Lit * 2.54 ≤ coneFam.K ∧ coneK3Lit * 2.38 ≤ coneFam.K ∧
        farSlopeLit * 2.85 ≤ 1 / 4 ∧ farK2Lit * 2.28 ≤ farFam.K ∧ farK3Lit * 1.80 ≤ farFam.K) ∧
      MemB4 γ B τ' := by
  have hUS := hZ4 S I γ θ₀ B τ' hγ hI hP hα h5 hB4 hax hreg hU
  have hc := hZ5c S I γ θ₀ B τ' sSLit kSLit nSLit hγ hsym hI hP h5 hend hB4 hax
    (by norm_num [sSLit]) (by norm_num [kSLit]) (by norm_num [nSLit]) hUS
  have hf := hZ5f S I γ θ₀ B τ' sSLit kSLit nSLit hγ hsym hI hP h5 hend hfar hB4 hax
    (by norm_num [sSLit]) (by norm_num [kSLit]) (by norm_num [nSLit]) hUS
  obtain ⟨⟨c1, c2, c3⟩, ⟨f1, f2, f3⟩⟩ := h6_numbers_v2
  have hc' := hc.mono c1 c2 (Real.sqrt_nonneg _) c3
  have hf' := hf.mono f1 f2 (Real.sqrt_nonneg _) f3
  obtain ⟨⟨k1, k2, k3, k4⟩, ⟨l1, l2, l3, l4⟩⟩ := h6_consumed_v2
  exact ⟨hc', hf', h6_strict_v2, hc'.oApriori k1 k2 k3 k4, hf'.oApriori l1 l2 l3 l4⟩

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3V2.memB4_closure_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closure_v2
/-- info: 'CWFlow.Hairclip.Zone3V2.horizon_of_frameLaw'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms horizon_of_frameLaw'

end CWFlow.Hairclip.Zone3V2
