import CWFlow.Hairclip.EI.SupsTier3
import CWFlow.Hairclip.E02S.NumE0T

/-!
# REDUX, review R_LEAN23 F-5: `|χ′| ≤ 35/48`

`max S₇′ = S₇′(1/2) = 140/64 = 35/16`, `χ(x) = S₇((32 − σ)/3)`: the last conjunct of `NumE0T.strip` is an equality at its
maximum, hence not decidable by enclosures; proved here. `strip_of_num` gives the whole field from its other conjuncts.
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI CWFlow.Hairclip.K6

theorem hasDerivAt_chi32 (σ : ℝ) : ∃ d : ℝ, |d| ≤ 35 / 48 ∧ HasDerivAt chi32 d σ := by
  obtain ⟨b0, b1⟩ := sm1_bounds ((32 - σ) / 3)
  refine ⟨sm1 ((32 - σ) / 3) * (-1 / 3), ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · exact (hasDerivAt_smooth7 _).comp σ (((hasDerivAt_id σ).const_sub 32).div_const 3)

/-- **`|χ′| ≤ 35/48`** for every shrinker. -/
theorem chi_deriv_le (S : Shrinker) (x : ℝ) : |deriv S.chi x| ≤ 35 / 48 := by
  obtain ⟨d, hd, h⟩ := hasDerivAt_chi32 (S.sigma x)
  have hs : HasDerivAt S.sigma 1 x := by
    unfold Shrinker.sigma
    exact (hasDerivAt_id x).add_const _
  have h2 : HasDerivAt S.chi (d * 1) x := h.comp x hs
  rw [h2.deriv, mul_one]; exact hd

/-- The field `NumE0T.strip` from its numerical conjuncts. -/
theorem strip_of_num {S : Shrinker} {C : E02C}
    (h : (∫ x in S.xChi0..S.xChi1, rho x) ≤ C.IR ∧ (∫ x in S.xChi0..S.xChi1, rho x ^ 2 / wW x) ≤ C.IRW ^ 2 ∧
      ∀ x ∈ Icc S.xChi0 S.xChi1, rho x / wW x ≤ C.RW ∧ Real.sqrt (rho x / wW x) ≤ C.SRW) :
    (∫ x in S.xChi0..S.xChi1, rho x) ≤ C.IR ∧ (∫ x in S.xChi0..S.xChi1, rho x ^ 2 / wW x) ≤ C.IRW ^ 2 ∧
    (∀ x ∈ Icc S.xChi0 S.xChi1, rho x / wW x ≤ C.RW ∧ Real.sqrt (rho x / wW x) ≤ C.SRW) ∧
    ∀ x, |deriv S.chi x| ≤ 35 / 48 :=
  ⟨h.1, h.2.1, h.2.2, chi_deriv_le S⟩

/-- info: 'CWFlow.Hairclip.Redux.chi_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chi_deriv_le

end CWFlow.Hairclip.Redux
