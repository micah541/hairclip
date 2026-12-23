import CWFlow.Hairclip.Defs2Far
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# CERTRED: integrability of `W(σ) e^{-2σ}` (field `int_W_integrable` of `QLinkL`)

`WU σ = (e^{-4(σ+3/10)} + 1 + e^{4(σ-ℓ₁-3/10)})⁻¹`.  Two pointwise bounds: `WU ≤ e^{4(σ+3/10)}` (used for `σ ≤ 0`,
where `WU e^{-2σ} ≤ e^{6/5} e^{2σ}`) and `WU ≤ e^{-4(σ-ℓ₁-3/10)}` (used for `σ > 0`, where
`WU e^{-2σ} ≤ e^{4ℓ₁+6/5} e^{-6σ}`).  Both bounds are integrable exponential tails.
-/

open Set MeasureTheory Real

noncomputable section

namespace CWFlow.Hairclip.CertRed

open CWFlow.Hairclip CWFlow.Hairclip.Step3 Filter

theorem WU_pos (σ : ℝ) : 0 < WU σ := by
  unfold WU; positivity

theorem WU_le_left (σ : ℝ) : WU σ ≤ Real.exp (4 * (σ + 3 / 10)) := by
  unfold WU
  have hA : 0 < Real.exp (-(4 * (σ + 3 / 10))) := Real.exp_pos _
  have hB : 0 < Real.exp (4 * (σ - ell1 - 3 / 10)) := Real.exp_pos _
  calc (Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹
      ≤ (Real.exp (-(4 * (σ + 3 / 10))))⁻¹ := inv_anti₀ hA (by linarith)
    _ = Real.exp (4 * (σ + 3 / 10)) := by rw [← Real.exp_neg, neg_neg]

theorem WU_le_right (σ : ℝ) : WU σ ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) := by
  unfold WU
  have hA : 0 < Real.exp (-(4 * (σ + 3 / 10))) := Real.exp_pos _
  have hB : 0 < Real.exp (4 * (σ - ell1 - 3 / 10)) := Real.exp_pos _
  calc (Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹
      ≤ (Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹ := inv_anti₀ hB (by linarith)
    _ = Real.exp (-(4 * (σ - ell1 - 3 / 10))) := by rw [← Real.exp_neg]

theorem WU_meas : Measurable WU := by
  unfold WU
  fun_prop

theorem int_W_integrable_holds : Integrable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))) := by
  have hm : Measurable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))) := by
    exact WU_meas.mul (Real.measurable_exp.comp (by fun_prop))
  have hmeas : AEStronglyMeasurable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))) volume :=
    hm.aestronglyMeasurable
  -- left half-line
  have hL : IntegrableOn (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))) (Iic 0) := by
    have hg : IntegrableOn (fun σ : ℝ => Real.exp (6 / 5) * Real.exp (2 * σ)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).const_mul _
    refine Integrable.mono' hg hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun σ _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (WU_pos σ).le (Real.exp_pos _).le)]
    calc WU σ * Real.exp (-(2 * σ)) ≤ Real.exp (4 * (σ + 3 / 10)) * Real.exp (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right (WU_le_left σ) (Real.exp_pos _).le
      _ = Real.exp (6 / 5) * Real.exp (2 * σ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- right half-line
  have hR : IntegrableOn (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))) (Ioi 0) := by
    have hg : IntegrableOn (fun σ : ℝ => Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 6)).const_mul _
    refine Integrable.mono' hg hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (WU_pos σ).le (Real.exp_pos _).le)]
    calc WU σ * Real.exp (-(2 * σ))
        ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) * Real.exp (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right (WU_le_right σ) (Real.exp_pos _).le
      _ = Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have := hL.union hR
  rw [Iic_union_Ioi] at this
  exact integrableOn_univ.1 this

/-- info: 'CWFlow.Hairclip.CertRed.int_W_integrable_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_W_integrable_holds

end CWFlow.Hairclip.CertRed
