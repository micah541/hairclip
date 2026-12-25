import CWFlow.Hairclip.CertRed.IntW
import CWFlow.Hairclip.LemmaU.PUQLinkR

/-!
# REDUX R5e: the tails of `int_W_em2s` and `qD`

The program integrates `W(σ)e^{−2σ}` over `[−12, 12]` and sums 80 terms of the series of `qD`; here: the parts left out are
at most the quantities that it adds (`numu.py`, `ints`).
-/

open Set MeasureTheory Real

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.CertRed CWFlow.Hairclip.Step3.LemmaU CWFlow.Hairclip.Step3.LemmaU.PU CWFlow.Hairclip.Step3.LemmaU.NumUHair

theorem int_W_tail {a : ℝ} :
    ∫ σ, WU σ * Real.exp (-(2 * σ)) ≤ (∫ σ in (-a)..a, WU σ * Real.exp (-(2 * σ)))
      + Real.exp (-(2 * a) + 6 / 5) / 2 + Real.exp (-(6 * a) + 4 * ell1 + 6 / 5) / 6 := by
  have hi := int_W_integrable_holds
  have e1 := intervalIntegral.integral_Iic_add_Ioi (hi.integrableOn (s := Iic (-a))) (hi.integrableOn (s := Ioi (-a)))
  have e2 := intervalIntegral.integral_interval_add_Ioi (hi.integrableOn (s := Ioi (-a))) (hi.integrableOn (s := Ioi a))
  have h1 : ∫ σ in Iic (-a), WU σ * Real.exp (-(2 * σ)) ≤ Real.exp (-(2 * a) + 6 / 5) / 2 := by
    have hg : IntegrableOn (fun σ : ℝ => Real.exp (6 / 5) * Real.exp (2 * σ)) (Iic (-a)) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) _).const_mul _
    refine (setIntegral_mono hi.integrableOn hg fun σ => ?_).trans (le_of_eq ?_)
    · calc WU σ * Real.exp (-(2 * σ)) ≤ Real.exp (4 * (σ + 3 / 10)) * Real.exp (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right (WU_le_left σ) (Real.exp_pos _).le
        _ = Real.exp (6 / 5) * Real.exp (2 * σ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    · rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by norm_num), ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : ∫ σ in Ioi a, WU σ * Real.exp (-(2 * σ)) ≤ Real.exp (-(6 * a) + 4 * ell1 + 6 / 5) / 6 := by
    have hg : IntegrableOn (fun σ : ℝ => Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ)) (Ioi a) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-6 : ℝ) < 0) _).const_mul _
    refine (setIntegral_mono hi.integrableOn hg fun σ => ?_).trans (le_of_eq ?_)
    · calc WU σ * Real.exp (-(2 * σ)) ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) * Real.exp (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right (WU_le_right σ) (Real.exp_pos _).le
        _ = Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    · rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num), neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
      congr 2; ring
  linarith

/-- **`QLinkL.int_W_em2s`** from the integral over `[−12, 12]`. -/
theorem int_W_em2s_of {c : ℝ} (h : (∫ σ in (-12 : ℝ)..12, WU σ * Real.exp (-(2 * σ))) + Real.exp (-(2 * 12) + 6 / 5) / 2
    + Real.exp (-(6 * 12) + 4 * ell1 + 6 / 5) / 6 ≤ c) : T_int_W_em2s ≤ c :=
  int_W_tail.trans h

theorem exp_ell1 : Real.exp (-(4 * ell1)) = 16 / 81 := by
  have h : Real.exp ell1 = 3 / 2 := by unfold ell1; exact Real.exp_log (by norm_num)
  have e : -(4 * ell1) = -(ell1 + ell1 + ell1 + ell1) := by ring
  rw [e, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_add, h]; norm_num

/-- `Σ_{i ≥ 0} W(σ₀ + iℓ₁) ≤ Σ_{i < n} + e^{−4(σ₀ + nℓ₁ − ℓ₁ − 3/10)}/(1 − 16/81)`. -/
theorem qD_tail (n : ℕ) : ∑' i : ℕ, qDSeries i ≤ ∑ i ∈ Finset.range n, qDSeries i
    + Real.exp (-(4 * (Real.log (350 / 56) + n * ell1 - ell1 - 3 / 10))) / (1 - 16 / 81) := by
  rw [← qD_summable_holds.sum_add_tsum_nat_add n]
  have hg : HasSum (fun i : ℕ => Real.exp (-(4 * (Real.log (350 / 56) + n * ell1 - ell1 - 3 / 10))) * (16 / 81 : ℝ) ^ i)
      (Real.exp (-(4 * (Real.log (350 / 56) + n * ell1 - ell1 - 3 / 10))) * (1 - 16 / 81)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable fun i : ℕ => qDSeries (i + n) := (summable_nat_add_iff n).2 qD_summable_holds
  have hle : ∀ i : ℕ, qDSeries (i + n) ≤ Real.exp (-(4 * (Real.log (350 / 56) + n * ell1 - ell1 - 3 / 10))) * (16 / 81 : ℝ) ^ i := by
    intro i
    refine (WU_le_right _).trans (le_of_eq ?_)
    rw [← exp_ell1, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have := hasSum_le hle hs.hasSum hg
  rw [div_eq_mul_inv]; linarith

/-- **`QLinkL.qD`** from 80 terms. -/
theorem qD_of {c : ℝ} (h0 : 0 ≤ DU (Real.log 350) * phiU (Real.log 350))
    (h : DU (Real.log 350) * phiU (Real.log 350) * (∑ i ∈ Finset.range 80, qDSeries i
      + Real.exp (-(4 * (Real.log (350 / 56) + (80 : ℕ) * ell1 - ell1 - 3 / 10))) / (1 - 16 / 81)) / wminU ≤ c) : T_qD ≤ c := by
  refine le_trans ?_ h
  unfold T_qD
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (qD_tail 80) h0) (by unfold wminU; norm_num)

/-- info: 'CWFlow.Hairclip.Redux.int_W_em2s_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_W_em2s_of
/-- info: 'CWFlow.Hairclip.Redux.qD_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qD_of

end CWFlow.Hairclip.Redux
