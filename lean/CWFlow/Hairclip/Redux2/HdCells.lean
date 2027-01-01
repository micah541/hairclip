import CWFlow.Hairclip.Redux2.Cells
import CWFlow.Hairclip.EIS.NumT

/-!
# REDUX2: the envelope fields `NumEIT.hd_A0, hd_B0, hd_EA1` from cell bounds

`∃ f, …` is replaced by: a grid, one number per cell, and two finite sums `Σ M_i² ∫_{cell} W`, `Σ M_i² Φ(t_{i+1}) ∫_{cell} W`
(`Φ = PhiH` is increasing).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.Redux

theorem cont_wWinv : Continuous fun t => (wW t)⁻¹ := K5.continuous_wW.inv₀ fun x => (wW_pos x).ne'

theorem phiH_mono : Monotone PhiH := fun x y h => by
  unfold PhiH
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont_wWinv.intervalIntegrable xIR1 x) (cont_wWinv.intervalIntegrable x y)]
  have := intervalIntegral.integral_nonneg (μ := volume) h fun t _ => (inv_pos.2 (wW_pos t)).le
  linarith

theorem cont_phiH : Continuous PhiH :=
  intervalIntegral.continuous_primitive (fun a b => cont_wWinv.intervalIntegrable a b) xIR1

/-- Cell table of an envelope on `[16.25, 57]`. -/
def HdTab (P : ℝ → ℝ → Prop) (h H : ℝ) : Prop :=
  ∃ (t M : ℕ → ℝ) (n : ℕ), Grid t n xIR1 xOR0 ∧ (∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), P x (M i)) ∧
    ∑ i ∈ Finset.range (n + 1), M i ^ 2 * ∫ x in (t i)..(t (i + 1)), wW x ≤ h ^ 2 ∧
    ∑ i ∈ Finset.range (n + 1), M i ^ 2 * PhiH (t (i + 1)) * ∫ x in (t i)..(t (i + 1)), wW x ≤ H ^ 2

theorem HdTab.env {P : ℝ → ℝ → Prop} {h H : ℝ} (T : HdTab P h H) :
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc xIR1 xOR0, P x (f x)) ∧ IntervalIntegrable (fun x => wW x * f x ^ 2) volume xIR1 xOR0 ∧
      IntervalIntegrable (fun x => wW x * f x ^ 2 * PhiH x) volume xIR1 xOR0 ∧
      (∫ x in xIR1..xOR0, wW x * f x ^ 2) ≤ h ^ 2 ∧ (∫ x in xIR1..xOR0, wW x * f x ^ 2 * PhiH x) ≤ H ^ 2 := by
  obtain ⟨t, M, n, ⟨hm, h0, h1⟩, hP, s1, s2⟩ := T
  refine majorant_L2 hm h0 h1 hP (K5.continuous_wW.intervalIntegrable _ _) ((K5.continuous_wW.mul cont_phiH).intervalIntegrable _ _) s1
    (le_trans (Finset.sum_le_sum fun i _ => ?_) s2)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (hm (Nat.le_succ i)) ((K5.continuous_wW.mul cont_phiH).intervalIntegrable _ _)
    ((K5.continuous_wW.const_mul _).intervalIntegrable _ _) fun x hx => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (phiH_mono hx.2) (wW_pos x).le

/-- info: 'CWFlow.Hairclip.Redux2.HdTab.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HdTab.env
end CWFlow.Hairclip.Redux2
