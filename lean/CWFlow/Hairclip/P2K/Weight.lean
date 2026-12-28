import CWFlow.Hairclip.P2.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# P2K: the weight of `P2NEW/FORMS.md` (version 2)

`w = r²`, `r = exp(½∫₀ˣ φ)`, `φ = w′/w = −H` on `[0, 16]`, `φ = −(5/2)/x` for `x ≥ 16`; `H` is continuous and piecewise linear with
`H(0, 2, 4, 6, 8, 10, 13, 16) = 0, 9/20, 1/2, 7/10, 3/5, 13/20, 3/5, 5/32` (`Hw_nodes`), written as a sum of hinges.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

/-- The hinge `(x − a)₊`. -/
def hg (a x : ℝ) : ℝ := max (x - a) 0
/-- Its right derivative. -/
def hg1 (a x : ℝ) : ℝ := if a ≤ x then 1 else 0

def Hw (x : ℝ) : ℝ := 9 / 40 * x - 1 / 5 * hg 2 x + 3 / 40 * hg 4 x - 3 / 20 * hg 6 x + 3 / 40 * hg 8 x - 1 / 24 * hg 10 x - 21 / 160 * hg 13 x
def Hw1 (x : ℝ) : ℝ := 9 / 40 - 1 / 5 * hg1 2 x + 3 / 40 * hg1 4 x - 3 / 20 * hg1 6 x + 3 / 40 * hg1 8 x - 1 / 24 * hg1 10 x - 21 / 160 * hg1 13 x

/-- `φ = w′/w`. -/
def phW (x : ℝ) : ℝ := -(Hw (min x 16) * (16 / max x 16))
/-- The right derivative of `φ`. -/
def ph1W (x : ℝ) : ℝ := if x < 16 then -Hw1 x else 5 / 2 / x ^ 2
/-- `r = w^{1/2}`. -/
def rW (x : ℝ) : ℝ := exp (1 / 2 * ∫ y in (0 : ℝ)..x, phW y)

theorem Hw_nodes : Hw 0 = 0 ∧ Hw 2 = 9 / 20 ∧ Hw 4 = 1 / 2 ∧ Hw 6 = 7 / 10 ∧ Hw 8 = 3 / 5 ∧ Hw 10 = 13 / 20 ∧ Hw 13 = 3 / 5 ∧ Hw 16 = 5 / 32 := by
  unfold Hw hg; norm_num

theorem hg_cont (a : ℝ) : Continuous (hg a) := by unfold hg; fun_prop

theorem Hw_cont : Continuous Hw := by
  have h := hg_cont
  unfold Hw
  fun_prop

theorem phW_cont : Continuous phW := by
  have h := Hw_cont
  unfold phW
  refine ((h.comp (continuous_id.min continuous_const)).mul (continuous_const.div (continuous_id.max continuous_const) fun x => ?_)).neg
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

theorem hg_rd (a x : ℝ) : HasDerivWithinAt (hg a) (hg1 a x) (Ioi x) x := by
  unfold hg hg1
  split_ifs with h
  · refine (((hasDerivAt_id x).sub_const a).hasDerivWithinAt).congr (fun y hy => ?_) ?_
    · exact max_eq_left (sub_nonneg.2 (h.trans (le_of_lt hy)))
    · exact max_eq_left (sub_nonneg.2 h)
  · push Not at h
    refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds h] with y hy
    exact max_eq_right (sub_nonpos.2 (le_of_lt hy))

theorem Hw_rd (x : ℝ) : HasDerivWithinAt Hw (Hw1 x) (Ioi x) x := by
  have e : ∀ a : ℝ, HasDerivWithinAt (hg a) (hg1 a x) (Ioi x) x := fun a => hg_rd a x
  have i : HasDerivWithinAt (fun y : ℝ => 9 / 40 * y) (9 / 40) (Ioi x) x := by
    simpa using ((hasDerivAt_id x).const_mul (9 / 40 : ℝ)).hasDerivWithinAt (s := Ioi x)
  exact ((((((i.sub ((e 2).const_mul _)).add ((e 4).const_mul _)).sub ((e 6).const_mul _)).add ((e 8).const_mul _)).sub
    ((e 10).const_mul _)).sub ((e 13).const_mul _))

theorem phW_lt {x : ℝ} (h : x ≤ 16) : phW x = -Hw x := by
  unfold phW; rw [min_eq_left h, max_eq_right h]; norm_num

theorem phW_ge {x : ℝ} (h : 16 ≤ x) : phW x = -(5 / 2 / x) := by
  unfold phW; rw [min_eq_right h, max_eq_left h, Hw_nodes.2.2.2.2.2.2.2]
  have : x ≠ 0 := by positivity
  field_simp; norm_num

theorem phW_rd (x : ℝ) : HasDerivWithinAt phW (ph1W x) (Ioi x) x := by
  unfold ph1W
  split_ifs with h
  · refine (Hw_rd x).neg.congr_of_eventuallyEq ?_ (phW_lt h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
    exact phW_lt (le_of_lt hy)
  · push Not at h
    have hx : x ≠ 0 := by positivity
    have d : HasDerivAt (fun y : ℝ => -(5 / 2 / y)) (5 / 2 / x ^ 2) x :=
      ((hasDerivAt_const x (5 / 2 : ℝ)).div (hasDerivAt_id x) hx).neg.congr_deriv (by simp only [id]; ring)
    exact d.hasDerivWithinAt.congr (fun y hy => phW_ge (h.trans (le_of_lt hy))) (phW_ge h)

theorem hg1_meas (a : ℝ) : Measurable (hg1 a) := Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem ph1W_int (X : ℝ) : IntegrableOn ph1W (Icc 0 X) := by
  have m : Measurable ph1W := by
    have h := hg1_meas
    refine Measurable.ite measurableSet_Iio ?_ (by fun_prop)
    unfold Hw1
    fun_prop
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) m.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold ph1W
  split_ifs with h
  · unfold Hw1 hg1
    constructor <;> split_ifs <;> linarith
  · push Not at h
    have : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have h1 : 5 / 2 / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h0 : (0 : ℝ) ≤ 5 / 2 / x ^ 2 := by positivity
    constructor <;> linarith

theorem rW_der (x : ℝ) : HasDerivAt rW (phW x / 2 * rW x) x := by
  have h := ((phW_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (1 / 2)).exp
  exact h.congr_deriv (by unfold rW; ring)

theorem rW_pos (x : ℝ) : 0 < rW x := exp_pos _

theorem rW_zero : rW 0 = 1 := by simp [rW]

/-! ### The outer closed form -/

theorem hg_sq (a x : ℝ) : HasDerivAt (fun y => hg a y ^ 2 / 2) (hg a x) x := by
  rcases lt_trichotomy x a with h | h | h
  · have e : hg a x = 0 := max_eq_right (sub_nonpos.2 h.le)
    rw [e]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [hg, max_eq_right (sub_nonpos.2 (le_of_lt (mem_Iio.1 hy)))]
  · subst h
    have e : hg x x = 0 := by simp [hg]
    rw [e, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [e, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℝ => y ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
      have : hg x (x + y) = max y 0 := by simp [hg]
      rw [this, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy]; linarith [sq_nonneg y]
      · rw [max_eq_left hy]; linarith [sq_nonneg y]
    · exact Asymptotics.isLittleO_pow_id one_lt_two
  · have e : hg a x = x - a := max_eq_left (sub_nonneg.2 h.le)
    rw [e]
    have d : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / 2) (x - a) x :=
      ((((hasDerivAt_id x).sub_const a).pow 2).div_const 2).congr_deriv (by simp)
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [hg, max_eq_left (sub_nonneg.2 (le_of_lt (mem_Ioi.1 hy)))]

/-- `−log w(16) = 8.159375`. -/
theorem int16 : ∫ y in (0 : ℝ)..16, phW y = -(5222 / 640) := by
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := 16) (f := fun y => -(9 / 40 * (y ^ 2 / 2) - 1 / 5 * (hg 2 y ^ 2 / 2) + 3 / 40 * (hg 4 y ^ 2 / 2)
      - 3 / 20 * (hg 6 y ^ 2 / 2) + 3 / 40 * (hg 8 y ^ 2 / 2) - 1 / 24 * (hg 10 y ^ 2 / 2) - 21 / 160 * (hg 13 y ^ 2 / 2))) (f' := phW)
    (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [phW_lt hx.2]
      have i : HasDerivAt (fun y : ℝ => 9 / 40 * (y ^ 2 / 2)) (9 / 40 * x) x :=
        (((hasDerivAt_pow 2 x).div_const 2).const_mul (9 / 40)).congr_deriv (by push_cast; ring)
      exact ((((((i.sub ((hg_sq 2 x).const_mul _)).add ((hg_sq 4 x).const_mul _)).sub ((hg_sq 6 x).const_mul _)).add ((hg_sq 8 x).const_mul _)).sub
        ((hg_sq 10 x).const_mul _)).sub ((hg_sq 13 x).const_mul _)).neg)
    (phW_cont.intervalIntegrable _ _)
  rw [key]
  unfold hg
  norm_num

/-- `r(x)⁴ x⁵ = w(16)² 16⁵` for `x ≥ 16`: the weight is `w(16) (16/x)^{5/2}`. -/
theorem rW_outer {x : ℝ} (hx : 16 ≤ x) : rW x ^ 4 * x ^ 5 = exp (-(5222 / 320)) * 16 ^ 5 := by
  have x0 : 0 < x := by positivity
  have h2 : ∫ y in (16 : ℝ)..x, phW y = -(5 / 2) * log (x / 16) := by
    have e : ∫ y in (16 : ℝ)..x, phW y = ∫ y in (16 : ℝ)..x, -(5 / 2) * y⁻¹ :=
      integral_congr fun y hy => by rw [uIcc_of_le hx] at hy; simp only [phW_ge hy.1]; rw [div_eq_mul_inv]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) x0]
  have h1 : ∫ y in (0 : ℝ)..x, phW y = -(5222 / 640) - 5 / 2 * log (x / 16) := by
    rw [← integral_add_adjacent_intervals (phW_cont.intervalIntegrable 0 16) (phW_cont.intervalIntegrable 16 x), int16, h2]; ring
  have h3 : rW x ^ 4 = exp (-(5222 / 320)) * (exp (log (x / 16)) ^ 5)⁻¹ := by
    unfold rW
    rw [h1, ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, ← exp_add]
    congr 1; push_cast; ring
  rw [h3, exp_log (by positivity)]
  have := x0.ne'
  field_simp

/-- `1024 w(16) ≤ 0.293`, in squared form. -/
theorem w16_bd : exp (-(5222 / 320)) * 16 ^ 5 ≤ (293 / 1000 : ℝ) ^ 2 := by
  have h1 : (2.7182818283 : ℝ) ^ 16 ≤ exp 16 := by
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 16
    rwa [← exp_nat_mul, show ((16 : ℕ) : ℝ) * 1 = 16 by norm_num] at this
  have h2 : (1 + 51 / 160 + (51 / 160) ^ 2 / 2 + (51 / 160) ^ 3 / 6 : ℝ) ≤ exp (51 / 160) := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 51 / 160 by norm_num) 4
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h3 : exp (5222 / 320) = exp 16 * exp (51 / 160) := by rw [← exp_add]; norm_num
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), h3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le) (by norm_num))
  norm_num

/-- `w x² √x ≤ 0.293` for `x ≥ 16`. -/
theorem w_outer_le {x : ℝ} (hx : 16 ≤ x) : (rW x ^ 2 * x ^ 2) * √x ≤ 293 / 1000 := by
  have x0 : 0 < x := by positivity
  refine le_of_sq_le_sq ?_ (by norm_num)
  have e : ((rW x ^ 2 * x ^ 2) * √x) ^ 2 = rW x ^ 4 * x ^ 5 := by
    rw [mul_pow, sq_sqrt x0.le]; ring
  rw [e, rW_outer hx]
  exact w16_bd

/-- info: 'CWFlow.Hairclip.P2K.w_outer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w_outer_le

end CWFlow.Hairclip.P2K
