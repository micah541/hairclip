import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Z4 (v2c), step 5: `L²` tools on a ray window

Unit Z4P. Mathlib only. `l2_mink` (Minkowski for continuous functions on `[c, d]` with `|F| ≤ a + b`),
`int_inv4_le` (`∫_c^d (K/y²)² ≤ K² (y₀⁻³ − y₁⁻³)/3`), `int_zlog_le` (`∫_c^d (z(ln y)/y²)² ≤ y₀⁻³ ∫_{ln c}^{ln d} z²`),
and `ywin_bound`, the `L²` norm of `ψ ≤ (|z₂(ln y)| + |z₁(ln y)| + K)/y²` on a window
(`Zone3V2.nWin` in ray units).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

/-- **Minkowski on `[c, d]`**: `|F| ≤ a + b` with `a, b ≥ 0`, all continuous, gives
`‖F‖₂ ≤ ‖a‖₂ + ‖b‖₂`. -/
theorem l2_mink {c d : ℝ} (hcd : c ≤ d) {F a b : ℝ → ℝ} (hF : ContinuousOn F (Icc c d))
    (ha : ContinuousOn a (Icc c d)) (hb : ContinuousOn b (Icc c d))
    (hpt : ∀ x ∈ Icc c d, |F x| ≤ a x + b x) (ha0 : ∀ x ∈ Icc c d, 0 ≤ a x)
    (hb0 : ∀ x ∈ Icc c d, 0 ≤ b x) :
    √(∫ x in c..d, F x ^ 2) ≤ √(∫ x in c..d, a x ^ 2) + √(∫ x in c..d, b x ^ 2) := by
  have hii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc c d) → IntervalIntegrable f volume c d := fun hf =>
    hf.intervalIntegrable_of_Icc hcd
  have ia2 : IntervalIntegrable (fun x => a x ^ 2) volume c d := hii (ha.pow 2)
  have ib2 : IntervalIntegrable (fun x => b x ^ 2) volume c d := hii (hb.pow 2)
  have iab : IntervalIntegrable (fun x => a x * b x) volume c d := hii (ha.mul hb)
  set A := ∫ x in c..d, a x ^ 2
  set Bb := ∫ x in c..d, b x ^ 2
  set I := ∫ x in c..d, a x * b x
  have hA0 : 0 ≤ A := integral_nonneg hcd fun x _ => sq_nonneg _
  have hB0 : 0 ≤ Bb := integral_nonneg hcd fun x _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + Bb := by
    intro t
    have h1 : 0 ≤ ∫ x in c..d, (t * a x - b x) ^ 2 := integral_nonneg hcd fun x _ => sq_nonneg _
    have e : (fun x => (t * a x - b x) ^ 2) =
        fun x => (t * t) * a x ^ 2 + (-(2 * t) * (a x * b x) + b x ^ 2) := by funext x; ring
    rw [e, integral_add (ia2.const_mul _) ((iab.const_mul _).add ib2), integral_add (iab.const_mul _) ib2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * Bb := by linarith
  have hI : I ≤ √A * √Bb := by
    calc I ≤ |I| := le_abs_self I
      _ ≤ √(A * Bb) := Real.abs_le_sqrt hI2
      _ = √A * √Bb := Real.sqrt_mul hA0 _
  have hFint : ∫ x in c..d, F x ^ 2 ≤ ∫ x in c..d, (a x + b x) ^ 2 := by
    refine integral_mono_on hcd (hii (hF.pow 2)) (hii ((ha.add hb).pow 2)) fun x hx => ?_
    rw [← sq_abs (F x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
  have e2 : ∫ x in c..d, (a x + b x) ^ 2 = A + 2 * I + Bb := by
    have e : (fun x => (a x + b x) ^ 2) = fun x => a x ^ 2 + (2 * (a x * b x) + b x ^ 2) := by
      funext x; ring
    rw [e, integral_add ia2 ((iab.const_mul _).add ib2), integral_add (iab.const_mul _) ib2, intervalIntegral.integral_const_mul]
    ring
  have hsA := Real.sq_sqrt hA0
  have hsB := Real.sq_sqrt hB0
  have hbound : ∫ x in c..d, F x ^ 2 ≤ (√A + √Bb) ^ 2 := by
    rw [e2] at hFint; nlinarith
  calc √(∫ x in c..d, F x ^ 2) ≤ √((√A + √Bb) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = √A + √Bb := Real.sqrt_sq (by positivity)

/-- `∫_c^d (K/y²)² ≤ K² (y₀⁻³ − y₁⁻³)/3` for `0 < y₀ ≤ c ≤ d ≤ y₁`. -/
theorem int_inv4_le {y0 y1 c d K : ℝ} (hy0 : 0 < y0) (hc : y0 ≤ c) (hcd : c ≤ d) (hd : d ≤ y1) :
    ∫ y in c..d, (K / y ^ 2) ^ 2 ≤ K ^ 2 * ((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3) := by
  have hc0 : 0 < c := hy0.trans_le hc
  have hder : ∀ y ∈ uIcc c d, HasDerivAt (fun y => -(K ^ 2 / 3) * (y ^ 3)⁻¹) ((K / y ^ 2) ^ 2) y := by
    intro y hy
    rw [uIcc_of_le hcd] at hy
    have hy0' : 0 < y := hc0.trans_le hy.1
    have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy0'.ne'
    have h := ((hasDerivAt_pow 3 y).inv hy3).const_mul (-(K ^ 2 / 3))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    field_simp
  have hcont : ContinuousOn (fun y => (K / y ^ 2) ^ 2) (uIcc c d) := by
    rw [uIcc_of_le hcd]
    exact ContinuousOn.pow (continuousOn_const.div (continuousOn_id.pow 2) fun y hy =>
      pow_ne_zero 2 (hc0.trans_le hy.1).ne') 2
  rw [integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)]
  have hd0 : 0 < d := hc0.trans_le hcd
  have h1 : 1 / c ^ 3 ≤ 1 / y0 ^ 3 := one_div_le_one_div_of_le (pow_pos hy0 3) (pow_le_pow_left₀ hy0.le hc 3)
  have h2 : 1 / y1 ^ 3 ≤ 1 / d ^ 3 := one_div_le_one_div_of_le (pow_pos hd0 3) (pow_le_pow_left₀ hd0.le hd 3)
  have e : -(K ^ 2 / 3) * (d ^ 3)⁻¹ - -(K ^ 2 / 3) * (c ^ 3)⁻¹ = K ^ 2 * ((1 / c ^ 3 - 1 / d ^ 3) / 3) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)

/-- `∫_c^d (z(ln y)/y²)² ≤ y₀⁻³ ∫_{ln c}^{ln d} z²` for `0 < y₀ ≤ c ≤ d`. -/
theorem int_zlog_le {y0 c d : ℝ} {z : ℝ → ℝ} (hy0 : 0 < y0) (hc : y0 ≤ c) (hcd : c ≤ d)
    (hz : ContinuousOn z (Icc (Real.log c) (Real.log d))) :
    ∫ y in c..d, (z (Real.log y) / y ^ 2) ^ 2 ≤ 1 / y0 ^ 3 * ∫ s in Real.log c..Real.log d, z s ^ 2 := by
  have hc0 : 0 < c := hy0.trans_le hc
  have hd0 : 0 < d := hc0.trans_le hcd
  have hl : Real.log c ≤ Real.log d := Real.log_le_log hc0 hcd
  set g : ℝ → ℝ := fun y => (z (Real.log y) / y ^ 2) ^ 2
  have himg : Real.exp '' uIcc (Real.log c) (Real.log d) ⊆ Icc c d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le hl] at hx
    exact ⟨by rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr hx.1,
      by rw [← Real.exp_log hd0]; exact Real.exp_le_exp.mpr hx.2⟩
  have hgc0 : ContinuousOn g (Icc c d) := by
    refine ContinuousOn.pow (ContinuousOn.div ?_ (continuousOn_id.pow 2) fun y hy =>
      pow_ne_zero 2 (hc0.trans_le hy.1).ne') 2
    refine hz.comp (Real.continuousOn_log.mono fun y hy => ?_) fun y hy => ?_
    · exact (hc0.trans_le hy.1).ne'
    · exact ⟨Real.log_le_log hc0 hy.1, Real.log_le_log (hc0.trans_le hy.1) hy.2⟩
  have hcv := integral_comp_mul_deriv'' (f := Real.exp) (f' := Real.exp) (g := g) (a := Real.log c)
    (b := Real.log d) Real.continuous_exp.continuousOn
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.continuous_exp.continuousOn (hgc0.mono himg)
  rw [Real.exp_log hc0, Real.exp_log hd0] at hcv
  rw [← hcv]
  have hpt : ∀ s ∈ Icc (Real.log c) (Real.log d), (g ∘ Real.exp) s * Real.exp s ≤ 1 / y0 ^ 3 * z s ^ 2 := by
    intro s hs
    simp only [g, Function.comp, Real.log_exp]
    have he : 0 < Real.exp s := Real.exp_pos s
    have hey : y0 ≤ Real.exp s := by
      calc y0 ≤ c := hc
        _ = Real.exp (Real.log c) := (Real.exp_log hc0).symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
    have e : (z s / Real.exp s ^ 2) ^ 2 * Real.exp s = z s ^ 2 * (1 / Real.exp s ^ 3) := by
      field_simp
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (pow_pos hy0 3)
      (pow_le_pow_left₀ hy0.le hey 3)) (sq_nonneg _)
  have hzc : ContinuousOn (fun s => z s ^ 2) (Icc (Real.log c) (Real.log d)) := hz.pow 2
  have hgc : ContinuousOn (fun s => (g ∘ Real.exp) s * Real.exp s) (Icc (Real.log c) (Real.log d)) := by
    refine ContinuousOn.mul ?_ Real.continuous_exp.continuousOn
    have e : (g ∘ Real.exp) = fun s => (z s / Real.exp s ^ 2) ^ 2 := by
      funext s; simp [g, Real.log_exp]
    rw [e]
    exact (hz.div (Real.continuous_exp.continuousOn.pow 2) fun s _ => pow_ne_zero 2 (Real.exp_pos s).ne').pow 2
  calc ∫ s in Real.log c..Real.log d, (g ∘ Real.exp) s * Real.exp s
      ≤ ∫ s in Real.log c..Real.log d, 1 / y0 ^ 3 * z s ^ 2 :=
        integral_mono_on hl (hgc.intervalIntegrable_of_Icc hl)
          ((hzc.const_mul _).intervalIntegrable_of_Icc hl) hpt
    _ = 1 / y0 ^ 3 * ∫ s in Real.log c..Real.log d, z s ^ 2 := intervalIntegral.integral_const_mul _ _

/-- **The `L²` norm of `ψ` on a ray window.** If `0 ≤ ψ(y) ≤ (|z₂(ln y)| + |z₁(ln y)| + K)/y²` on `[c, d]`,
`y₀ ≤ c ≤ d ≤ y₁`, and `∫_{ln c}^{ln d} z_j² ≤ E_j`, then
`‖ψ‖_{L²(c,d)} ≤ (√E₂ + √E₁)/(y₀√y₀) + K √((y₀⁻³ − y₁⁻³)/3)`. -/
theorem ywin_bound {y0 y1 c d K E1 E2 : ℝ} {ψ z1 z2 : ℝ → ℝ} (hy0 : 0 < y0) (hc : y0 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ y1) (hK : 0 ≤ K) (hψ : ContinuousOn ψ (Icc c d))
    (hz1 : ContinuousOn z1 (Icc (Real.log c) (Real.log d)))
    (hz2 : ContinuousOn z2 (Icc (Real.log c) (Real.log d)))
    (hpt : ∀ y ∈ Icc c d, |ψ y| ≤ |z2 (Real.log y)| / y ^ 2 + |z1 (Real.log y)| / y ^ 2 + K / y ^ 2)
    (hE1 : ∫ s in Real.log c..Real.log d, z1 s ^ 2 ≤ E1) (hE2 : ∫ s in Real.log c..Real.log d, z2 s ^ 2 ≤ E2) :
    √(∫ y in c..d, ψ y ^ 2) ≤ (√E2 + √E1) / (y0 * √y0) + K * √((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3) := by
  have hc0 : 0 < c := hy0.trans_le hc
  have hpos : ∀ y ∈ Icc c d, 0 < y := fun y hy => hc0.trans_le hy.1
  have hzl : ∀ {z : ℝ → ℝ}, ContinuousOn z (Icc (Real.log c) (Real.log d)) →
      ContinuousOn (fun y => |z (Real.log y)| / y ^ 2) (Icc c d) := fun hz =>
    ((hz.comp (Real.continuousOn_log.mono fun y hy => (hpos y hy).ne') fun y hy =>
      ⟨Real.log_le_log hc0 hy.1, Real.log_le_log (hpos y hy) hy.2⟩).abs.div (continuousOn_id.pow 2)
      fun y hy => (pow_pos (hpos y hy) 2).ne')
  have hKc : ContinuousOn (fun y => K / y ^ 2) (Icc c d) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun y hy => (pow_pos (hpos y hy) 2).ne'
  have hnz : ∀ {z : ℝ → ℝ}, ∀ y ∈ Icc c d, 0 ≤ |z (Real.log y)| / y ^ 2 := fun y _ =>
    div_nonneg (abs_nonneg _) (sq_nonneg _)
  have h1 := l2_mink hcd hψ ((hzl hz2).add (hzl hz1)) hKc (fun y hy => by
      show |ψ y| ≤ (|z2 (Real.log y)| / y ^ 2 + |z1 (Real.log y)| / y ^ 2) + K / y ^ 2
      exact hpt y hy)
    (fun y hy => add_nonneg (hnz y hy) (hnz y hy)) (fun y _ => div_nonneg hK (sq_nonneg _))
  have h2 := l2_mink hcd ((hzl hz2).add (hzl hz1)) (hzl hz2) (hzl hz1)
    (fun y hy => by
      show |(|z2 (Real.log y)| / y ^ 2 + |z1 (Real.log y)| / y ^ 2)| ≤ _
      rw [abs_of_nonneg (add_nonneg (hnz y hy) (hnz y hy))])
    hnz hnz
  have hy03 : 0 < y0 ^ 3 := pow_pos hy0 3
  have hsq : √(1 / y0 ^ 3) = 1 / (y0 * √y0) := by
    rw [Real.sqrt_div' _ hy03.le, Real.sqrt_one, show y0 ^ 3 = y0 ^ 2 * y0 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy0.le]
  have hz : ∀ {z : ℝ → ℝ} {E : ℝ}, ContinuousOn z (Icc (Real.log c) (Real.log d)) →
      ∫ s in Real.log c..Real.log d, z s ^ 2 ≤ E →
      √(∫ y in c..d, (|z (Real.log y)| / y ^ 2) ^ 2) ≤ √E / (y0 * √y0) := by
    intro z E hzc hE
    have e : ∀ y, (|z (Real.log y)| / y ^ 2) ^ 2 = (z (Real.log y) / y ^ 2) ^ 2 := fun y => by
      rw [div_pow, div_pow, sq_abs]
    simp_rw [e]
    have := int_zlog_le hy0 hc hcd hzc
    have hl : Real.log c ≤ Real.log d := Real.log_le_log hc0 hcd
    have hE0 : 0 ≤ ∫ s in Real.log c..Real.log d, z s ^ 2 := integral_nonneg hl fun s _ => sq_nonneg _
    calc √(∫ y in c..d, (z (Real.log y) / y ^ 2) ^ 2) ≤ √(1 / y0 ^ 3 * E) :=
          Real.sqrt_le_sqrt (this.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
      _ = √E / (y0 * √y0) := by
          rw [Real.sqrt_mul (by positivity), hsq]; ring
  have hKb : √(∫ y in c..d, (K / y ^ 2) ^ 2) ≤ K * √((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3) := by
    have := int_inv4_le (K := K) hy0 hc hcd hd
    calc √(∫ y in c..d, (K / y ^ 2) ^ 2) ≤ √(K ^ 2 * ((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3)) := Real.sqrt_le_sqrt this
      _ = K * √((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  have h3 := hz hz2 hE2
  have h4 := hz hz1 hE1
  have : (√E2 + √E1) / (y0 * √y0) = √E2 / (y0 * √y0) + √E1 / (y0 * √y0) := add_div _ _ _
  linarith

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.ywin_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ywin_bound

end CWFlow.Hairclip.Zone3V2.Z4
