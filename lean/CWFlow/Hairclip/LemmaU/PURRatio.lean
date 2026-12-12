import CWFlow.Hairclip.LemmaU.PUCubic

/-!
# Lemma U: Lean proof of `QLink.R_ratio` from `QLink.L_max` (`PURRatio`)

Closes `R_W4LU` F-1 (`QHLink.lean:125–126`): `QLink QHair`'s `L_max` conjunct
(`|deriv (XiIn w gU) s / XiIn w gU s| ≤ L_max` on `Icc (ln 28) (ln 56)`, `0 ≤ w`)
implies `kRatio (w, s1, s2) = XiIn w gU s1 / XiIn w gU s2 ≤ exp(L_max * ln 2) ≤ QHair.R_ratio`
on `RatioDom`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open NumUHair WJ Cubic

/-- Smoothness of `XiIn w gU` on `ℝ`. -/
theorem contDiff_XiIn (w : ℝ) : ContDiff ℝ ∞ (XiIn w gU) := by
  have e : XiIn w gU = fun s => Real.exp (-(4 * s)) * ThPhi (w + Real.log 56) s := by
    funext s
    show Real.exp (-(4 * s)) * ThPhiIn w gU s = _
    rw [ThPhi_eq_ThPhiIn, add_sub_cancel_right]
  rw [e]
  exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-(4 * s))).mul (contDiff_ThPhi _)

/-- `d/ds ln (XiIn w gU s) = LIn w gU s`. -/
theorem hasDerivAt_log_XiIn (w s : ℝ) :
    HasDerivAt (fun x => Real.log (XiIn w gU x)) (LIn w gU s) s := by
  have hd : HasDerivAt (XiIn w gU) (deriv (XiIn w gU) s) s :=
    ((contDiff_XiIn w).differentiable (by simp) s).hasDerivAt
  simpa only [LIn] using hd.log (XiIn_pos' w s).ne'

/-- Mean-value bound on `ln (XiIn w gU)`: `kRatio ≤ exp (L * ln 2)` from `L_max ≤ L`. -/
theorem R_ratio_of_L_max_gen {L : ℝ} (hL : PwLe kLmax InnerDomU L) :
    ∀ p ∈ RatioDom, kRatio p ≤ Real.exp (L * Real.log 2) := by
  rintro ⟨w, s1, s2⟩ ⟨hw, hs1, hs2⟩
  have hL0 : 0 ≤ L := by
    have h0 := hL (Real.log 28, 0) ⟨⟨le_rfl, log28_lt_log56.le⟩, le_rfl⟩
    exact (abs_nonneg _).trans h0
  have hd : ∀ x ∈ Icc (Real.log 28) (Real.log 56),
      HasDerivWithinAt (fun y => Real.log (XiIn w gU y)) (LIn w gU x) (Icc (Real.log 28) (Real.log 56)) x :=
    fun x _ => (hasDerivAt_log_XiIn w x).hasDerivWithinAt
  have hb : ∀ x ∈ Icc (Real.log 28) (Real.log 56), ‖LIn w gU x‖ ≤ L := fun x hx => by
    rw [Real.norm_eq_abs]
    exact hL (x, w) ⟨hx, hw⟩
  have hmvt := (convex_Icc (Real.log 28) (Real.log 56)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb hs2 hs1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist : |s1 - s2| ≤ Real.log 2 := by
    rw [abs_le, ← log56_sub_log28]
    exact ⟨by linarith [hs1.1, hs2.2], by linarith [hs1.2, hs2.1]⟩
  have hdiff : Real.log (XiIn w gU s1) - Real.log (XiIn w gU s2) ≤ L * Real.log 2 := by
    have h1 := (abs_le.1 hmvt).2
    have h2 : L * |s1 - s2| ≤ L * Real.log 2 := mul_le_mul_of_nonneg_left hdist hL0
    linarith
  have hk : kRatio (w, s1, s2) = Real.exp (Real.log (XiIn w gU s1) - Real.log (XiIn w gU s2)) := by
    simp only [kRatio]
    rw [Real.exp_sub, Real.exp_log (XiIn_pos' w s1), Real.exp_log (XiIn_pos' w s2)]
  rw [hk]
  exact Real.exp_le_exp.2 hdiff

/-- Explicit Taylor upper bound `exp (QHair.L_max * ln 2) ≤ QHair.R_ratio` (`3.43119 * ln 2`, room `~3.5e-6`). -/
theorem exp_Lmax_log2_le : Real.exp (QHair.L_max * Real.log 2) ≤ QHair.R_ratio := by
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hy_le : QHair.L_max * Real.log 2 ≤ (4 : ℕ) * (59458 / 100000 : ℝ) := by
    have hL : QHair.L_max = 3.43119 := rfl
    rw [hL]
    push_cast
    linarith
  have hb := Real.exp_bound (x := (59458 / 100000 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 10) (by norm_num)
  have h2 := (abs_le.1 hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hexp_u : Real.exp (59458 / 100000 : ℝ) ≤ 181227 / 100000 := by linarith
  have hpow : Real.exp (59458 / 100000 : ℝ) ^ 4 ≤ (181227 / 100000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_u 4
  have hR : (181227 / 100000 : ℝ) ^ 4 ≤ QHair.R_ratio := by
    have hRq : QHair.R_ratio = 1.07868e1 := rfl
    rw [hRq]; norm_num
  calc Real.exp (QHair.L_max * Real.log 2)
      ≤ Real.exp ((4 : ℕ) * (59458 / 100000 : ℝ)) := Real.exp_le_exp.2 hy_le
    _ = Real.exp (59458 / 100000 : ℝ) ^ 4 := Real.exp_nat_mul _ 4
    _ ≤ (181227 / 100000 : ℝ) ^ 4 := hpow
    _ ≤ QHair.R_ratio := hR

/-- **`QLink.R_ratio` proved in Lean from `QLink.L_max`** (discharges `R_W4LU` F-1 / route `[L]`). -/
theorem R_ratio_of_L_max (hL : PwLe kLmax InnerDomU QHair.L_max) :
    PwLe kRatio RatioDom QHair.R_ratio :=
  fun p hp => (R_ratio_of_L_max_gen hL p hp).trans exp_Lmax_log2_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.R_ratio_of_L_max_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms R_ratio_of_L_max_gen
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.R_ratio_of_L_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms R_ratio_of_L_max

end CWFlow.Hairclip.Step3.LemmaU.PU
