import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# M6b, part 2: the step-plus-tail majorant of a sweep list

A sweep list `G_i` bounds a profile on the cells `u ∈ [s_i, s_{i+1})` (`u = t − τ_ρ`, `s_i = ln(Y_i/y_c)/c`), and `T e^{−κ(u − s_n)}`
beyond `s_n`. The **nonincreasing majorant**
`M̂(u) = T·min(1, e^{−κ(u−s_n)}) + Σ_{i∈[i₀,n)} (G_i − G_{i+1}) 1[u < s_{i+1}]` (with `G_n := T`) is, by construction, a sum of
nonnegative antitone pieces; it equals `≥ G_k` on the cell `k`, and `∫_0^U M̂ ≤ Σ G_i(s_{i+1} − s_i) + T/κ`
(Abel summation). This is the object fed to `ConvAbel.abel_antitone`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.ConvStep

theorem tele (f : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : ∑ i ∈ Finset.Ico k n, (f i - f (i + 1)) = f k - f n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

theorem abel_sum (G s : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    ∑ i ∈ Finset.Ico k n, (G i - G (i + 1)) * s (i + 1)
      = ∑ i ∈ Finset.Ico k n, G i * (s (i + 1) - s i) + G k * s k - G n * s n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, ih]; ring

/-- The step-plus-tail majorant. -/
def Mhat (Gt s : ℕ → ℝ) (i0 n : ℕ) (T κ : ℝ) (u : ℝ) : ℝ :=
  T * min 1 (Real.exp (-(κ * (u - s n))))
    + ∑ i ∈ Finset.Ico i0 n, (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u

variable {Gt s : ℕ → ℝ} {i0 n : ℕ} {T κ : ℝ}

theorem ind_antitone (c : ℝ) : Antitone fun u : ℝ => (Iio c).indicator (fun _ => (1 : ℝ)) u := by
  intro a b hab
  by_cases hb : b < c
  · have ha : a < c := lt_of_le_of_lt hab hb
    simp [Set.indicator, ha, hb]
  · by_cases ha : a < c <;> simp [Set.indicator, ha, hb]

theorem ind_nonneg (c u : ℝ) : 0 ≤ (Iio c).indicator (fun _ => (1 : ℝ)) u := by
  by_cases h : u < c <;> simp [Set.indicator, h]

theorem tail_antitone (hκ : 0 ≤ κ) :
    Antitone fun u : ℝ => min 1 (Real.exp (-(κ * (u - s n)))) := by
  intro a b hab
  refine min_le_min le_rfl (Real.exp_le_exp.2 ?_)
  nlinarith

theorem Mhat_antitone (hd : ∀ i ∈ Finset.Ico i0 n, Gt (i + 1) ≤ Gt i) (hT : 0 ≤ T) (hκ : 0 ≤ κ) :
    Antitone (Mhat Gt s i0 n T κ) := by
  intro a b hab
  unfold Mhat
  refine add_le_add (mul_le_mul_of_nonneg_left (tail_antitone hκ hab) hT) ?_
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (ind_antitone _ hab) (sub_nonneg.2 (hd i hi))

theorem Mhat_nonneg (hd : ∀ i ∈ Finset.Ico i0 n, Gt (i + 1) ≤ Gt i) (hT : 0 ≤ T) (u : ℝ) :
    0 ≤ Mhat Gt s i0 n T κ u := by
  unfold Mhat
  refine add_nonneg (mul_nonneg hT (le_min zero_le_one (Real.exp_pos _).le)) ?_
  exact Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (hd i hi)) (ind_nonneg _ _)

theorem exists_cell {s : ℕ → ℝ} {i0 : ℕ} :
    ∀ n, i0 ≤ n → (∀ i ∈ Finset.Ico i0 n, s i ≤ s (i + 1)) → ∀ u : ℝ, s i0 ≤ u → u < s n →
      ∃ k ∈ Finset.Ico i0 n, s k ≤ u ∧ u < s (k + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _ u h0 hu; exact absurd (lt_of_le_of_lt h0 hu) (lt_irrefl _)
  | succ n hn ih =>
    intro hs u h0 hu
    by_cases hlt : u < s n
    · obtain ⟨k, hk, h1, h2⟩ := ih (fun i hi => hs i (by
        simp only [Finset.mem_Ico] at hi ⊢; omega)) u h0 hlt
      exact ⟨k, by simp only [Finset.mem_Ico] at hk ⊢; omega, h1, h2⟩
    · exact ⟨n, by simp [Finset.mem_Ico, hn], not_lt.1 hlt, hu⟩

theorem step_of_mono (hm : MonotoneOn s (Icc i0 n)) : ∀ i ∈ Finset.Ico i0 n, s i ≤ s (i + 1) := by
  intro i hi
  simp only [Finset.mem_Ico] at hi
  exact hm ⟨hi.1, by omega⟩ ⟨by omega, by omega⟩ (Nat.le_succ i)

/-- On the cell `k`, `M̂ ≥ G_k`. -/
theorem Mhat_ge_cell (hm : MonotoneOn s (Icc i0 n)) (hd : ∀ i ∈ Finset.Ico i0 n, Gt (i + 1) ≤ Gt i) (_hT : 0 ≤ T)
    (hκ : 0 ≤ κ) (hGn : Gt n = T) {k : ℕ} (hk : k ∈ Finset.Ico i0 n) {u : ℝ} (hu : u < s (k + 1)) :
    Gt k ≤ Mhat Gt s i0 n T κ u := by
  have hkn : k + 1 ≤ n := by simp only [Finset.mem_Ico] at hk; omega
  have hk0 : i0 ≤ k := by simp only [Finset.mem_Ico] at hk; omega
  have hsn : u < s n := lt_of_lt_of_le hu (hm ⟨by omega, hkn⟩ ⟨by omega, le_rfl⟩ hkn)
  have hmin : min 1 (Real.exp (-(κ * (u - s n)))) = 1 := by
    refine min_eq_left ?_
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hsub : Finset.Ico k n ⊆ Finset.Ico i0 n := Finset.Ico_subset_Ico_left hk0
  have hact : ∀ i ∈ Finset.Ico k n, (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u = 1 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have : s (k + 1) ≤ s (i + 1) := hm ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    simp [Set.indicator, lt_of_lt_of_le hu this]
  unfold Mhat
  rw [hmin]
  have h1 : ∑ i ∈ Finset.Ico k n, (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u
      = Gt k - Gt n := by
    rw [← tele Gt (show k ≤ n by omega)]
    exact Finset.sum_congr rfl fun i hi => by rw [hact i hi, mul_one]
  have h2 : ∑ i ∈ Finset.Ico k n, (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u
      ≤ ∑ i ∈ Finset.Ico i0 n, (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (sub_nonneg.2 (hd i hi)) (ind_nonneg _ _)
  rw [h1] at h2
  rw [hGn] at h2
  linarith

/-- Beyond `s_n`, `M̂ ≥ T e^{−κ(u − s_n)}`. -/
theorem Mhat_ge_tail (hd : ∀ i ∈ Finset.Ico i0 n, Gt (i + 1) ≤ Gt i) (_hT : 0 ≤ T) (hκ : 0 ≤ κ) {u : ℝ}
    (hu : s n ≤ u) : T * Real.exp (-(κ * (u - s n))) ≤ Mhat Gt s i0 n T κ u := by
  unfold Mhat
  have hmin : min 1 (Real.exp (-(κ * (u - s n)))) = Real.exp (-(κ * (u - s n))) := by
    refine min_eq_right ?_
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  rw [hmin]
  have : 0 ≤ ∑ i ∈ Finset.Ico i0 n, (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (hd i hi)) (ind_nonneg _ _)
  linarith

/-! ### Integrals -/

theorem int_ind {c U : ℝ} (hc : 0 ≤ c) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, (Iio c).indicator (fun _ => (1 : ℝ)) u ≤ c := by
  rw [intervalIntegral.integral_of_le hU, setIntegral_indicator measurableSet_Iio]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  change (volume (Ioc 0 U ∩ Iio c)).toReal ≤ c
  have hm : (volume (Ioc 0 U ∩ Iio c)).toReal ≤ (volume (Ioc (0 : ℝ) c)).toReal :=
    ENNReal.toReal_mono (by simp) (measure_mono fun u hu => ⟨hu.1.1, hu.2.le⟩)
  rwa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc] at hm

theorem int_tail {T κ sn U : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hsn : 0 ≤ sn) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, T * min 1 (Real.exp (-(κ * (u - sn)))) ≤ T * sn + T / κ := by
  have hcont : Continuous fun u : ℝ => T * min 1 (Real.exp (-(κ * (u - sn)))) := by fun_prop
  have hle1 : ∀ u : ℝ, T * min 1 (Real.exp (-(κ * (u - sn)))) ≤ T := fun u =>
    by simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (Real.exp (-(κ * (u - sn))))) hT
  have hTk : 0 ≤ T / κ := div_nonneg hT hκ.le
  by_cases hUs : U ≤ sn
  · calc ∫ u in (0 : ℝ)..U, T * min 1 (Real.exp (-(κ * (u - sn)))) ≤ ∫ u in (0 : ℝ)..U, T :=
          intervalIntegral.integral_mono_on hU (hcont.intervalIntegrable _ _) (by simp)
            fun u _ => hle1 u
      _ = T * U := by simp [mul_comm]
      _ ≤ T * sn + T / κ := by nlinarith
  · push Not at hUs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := sn) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have h1 : ∫ u in (0 : ℝ)..sn, T * min 1 (Real.exp (-(κ * (u - sn)))) ≤ T * sn := by
      calc _ ≤ ∫ u in (0 : ℝ)..sn, T :=
            intervalIntegral.integral_mono_on hsn (hcont.intervalIntegrable _ _) (by simp)
              fun u _ => hle1 u
        _ = T * sn := by simp [mul_comm]
    have hF : ∀ u ∈ uIcc sn U, HasDerivAt (fun u : ℝ => -(T / κ) * Real.exp (-(κ * (u - sn))))
        (T * Real.exp (-(κ * (u - sn)))) u := by
      intro u _
      have h := (((hasDerivAt_id u).sub_const sn).const_mul κ).neg.exp.const_mul (-(T / κ))
      refine h.congr_deriv ?_
      have hκ0 : κ ≠ 0 := hκ.ne'
      simp only [id, Pi.neg_apply]
      field_simp
    have hint : IntervalIntegrable (fun u : ℝ => T * Real.exp (-(κ * (u - sn)))) volume sn U :=
      (by fun_prop : Continuous fun u : ℝ => T * Real.exp (-(κ * (u - sn)))).intervalIntegrable _ _
    have h2 : ∫ u in sn..U, T * min 1 (Real.exp (-(κ * (u - sn)))) ≤ T / κ := by
      calc ∫ u in sn..U, T * min 1 (Real.exp (-(κ * (u - sn))))
          ≤ ∫ u in sn..U, T * Real.exp (-(κ * (u - sn))) :=
            intervalIntegral.integral_mono_on hUs.le (hcont.intervalIntegrable _ _) hint fun u _ =>
              mul_le_mul_of_nonneg_left (min_le_right _ _) hT
        _ = (-(T / κ) * Real.exp (-(κ * (U - sn)))) - (-(T / κ) * Real.exp (-(κ * (sn - sn)))) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
        _ ≤ T / κ := by
            have : 0 ≤ T / κ * Real.exp (-(κ * (U - sn))) := mul_nonneg hTk (Real.exp_pos _).le
            simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
            nlinarith
    linarith

variable (Gt s i0 n T κ) in
/-- Integral of the majorant (Abel summation). -/
theorem int_Mhat (hm : MonotoneOn s (Icc i0 n)) (hd : ∀ i ∈ Finset.Ico i0 n, Gt (i + 1) ≤ Gt i) (hT : 0 ≤ T)
    (hκ : 0 < κ) (hGn : Gt n = T) (hs0 : s i0 = 0) (hi : i0 ≤ n) {U : ℝ} (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, Mhat Gt s i0 n T κ u ≤ ∑ i ∈ Finset.Ico i0 n, Gt i * (s (i + 1) - s i) + T / κ := by
  have hs_nonneg : ∀ j, i0 ≤ j → j ≤ n → 0 ≤ s j := fun j h1 h2 => by
    have := hm ⟨le_rfl, hi⟩ ⟨h1, h2⟩ h1
    linarith
  have htail_anti : Antitone fun u : ℝ => T * min 1 (Real.exp (-(κ * (u - s n)))) :=
    fun a b hab => mul_le_mul_of_nonneg_left (tail_antitone hκ.le hab) hT
  have hind_anti : ∀ i ∈ Finset.Ico i0 n, Antitone fun u : ℝ =>
      (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u := fun i hi a b hab =>
    mul_le_mul_of_nonneg_left (ind_antitone _ hab) (sub_nonneg.2 (hd i hi))
  have h1 : IntervalIntegrable (fun u : ℝ => T * min 1 (Real.exp (-(κ * (u - s n))))) volume 0 U :=
    htail_anti.intervalIntegrable
  have h2 : ∀ i ∈ Finset.Ico i0 n, IntervalIntegrable (fun u : ℝ =>
      (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u) volume 0 U :=
    fun i hi => (hind_anti i hi).intervalIntegrable
  have hsum_int : IntervalIntegrable (fun u => ∑ i ∈ Finset.Ico i0 n,
      (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u) volume 0 U :=
    (IntervalIntegrable.sum (Finset.Ico i0 n) h2).congr_ae
      (Filter.Eventually.of_forall fun u => by simp [Finset.sum_apply])
  unfold Mhat
  rw [intervalIntegral.integral_add h1 hsum_int, intervalIntegral.integral_finsetSum h2]
  have hsn : 0 ≤ s n := hs_nonneg n hi le_rfl
  have ht := int_tail hT hκ hsn hU (sn := s n)
  have hsum : ∑ i ∈ Finset.Ico i0 n, ∫ u in (0 : ℝ)..U,
        (Gt i - Gt (i + 1)) * (Iio (s (i + 1))).indicator (fun _ => (1 : ℝ)) u
      ≤ ∑ i ∈ Finset.Ico i0 n, (Gt i - Gt (i + 1)) * s (i + 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [intervalIntegral.integral_const_mul]
    have hmi : i ∈ Finset.Ico i0 n := hi
    simp only [Finset.mem_Ico] at hi
    exact mul_le_mul_of_nonneg_left (int_ind (hs_nonneg (i + 1) (by omega) (by omega)) hU)
      (sub_nonneg.2 (hd i hmi))
  have hab := abel_sum Gt s hi
  rw [hs0, hGn] at hab
  linarith

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvStep.Mhat_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mhat_antitone
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvStep.Mhat_ge_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mhat_ge_cell
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvStep.Mhat_ge_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mhat_ge_tail
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvStep.int_Mhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_Mhat

end CWFlow.Hairclip.Step3.LemmaU.ConvStep
