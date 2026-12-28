import CWFlow.Hairclip.P1F.Resid
import CWFlow.Hairclip.P1X.Main

/-!
# P1F 4: the rectangle rule for `e^{ig}` with an exponentially small error

`wn τ D a = ∑_{|m|≤D} |a_m| e^{τ|m|}` is submultiplicative under convolution.  The rule with `N` equally spaced nodes is exact for `e^{imx}` unless `N ∣ m`, `m ≠ 0`;
hence for `Φ = LS D b · exp (LS M γ)` the error of the mean over a period is at most `e^{-τN} wn(b) e^{wn(γ)}` (`rect_rule`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X

/-- Weighted `ℓ¹` norm. -/
def wn (τ : ℝ) (D : ℕ) (a : ℤ → ℝ) : ℝ := ∑ m ∈ Finset.Icc (-(D : ℤ)) D, |a m| * exp (τ * |(m : ℝ)|)

theorem reindex (A B : ℕ) (G : ℤ → ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-((A + B : ℕ) : ℤ)) ((A + B : ℕ) : ℤ), ∑ j ∈ Finset.Icc (-(A : ℤ)) A, (if m - j ∈ Finset.Icc (-(B : ℤ)) B then G j (m - j) else 0) =
      ∑ j ∈ Finset.Icc (-(A : ℤ)) A, ∑ k ∈ Finset.Icc (-(B : ℤ)) B, G j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => j + k) (fun k hk => ?_) (fun k _ k' _ h => by simpa using h) (fun m hm => ?_) fun k _ => by simp
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]; push_cast; constructor <;> constructor <;> linarith
  · exact ⟨m - j, (Finset.mem_filter.1 hm).2, by ring⟩

theorem wn_nonneg (τ : ℝ) (D : ℕ) (a : ℤ → ℝ) : 0 ≤ wn τ D a := Finset.sum_nonneg fun _ _ => by positivity

theorem wn_conv {τ : ℝ} (hτ : 0 ≤ τ) (A B : ℕ) (a b : ℤ → ℝ) : wn τ (A + B) (conv A B a b) ≤ wn τ A a * wn τ B b := by
  have e : wn τ A a * wn τ B b = ∑ j ∈ Finset.Icc (-(A : ℤ)) A, ∑ k ∈ Finset.Icc (-(B : ℤ)) B, (|a j| * exp (τ * |(j : ℝ)|)) * (|b k| * exp (τ * |(k : ℝ)|)) := by
    unfold wn; rw [Finset.sum_mul_sum]
  rw [e, ← reindex A B fun j k => (|a j| * exp (τ * |(j : ℝ)|)) * (|b k| * exp (τ * |(k : ℝ)|))]
  unfold wn conv
  refine Finset.sum_le_sum fun m _ => ?_
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have h1 : exp (τ * |(m : ℝ)|) ≤ exp (τ * |(j : ℝ)|) * exp (τ * |((m - j : ℤ) : ℝ)|) := by
      rw [← exp_add, exp_le_exp, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hτ
      have := abs_add_le (j : ℝ) (m - j)
      push_cast; rwa [add_sub_cancel] at this
    calc |a j * b (m - j)| * exp (τ * |(m : ℝ)|) ≤ |a j| * |b (m - j)| * (exp (τ * |(j : ℝ)|) * exp (τ * |((m - j : ℤ) : ℝ)|)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · simp

/-- Powers of `LS M γ` times a fixed factor. -/
theorem pow_LS {τ : ℝ} (hτ : 0 ≤ τ) (D M : ℕ) (b γ : ℤ → ℝ) (k : ℕ) :
    ∃ (E : ℕ) (a : ℤ → ℝ), (∀ x, LS D b x * LS M γ x ^ k = LS E a x) ∧ wn τ E a ≤ wn τ D b * wn τ M γ ^ k := by
  induction k with
  | zero => exact ⟨D, b, fun x => by simp, by simp⟩
  | succ k ih =>
    obtain ⟨E, a, h1, h2⟩ := ih
    refine ⟨E + M, conv E M a γ, fun x => by rw [pow_succ, ← mul_assoc, h1, LS_mul], (wn_conv hτ _ _ _ _).trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (wn_nonneg _ _ _)

theorem LS_norm_le (D : ℕ) (a : ℤ → ℝ) (x : ℝ) : ‖LS D a x‖ ≤ wn 0 D a := by
  unfold LS wn
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, ee_norm]; simp

theorem int_ee (m : ℤ) : (∫ x in (0 : ℝ)..2 * π, ee m x) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ee_zero]
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ x : ℝ, ee m x = Complex.exp ((m : ℂ) * Complex.I * x) := fun x => by unfold ee; congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((m : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [h1]; simp

/-- Rectangle rule minus mean over a period. -/
def Lam (N : ℕ) (δ : ℝ) (f : ℝ → ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, f (δ + 2 * π * j / N) - (2 * (π : ℂ))⁻¹ * ∫ x in (0 : ℝ)..2 * π, f x

theorem Lam_LS {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 0 < N) (δ : ℝ) (D : ℕ) (a : ℤ → ℝ) : ‖Lam N δ (LS D a)‖ ≤ exp (-(τ * N)) * wn τ D a := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (2 * (π : ℂ)) ≠ 0 := by simp [pi_ne_zero]
  have e : Lam N δ (LS D a) = ∑ m ∈ Finset.Icc (-(D : ℤ)) D, (a m : ℂ) * ((if (N : ℤ) ∣ m then ee m δ else 0) - if m = 0 then 1 else 0) := by
    unfold Lam LS
    rw [Finset.sum_comm, intervalIntegral.integral_finsetSum fun m _ => (show Continuous fun x => (a m : ℂ) * ee m x from continuous_const.mul (ee_cont m)).intervalIntegrable _ _, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, node_sum hN, intervalIntegral.integral_const_mul, int_ee]
    split_ifs <;> field_simp <;> ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  unfold wn; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [norm_mul, Complex.norm_real, norm_eq_abs]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ee_zero]; positivity
  · rw [if_neg hm, sub_zero]
    split_ifs with hd
    · rw [ee_norm, mul_one]
      have h1 : (N : ℝ) ≤ |(m : ℝ)| := by
        have := Int.le_of_dvd (abs_pos.2 hm) ((dvd_abs _ _).2 hd)
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ exp (-(τ * N)) * exp (τ * |(m : ℝ)|) := by
        rw [← exp_add]; refine one_le_exp ?_; nlinarith [mul_le_mul_of_nonneg_left h1 hτ]
      calc |a m| ≤ |a m| * (exp (-(τ * N)) * exp (τ * |(m : ℝ)|)) := le_mul_of_one_le_right (abs_nonneg _) h2
        _ = _ := by ring
    · rw [norm_zero, mul_zero]; positivity

/-- **The rectangle rule for `LS D b · exp (LS M γ)`.** -/
theorem rect_rule {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 0 < N) (δ : ℝ) (D M : ℕ) (b γ : ℤ → ℝ) :
    ‖Lam N δ fun x => LS D b x * Complex.exp (LS M γ x)‖ ≤ exp (-(τ * N)) * (wn τ D b * exp (wn τ M γ)) := by
  set F : ℕ → ℝ → ℂ := fun k x => (k.factorial : ℂ)⁻¹ * (LS D b x * LS M γ x ^ k) with hF
  have hp : ∀ x, HasSum (fun k => F k x) (LS D b x * Complex.exp (LS M γ x)) := fun x => by
    have h := (NormedSpace.expSeries_div_hasSum_exp (LS M γ x)).mul_left (LS D b x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun ?_ |> id
    intro k; simp only [hF]; field_simp
  have cF : ∀ k, Continuous (F k) := fun k => continuous_const.mul ((LS_cont D b).mul ((LS_cont M γ).pow k))
  have hsum : ∀ q : ℝ, HasSum (fun k : ℕ => q ^ k / (k.factorial : ℝ)) (exp q) := fun q => by
    have h := NormedSpace.expSeries_div_hasSum_exp q
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hI : HasSum (fun k => ∫ x in (0 : ℝ)..2 * π, F k x) (∫ x in (0 : ℝ)..2 * π, LS D b x * Complex.exp (LS M γ x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (bound := fun k _ => wn 0 D b * (wn 0 M γ ^ k / (k.factorial : ℝ)))
      (fun k => (cF k).aestronglyMeasurable) (fun k => Filter.Eventually.of_forall fun x _ => ?_)
      (Filter.Eventually.of_forall fun x _ => ((hsum (wn 0 M γ)).summable.mul_left _)) intervalIntegrable_const (Filter.Eventually.of_forall fun x _ => hp x)
    simp only [hF]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * (‖LS D b x‖ * ‖LS M γ x‖ ^ k) ≤ (k.factorial : ℝ)⁻¹ * (wn 0 D b * wn 0 M γ ^ k) := by
          have := LS_norm_le D b x; have := LS_norm_le M γ x; have := wn_nonneg 0 D b
          gcongr
      _ = _ := by ring
  have hL : HasSum (fun k => Lam N δ (F k)) (Lam N δ fun x => LS D b x * Complex.exp (LS M γ x)) := by
    unfold Lam
    exact ((hasSum_sum fun j _ => hp _).mul_left _).sub (hI.mul_left _)
  have hb : HasSum (fun k : ℕ => exp (-(τ * N)) * (wn τ D b * (wn τ M γ ^ k / (k.factorial : ℝ)))) (exp (-(τ * N)) * (wn τ D b * exp (wn τ M γ))) :=
    ((hsum _).mul_left _).mul_left _
  rw [← hL.tsum_eq]
  refine tsum_of_norm_bounded hb fun k => ?_
  obtain ⟨E, a, h1, h2⟩ := pow_LS hτ D M b γ k
  have e : Lam N δ (F k) = (k.factorial : ℂ)⁻¹ * Lam N δ (LS E a) := by
    unfold Lam; simp only [hF, h1]
    rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]; ring
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖Lam N δ (LS E a)‖ ≤ (k.factorial : ℝ)⁻¹ * (exp (-(τ * N)) * (wn τ D b * wn τ M γ ^ k)) := by
        gcongr; exact (Lam_LS hτ hN δ E a).trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
    _ = _ := by ring

/-! ### The initial angle -/

/-- Coefficient of `sin nα` in a mode list. -/
def lc (l : List (ℕ × ℤ × ℤ)) (n : ℕ) : ℝ := (l.map fun p => if p.1 = n then C1.modeCoeff p.2.1 p.2.2 else 0).sum

theorem sinSum_SS {M : ℕ} {l : List (ℕ × ℤ × ℤ)} (h : ∀ p ∈ l, p.1 ∈ Finset.Icc 1 M) (x : ℝ) : C1.sinSum l x = SS M (lc l) 0 x := by
  induction l with
  | nil => simp [C1.sinSum, SS, lc]
  | cons p l ih =>
    have e : ∀ n, lc (p :: l) n = (if p.1 = n then C1.modeCoeff p.2.1 p.2.2 else 0) + lc l n := fun n => by simp [lc]
    rw [show SS M (lc (p :: l)) 0 x = SS M (fun n => if p.1 = n then C1.modeCoeff p.2.1 p.2.2 else 0) 0 x + SS M (lc l) 0 x by
      rw [SS_add]; congr 1, ← ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    have : SS M (fun n => if p.1 = n then C1.modeCoeff p.2.1 p.2.2 else 0) 0 x = C1.modeCoeff p.2.1 p.2.2 * sin (p.1 * x) := by
      unfold SS
      rw [Finset.sum_eq_single p.1 (fun n _ hn => by simp [hn.symm]) fun hn => absurd (h p List.mem_cons_self) hn]
      simp
    rw [this]; rfl

theorem iter_SS {f : ℝ → ℝ} {M : ℕ} {a : ℕ → ℝ} (h : ∀ x, f x = SS M a 0 x) (j : ℕ) : iteratedDeriv j f = SS M a j := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; exact funext h
  | succ j ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (SS_SJ M a j x).deriv

/-- Sine coefficients of `th0 β`. -/
def gc (β : ℝ) (n : ℕ) : ℝ := (if n = 2 then β else 0) + lc C1.gamma0Modes n

theorem gamma0_range : ∀ p ∈ C1.gamma0Modes, p.1 ∈ Finset.Icc 1 7800 := by
  have h : (C1.gamma0Modes.all fun p => decide (1 ≤ p.1) && decide (p.1 ≤ 7800)) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact Finset.mem_Icc.2 this

theorem th0_SS (β x : ℝ) : C1.th0 β x = SS 7800 (gc β) 0 x := by
  unfold C1.th0
  rw [sinSum_SS gamma0_range]
  have : β * sin (2 * x) = SS 7800 (fun n => if n = 2 then β else 0) 0 x := by
    unfold SS
    rw [Finset.sum_eq_single 2 (fun n _ hn => by simp [hn]) fun hn => absurd (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩) hn]
    simp
  rw [this, SS_add]; rfl

/-- `i ∑ c_n sin nx` as a Laurent sum. -/
def gm (c : ℕ → ℝ) (m : ℤ) : ℝ := if 0 < m then c m.natAbs / 2 else if m < 0 then -(c m.natAbs / 2) else 0

theorem gm_LS (M : ℕ) (c : ℕ → ℝ) (x : ℝ) : Complex.I * ((SS M c 0 x : ℝ) : ℂ) = LS M (gm c) x := by
  unfold LS; rw [sum_symm]
  unfold SS; push_cast
  rw [show (gm c 0 : ℂ) * ee 0 x = 0 by simp [gm], zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 : 0 < (n : ℤ) := by have := (Finset.mem_Icc.1 hn).1; omega
  have e1 : gm c n = c n / 2 := by unfold gm; rw [if_pos h0]; simp
  have e2 : gm c (-n) = -(c n / 2) := by unfold gm; rw [if_neg (by omega), if_pos (by omega)]; simp
  rw [e1, e2, show ((c n / 2 : ℝ) : ℂ) * ee n x + ((-(c n / 2) : ℝ) : ℂ) * ee (-n) x = ((c n / 2 : ℝ) : ℂ) * (ee n x - ee (-n) x) by push_cast; ring, ee_neg_sub]
  push_cast; simp; ring

theorem gm_wn (τ : ℝ) (M : ℕ) (c : ℕ → ℝ) : wn τ M (gm c) = ∑ n ∈ Finset.Icc 1 M, |c n| * exp (τ * n) := by
  have h := sum_symm M fun m => ((|gm c m| * exp (τ * |(m : ℝ)|) : ℝ) : ℂ)
  have h2 : wn τ M (gm c) = |gm c 0| * exp (τ * |((0 : ℤ) : ℝ)|) + ∑ n ∈ Finset.Icc 1 M, (|gm c n| * exp (τ * |((n : ℤ) : ℝ)|) + |gm c (-n)| * exp (τ * |((-(n : ℤ) : ℤ) : ℝ)|)) := by
    unfold wn; exact_mod_cast h
  rw [h2, show gm c 0 = 0 by simp [gm]]
  simp only [abs_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 : 0 < (n : ℤ) := by have := (Finset.mem_Icc.1 hn).1; omega
  have e1 : gm c n = c n / 2 := by unfold gm; rw [if_pos h0]; simp
  have e2 : gm c (-n) = -(c n / 2) := by unfold gm; rw [if_neg (by omega), if_pos (by omega)]; simp
  rw [e1, e2, abs_neg]; push_cast
  rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)), abs_div, abs_two]; ring

theorem half_period {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f (2 * π - x) = f x) : (∫ x in (0 : ℝ)..2 * π, f x) = 2 * I0 f := by
  have h1 : (∫ x in π..2 * π, f x) = I0 f := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at this
    rw [← this]; exact integral_congr fun x _ => h x
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π _), h1]; unfold I0; ring

/-- The real part of the rule. -/
theorem half_rule {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f (2 * π - x) = f x) {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (hr : ∀ x, (Φ x).re = f x) {N : ℕ} (hN : 0 < N) {δ E : ℝ}
    (hE : ‖Lam N δ Φ‖ ≤ E) : |π / N * ∑ j ∈ Finset.range N, f (δ + 2 * π * j / N) - I0 f| ≤ π * E := by
  have h1 : (Lam N δ Φ).re = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f (δ + 2 * π * j / N) - (2 * π)⁻¹ * (2 * I0 f) := by
    unfold Lam
    rw [Complex.sub_re, show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, show (2 * (π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_sum, ← half_period hf h]
    congr 1
    · simp only [hr]
    · congr 1
      have := Complex.reCLM.intervalIntegral_comp_comm (hΦ.intervalIntegrable (μ := volume) 0 (2 * π))
      simp only [Complex.reCLM_apply, hr] at this
      exact this.symm
  have h2 := (Complex.abs_re_le_norm _).trans hE
  rw [h1] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 pi_pos.le
  rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1; field_simp

theorem th0_cont (β : ℝ) : Continuous (C1.th0 β) := (C1.contDiff_th0 β).continuous
theorem phi0_refl (β x : ℝ) : C1.phi0 β (2 * π - x) = 2 * π - C1.phi0 β x := by
  unfold C1.phi0
  rw [show 2 * π - x = -x + 2 * π by ring, C1.th0_periodic β (-x), C1.th0_neg]; ring

theorem exp_phi (β x : ℝ) : ee 1 x * Complex.exp (LS 7800 (gm (gc β)) x) = Complex.exp ((C1.phi0 β x : ℂ) * Complex.I) := by
  rw [← gm_LS, ← th0_SS]; unfold ee C1.phi0; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Error of the rule for `closureInt` and the slope. -/
def rerr (β τ : ℝ) (N : ℕ) : ℝ := π * exp (3 * τ + (∑ n ∈ Finset.Icc 1 7800, |gc β n| * exp (τ * n)) - τ * N)

/-- **`closureInt` by a finite sum.** -/
theorem closure_rule {β τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 0 < N) (δ : ℝ) :
    |π / N * ∑ j ∈ Finset.range N, cos (C1.phi0 β (δ + 2 * π * j / N)) - C1.closureInt β| ≤ rerr β τ N := by
  have hb : ∀ x, LS 1 (fun m => if m = 1 then 1 else 0) x = ee 1 x := fun x => by
    unfold LS; rw [show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]; simp
  have hw : wn τ 1 (fun m => if m = 1 then 1 else 0) = exp τ := by
    have : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
    unfold wn; rw [this]; simp
  have h := rect_rule hτ hN δ 1 7800 (fun m => if m = 1 then 1 else 0) (gm (gc β))
  rw [hw, gm_wn] at h
  have c : Continuous (C1.phi0 β) := continuous_id.add (th0_cont β)
  have h2 := half_rule (f := fun x => cos (C1.phi0 β x)) (by fun_prop) (fun x => by rw [phi0_refl, cos_two_pi_sub])
    (Φ := fun x => LS 1 (fun m => if m = 1 then 1 else 0) x * Complex.exp (LS 7800 (gm (gc β)) x)) ((LS_cont _ _).mul (Complex.continuous_exp.comp (LS_cont _ _)))
    (fun x => by rw [hb, exp_phi, Complex.exp_ofReal_mul_I_re]) hN h
  refine h2.trans ?_
  unfold rerr
  refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
  rw [← exp_add, ← exp_add, exp_le_exp]; linarith

/-- **The slope integral by a finite sum.** -/
theorem slope_rule {β τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 0 < N) (δ : ℝ) :
    |π / N * ∑ j ∈ Finset.range N, (sin (C1.phi0 β (δ + 2 * π * j / N)) * sin (2 * (δ + 2 * π * j / N))) - I0 fun x => sin (C1.phi0 β x) * sin (2 * x)| ≤ rerr β τ N := by
  set b : ℤ → ℝ := fun m => if m = 3 then -(1 / 2) else if m = -1 then 1 / 2 else 0 with hb'
  have hs : Finset.Icc (-((3 : ℕ) : ℤ)) (3 : ℕ) = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hb : ∀ x, LS 3 b x = -(Complex.I * (sin (2 * x) : ℂ)) * ee 1 x := fun x => by
    have h1 : ee 3 x = ee 2 x * ee 1 x := by rw [← ee_add]; norm_num
    have h2 : ee (-1) x = ee (-2) x * ee 1 x := by rw [← ee_add]; norm_num
    have h3 := I_sin 2 x
    unfold LS; rw [hs]; simp [hb']
    rw [h1, h2]; push_cast at h3; rw [h3]; ring
  have hw : wn τ 3 b ≤ exp (3 * τ) := by
    have h1 : exp τ ≤ exp (3 * τ) := exp_le_exp.2 (by linarith)
    unfold wn; rw [hs]; simp [hb', abs_neg]
    rw [mul_comm τ 3]; linarith
  have h := rect_rule hτ hN δ 3 7800 b (gm (gc β))
  rw [gm_wn] at h
  have c : Continuous (C1.phi0 β) := continuous_id.add (th0_cont β)
  have h2 := half_rule (f := fun x => sin (C1.phi0 β x) * sin (2 * x)) (by fun_prop) (fun x => by
      rw [phi0_refl, sin_two_pi_sub, show 2 * (2 * π - x) = -(2 * x) + (2 : ℕ) * (2 * π) by push_cast; ring, sin_add_nat_mul_two_pi, sin_neg]; ring)
    (Φ := fun x => LS 3 b x * Complex.exp (LS 7800 (gm (gc β)) x)) ((LS_cont _ _).mul (Complex.continuous_exp.comp (LS_cont _ _)))
    (fun x => by
      rw [hb, mul_assoc, exp_phi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring) hN h
  refine h2.trans ?_
  unfold rerr
  refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]; linarith

/-- info: 'CWFlow.Hairclip.P1F.slope_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slope_rule
/-- info: 'CWFlow.Hairclip.P1F.closure_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_rule

end CWFlow.Hairclip.P1F
