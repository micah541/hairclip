import CWFlow.Hairclip.Zone3V2.Statements
import CWFlow.Hairclip.Zone3V2.Strip
import CWFlow.Hairclip.Glue.ChartReg

/-!
# Zone III v2, unit Z4a: the `t₁` axis angles (`axisAngle_statement`)

Review R_ZS §1.1 and Q6. From the hand-off (`HandOffWith`: (H1) `|α₁| ≤ 1.5·10⁻⁴`, (H3) on the windows
`[y_w, 1.5 y_w]`, `y_w ∈ [50, 253.125]`, (H2f) on `[60, 700]`) and the flow (`IsCDF`, `t₁ ∈ I`; smoothness of
`v ∘ exp`, `v = f − U(α₁, ·)`, by `Glue.vexp_τ₁_contDiffOn`):

`|f(y)| ≤ |U(α₁, y)| + |v(y)|`, with `|U(α₁, y)| ≤ U(1.5·10⁻⁴, y_top)` (`rpow` monotone) and `|v(y)|` from the window
Sobolev bound (`Toolkit2.abs_le_of_energy`) on a window containing `y` whose top is `≤ y_top`, the unweighted
energies being `≤ (y_top/28)` times the shell energies (weight `28/y ≥ 28/y_top` on the window):

* `[50, 300]`: (H3) window `y_w = 50` (`y ≤ 75`) or `y_w = y/1.5`; top `≤ 300`;
* `[300, 380]`: (H3) window `y_w = y/1.5` up to `379.6875`; on `(379.6875, 380]` the increment
  `|v(y) − v(379.6875)| ≤ (λ/2)∫(∂_s v)² + ln(y/379.6875)/(2λ)` (pointwise AM–GM, `λ = 3.483`) with
  `∫(∂_s v)² ≤ (380/28)·5·10⁻⁶` from (H2f);
* `[380, 490]`, `[490, 640]`, `[640, 700]`: (H2f) sub-window `[y/1.5, y] ⊂ [60, 700]`, top `≤ 490, 640, 700`.

No sampling and no monotonicity argument in `y` is needed beyond `rpow` monotonicity: every window bound is evaluated
with the range top as weight factor. The five `rpow` end-point numbers `U(α₁, T)`, `T = 300, 380, 490, 640, 700`,
are `T^{123} ≤ q^{5000}` certificates (`Strip.pow_cert`, `decide +kernel` on naturals), as `Strip.U225_le`.
Exact pre-check: `TAKEOVER/ZV2B/z4a_pre.py` (all six end-point sums pass; tightest `AX300`, room `3.0·10⁻⁵` rel.).
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6

/-! ### Numbers -/

/-- `U(α, y) ≤ U(α₁, z)` in absolute value for `|α| ≤ α₁`, `0 < y ≤ z`. -/
theorem abs_Uprof_le {α y z : ℝ} (hα : |α| ≤ alpha1) (hy : 0 < y) (hyz : y ≤ z) :
    |Uprof α y| ≤ Uprof alpha1 z := by
  unfold Uprof
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have hc : (0 : ℝ) < cU := by norm_num [cU]
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hα hc.le) (Real.rpow_le_rpow hy.le hyz hp)
    (Real.rpow_nonneg hy.le _) (by norm_num [cU, alpha1])

/-- `U(α₁, T) ≤ c_U α₁ T (n/10⁷)` from the natural-number certificate `T^{123} 10^{35000} ≤ n^{5000}`. -/
theorem Uprof_cert {T n : ℕ} (hT : 0 < T) (h : T ^ 123 * 10 ^ (5000 * 7) ≤ n ^ 5000) :
    Uprof alpha1 T ≤ cU * alpha1 * (T * ((n : ℝ) / 10 ^ 7)) := by
  have hc : (T : ℝ) ^ 123 ≤ ((n : ℝ) / 10 ^ 7) ^ 5000 := pow_cert h
  have hp := rpow_pExp_le_of (y := T) (q := (n : ℝ) / 10 ^ 7) (by exact_mod_cast hT) (by positivity) hc
  unfold Uprof
  exact mul_le_mul_of_nonneg_left hp (by norm_num [cU, alpha1])

theorem U300_le : Uprof alpha1 300 ≤ cU * alpha1 * (300 * ((11506340 : ℕ) / 10 ^ 7)) := by
  have := Uprof_cert (T := 300) (n := 11506340) (by norm_num) (by decide +kernel); exact_mod_cast this

theorem U380_le : Uprof alpha1 380 ≤ cU * alpha1 * (380 * ((11573446 : ℕ) / 10 ^ 7)) := by
  have := Uprof_cert (T := 380) (n := 11573446) (by norm_num) (by decide +kernel); exact_mod_cast this

theorem U490_le : Uprof alpha1 490 ≤ cU * alpha1 * (490 * ((11646055 : ℕ) / 10 ^ 7)) := by
  have := Uprof_cert (T := 490) (n := 11646055) (by norm_num) (by decide +kernel); exact_mod_cast this

theorem U640_le : Uprof alpha1 640 ≤ cU * alpha1 * (640 * ((11722819 : ℕ) / 10 ^ 7)) := by
  have := Uprof_cert (T := 640) (n := 11722819) (by norm_num) (by decide +kernel); exact_mod_cast this

theorem U700_le : Uprof alpha1 700 ≤ cU * alpha1 * (700 * ((11748690 : ℕ) / 10 ^ 7)) := by
  have := Uprof_cert (T := 700) (n := 11748690) (by norm_num) (by decide +kernel); exact_mod_cast this

/-- The Sobolev constant `√(E₀/ℓ + 2√(E₀E₁))` at `E_j = (W/28) t_j`, `ℓ = 0.40546`, from rational witnesses. -/
theorem sob_le {W t0 t1 s r : ℝ} (hW : 0 ≤ W) (hs0 : 0 ≤ s) (hs : t0 * t1 ≤ s ^ 2) (hr0 : 0 ≤ r)
    (hr : W / 28 * t0 / 0.40546 + 2 * (W / 28 * s) ≤ r ^ 2) :
    √(W / 28 * t0 / 0.40546 + 2 * √(W / 28 * t0 * (W / 28 * t1))) ≤ r := by
  have hi : √(W / 28 * t0 * (W / 28 * t1)) ≤ W / 28 * s := by
    apply sqrt_le_q (by positivity)
    have e : W / 28 * t0 * (W / 28 * t1) = (W / 28) ^ 2 * (t0 * t1) := by ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  exact sqrt_le_q hr0 (by linarith)

/-! ### Window Sobolev on a sub-window of `[14, 700]` -/

section win

variable {v : ℝ → ℝ}

theorem log_mem_big {y : ℝ} (h14 : 14 ≤ y) (h700 : y ≤ 700) : Real.log y ∈ Icc (Real.log 14) (Real.log 700) :=
  ⟨Real.log_le_log (by norm_num) h14, Real.log_le_log (by linarith) h700⟩

/-- `∂_s(v ∘ exp)` at interior points of `[ln 14, ln 700]`. -/
theorem hasDerivAt_vexp (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {z : ℝ} (hz : z ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun s => v (Real.exp s))
      (iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) z) z := by
  have hd : DifferentiableAt ℝ (fun s => v (Real.exp s)) z :=
    (hg.contDiffAt (Icc_mem_nhds hz.1 hz.2)).differentiableAt (by simp)
  rw [Glue.iteratedDerivWithin_Icc_eq 1 hz, iteratedDeriv_one]; exact hd.hasDerivAt

/-- **Unweighted energy on a sub-window** `[y₀, y₁] ⊆ [14, 700]`: `≤ (W/28)` times the shell energy, `y₁ ≤ W`. -/
theorem unw_le (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {y0 y1 W : ℝ} (h14 : 14 ≤ y0) (hlt : y0 < y1) (h700 : y1 ≤ 700) (hW : y1 ≤ W) (j : ℕ) :
    ∫ s in Real.log y0..Real.log y1,
        iteratedDerivWithin j (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s ^ 2
      ≤ W / 28 * shellE v j y0 y1 := by
  have hy0 : 0 < y0 := by linarith
  have hab : Real.log y0 < Real.log y1 := Real.log_lt_log hy0 hlt
  have hsub : Icc (Real.log y0) (Real.log y1) ⊆ Icc (Real.log 14) (Real.log 700) :=
    Icc_subset_Icc (log_mem_big h14 (by linarith)).1 (log_mem_big (by linarith) h700).2
  have hint := Glue.shell_integrable hab (hg.mono hsub) j
  have hbig : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hc : ContinuousOn (fun s => iteratedDerivWithin j (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) (uIcc (Real.log y0) (Real.log y1)) := by
    rw [uIcc_of_le hab.le]
    exact ((hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top)
      (uniqueDiffOn_Icc hbig)).pow 2).mono hsub
  unfold shellE
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le hc.intervalIntegrable (hint.const_mul _)
    fun s hs => ?_
  have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
    ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hab.le⟩).1 hs.1, lt_of_lt_of_le hs.2 (hsub ⟨hab.le, le_rfl⟩).2⟩
  rw [Glue.iteratedDerivWithin_Icc_eq j hs']
  have hes : Real.exp s ≤ W := by
    have := Real.exp_le_exp.2 hs.2.le; rw [Real.exp_log (by linarith)] at this; linarith
  have hq : 1 ≤ W / Real.exp s := by rw [le_div_iff₀ (Real.exp_pos s)]; linarith
  have hX : 0 ≤ iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := sq_nonneg _
  have e : W / 28 * (28 / Real.exp s * sDer j v s ^ 2) =
      W / Real.exp s * iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := by
    simp only [sDer]; field_simp
  rw [e]; nlinarith

/-- **Window Sobolev bound**: on a sub-window `[y₀, y₁] ⊆ [14, 700]` of log-length `≥ ℓ > 0` with shell energies
`≤ B₀, B₁` and top `y₁ ≤ W`, `|v| ≤ √((W/28)B₀/ℓ + 2√((W/28)B₀ (W/28)B₁))`. -/
theorem v_window (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {y0 y1 W B0 B1 ℓ : ℝ} (h14 : 14 ≤ y0) (hlt : y0 < y1) (h700 : y1 ≤ 700) (hW : y1 ≤ W)
    (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ Real.log y1 - Real.log y0)
    (hB0 : shellE v 0 y0 y1 ≤ B0) (hB1 : shellE v 1 y0 y1 ≤ B1) :
    ∀ y ∈ Icc y0 y1, |v y| ≤ √(W / 28 * B0 / ℓ + 2 * √(W / 28 * B0 * (W / 28 * B1))) := by
  have hy0 : 0 < y0 := by linarith
  have hab : Real.log y0 < Real.log y1 := Real.log_lt_log hy0 hlt
  have hbig : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hsub : Icc (Real.log y0) (Real.log y1) ⊆ Icc (Real.log 14) (Real.log 700) :=
    Icc_subset_Icc (log_mem_big h14 (by linarith)).1 (log_mem_big (by linarith) h700).2
  have hW0 : 0 ≤ W / 28 := by linarith
  have hG1c : ContinuousOn (iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
      (Icc (Real.log y0) (Real.log y1)) :=
    (hg.continuousOn_iteratedDerivWithin (m := 1) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hbig)).mono hsub
  have dG : ∀ z ∈ Ioo (Real.log y0) (Real.log y1), HasDerivAt (fun s => v (Real.exp s))
      (iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) z) z := fun z hz =>
    hasDerivAt_vexp hg ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hab.le⟩).1 hz.1,
      lt_of_lt_of_le hz.2 (hsub ⟨hab.le, le_rfl⟩).2⟩
  have hE0 := unw_le hg h14 hlt h700 hW 0
  rw [iteratedDerivWithin_zero] at hE0
  have hE1 := unw_le hg h14 hlt h700 hW 1
  have hB0' : (∫ s in Real.log y0..Real.log y1, (fun s => v (Real.exp s)) s ^ 2) ≤ W / 28 * B0 :=
    hE0.trans (mul_le_mul_of_nonneg_left hB0 hW0)
  have hB1' : (∫ s in Real.log y0..Real.log y1, iteratedDerivWithin 1 (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) ≤ W / 28 * B1 :=
    hE1.trans (mul_le_mul_of_nonneg_left hB1 hW0)
  have hS := Toolkit2.abs_le_of_energy hab (hg.continuousOn.mono hsub) hG1c dG hB0' hB1'
  have hX : 0 ≤ W / 28 * B0 := mul_nonneg hW0 ((shellE_nonneg v 0 hy0 hlt.le).trans hB0)
  intro y hy
  have hyp : 0 < y := by linarith [hy.1]
  have hs : Real.log y ∈ Icc (Real.log y0) (Real.log y1) :=
    ⟨Real.log_le_log hy0 hy.1, Real.log_le_log hyp hy.2⟩
  have h1 := hS _ hs
  rw [Real.exp_log hyp] at h1
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have : W / 28 * B0 / (Real.log y1 - Real.log y0) ≤ W / 28 * B0 / ℓ :=
    div_le_div_of_nonneg_left hX hℓ0 hℓ
  linarith

/-- Shell energy of a sub-window of `[60, 700]` is at most the (H2f) shell energy. -/
theorem shellE_sub (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {y0 y1 : ℝ} (h60 : 60 ≤ y0) (hle : y0 ≤ y1) (h700 : y1 ≤ 700) (j : ℕ) :
    shellE v j y0 y1 ≤ shellE v j 60 700 := by
  have h6 : Real.log 60 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hsub : Icc (Real.log 60) (Real.log 700) ⊆ Icc (Real.log 14) (Real.log 700) :=
    Icc_subset_Icc (Real.log_le_log (by norm_num) (by norm_num)) le_rfl
  have hint := Glue.shell_integrable h6 (hg.mono hsub) j
  unfold shellE
  refine intervalIntegral.integral_mono_interval (Real.log_le_log (by norm_num) h60)
    (Real.log_le_log (by linarith) hle) (Real.log_le_log (by linarith) h700)
    (Filter.Eventually.of_forall fun s => ?_) hint
  exact mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)

/-- `|x| ≤ (λx² + 1/λ)/2` for `λ > 0`. -/
theorem abs_le_amgm {x lam : ℝ} (hlam : 0 < lam) : |x| ≤ lam / 2 * x ^ 2 + 1 / (2 * lam) := by
  have h : 0 ≤ (lam * |x| - 1) ^ 2 := sq_nonneg _
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [show lam / 2 * x ^ 2 + 1 / (2 * lam) = (lam ^ 2 * x ^ 2 + 1) / (2 * lam) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Increment** from `y₀` to `y ∈ [y₀, 700]`: `|v(y)| ≤ |v(y₀)| + (λ/2)(W/28)B₁ + (y/y₀ − 1)/(2λ)` when
`shellE v 1 y₀ y ≤ B₁`, `y ≤ W` (pointwise AM–GM in place of Cauchy–Schwarz). -/
theorem v_inc (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {y0 y W B1 lam : ℝ} (h14 : 14 ≤ y0) (hle : y0 ≤ y) (h700 : y ≤ 700) (hW : y ≤ W) (hlam : 0 < lam)
    (hB1 : shellE v 1 y0 y ≤ B1) :
    |v y| ≤ |v y0| + (lam / 2 * (W / 28 * B1) + (y / y0 - 1) / (2 * lam)) := by
  have hy0 : 0 < y0 := by linarith
  have hB10 : 0 ≤ B1 := (shellE_nonneg v 1 hy0 hle).trans hB1
  have hW0 : 0 ≤ W / 28 := by linarith
  rcases hle.eq_or_lt with heq | hlt
  · subst heq
    have : 0 ≤ lam / 2 * (W / 28 * B1) + (y0 / y0 - 1) / (2 * lam) := by
      rw [div_self hy0.ne']; simp only [sub_self, zero_div, add_zero]; positivity
    linarith
  set a := Real.log y0
  set b := Real.log y
  have hab : a < b := Real.log_lt_log hy0 hlt
  have hbig : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hsub : Icc a b ⊆ Icc (Real.log 14) (Real.log 700) :=
    Icc_subset_Icc (log_mem_big h14 (by linarith)).1 (log_mem_big (by linarith) h700).2
  set G1 := iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700))
  have hG1c : ContinuousOn G1 (Icc a b) :=
    (hg.continuousOn_iteratedDerivWithin (m := 1) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hbig)).mono hsub
  have dG : ∀ z ∈ Ioo a b, HasDerivAt (fun s => v (Real.exp s)) (G1 z) z := fun z hz =>
    hasDerivAt_vexp hg ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hab.le⟩).1 hz.1,
      lt_of_lt_of_le hz.2 (hsub ⟨hab.le, le_rfl⟩).2⟩
  have hG1i : IntervalIntegrable G1 volume a b := (hG1c.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hg.continuousOn.mono hsub) dG hG1i
  simp only [a, b, Real.exp_log hy0, Real.exp_log (by linarith : (0 : ℝ) < y)] at hftc
  have hE1 : (∫ s in a..b, G1 s ^ 2) ≤ W / 28 * B1 :=
    (unw_le hg h14 hlt h700 hW 1).trans (mul_le_mul_of_nonneg_left hB1 hW0)
  have hsq_i : IntervalIntegrable (fun s => G1 s ^ 2) volume a b :=
    ((hG1c.pow 2).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have habs : |∫ s in a..b, G1 s| ≤ lam / 2 * (∫ s in a..b, G1 s ^ 2) + (b - a) / (2 * lam) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
    have hm : (∫ s in a..b, |G1 s|) ≤ ∫ s in a..b, (lam / 2 * G1 s ^ 2 + 1 / (2 * lam)) :=
      intervalIntegral.integral_mono_on hab.le hG1i.abs ((hsq_i.const_mul _).add intervalIntegrable_const)
        fun s _ => abs_le_amgm hlam
    rw [intervalIntegral.integral_add (hsq_i.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
    have e : (b - a) * (1 / (2 * lam)) = (b - a) / (2 * lam) := by ring
    linarith
  have hba : b - a ≤ y / y0 - 1 := by
    simp only [a, b]
    rw [← Real.log_div (by linarith) hy0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hy0)
  have hl2 : (b - a) / (2 * lam) ≤ (y / y0 - 1) / (2 * lam) :=
    div_le_div_of_nonneg_right hba (by positivity)
  have hl1 : lam / 2 * (∫ s in a..b, G1 s ^ 2) ≤ lam / 2 * (W / 28 * B1) :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  have hdiff : |v y - v y0| ≤ lam / 2 * (W / 28 * B1) + (y / y0 - 1) / (2 * lam) := by
    rw [← hftc]; linarith
  calc |v y| = |v y0 + (v y - v y0)| := by ring_nf
    _ ≤ |v y0| + |v y - v y0| := abs_add_le _ _
    _ ≤ _ := by linarith

end win

/-! ### Z4a -/

theorem log_window (yw : ℝ) (h : 0 < yw) : (0.40546 : ℝ) ≤ Real.log (3 / 2 * yw) - Real.log yw := by
  rw [Real.log_mul (by norm_num) h.ne']
  have := ell1_ge; unfold ell1 at this; linarith

/-- **Z4a: the axis-angle lemma** (`axisAngle_statement`). -/
theorem axisAngle_holds : axisAngle_statement := by
  intro S D I γ θ₀ P₁ u θ h ϑ θend hγ ht H
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    Glue.vexp_τ₁_contDiffOn hγ ht H
  have hα := H.h1_alpha
  -- `|f| ≤ |v| + U(α₁, top)`
  have split : ∀ y T : ℝ, 0 < y → y ≤ T → |slopeOf 700 h y| ≤ |v y| + Uprof alpha1 T := fun y T hy hyT => by
    have e : slopeOf 700 h y = v y + Uprof P₁.alpha y := by simp only [hv]; ring
    rw [e]; linarith [abs_add_le (v y) (Uprof P₁.alpha y), abs_Uprof_le hα hy hyT]
  -- (H3) window `[y_w, 1.5 y_w]` with top `≤ W`
  have h3win : ∀ yw W : ℝ, yw ∈ Icc yWin0 yWin1 → 3 / 2 * yw ≤ W → ∀ y ∈ Icc yw (3 / 2 * yw),
      |v y| ≤ √(W / 28 * H3thr 0 / 0.40546 + 2 * √(W / 28 * H3thr 0 * (W / 28 * H3thr 1))) := by
    intro yw W hyw hW
    have hyw0 : (50 : ℝ) ≤ yw := by simpa [yWin0] using hyw.1
    have hyw1 : yw ≤ 2025 / 8 := by simpa [yWin1] using hyw.2
    exact v_window hg (by linarith) (by linarith) (by linarith) hW (by norm_num)
      (log_window yw (by linarith)) (H.h3 yw hyw 0 (by norm_num)) (H.h3 yw hyw 1 (by norm_num))
  -- (H2f) sub-window `[y/1.5, y] ⊆ [60, 700]` with top `≤ W`
  have h2fwin : ∀ y W : ℝ, 90 ≤ y → y ≤ 700 → y ≤ W →
      |v y| ≤ √(W / 28 * H2fthr 0 / 0.40546 + 2 * √(W / 28 * H2fthr 0 * (W / 28 * H2fthr 1))) := by
    intro y W h90 h700 hW
    have e : 3 / 2 * (y / (3 / 2)) = y := by field_simp
    have hl := log_window (y / (3 / 2)) (by positivity)
    rw [e] at hl
    exact v_window hg (by linarith) (by linarith) h700 hW (by norm_num) hl
      ((shellE_sub hg (by linarith) (by linarith) h700 0).trans (H.h2f 0 (by norm_num)))
      ((shellE_sub hg (by linarith) (by linarith) h700 1).trans (H.h2f 1 (by norm_num))) y
      ⟨by linarith, le_rfl⟩
  -- the Sobolev numbers
  have s300 := sob_le (W := 300) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
    (r := 596571 / 100000000) (by norm_num) (by norm_num) (by norm_num [H3thr]) (by norm_num)
    (by norm_num [H3thr])
  have s3H := sob_le (W := 379.6875) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
    (r := 335571 / 50000000) (by norm_num) (by norm_num) (by norm_num [H3thr]) (by norm_num)
    (by norm_num [H3thr])
  have s490 := sob_le (W := 490) (t0 := H2fthr 0) (t1 := H2fthr 1) (s := 559017 / 250000000000)
    (r := 1101923 / 100000000) (by norm_num) (by norm_num) (by norm_num [H2fthr]) (by norm_num)
    (by norm_num [H2fthr])
  have s640 := sob_le (W := 640) (t0 := H2fthr 0) (t1 := H2fthr 1) (s := 559017 / 250000000000)
    (r := 62967 / 5000000) (by norm_num) (by norm_num) (by norm_num [H2fthr]) (by norm_num)
    (by norm_num [H2fthr])
  have s700 := sob_le (W := 700) (t0 := H2fthr 0) (t1 := H2fthr 1) (s := 559017 / 250000000000)
    (r := 1317049 / 100000000) (by norm_num) (by norm_num) (by norm_num [H2fthr]) (by norm_num)
    (by norm_num [H2fthr])
  have u300 := U300_le
  have u380 := U380_le
  have u490 := U490_le
  have u640 := U640_le
  have u700 := U700_le
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · -- `[50, 300]`
    have hv' : |v y| ≤ 596571 / 100000000 := by
      rcases le_total y 75 with h75 | h75
      · exact (h3win 50 300 ⟨by norm_num [yWin0], by norm_num [yWin1]⟩ (by norm_num) y
          ⟨hy.1, by linarith⟩).trans s300
      · have e : 3 / 2 * (y / (3 / 2)) = y := by field_simp
        refine (h3win (y / (3 / 2)) 300 ⟨by norm_num [yWin0]; linarith, by norm_num [yWin1]; linarith [hy.2]⟩
          (by rw [e]; exact hy.2) y ⟨by linarith [hy.1], by rw [e]⟩).trans s300
    have := split y 300 (by linarith [hy.1]) hy.2
    calc |slopeOf 700 h y| ≤ 596571 / 100000000 + cU * alpha1 * (300 * ((11506340 : ℕ) / 10 ^ 7)) := by linarith
      _ ≤ AX300 := by norm_num [cU, alpha1, AX300]
  · -- `[300, 380]`
    have hU := split y 380 (by linarith [hy.1]) hy.2
    rcases le_or_gt y 379.6875 with hl | hl
    · have e : 3 / 2 * (y / (3 / 2)) = y := by field_simp
      have hv' := (h3win (y / (3 / 2)) 379.6875 ⟨by norm_num [yWin0]; linarith [hy.1], by norm_num [yWin1]; linarith⟩
        (by rw [e]; exact hl) y ⟨by linarith [hy.1], by rw [e]⟩).trans s3H
      calc |slopeOf 700 h y| ≤ 335571 / 50000000 + cU * alpha1 * (380 * ((11573446 : ℕ) / 10 ^ 7)) := by linarith
        _ ≤ AXcone := by norm_num [cU, alpha1, AXcone]
    · -- (H3) at `379.6875`, then the (H2f) increment
      have h0 : |v 379.6875| ≤ 335571 / 50000000 := by
        have e : (3 / 2 : ℝ) * (2025 / 8) = 379.6875 := by norm_num
        have := h3win (2025 / 8) 379.6875 ⟨by norm_num [yWin0], by norm_num [yWin1]⟩ (by norm_num) 379.6875
          ⟨by norm_num, by norm_num⟩
        exact this.trans s3H
      have hi := v_inc (y0 := 379.6875) (y := y) (W := 380) (B1 := H2fthr 1) (lam := 3483 / 1000) hg
        (by norm_num) hl.le (by linarith [hy.2]) hy.2 (by norm_num)
        ((shellE_sub hg (by norm_num) hl.le (by linarith [hy.2]) 1).trans (H.h2f 1 (by norm_num)))
      have hq : (y / 379.6875 - 1) / (2 * (3483 / 1000)) ≤ (0.3125 / 379.6875) / (2 * (3483 / 1000)) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith [hy.2]
      calc |slopeOf 700 h y| ≤ 335571 / 50000000 + ((3483 / 1000) / 2 * (380 / 28 * H2fthr 1)
            + (0.3125 / 379.6875) / (2 * (3483 / 1000))) + cU * alpha1 * (380 * ((11573446 : ℕ) / 10 ^ 7)) := by
            linarith
        _ ≤ AXcone := by norm_num [H2fthr, cU, alpha1, AXcone]
  · -- `[380, 490]`
    have hv' := (h2fwin y 490 (by linarith [hy.1]) (by linarith [hy.2]) hy.2).trans s490
    have := split y 490 (by linarith [hy.1]) hy.2
    calc |slopeOf 700 h y| ≤ 1101923 / 100000000 + cU * alpha1 * (490 * ((11646055 : ℕ) / 10 ^ 7)) := by linarith
      _ ≤ AX490 := by norm_num [cU, alpha1, AX490]
  · -- `[490, 640]`
    have hv' := (h2fwin y 640 (by linarith [hy.1]) (by linarith [hy.2]) hy.2).trans s640
    have := split y 640 (by linarith [hy.1]) hy.2
    calc |slopeOf 700 h y| ≤ 62967 / 5000000 + cU * alpha1 * (640 * ((11722819 : ℕ) / 10 ^ 7)) := by linarith
      _ ≤ AX640 := by norm_num [cU, alpha1, AX640]
  · -- `[640, 700]`
    have hv' := (h2fwin y 700 (by linarith [hy.1]) hy.2 hy.2).trans s700
    have := split y 700 (by linarith [hy.1]) hy.2
    calc |slopeOf 700 h y| ≤ 1317049 / 100000000 + cU * alpha1 * (700 * ((11748690 : ℕ) / 10 ^ 7)) := by linarith
      _ ≤ AX700 := by norm_num [cU, alpha1, AX700]

/-! ### Bridge to the consumers' form -/

/-- **Z4a in the consumers' form** `AxisAngles (B.f B.τ₁)` (review R_ZS §1.1 "Feeding"): for any bootstrap data `B`
whose `τ₁` slope is the hand-off slope `slopeOf 700 h`. -/
theorem axisAngles_of_eq {f g : ℝ → ℝ} (hfg : ∀ y ∈ Icc (50 : ℝ) 700, f y = g y) (hg : AxisAngles g) :
    AxisAngles f := by
  obtain ⟨a, b, c, d, e⟩ := hg
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hfg y ⟨hy.1, by linarith [hy.2]⟩]; exact a y hy
  · rw [hfg y ⟨by linarith [hy.1], by linarith [hy.2]⟩]; exact b y hy
  · rw [hfg y ⟨by linarith [hy.1], by linarith [hy.2]⟩]; exact c y hy
  · rw [hfg y ⟨by linarith [hy.1], by linarith [hy.2]⟩]; exact d y hy
  · rw [hfg y ⟨by linarith [hy.1], hy.2⟩]; exact e y hy

/-- **Z4a at the bootstrap data**: `AxisAngles (B.f B.τ₁)` from the hand-off identification
(`Glue.f_τ₁_of_handOff`: `B.f B.τ₁ = slopeOf 700 h`), the hand-off and the flow. This is the premise `hax` of
`memB4_closure_v2`, `ufineStrip2_statement`, `h6Geom*_v2_statement`, `b4Open_v2_statement`. -/
theorem axisAngles_τ₁ {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hI : Glue.HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hγ : IsCDF I γ) (ht : P₁.t ∈ I) :
    AxisAngles (B.f B.τ₁) := by
  rw [Glue.f_τ₁_of_handOff hI H]
  exact axisAngle_holds S D I γ θ₀ P₁ u θ h ϑ θend hγ ht H

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3V2.axisAngle_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axisAngle_holds
/-- info: 'CWFlow.Hairclip.Zone3V2.axisAngles_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axisAngles_of_eq
/-- info: 'CWFlow.Hairclip.Zone3V2.axisAngles_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axisAngles_τ₁

end CWFlow.Hairclip.Zone3V2
