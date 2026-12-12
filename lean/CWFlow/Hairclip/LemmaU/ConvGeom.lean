import CWFlow.Hairclip.LemmaU.PUSpec
import CWFlow.Hairclip.LemmaU.PUForm
import CWFlow.Hairclip.LemmaU.PUFix
import CWFlow.Hairclip.LemmaU.NumUHairBasis
import CWFlow.Hairclip.LemmaU.Profile
import CWFlow.Hairclip.LemmaU.PUEnergyLeib
import CWFlow.Hairclip.LemmaU.PUBridge
import CWFlow.Hairclip.Toolkit.WL2
import CWFlow.Hairclip.SAD1.Jets

/-!
# M6b: Conversion geometric & analytic bounds (`ConvGeom`)

Elementary bounds and spatial/time-slice reductions used by `ConvU.lean` (`Unit M6b`, `ConvSpec`):

* `log_le_half_sub_inv`, `log_div_le_wt`: `ln x ≤ ½(x − x⁻¹)` for `x ≥ 1`, bounding `s_{i+1} − s_i` by
  the discrete trapezoidal weight `wtQ`;
* `WU_mono_nonpos`: `WU` is nondecreasing on `(−∞, 0]` (from `WJ.WU_monotoneOn` on `(-∞, ℓ₁/2]`);
* inner-ramp integrand identities matching `dInfl`, `dRamp`, `dRs` with `fInn`, `fE`, `fX`, `fRs`;
* spatial Minkowski & mismatch bounds:
  - `shell_vA_le_EA`: `∫_{ln 28}^{ln 56} ω (z^A_j)² ≤ E^A_j`,
  - `shell_deltaU_le`: `∫_{ln 28}^{ln 56} ω (∂_s^j δU)² ≤ T_deltaU j`,
  - `shell_v_le_Ek`: `∫_{ln 28}^{ln 56} ω z_j² ≤ U.Ek j`,
  - `dRamp_split_le`: `L²`-Minkowski split for `z_k = z^A_k − ∂_s^k δU` (`k = 2, 3`);
* `spaceTime_minkowski`: 1D weighted Cauchy–Schwarz in `t` giving `∫(a + b + 2√(ab)) ≤ A + B + 2√(AB)`;
* `xA_continuousOn` & `xA_integrableOn`: continuity & integrability of the (A) dissipation slice `X_k(t)` on
  `[τ₁, σ]` directly from `smooth_input` and `alphaMod_input`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.ConvGeom

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Elementary log and window inequalities -/

/-- For `x ≥ 1`, `ln x ≤ (x − x⁻¹) / 2`. -/
theorem log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  let g : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hmono : MonotoneOn g (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) ?_ ?_ ?_
    · refine ContinuousOn.sub ((continuousOn_id.sub (continuousOn_inv₀.mono fun (t : ℝ) ht =>
        (by simp only [mem_Ici] at ht; linarith : t ≠ 0))).div_const 2) ?_
      exact Real.continuousOn_log.mono fun (t : ℝ) ht =>
        (by simp only [mem_Ici] at ht; linarith : t ≠ 0)
    · intro t ht
      simp only [interior_Ici, mem_Ioi] at ht
      have ht0 : t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2) ((1 - (-(t ^ 2)⁻¹)) / 2) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ici, mem_Ioi] at ht
      have ht0 : t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2) ((1 - (-(t ^ 2)⁻¹)) / 2) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have hd : HasDerivAt g ((1 - -(t ^ 2)⁻¹) / 2 - t⁻¹) t := hd1.sub hd2
      rw [hd.deriv]
      have hsq : 0 ≤ (1 - t⁻¹) ^ 2 / 2 := by positivity
      have heq : (1 - (-(t ^ 2)⁻¹)) / 2 - t⁻¹ = (1 - t⁻¹) ^ 2 / 2 := by
        field_simp
        ring
      rw [heq]
      exact hsq
  have h1 : (1 : ℝ) ∈ Ici (1 : ℝ) := mem_Ici.mpr le_rfl
  have hx' : x ∈ Ici (1 : ℝ) := hx
  have hg := hmono h1 hx' hx
  dsimp only [g] at hg
  norm_num at hg
  linarith

/-- For `0 < a ≤ b`, `ln b − ln a ≤ (b / a − a / b) / 2`. -/
theorem log_div_le_wt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b / a - a / b) / 2 := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 1 ≤ b / a := (one_le_div ha).2 hab
  have hlog := log_le_half_sub_inv h1
  rw [Real.log_div hb.ne' ha.ne', inv_div] at hlog
  exact hlog

/-- `WU` is nondecreasing on `(−∞, 0]`. -/
theorem WU_mono_nonpos {a b : ℝ} (ha : a ≤ b) (hb : b ≤ 0) : WU a ≤ WU b := by
  have hel := ell1_pos
  exact WJ.WU_monotoneOn (by simp only [mem_Iic]; linarith) (by simp only [mem_Iic]; linarith) ha

/-! ### Inner-ramp profile identities on `s ∈ [ln 28, ln 56]` -/

theorem log28_le_log56 : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)

theorem tU_exp (s : ℝ) : tU (Real.exp s) = (s - Real.log 28) / Real.log 2 := by
  unfold tU
  rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]

theorem tU_mem_Icc {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    tU (Real.exp s) ∈ Icc (0 : ℝ) 1 := by
  rw [tU_exp]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h56 : Real.log 56 - Real.log 28 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  constructor
  · exact div_nonneg (sub_nonneg.2 hs.1) hl2.le
  · rw [div_le_one hl2, sub_le_iff_le_add']
    linarith [hs.2, h56]

theorem uS_eq_sstep {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : uS u = LemmaO.sstep u := by
  unfold LemmaO.sstep LemmaO.clamp01 LemmaO.sPoly uS
  rw [min_eq_left hu.2, max_eq_right hu.1]

theorem uS1_eq_sstep1 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : uS1 u = LemmaO.sstep1 u := by
  unfold LemmaO.sstep1 LemmaO.clamp01 LemmaO.sPoly1 uS1
  rw [min_eq_left hu.2, max_eq_right hu.1]
  ring

theorem uS_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ uS u := by
  rw [uS_eq_sstep hu]; exact LemmaO.sstep_nonneg u

theorem uS1_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ uS1 u := by
  rw [uS1_eq_sstep1 hu]; exact LemmaO.sstep1_nonneg u

theorem etaU_exp_eq_uS {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    etaU (Real.exp s) = uS (tU (Real.exp s)) := by
  rw [WJ.etaU_exp, ← tU_exp, uS_eq_sstep (tU_mem_Icc hs)]

theorem deriv_etaSq_eq_fInn_factor {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    deriv (fun s => etaU (Real.exp s) ^ 2) s =
      |2 * uS (tU (Real.exp s)) * uS1 (tU (Real.exp s))| / Real.log 2 := by
  have hu := tU_mem_Icc hs
  rw [PU.deriv_etaSq']
  unfold PU.dEtaSq
  rw [etaU_exp_eq_uS hs, ← tU_exp, ← uS1_eq_sstep1 hu]
  have hnn : 0 ≤ 2 * uS (tU (Real.exp s)) * uS1 (tU (Real.exp s)) :=
    mul_nonneg (mul_nonneg (by norm_num) (uS_nonneg hu)) (uS1_nonneg hu)
  rw [abs_of_nonneg hnn]
  ring

theorem dInfl_integrand_eq {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y)
    (hs : s ∈ Icc (Real.log 28) (Real.log 56)) (j : ℕ) :
    deriv (fun s => etaU (Real.exp s) ^ 2) s * PU.thPhi B ρ t s * PU.zU B j t s ^ 2 =
      fInn (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (28 / Real.exp s) * PU.zU B j t s ^ 2 := by
  have hy0 : (Real.exp s) ≠ 0 := (Real.exp_pos s).ne'
  rw [deriv_etaSq_eq_fInn_factor hs]
  unfold PU.thPhi fInn
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  field_simp

theorem dRamp_integrand_eq_fE {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y) (k : ℕ) :
    PU.epsU s * PU.thPhi B ρ t s * PU.zU B k t s ^ 2 =
      PU.eps28 * fE (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (28 / Real.exp s) * PU.zU B k t s ^ 2 := by
  have hy0 : (Real.exp s) ≠ 0 := (Real.exp_pos s).ne'
  unfold PU.epsU PU.thPhi PU.eps28 fE
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  have he4 : Real.exp (-(4 * s)) = (Real.exp s ^ 4)⁻¹ := by
    rw [Real.exp_neg, show (4 : ℝ) * s = (4 : ℕ) * s by norm_num, Real.exp_nat_mul]
  rw [he4]
  field_simp

theorem dRamp_integrand_eq_fX {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y) (k : ℕ) :
    PU.epsU s * PU.thPhi B ρ t s * PU.zU B k t s ^ 2 =
      fX (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (PU.epsU s * (28 / Real.exp s)) * PU.zU B k t s ^ 2 := by
  have hy0 : (Real.exp s) ≠ 0 := (Real.exp_pos s).ne'
  unfold PU.thPhi fX
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  field_simp

theorem GhL_2_2_eq : PU.GhL 2 2 = 3.4276835e5 := by
  simp [PU.GhL, lit_Ghat_22]

theorem dRs_integrand_eq {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y)
    (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    PU.epsU s * max 0 (PU.GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU) * etaU (Real.exp s) ^ 2
        * WU (s - Real.log (ρ / B.lam t)) * phiU s * PU.zU B 2 t s ^ 2 =
      fRs 3.4276835e5 (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (28 / Real.exp s) * PU.zU B 2 t s ^ 2 := by
  have hy0 : (Real.exp s) ≠ 0 := (Real.exp_pos s).ne'
  rw [GhL_2_2_eq, etaU_exp_eq_uS hs]
  unfold PU.epsU fRs
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  have he4 : Real.exp (-(4 * s)) = (Real.exp s ^ 4)⁻¹ := by
    rw [Real.exp_neg, show (4 : ℝ) * s = (4 : ℕ) * s by norm_num, Real.exp_nat_mul]
  rw [he4]
  field_simp

/-! ### Closed-rectangle `vA` continuity, `energyA` and `X_k` integrability -/

theorem lam1_pos_of {B : BSData} {σ : ℝ} (hpos : lamPos_input B σ) (hle : B.τ₁ ≤ σ) : 0 < B.lam1 :=
  hpos B.τ₁ ⟨le_rfl, hle⟩

theorem vA_slice_contDiffOn {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (_hαm : alphaMod_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) :
    ContDiffOn ℝ ∞ (fun s => B.vA t (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) := by
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  have hYm : 700 ≤ B.Ymax t := by
    unfold BSData.Ymax
    rw [le_div_iff₀ hl]
    linarith
  have hsub : Icc (Real.log 14) (Real.log 700) ⊆ Icc (Real.log 14) (Real.log (B.Ymax t)) :=
    Icc_subset_Icc_right (Real.log_le_log (by norm_num) hYm)
  have hf := (fexp_contDiffOn hsm ht).mono hsub
  have heq : (fun s => B.vA t (Real.exp s)) =
      fun s => B.f t (Real.exp s) - cU * B.alpha t * Real.exp (s * pExp) := by
    funext s
    simp only [BSData.vA, Uprof, Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp]
  rw [heq]
  exact hf.sub (by fun_prop)

theorem shell_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : EqOn f g (Ioo a b)) : IntervalIntegrable g volume a b ∧ (∫ s in a..b, f s) = ∫ s in a..b, g s := by
  have h1 : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo] at hf ⊢
    exact hf.congr_fun h measurableSet_Ioo
  have h2 : (∫ s in a..b, f s) = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_set (f := g) Ioo_ae_eq_Ioc.symm]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h
  exact ⟨h1, h2⟩

theorem vA_shell_integrable {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (j : ℕ) {w : ℝ → ℝ} (hw : Continuous w) {a' b' : ℝ} (hab' : a' ≤ b')
    (ha : Real.log 14 ≤ a') (hb : b' ≤ Real.log 700) :
    IntervalIntegrable (fun s => w s * sDer j (B.vA t) s ^ 2) volume a' b' := by
  have hg := vA_slice_contDiffOn hF hpos hab hαm hsm ht
  set fW := iteratedDerivWithin j (fun s => B.vA t (Real.exp s)) (Icc (Real.log 14) (Real.log 700))
  have hsub : Icc a' b' ⊆ Icc (Real.log 14) (Real.log 700) := Icc_subset_Icc ha hb
  have hcont : ContinuousOn (fun s => w s * fW s ^ 2) (Icc a' b') := by
    have hfW : ContinuousOn fW (Icc (Real.log 14) (Real.log 700)) :=
      hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top)
        (uniqueDiffOn_Icc SA.D1.log14_lt_log700)
    exact hw.continuousOn.mul ((hfW.mono hsub).pow 2)
  refine (shell_congr_Ioo hab' (hcont.intervalIntegrable_of_Icc hab') fun s hs => ?_).1
  have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hca : ContDiffAt ℝ j (fun u => B.vA t (Real.exp u)) s :=
    (hg.contDiffAt (Icc_mem_nhds hs'.1 hs'.2)).of_le (by exact_mod_cast le_top)
  have heq : fW s = sDer j (B.vA t) s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc SA.D1.log14_lt_log700) hca (Ioo_subset_Icc_self hs')
  rw [heq]

theorem v_ramp_sDer_continuousOn {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) (k : ℕ) :
    ContinuousOn (fun s => sDer k (B.v t) s) (Icc (Real.log 28) (Real.log 56)) := by
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  have hYm : 700 ≤ B.Ymax t := by
    unfold BSData.Ymax
    rw [le_div_iff₀ hl]
    linarith
  have hsub : Icc (Real.log 28) (Real.log 56) ⊆ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
    intro s hs
    exact ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
      lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by linarith))⟩
  have hcd := PUE.contDiffOn_iteratedDeriv_open isOpen_Ioo (PUE.vsl_contDiffOn hpos hsm ht) k
  exact hcd.continuousOn.mono hsub

/-- `∫_{ln 28}^{ln 56} ω (z^A_j)² ≤ E^A_j` (`η_A = 1` on `[28, 56]`). -/
theorem shell_vA_le_EA {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) (j : ℕ) :
    ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * sDer j (B.vA t) s ^ 2 ≤ energyA (B.vA t) j := by
  have h14 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h28 : Real.log 28 ≤ Real.log 56 := log28_le_log56
  have h56 : Real.log 56 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have e : (∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * sDer j (B.vA t) s ^ 2) =
      ∫ s in Real.log 28..Real.log 56, SA.D1.wA s * sDer j (B.vA t) s ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28] at hs
    have hy : Real.exp s ∈ Icc (28 : ℝ) 350 := by
      constructor
      · calc (28 : ℝ) = Real.exp (Real.log 28) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp s := Real.exp_le_exp.2 hs.1
      · calc Real.exp s ≤ Real.exp (Real.log 56) := Real.exp_le_exp.2 hs.2
          _ = 56 := Real.exp_log (by norm_num)
          _ ≤ 350 := by norm_num
    simp only [SA.D1.wA, etaA_of_mem hy, one_pow, mul_one]
  rw [e]
  unfold energyA
  have hi := vA_shell_integrable hF hpos hab hαm hsm ht j SA.D1.continuous_wA
    SA.D1.log14_lt_log700.le le_rfl le_rfl
  refine intervalIntegral.integral_mono_interval h14 h28 h56 ?_ (by simpa only [SA.D1.wA] using hi)
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.zero_apply, SA.D1.wA]
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) (sq_nonneg _)

/-- Spatial mismatch integral bound on `[ln 28, ln 56]` for any `j : ℕ`. -/
theorem shell_deltaU_le {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) (j : ℕ) :
    ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * sDer j (deltaU B t) s ^ 2 ≤
      NumUHair.T_deltaU j := by
  have h28 : Real.log 28 ≤ Real.log 56 := log28_le_log56
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hlt := hpos t ht
  have heq : (fun s => sDer j (deltaU B t) s) =
      fun s => (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
        * pExp ^ j * Real.exp (pExp * s) := by
    funext s
    have hf : (fun u => deltaU B t (Real.exp u)) = fun u =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * Real.exp (pExp * u) :=
      funext (deltaU_exp h1 hlt)
    unfold sDer
    rw [hf, iteratedDeriv_const_mul_exp]
  have hcont : Continuous fun s => 28 / Real.exp s * sDer j (deltaU B t) s ^ 2 := by
    have e : (fun s => 28 / Real.exp s * sDer j (deltaU B t) s ^ 2) = fun s =>
        28 / Real.exp s * ((cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * pExp ^ j * Real.exp (pExp * s)) ^ 2 := by
      funext s; rw [congrFun heq s]
    rw [e]
    exact SA.D1.continuous_omega.mul (by fun_prop)
  set C := pExp ^ j * cdU * (56 : ℝ) ^ pExp
  have hpw : ∀ s ∈ Icc (Real.log 28) (Real.log 56),
      28 / Real.exp s * sDer j (deltaU B t) s ^ 2 ≤ C ^ 2 := by
    intro s hs
    have hy28 : 28 ≤ Real.exp s := by
      calc (28 : ℝ) = Real.exp (Real.log 28) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.2 hs.1
    have hy56 : Real.exp s ≤ 56 := by
      calc Real.exp s ≤ Real.exp (Real.log 56) := Real.exp_le_exp.2 hs.2
        _ = 56 := Real.exp_log (by norm_num)
    have hom : 28 / Real.exp s ≤ 1 := (div_le_one (Real.exp_pos s)).2 hy28
    have hd := lemma_dU hF hpos hab hαm ht j (Real.exp_pos s)
    rw [Real.log_exp] at hd
    have hp : (Real.exp s) ^ pExp ≤ (56 : ℝ) ^ pExp :=
      Real.rpow_le_rpow (Real.exp_pos s).le hy56 (by norm_num [pExp])
    have hpk : 0 ≤ pExp ^ j := pow_nonneg (by norm_num [pExp]) j
    have hcd : 0 ≤ cdU := by
      unfold cdU
      exact div_nonneg (mul_nonneg (by norm_num [cU]) MdU_nonneg) (by norm_num [pExp, SA.abar])
    have hle : |sDer j (deltaU B t) s| ≤ C := by
      calc |sDer j (deltaU B t) s| ≤ pExp ^ j * cdU * (Real.exp s) ^ pExp := hd
        _ ≤ C := mul_le_mul_of_nonneg_left hp (mul_nonneg hpk hcd)
    have hsq : sDer j (deltaU B t) s ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (sDer j (deltaU B t) s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc 28 / Real.exp s * sDer j (deltaU B t) s ^ 2 ≤ 1 * C ^ 2 :=
          mul_le_mul hom hsq (sq_nonneg _) (by positivity)
      _ = C ^ 2 := one_mul _
  have hle_int : ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * sDer j (deltaU B t) s ^ 2 ≤
      ∫ _s in Real.log 28..Real.log 56, C ^ 2 :=
    intervalIntegral.integral_mono_on h28 (hcont.intervalIntegrable _ _) intervalIntegrable_const hpw
  have hconst : (∫ _s in Real.log 28..Real.log 56, C ^ 2) = NumUHair.T_deltaU j := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h56 : Real.log 56 - Real.log 28 = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h56, mul_comm]
    rfl
  exact hle_int.trans_eq hconst

theorem v_eq_vA_sub_deltaU_sDer {B : BSData} {σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    sDer k (B.v t) s = sDer k (B.vA t) s - sDer k (deltaU B t) s := by
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  have hYm : 700 ≤ B.Ymax t := by
    unfold BSData.Ymax
    rw [le_div_iff₀ hl]
    linarith
  have hsI : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) :=
    ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
     lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by linarith))⟩
  have hv : ContDiffAt ℝ k (fun u => B.v t (Real.exp u)) s :=
    ((PUE.vsl_contDiffOn hpos hsm ht).contDiffAt (isOpen_Ioo.mem_nhds hsI)).of_le (by exact_mod_cast le_top)
  have hd_eq : (fun u => deltaU B t (Real.exp u)) = fun u =>
      (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
        * Real.exp (pExp * u) :=
    funext (deltaU_exp h1 hl)
  have hd : ContDiffAt ℝ k (fun u => deltaU B t (Real.exp u)) s := by
    rw [hd_eq]; exact (by fun_prop : ContDiff ℝ ∞ _).contDiffAt.of_le (by exact_mod_cast le_top)
  have hva : (fun u => B.vA t (Real.exp u)) =
      (fun u => B.v t (Real.exp u)) + (fun u => deltaU B t (Real.exp u)) := by
    funext u
    simp only [Pi.add_apply, ← vA_sub_v B t (Real.exp u)]
    ring
  unfold sDer
  have hsum := iteratedDeriv_add hv hd (x := s)
  rw [← hva] at hsum
  linarith

theorem minkowski_sq_add {W f g : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => W x * f x * g x) volume a b)
    (hiA : (∫ x in a..b, W x * f x ^ 2) ≤ A) (hiB : (∫ x in a..b, W x * g x ^ 2) ≤ B) :
    (∫ x in a..b, W x * (f x + g x) ^ 2) ≤ A + B + 2 * √(A * B) := by
  have hm := Toolkit.wl2_add_le hab hW hf hg hfg
  have h1 : K6.wl2 W a b f ≤ √A := by
    unfold K6.wl2; exact Real.sqrt_le_sqrt hiA
  have h2 : K6.wl2 W a b g ≤ √B := by
    unfold K6.wl2; exact Real.sqrt_le_sqrt hiB
  have htot : K6.wl2 W a b (fun x => f x + g x) ≤ √A + √B := hm.trans (add_le_add h1 h2)
  have hsq : K6.wl2 W a b (fun x => f x + g x) ^ 2 ≤ (√A + √B) ^ 2 :=
    pow_le_pow_left₀ (K6.wl2_nonneg _ _ _ _) htot 2
  rw [K6.wl2_sq hab hW] at hsq
  calc ∫ x in a..b, W x * (f x + g x) ^ 2 ≤ (√A + √B) ^ 2 := hsq
    _ = √A ^ 2 + √B ^ 2 + 2 * (√A * √B) := by ring
    _ = A + B + 2 * √(A * B) := by
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB, ← Real.sqrt_mul hA]

/-- Spatial inner-ramp shell bound `∫_{ln 28}^{ln 56} ω z_j² ≤ U.Ek j`. -/
theorem shell_v_le_Ek {B : BSData} {σ : ℝ} {U : PU.UData}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) {j : ℕ}
    (hEh : energyA (B.vA t) j ≤ U.Eh j) (hdU : NumUHair.T_deltaU j ≤ U.P.dU j) :
    ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B j t s ^ 2 ≤ U.Ek j := by
  have h28 : Real.log 28 ≤ Real.log 56 := log28_le_log56
  have h14 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h56 : Real.log 56 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hl := hpos t ht
  set W : ℝ → ℝ := fun s => 28 / Real.exp s
  set f : ℝ → ℝ := fun s => sDer j (B.vA t) s
  set g : ℝ → ℝ := fun s => -(sDer j (deltaU B t) s)
  have hW : ∀ s ∈ Icc (Real.log 28) (Real.log 56), 0 ≤ W s := fun s _ =>
    div_nonneg (by norm_num) (Real.exp_pos s).le
  have hif : IntervalIntegrable (fun s => W s * f s ^ 2) volume (Real.log 28) (Real.log 56) :=
    vA_shell_integrable hF hpos hab hαm hsm ht j SA.D1.continuous_omega h28 h14 h56
  have heqd : (fun s => sDer j (deltaU B t) s) =
      fun s => (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
        * pExp ^ j * Real.exp (pExp * s) := by
    funext s
    have hf : (fun u => deltaU B t (Real.exp u)) = fun u =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * Real.exp (pExp * u) :=
      funext (deltaU_exp h1 hl)
    unfold sDer
    rw [hf, iteratedDeriv_const_mul_exp]
  have hgc : Continuous g := by
    have e : g = fun s =>
        -((cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * pExp ^ j * Real.exp (pExp * s)) := by
      funext s; simp only [g]; rw [congrFun heqd s]
    rw [e]; fun_prop
  have hig : IntervalIntegrable (fun s => W s * g s ^ 2) volume (Real.log 28) (Real.log 56) :=
    (SA.D1.continuous_omega.mul (hgc.pow 2)).intervalIntegrable _ _
  have hv_c := v_ramp_sDer_continuousOn hF hpos hab hsm ht j
  have hiv : IntervalIntegrable (fun s => W s * (f s + g s) ^ 2) volume (Real.log 28) (Real.log 56) := by
    have hcongr : EqOn (fun s => W s * sDer j (B.v t) s ^ 2) (fun s => W s * (f s + g s) ^ 2)
        (Icc (Real.log 28) (Real.log 56)) := by
      intro s hs
      have e := v_eq_vA_sub_deltaU_sDer hF hpos hab hsm ht j hs
      dsimp only [f, g]
      rw [e]; ring_nf
    exact ((SA.D1.continuous_omega.continuousOn.mul (hv_c.pow 2)).intervalIntegrable_of_Icc h28).congr
      (fun s hs => by rw [uIoc_of_le h28] at hs; exact hcongr (Ioc_subset_Icc_self hs))
  have hifp : IntervalIntegrable (fun s => W s * f s * g s) volume (Real.log 28) (Real.log 56) := by
    have hcongr : ∀ s, W s * f s * g s = ((W s * (f s + g s) ^ 2) - W s * f s ^ 2 - W s * g s ^ 2) / 2 := by
      intro s; ring
    simp_rw [hcongr]
    exact ((hiv.sub hif).sub hig).div_const 2
  have hiA : (∫ s in Real.log 28..Real.log 56, W s * f s ^ 2) ≤ U.Eh j :=
    (shell_vA_le_EA hF hpos hab hαm hsm ht j).trans hEh
  have hiB : (∫ s in Real.log 28..Real.log 56, W s * g s ^ 2) ≤ U.P.dU j := by
    have eg : (fun s => W s * g s ^ 2) = fun s => W s * sDer j (deltaU B t) s ^ 2 := by
      funext s; simp only [g, neg_sq]
    rw [eg]
    exact (shell_deltaU_le hF hpos hab hαm ht j).trans hdU
  have hEh0 : 0 ≤ U.Eh j := (energyA_nonneg (B.vA t) j).trans hEh
  have hdU0 : 0 ≤ U.P.dU j := (show (0 : ℝ) ≤ NumUHair.T_deltaU j by unfold NumUHair.T_deltaU; positivity).trans hdU
  have hm := minkowski_sq_add h28 hW hEh0 hdU0 hif hig hifp hiA hiB
  have hzeq : (∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B j t s ^ 2) =
      ∫ s in Real.log 28..Real.log 56, W s * (f s + g s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28] at hs
    have e := v_eq_vA_sub_deltaU_sDer hF hpos hab hsm ht j hs
    dsimp only [W, f, g, PU.zU]
    rw [e]; ring_nf
  rw [hzeq]
  exact hm

/-- Inner-ramp `L²` Minkowski split for `k = 2, 3`:
`dRamp B ρ k t ≤ ∫ εΘφ (z^A_k)² + ∫ εΘφ (∂_s^k δU)² + 2√(⋯)`. -/
theorem dRamp_split_le {B : BSData} {σ ρ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) (k : ℕ) :
    PU.dRamp B ρ k t ≤
      (∫ s in Real.log 28..Real.log 56, PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2)
      + (∫ s in Real.log 28..Real.log 56, PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2)
      + 2 * √((∫ s in Real.log 28..Real.log 56, PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2) *
              (∫ s in Real.log 28..Real.log 56, PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2)) := by
  have h28 : Real.log 28 ≤ Real.log 56 := log28_le_log56
  have h14 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h56 : Real.log 56 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have h1 := lam1_pos_of hpos (ht.1.trans ht.2)
  have hl := hpos t ht
  set W : ℝ → ℝ := fun s => PU.epsU s * PU.thPhi B ρ t s
  set f : ℝ → ℝ := fun s => sDer k (B.vA t) s
  set g : ℝ → ℝ := fun s => -(sDer k (deltaU B t) s)
  have hWc : Continuous W := by
    unfold W PU.epsU PU.thPhi
    have hW := (WJ.contDiff_WU_sub (Real.log (ρ / B.lam t))).continuous
    have hD := WJ.contDiff_DU.continuous
    have hP := WJ.contDiff_phiU.continuous
    fun_prop
  have hW0 : ∀ s ∈ Icc (Real.log 28) (Real.log 56), 0 ≤ W s := fun s _ => by
    unfold W PU.epsU PU.thPhi
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (WU_pos _).le (WJ.DU_pos' s).le) (WJ.phiU_pos' s).le)
  have hif : IntervalIntegrable (fun s => W s * f s ^ 2) volume (Real.log 28) (Real.log 56) := by
    have hv := vA_shell_integrable hF hpos hab hαm hsm ht k SA.D1.continuous_omega h28 h14 h56
    -- `W s = (W s / (28 / exp s)) * (28 / exp s)` with continuous ratio
    set R : ℝ → ℝ := fun s => W s * (Real.exp s / 28)
    have hRc : Continuous R := hWc.mul (Real.continuous_exp.div_const 28)
    have e : (fun s => W s * f s ^ 2) = fun s => R s * (28 / Real.exp s * f s ^ 2) := by
      funext s; simp only [R]; field_simp [(Real.exp_pos s).ne']
    rw [e]
    exact hv.continuousOn_mul hRc.continuousOn
  have heqd : (fun s => sDer k (deltaU B t) s) =
      fun s => (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
        * pExp ^ k * Real.exp (pExp * s) := by
    funext s
    have hf : (fun u => deltaU B t (Real.exp u)) = fun u =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * Real.exp (pExp * u) :=
      funext (deltaU_exp h1 hl)
    unfold sDer
    rw [hf, iteratedDeriv_const_mul_exp]
  have hgc : Continuous g := by
    have e : g = fun s =>
        -((cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * pExp ^ k * Real.exp (pExp * s)) := by
      funext s; simp only [g]; rw [congrFun heqd s]
    rw [e]; fun_prop
  have hig : IntervalIntegrable (fun s => W s * g s ^ 2) volume (Real.log 28) (Real.log 56) :=
    (hWc.mul (hgc.pow 2)).intervalIntegrable _ _
  have hv_c := v_ramp_sDer_continuousOn hF hpos hab hsm ht k
  have hiv : IntervalIntegrable (fun s => W s * (f s + g s) ^ 2) volume (Real.log 28) (Real.log 56) := by
    have hcongr : EqOn (fun s => W s * sDer k (B.v t) s ^ 2) (fun s => W s * (f s + g s) ^ 2)
        (Icc (Real.log 28) (Real.log 56)) := by
      intro s hs
      have e := v_eq_vA_sub_deltaU_sDer hF hpos hab hsm ht k hs
      dsimp only [f, g]
      rw [e]; ring_nf
    exact ((hWc.continuousOn.mul (hv_c.pow 2)).intervalIntegrable_of_Icc h28).congr
      (fun s hs => by rw [uIoc_of_le h28] at hs; exact hcongr (Ioc_subset_Icc_self hs))
  have hifp : IntervalIntegrable (fun s => W s * f s * g s) volume (Real.log 28) (Real.log 56) := by
    have hcongr : ∀ s, W s * f s * g s = ((W s * (f s + g s) ^ 2) - W s * f s ^ 2 - W s * g s ^ 2) / 2 := by
      intro s; ring
    simp_rw [hcongr]
    exact ((hiv.sub hif).sub hig).div_const 2
  set A := ∫ s in Real.log 28..Real.log 56, W s * f s ^ 2
  set B' := ∫ s in Real.log 28..Real.log 56, W s * g s ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg h28 fun s hs =>
    mul_nonneg (hW0 s hs) (sq_nonneg _)
  have hB0 : 0 ≤ B' := intervalIntegral.integral_nonneg h28 fun s hs =>
    mul_nonneg (hW0 s hs) (sq_nonneg _)
  have hm := minkowski_sq_add h28 hW0 hA0 hB0 hif hig hifp le_rfl le_rfl
  have eB : B' = ∫ s in Real.log 28..Real.log 56, W s * sDer k (deltaU B t) s ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [g]; rw [neg_sq]
  have eRamp : PU.dRamp B ρ k t = ∫ s in Real.log 28..Real.log 56, W s * (f s + g s) ^ 2 := by
    unfold PU.dRamp
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28] at hs
    have e := v_eq_vA_sub_deltaU_sDer hF hpos hab hsm ht k hs
    dsimp only [W, f, g, PU.zU]
    rw [e]; ring_nf
  rw [eRamp, ← eB]
  exact hm

/-- Space-time 1D Minkowski over `[a, b]` from pointwise `d t ≤ x t + y t + 2 √(x t * y t)`. -/
theorem spaceTime_minkowski {d x y : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hd : IntervalIntegrable d volume a b) (hx : IntervalIntegrable x volume a b) (hy : IntervalIntegrable y volume a b)
    (hx0 : ∀ t ∈ Icc a b, 0 ≤ x t) (hy0 : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hxy : ∀ t ∈ Icc a b, d t ≤ x t + y t + 2 * √(x t * y t))
    (hxA : ∫ t in a..b, x t ≤ A) (hyB : ∫ t in a..b, y t ≤ B) :
    ∫ t in a..b, d t ≤ A + B + 2 * √(A * B) := by
  set F : ℝ → ℝ := fun t => √(x t)
  set G : ℝ → ℝ := fun t => √(y t)
  have h1 : IntervalIntegrable (fun t => (1 : ℝ) * F t ^ 2) volume a b := by
    refine hx.congr fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    simp only [F, one_mul, Real.sq_sqrt (hx0 t (Ioc_subset_Icc_self ht))]
  have h2 : IntervalIntegrable (fun t => (1 : ℝ) * G t ^ 2) volume a b := by
    refine hy.congr fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    simp only [G, one_mul, Real.sq_sqrt (hy0 t (Ioc_subset_Icc_self ht))]
  have hm : IntervalIntegrable (fun t => √(x t * y t)) volume a b := by
    have hsm : IntegrableOn (fun t => √(x t * y t)) (Ioc a b) := by
      have hm1 : AEStronglyMeasurable (fun t => √(x t * y t)) (volume.restrict (Ioc a b)) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable (hx.1.aestronglyMeasurable.mul hy.1.aestronglyMeasurable)
      have hdom : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖√(x t * y t)‖ ≤ (x t + y t) / 2 := by
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
        have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : 0 ≤ (√(x t) - √(y t)) ^ 2 := sq_nonneg _
        have e1 : √(x t) ^ 2 = x t := Real.sq_sqrt (hx0 t htI)
        have e2 : √(y t) ^ 2 = y t := Real.sq_sqrt (hy0 t htI)
        have e3 : √(x t) * √(y t) = √(x t * y t) := (Real.sqrt_mul (hx0 t htI) (y t)).symm
        nlinarith
      exact ((hx.1.add hy.1).div_const 2).mono' hm1 hdom
    exact ⟨hsm, by rw [Ioc_eq_empty (not_lt.2 hab)]; exact integrableOn_empty⟩
  have hfg : IntervalIntegrable (fun t => (1 : ℝ) * F t * G t) volume a b := by
    refine hm.congr fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    simp only [F, G, one_mul, ← Real.sqrt_mul (hx0 t (Ioc_subset_Icc_self ht)) (y t)]
  have hcs := Toolkit.abs_integral_W_mul_le hab (fun _ _ => zero_le_one) h1 h2 hfg
  have hpw : ∀ t ∈ Icc a b, d t ≤ x t + y t + 2 * ((1 : ℝ) * F t * G t) := fun t ht => by
    have := hxy t ht
    simpa only [F, G, one_mul, ← Real.sqrt_mul (hx0 t ht) (y t)] using this
  have hsum_int : IntervalIntegrable (fun t => x t + y t + 2 * ((1 : ℝ) * F t * G t)) volume a b :=
    (hx.add hy).add (hfg.const_mul 2)
  have hint := intervalIntegral.integral_mono_on hab hd hsum_int hpw
  rw [intervalIntegral.integral_add (hx.add hy) (hfg.const_mul 2),
    intervalIntegral.integral_add hx hy, intervalIntegral.integral_const_mul] at hint
  have hwl : K6.wl2 (fun _ => (1 : ℝ)) a b F * K6.wl2 (fun _ => (1 : ℝ)) a b G ≤ √(A * B) := by
    have w1 : K6.wl2 (fun _ => (1 : ℝ)) a b F ≤ √A := by
      unfold K6.wl2
      refine Real.sqrt_le_sqrt ?_
      refine (intervalIntegral.integral_congr fun t ht => ?_).le.trans hxA
      rw [uIcc_of_le hab] at ht
      simp only [F, one_mul, Real.sq_sqrt (hx0 t ht)]
    have w2 : K6.wl2 (fun _ => (1 : ℝ)) a b G ≤ √B := by
      unfold K6.wl2
      refine Real.sqrt_le_sqrt ?_
      refine (intervalIntegral.integral_congr fun t ht => ?_).le.trans hyB
      rw [uIcc_of_le hab] at ht
      simp only [G, one_mul, Real.sq_sqrt (hy0 t ht)]
    calc K6.wl2 (fun _ => (1 : ℝ)) a b F * K6.wl2 (fun _ => (1 : ℝ)) a b G
        ≤ √A * √B := mul_le_mul w1 w2 (K6.wl2_nonneg _ _ _ _) (Real.sqrt_nonneg _)
      _ = √(A * B) := (Real.sqrt_mul hA B).symm
  have hI := (le_abs_self _).trans (hcs.trans hwl)
  linarith

/-- Continuity of the (A) dissipation slice `t ↦ X_k(t)` on `[τ₁, σ]` (`τ₁ < σ`) directly from `smooth_input`
and `alphaMod_input`. -/
theorem xA_continuousOn {B : BSData} {σ : ℝ} (hlt : B.τ₁ < σ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) (j : ℕ) :
    ContinuousOn (fun t => ∫ s in Real.log 28..Real.log 350,
      Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer j (B.vA t) s ^ 2) (Icc B.τ₁ σ) := by
  have h14 : Real.log 14 < Real.log 700 := SA.D1.log14_lt_log700
  have hsub28 : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  set t1 := σ - B.τ₁
  have ht1 : 0 < t1 := sub_pos.mpr hlt
  set Gs : ℝ × ℝ → ℝ := fun q => B.vA (B.τ₁ + q.1) (Real.exp q.2)
  have hGs : ContDiffOn ℝ ∞ Gs (LemmaO.rect t1 (Real.log 14) (Real.log 700)) := by
    have hmap : MapsTo (fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2))
        (LemmaO.rect t1 (Real.log 14) (Real.log 700)) (RgnU B σ) := by
      intro q hq
      have htI : B.τ₁ + q.1 ∈ Icc B.τ₁ σ := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h1 := lam1_pos_of hpos hlt.le
      have hl := hpos (B.τ₁ + q.1) htI
      have hle := lam_le_lam1 hF hpos hab htI
      have hYm : 700 ≤ B.Ymax (B.τ₁ + q.1) := by
        unfold BSData.Ymax; rw [le_div_iff₀ hl]; linarith
      exact ⟨htI, hq.2.1, hq.2.2.trans (Real.log_le_log (by norm_num) hYm)⟩
    have hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f (B.τ₁ + q.1) (Real.exp q.2))
        (LemmaO.rect t1 (Real.log 14) (Real.log 700)) :=
      hsm.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2)).contDiffOn hmap
    have hα : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.alpha (B.τ₁ + q.1))
        (LemmaO.rect t1 (Real.log 14) (Real.log 700)) :=
      hαm.1.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.τ₁ + q.1).contDiffOn
        fun q hq => ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have heq : Gs = fun q => B.f (B.τ₁ + q.1) (Real.exp q.2) - cU * B.alpha (B.τ₁ + q.1) * Real.exp (q.2 * pExp) := by
      funext q
      simp only [Gs, BSData.vA, Uprof, Real.rpow_def_of_pos (Real.exp_pos q.2), Real.log_exp]
    rw [heq]
    exact hf.sub ((contDiffOn_const.mul hα).mul (by fun_prop))
  set zeta : ℝ × ℝ → ℝ := fun q => (LemmaO.pdx t1 (Real.log 14) (Real.log 700))^[j] Gs (q.1 - B.τ₁, q.2)
  have hzc : ContinuousOn zeta (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 350)) := by
    have h0 := (LemmaO.contDiffOn_pdx_iterate hGs ht1 h14 j).continuousOn
    have hcomp : ContinuousOn zeta (Icc B.τ₁ σ ×ˢ Icc (Real.log 14) (Real.log 700)) :=
      h0.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - B.τ₁, q.2)).continuousOn
        fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    exact hcomp.mono (prod_mono_right (Icc_subset_Icc (Real.log_le_log (by norm_num) (by norm_num))
      (Real.log_le_log (by norm_num) (by norm_num))))
  have hFc : ContinuousOn (fun q : ℝ × ℝ => Real.exp (-(4 * q.2)) * (28 / Real.exp q.2) * zeta q ^ 2)
      (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 350)) :=
    ((Continuous.mul (by fun_prop) (continuous_const.div (Real.continuous_exp.comp continuous_snd)
      fun q => (Real.exp_pos q.2).ne')).continuousOn).mul (hzc.pow 2)
  have hpc := SA.D1.continuousOn_paramIntegral hsub28 hFc
  refine hpc.congr fun t ht => ?_
  have hg := vA_slice_contDiffOn hF hpos hab hαm hsm ht
  refine (shell_congr_Ioo hsub28
    (f := fun s => Real.exp (-(4 * s)) * (28 / Real.exp s) * zeta (t, s) ^ 2)
    (g := fun s => Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer j (B.vA t) s ^ 2)
    ((hFc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun s hs =>
      ⟨ht, hs⟩).intervalIntegrable_of_Icc hsub28)
    fun s hs => ?_).2.symm
  · have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num : (14 : ℝ) < 28)) hs.1.le,
       lt_trans hs.2 (Real.log_lt_log (by norm_num) (by norm_num : (350 : ℝ) < 700))⟩
    have hca : ContDiffAt ℝ j (fun u => B.vA t (Real.exp u)) s :=
      (hg.contDiffAt (Icc_mem_nhds hs'.1 hs'.2)).of_le (by exact_mod_cast le_top)
    have e1 : sDer j (B.vA t) s = iteratedDerivWithin j (fun u => B.vA t (Real.exp u))
        (Icc (Real.log 14) (Real.log 700)) s :=
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h14) hca (Ioo_subset_Icc_self hs')).symm
    have hτ' : t - B.τ₁ ∈ Icc 0 t1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have eGs : (fun u => B.vA t (Real.exp u)) = fun y => Gs (t - B.τ₁, y) := by
      funext y; simp only [Gs, add_sub_cancel]
    have e2 : iteratedDerivWithin j (fun u => B.vA t (Real.exp u)) (Icc (Real.log 14) (Real.log 700)) s =
        zeta (t, s) := by
      rw [eGs]
      exact LemmaO.iteratedDerivWithin_eq_pdx_iterate hGs ht1 h14 hτ' j s (Ioo_subset_Icc_self hs')
    dsimp only
    rw [e1, e2]

theorem xA_integrableOn {B : BSData} {σ τρ τ : ℝ} (hτρ : B.τ₁ ≤ τρ) (hτ : τ ≤ σ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) (j : ℕ) :
    IntegrableOn (fun t => ∫ s in Real.log 28..Real.log 350,
      Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer j (B.vA t) s ^ 2) (Ioc τρ τ) := by
  rcases le_or_gt τ τρ with h | h
  · rw [Ioc_eq_empty (not_lt.mpr h)]; exact integrableOn_empty
  · have hlt : B.τ₁ < σ := hτρ.trans_lt (h.trans_le hτ)
    have hsub : Icc τρ τ ⊆ Icc B.τ₁ σ := Icc_subset_Icc hτρ hτ
    exact (((xA_continuousOn hlt hF hpos hab hαm hsm j).mono hsub).intervalIntegrable_of_Icc h.le).1

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.log_le_half_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log_le_half_sub_inv
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.WU_mono_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WU_mono_nonpos
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.shell_v_le_Ek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shell_v_le_Ek
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.dRamp_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dRamp_split_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.spaceTime_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spaceTime_minkowski
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvGeom.xA_integrableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xA_integrableOn

end CWFlow.Hairclip.Step3.LemmaU.ConvGeom
