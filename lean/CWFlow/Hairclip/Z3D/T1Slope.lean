import CWFlow.Hairclip.Z3D.Arith
import CWFlow.Hairclip.Z3D.Member
import CWFlow.Hairclip.Glue.FarCurvArc

/-!
# D5A Wave 1, U4: `t₁` axis angles and ray-chart slopes (`(H3)` continuous windows + chained far)

Provides both `t₁` ray-chart bounds used by `U5`–`U8`:
* Part A (cone regime `[50, 379.6875]`): `t1_H3_bounds` gives pointwise `|v|`, `|sDer 1 v|`, `|f|`, `|y f_y|` on any
  continuous `(H3)` window `[W/(3/2), W]` (`W ∈ [75, 379.6875]`), plus `F0_3796875_le : F0H3 (6075/16) ≤ 927676/10^7`;
* Part B (chained far `[379.5, 700]`): `t1_ray_curv_far` bounds `|f₁'(y)/(1+f₁(y)²)^{3/2}| ≤ 0.04/113` via `Z3D/Member`
  and `FC.frame_jets` / `FC.q_id`; `t1_far_angle_le` integrates the curvature via MVT (`|f₁| ≤ ½`), and `t1_far_fD_le`
  gives `|y f₁'(y)| ≤ (0.04/113) p32(sq1(f₁ y)) y`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)
open CWFlow.Hairclip.LemmaO (dx HypA)

/-! ### Part A: continuous `(H3)` window Sobolev bounds at `t₁` -/

def S0H3 (W : ℝ) : ℝ := √(W / 28 * H3thr 0 / Step3.ell1 + 2 * √(W / 28 * H3thr 0 * (W / 28 * H3thr 1)))
def S1H3 (W : ℝ) : ℝ := √(W / 28 * H3thr 1 / Step3.ell1 + 2 * √(W / 28 * H3thr 1 * (W / 28 * H3thr 2)))

theorem B_v_τ₁_eq {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    B.v B.τ₁ = fun y => slopeOf 700 h y - Uprof P₁.alpha y := by
  ext y
  unfold BSData.v
  rw [Glue.f_τ₁_of_handOff hI H, hI.alpha_eq]
  have heq : U1At P₁.alpha B.lam1 (B.lam B.τ₁) y = Uprof P₁.alpha y := by
    have h1 : B.lam B.τ₁ = B.lam1 := rfl
    have hl : 0 < B.lam1 := hI.lam1_eq ▸ H.lam_pos
    rw [h1]
    unfold U1At U1 Uprof
    rw [mul_div_cancel_left₀ _ hl.ne']
  rw [heq]

/-- Continuous `(H3)` window Sobolev bounds at `t₁` on `[W / (3/2), W]`, `W ∈ [75, 379.6875]`. -/
theorem t1_H3_bounds {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend W y₁ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hI : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hWlo : 50 * (3 / 2) ≤ W) (hWhi : W ≤ 379.6875) (hy₁ : y₁ ∈ Icc (W / (3 / 2)) W) :
    |B.v B.τ₁ y₁| ≤ S0H3 W ∧
    |sDer 1 (B.v B.τ₁) (Real.log y₁)| ≤ S1H3 W ∧
    |B.f B.τ₁ y₁| ≤ Uprof alpha1 W + S0H3 W ∧
    |B.fD B.τ₁ y₁| ≤ pExp * Uprof alpha1 W + S1H3 W := by
  set yw := W / (3 / 2) with hyw_def
  have hyw : yw ∈ Icc yWin0 yWin1 := ⟨by unfold yWin0; linarith, by unfold yWin1; linarith⟩
  have hWy : 3 / 2 * yw = W := by rw [hyw_def]; field_simp
  have h14 : 14 ≤ yw := by linarith [hyw.1]
  have hlt : yw < W := by linarith [hyw.1]
  have hW700 : W ≤ 700 := by linarith
  have hyw0 : 0 < yw := by linarith
  have hlog : Step3.ell1 ≤ Real.log W - Real.log yw := by
    rw [← hWy, Real.log_mul (by norm_num) hyw0.ne']
    unfold Step3.ell1; linarith
  have hell0 : 0 < Step3.ell1 := lt_of_lt_of_le (by norm_num) ell1_ge_sharp
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv_def
  have hv_eq : B.v B.τ₁ = v := B_v_τ₁_eq hI H
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    Glue.vexp_τ₁_contDiffOn hγ ht H
  have hh3 : ∀ j < 4, shellE v j yw W ≤ H3thr j := fun j hj => by
    rw [← hWy]; exact H.h3 yw hyw j hj
  -- 1. `|v y₁| ≤ S0H3 W`
  have hv0 : |B.v B.τ₁ y₁| ≤ S0H3 W := by
    rw [hv_eq]
    exact v_window hg h14 hlt hW700 le_rfl hell0 hlog (hh3 0 (by norm_num))
      (hh3 1 (by norm_num)) y₁ hy₁
  -- 2. `|sDer 1 v (log y₁)| ≤ S1H3 W` via `abs_le_of_energy` on `G1`
  have hv1 : |sDer 1 (B.v B.τ₁) (Real.log y₁)| ≤ S1H3 W := by
    rw [hv_eq]
    set a := Real.log yw
    set b := Real.log W
    have hab : a < b := Real.log_lt_log hyw0 hlt
    have hbig : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
    have hUbig : UniqueDiffOn ℝ (Icc (Real.log 14) (Real.log 700)) := uniqueDiffOn_Icc hbig
    have hsub : Icc a b ⊆ Icc (Real.log 14) (Real.log 700) :=
      Icc_subset_Icc (Real.log_le_log (by norm_num) h14) (Real.log_le_log (by linarith) hW700)
    have hsubO : Icc a b ⊆ Ioo (Real.log 14) (Real.log 700) := fun z hz =>
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by linarith [hyw.1])) hz.1,
       lt_of_le_of_lt hz.2 (Real.log_lt_log (by linarith) (by linarith))⟩
    set G1 := iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) with hG1_def
    set G2 := iteratedDerivWithin 2 (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) with hG2_def
    have hG1_cd : ContDiffOn ℝ ∞ G1 (Icc (Real.log 14) (Real.log 700)) := by
      rw [hG1_def, iteratedDerivWithin_one]; exact hg.derivWithin hUbig (by simp)
    have hG2_c : ContinuousOn G2 (Icc a b) :=
      (hg.continuousOn_iteratedDerivWithin (m := 2) (WithTop.coe_le_coe.2 le_top) hUbig).mono hsub
    have dG1 : ∀ z ∈ Ioo a b, HasDerivAt G1 (G2 z) z := by
      intro z hz
      have hzI := hsubO (Ioo_subset_Icc_self hz)
      have hdiff : DifferentiableAt ℝ G1 z := (hG1_cd.contDiffAt (Icc_mem_nhds hzI.1 hzI.2)).differentiableAt (by simp)
      have hderiv : deriv G1 z = G2 z := by
        have e : derivWithin G1 (Icc (Real.log 14) (Real.log 700)) z = deriv G1 z :=
          hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hUbig z (Ioo_subset_Icc_self hzI))
        rw [← e, hG2_def, FC.iDW_two, hG1_def, iteratedDerivWithin_one]
      rw [← hderiv]
      exact hdiff.hasDerivAt
    have hW0 : 0 ≤ W / 28 := by linarith
    have hB1 : (∫ s in a..b, G1 s ^ 2) ≤ W / 28 * H3thr 1 :=
      (unw_le hg h14 hlt hW700 le_rfl 1).trans (mul_le_mul_of_nonneg_left (hh3 1 (by norm_num)) hW0)
    have hB2 : (∫ s in a..b, G2 s ^ 2) ≤ W / 28 * H3thr 2 :=
      (unw_le hg h14 hlt hW700 le_rfl 2).trans (mul_le_mul_of_nonneg_left (hh3 2 (by norm_num)) hW0)
    have hS := Toolkit2.abs_le_of_energy hab (hG1_cd.continuousOn.mono hsub) hG2_c dG1 hB1 hB2
    have hy1p : 0 < y₁ := by linarith [hy₁.1]
    have hsy : Real.log y₁ ∈ Icc a b := ⟨Real.log_le_log hyw0 hy₁.1, Real.log_le_log hy1p hy₁.2⟩
    have h1 := hS (Real.log y₁) hsy
    have hG1eq : G1 (Real.log y₁) = sDer 1 v (Real.log y₁) :=
      Glue.iteratedDerivWithin_Icc_eq 1 (hsubO hsy)
    rw [hG1eq] at h1
    exact h1.trans (Real.sqrt_le_sqrt (by
      have hX : 0 ≤ W / 28 * H3thr 1 := mul_nonneg hW0 ((shellE_nonneg v 1 hyw0 hlt.le).trans (hh3 1 (by norm_num)))
      have := div_le_div_of_nonneg_left hX hell0 hlog
      linarith))
  -- 3 & 4. `|B.f B.τ₁ y₁|` and `|B.fD B.τ₁ y₁|`
  have hy1p : 0 < y₁ := by linarith [hy₁.1]
  have hU := Zone3V2.abs_Uprof_le H.h1_alpha hy1p hy₁.2
  have hf_le : |B.f B.τ₁ y₁| ≤ Uprof alpha1 W + S0H3 W := by
    have e : B.f B.τ₁ y₁ = B.v B.τ₁ y₁ + Uprof P₁.alpha y₁ := by
      rw [hv_eq]; simp only [v]; rw [Glue.f_τ₁_of_handOff hI H]; ring
    rw [e]
    linarith [abs_add_le (B.v B.τ₁ y₁) (Uprof P₁.alpha y₁)]
  have hfD_le : |B.fD B.τ₁ y₁| ≤ pExp * Uprof alpha1 W + S1H3 W := by
    have hy1_log : Real.log y₁ ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨Real.log_lt_log (by norm_num) (by linarith [hy₁.1]), Real.log_lt_log hy1p (by linarith [hy₁.2])⟩
    have hdiff_v : DifferentiableAt ℝ (fun s => B.v B.τ₁ (Real.exp s)) (Real.log y₁) := by
      rw [hv_eq]
      exact (hg.contDiffAt (Icc_mem_nhds hy1_log.1 hy1_log.2)).differentiableAt (by simp)
    have hUexp := hasDerivAt_Uexp (B.alpha B.τ₁) (Real.log y₁)
    rw [Real.exp_log hy1p] at hUexp
    have hd_f : DifferentiableAt ℝ (fun s => B.f B.τ₁ (Real.exp s)) (Real.log y₁) := by
      have e : (fun s => B.f B.τ₁ (Real.exp s)) = fun s => B.v B.τ₁ (Real.exp s) + Uprof (B.alpha B.τ₁) (Real.exp s) := by
        funext s
        have hv' : B.v B.τ₁ (Real.exp s) = B.f B.τ₁ (Real.exp s) - Uprof P₁.alpha (Real.exp s) := by
          rw [hv_eq]; simp only [v]; rw [Glue.f_τ₁_of_handOff hI H]
        rw [hv', hI.alpha_eq]; ring
      rw [e]; exact hdiff_v.add hUexp.differentiableAt
    have hY0 : yG0 < B.Ymax B.τ₁ := by
      have hl : 0 < B.lam1 := hI.lam1_eq ▸ H.lam_pos
      rw [show B.Ymax B.τ₁ = 700 from by unfold BSData.Ymax; show 700 * B.lam1 / B.lam1 = 700; field_simp]
      norm_num [yG0]
    have hmem : y₁ ∈ Icc yG0 (B.Ymax B.τ₁) := by
      have hl : 0 < B.lam1 := hI.lam1_eq ▸ H.lam_pos
      rw [show B.Ymax B.τ₁ = 700 from by unfold BSData.Ymax; show 700 * B.lam1 / B.lam1 = 700; field_simp]
      exact ⟨by unfold yG0; linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hfd_eq : B.fD B.τ₁ y₁ = deriv (fun s => B.f B.τ₁ (Real.exp s)) (Real.log y₁) := by
      have h1 : HasDerivAt (fun z => B.f B.τ₁ (Real.exp (Real.log z)))
          (deriv (fun s => B.f B.τ₁ (Real.exp s)) (Real.log y₁) * y₁⁻¹) y₁ :=
        hd_f.hasDerivAt.comp y₁ (Real.hasDerivAt_log hy1p.ne')
      have hev : (fun z => B.f B.τ₁ (Real.exp (Real.log z))) =ᶠ[𝓝 y₁] B.f B.τ₁ := by
        filter_upwards [Ioi_mem_nhds hy1p] with z hz; rw [Real.exp_log hz]
      have h2 := h1.congr_of_eventuallyEq hev.symm
      show y₁ * derivWithin (B.f B.τ₁) (Icc yG0 (B.Ymax B.τ₁)) y₁ = _
      rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hY0 y₁ hmem)]
      field_simp [hy1p.ne']
    have hv_der : sDer 1 (B.v B.τ₁) (Real.log y₁) = B.fD B.τ₁ y₁ - pExp * Uprof P₁.alpha y₁ := by
      have e : (fun s => B.v B.τ₁ (Real.exp s)) = fun s => B.f B.τ₁ (Real.exp s) - Uprof (B.alpha B.τ₁) (Real.exp s) := by
        funext s
        have hv' : B.v B.τ₁ (Real.exp s) = B.f B.τ₁ (Real.exp s) - Uprof P₁.alpha (Real.exp s) := by
          rw [hv_eq]; simp only [v]; rw [Glue.f_τ₁_of_handOff hI H]
        rw [hv', hI.alpha_eq]
      have hd' : HasDerivAt (fun s => B.v B.τ₁ (Real.exp s))
          (deriv (fun s => B.f B.τ₁ (Real.exp s)) (Real.log y₁) - pExp * Uprof (B.alpha B.τ₁) y₁) (Real.log y₁) := by
        rw [e]; exact hd_f.hasDerivAt.sub hUexp
      unfold sDer; rw [iteratedDeriv_one, hd'.deriv, hfd_eq, hI.alpha_eq]
    have hp0 : (0 : ℝ) < pExp := by norm_num [pExp]
    have e : B.fD B.τ₁ y₁ = sDer 1 (B.v B.τ₁) (Real.log y₁) + pExp * Uprof P₁.alpha y₁ := by linarith
    rw [e]
    have htri := abs_add_le (sDer 1 (B.v B.τ₁) (Real.log y₁)) (pExp * Uprof P₁.alpha y₁)
    rw [abs_mul, abs_of_pos hp0] at htri
    nlinarith [mul_le_mul_of_nonneg_left hU hp0.le]
  exact ⟨hv0, hv1, hf_le, hfD_le⟩

/-- `F₀(379.6875) ≤ 0.0927676` under continuous `(H3)` window bound (`U0b`). -/
theorem F0_3796875_le : Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16) ≤ 927676 / 10000000 := by
  have hU : Uprof alpha1 ((6075 : ℕ) / 16) ≤ cU * alpha1 * (((6075 : ℕ) / 16) * ((11573212 : ℕ) / 10 ^ 7)) :=
    Uprof_cert_rat (a := 6075) (b := 16) (m := 11573212) (k := 7) (by norm_num) (by norm_num) (by decide +kernel)
  have hS : S0H3 (6075 / 16) ≤ 671141 / 100000000 := by
    unfold S0H3
    exact sob_H3_le (W := 6075 / 16) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
      (r := 671141 / 100000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
      (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
  norm_num [cU, alpha1] at hU ⊢
  linarith

/-! ### Part B: chained far `t₁` curvature, tangent angle and `fD` on `[379.5, 700]` -/

/-- Exact curvature equality for a graph through an inverse parametrisation (`FarCurvRay.curv_graph_inv` equality). -/
private theorem curv_graph_inv_eq {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {φ k : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hφc : ∀ x ∈ O, ContinuousAt φ x) (hre : ∀ x ∈ O, (c (φ x)).re = x)
    (him : ∀ x ∈ O, (c (φ x)).im = k x) (hne : ∀ x ∈ O, (deriv c (φ x)).re ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ O) :
    ∃ D : ℝ, HasDerivAt (deriv k) D x₀ ∧
      |D| / (1 + deriv k x₀ ^ 2) ^ ((3 : ℝ) / 2) = |curv c (φ x₀)| := by
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hc1d : Differentiable ℝ (deriv c) :=
    (contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp)
  have hφ : ∀ x ∈ O, HasDerivAt φ ((deriv c (φ x)).re)⁻¹ x := fun x hx =>
    HasDerivAt.of_local_left_inverse (f := fun u => (c u).re) (hφc x hx)
      (FarCurvRay.hasDerivAt_re_comp (hcd (φ x)).hasDerivAt) (hne x hx)
      (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => hre y hy)
  have hk : ∀ x ∈ O, HasDerivAt k
      ((deriv c (φ x)).im * ((deriv c (φ x)).re)⁻¹) x := fun x hx => by
    have h1 := (FarCurvRay.hasDerivAt_im_comp (hcd (φ x)).hasDerivAt).comp x (hφ x hx)
    refine h1.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => (him y hy).symm
  have hdk : deriv k =ᶠ[𝓝 x₀]
      fun x => (deriv c (φ x)).im * ((deriv c (φ x)).re)⁻¹ :=
    Filter.eventually_of_mem (hO.mem_nhds hx₀) fun x hx => (hk x hx).deriv
  have hv : (deriv c (φ x₀)).re ≠ 0 := hne x₀ hx₀
  have hGd : HasDerivAt (fun u => (deriv c u).im * ((deriv c u).re)⁻¹)
      ((deriv (deriv c) (φ x₀)).im * ((deriv c (φ x₀)).re)⁻¹ +
        (deriv c (φ x₀)).im * (-(deriv (deriv c) (φ x₀)).re / (deriv c (φ x₀)).re ^ 2)) (φ x₀) :=
    (FarCurvRay.hasDerivAt_im_comp (hc1d (φ x₀)).hasDerivAt).mul
      ((FarCurvRay.hasDerivAt_re_comp (hc1d (φ x₀)).hasDerivAt).inv hv)
  have hD := (hGd.comp x₀ (hφ x₀ hx₀)).congr_of_eventuallyEq hdk
  refine ⟨_, hD, ?_⟩
  set v := deriv c (φ x₀) with hv_def
  set w := deriv (deriv c) (φ x₀) with hw_def
  have hD' : (w.im * (v.re)⁻¹ + v.im * (-w.re / v.re ^ 2)) * (v.re)⁻¹ =
      (w.im * v.re - v.im * w.re) / v.re ^ 3 := by
    field_simp; ring
  have hdk0 : deriv k x₀ = v.im / v.re := by
    rw [(hk x₀ hx₀).deriv, div_eq_mul_inv]
  have hcurv : curv c (φ x₀) = (w.im * v.re - v.im * w.re) / ‖v‖ ^ 3 := by
    unfold curv
    rw [← hv_def, ← hw_def]
    congr 1
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hq : 1 + (v.im / v.re) ^ 2 = ‖v‖ ^ 2 / v.re ^ 2 := by
    rw [hnv]; field_simp
  have hrpow : (‖v‖ ^ 2 / v.re ^ 2) ^ ((3 : ℝ) / 2) = ‖v‖ ^ 3 / |v.re| ^ 3 := by
    rw [FC.rpow32 (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq_eq_abs, ← sq_abs v.re]
    ring
  rw [hD', hdk0, hq, hrpow, hcurv, abs_div, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v‖ ^ 3)]
  have hav : |v.re| ≠ 0 := abs_ne_zero.2 hv
  by_cases hn0 : ‖v‖ = 0
  · simp [hn0] at hnv; exact False.elim (hv (by nlinarith [sq_nonneg v.im]))
  · field_simp

/-- Exact curvature equality on an interior point of a ray chart (`y ∈ Ioo Y₀ Y₁`). -/
theorem abs_curv_rayChart_eq {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Y₀ Y₁ : ℝ}
    {h ϑ : ℝ → ℝ} (hr : IsRayChart S c Y₀ Y₁ h ϑ) {y : ℝ} (hy : y ∈ Ioo Y₀ Y₁) :
    |derivWithin (derivWithin h (Icc Y₀ Y₁)) (Icc Y₀ Y₁) y| /
        (1 + derivWithin h (Icc Y₀ Y₁) y ^ 2) ^ ((3 : ℝ) / 2) = |curv c (ϑ y)| := by
  have hu : ‖(starRingEnd ℂ) S.rayDir‖ = 1 := by rw [Complex.norm_conj]; exact S.norm_rayDir
  have hu1 : (starRingEnd ℂ) S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rayDir]; norm_num
  set c' : ℝ → ℂ := fun θ => (starRingEnd ℂ) S.rayDir * c θ with hc'
  have hc'd : ContDiff ℝ ∞ c' := contDiff_const.mul hc
  have hcurv : curv c' = curv c := Far.curv_rot hu c
  have hgraph : ∀ z ∈ Icc Y₀ Y₁, c' (ϑ z) = (z : ℂ) + (h z : ℂ) * Complex.I := by
    intro z hz
    simp only [hc', hr.graph z hz, Shrinker.rayPt]
    rw [← mul_assoc, hu1, one_mul]
  have hre : ∀ z ∈ Ioo Y₀ Y₁, (c' (ϑ z)).re = z := fun z hz => by
    rw [hgraph z (Ioo_subset_Icc_self hz)]; simp
  have him : ∀ z ∈ Ioo Y₀ Y₁, (c' (ϑ z)).im = h z := fun z hz => by
    rw [hgraph z (Ioo_subset_Icc_self hz)]; simp
  have hϑd : ∀ z ∈ Ioo Y₀ Y₁, DifferentiableAt ℝ ϑ z := fun z hz =>
    (hr.ϑ_contDiffOn.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hz)).differentiableAt
      (Icc_mem_nhds hz.1 hz.2)
  have hφc : ∀ z ∈ Ioo Y₀ Y₁, ContinuousAt ϑ z := fun z hz => (hϑd z hz).continuousAt
  have hne : ∀ z ∈ Ioo Y₀ Y₁, (deriv c' (ϑ z)).re ≠ 0 := by
    intro z hz
    have h1 : HasDerivAt (fun x => (c' (ϑ x)).re) ((deriv c' (ϑ z)).re * deriv ϑ z) z :=
      (FarCurvRay.hasDerivAt_re_comp ((hc'd.differentiable (by simp)) (ϑ z)).hasDerivAt).comp z
        (hϑd z hz).hasDerivAt
    have h2 : HasDerivAt (fun x => (c' (ϑ x)).re) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
      exact hre x hx
    exact left_ne_zero_of_mul_eq_one (h1.unique h2)
  obtain ⟨D, hD, heq⟩ := curv_graph_inv_eq hc'd isOpen_Ioo hφc hre him hne hy
  have hhd : derivWithin h (Icc Y₀ Y₁) y = deriv h y :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  rw [hcurv] at heq
  rw [FarCurvRay.derivWithin_derivWithin_eq hy hD, hhd]
  exact heq

theorem rayChart_f_contDiffOn {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Y₀ Y₁ : ℝ}
    (hY : Y₀ < Y₁) {h ϑ : ℝ → ℝ} (hr : IsRayChart S c Y₀ Y₁ h ϑ) :
    ContDiffOn ℝ 1 (derivWithin h (Icc Y₀ Y₁)) (Icc Y₀ Y₁) := by
  have hu1 : (starRingEnd ℂ) S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rayDir]; norm_num
  set c' : ℝ → ℂ := fun θ => (starRingEnd ℂ) S.rayDir * c θ
  have hc'd : ContDiff ℝ ∞ c' := contDiff_const.mul hc
  have hc'1 : ContDiff ℝ ∞ (deriv c') := (contDiff_infty_iff_deriv.mp hc'd).2
  have hgraph : ∀ z ∈ Icc Y₀ Y₁, c' (ϑ z) = (z : ℂ) + (h z : ℂ) * Complex.I := fun z hz => by
    simp only [c', hr.graph z hz, Shrinker.rayPt]
    rw [← mul_assoc, hu1, one_mul]
  have hre : ∀ z ∈ Icc Y₀ Y₁, (c' (ϑ z)).re = z := fun z hz => by rw [hgraph z hz]; simp
  have him : ∀ z ∈ Icc Y₀ Y₁, (c' (ϑ z)).im = h z := fun z hz => by rw [hgraph z hz]; simp
  have hU : UniqueDiffOn ℝ (Icc Y₀ Y₁) := uniqueDiffOn_Icc hY
  have hne : ∀ z ∈ Icc Y₀ Y₁, (deriv c' (ϑ z)).re ≠ 0 ∧
      derivWithin h (Icc Y₀ Y₁) z = (deriv c' (ϑ z)).im / (deriv c' (ϑ z)).re := by
    intro z hz
    have hϑd := (hr.ϑ_contDiffOn.differentiableOn one_ne_zero z hz).hasDerivWithinAt
    have hc'diff := (hc'd.differentiable (by simp) (ϑ z)).hasDerivAt
    have h1 := (FarCurvRay.hasDerivAt_re_comp hc'diff).comp_hasDerivWithinAt z hϑd
    have h2 : HasDerivWithinAt (fun x => (c' (ϑ x)).re) 1 (Icc Y₀ Y₁) z :=
      (hasDerivWithinAt_id z (Icc Y₀ Y₁)).congr (fun x hx => hre x hx) (hre z hz)
    have hprod := (hU z hz).eq_deriv _ h1 h2
    have hnz : (deriv c' (ϑ z)).re ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    have hϑv : derivWithin ϑ (Icc Y₀ Y₁) z = (deriv c' (ϑ z)).re⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hh1 := (FarCurvRay.hasDerivAt_im_comp hc'diff).comp_hasDerivWithinAt z hϑd
    have hh2 : HasDerivWithinAt (fun x => (c' (ϑ x)).im) (derivWithin h (Icc Y₀ Y₁) z) (Icc Y₀ Y₁) z :=
      (hr.h_contDiffOn.differentiableOn one_ne_zero z hz).hasDerivWithinAt.congr
        (fun x hx => him x hx) (him z hz)
    refine ⟨hnz, ?_⟩
    rw [← (hU z hz).eq_deriv _ hh1 hh2, hϑv, div_eq_mul_inv]
  have hcomp : ContDiffOn ℝ 1 (fun z => deriv c' (ϑ z)) (Icc Y₀ Y₁) :=
    ((hc'1.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 1 (deriv c')).contDiffOn (s := univ)).comp
      hr.ϑ_contDiffOn (mapsTo_univ _ _)
  have him_cd : ContDiffOn ℝ 1 (fun z => (deriv c' (ϑ z)).im) (Icc Y₀ Y₁) :=
    (Complex.imCLM.contDiff (n := 1)).contDiffOn.comp hcomp (mapsTo_univ _ _)
  have hre_cd : ContDiffOn ℝ 1 (fun z => (deriv c' (ϑ z)).re) (Icc Y₀ Y₁) :=
    (Complex.reCLM.contDiff (n := 1)).contDiffOn.comp hcomp (mapsTo_univ _ _)
  exact (him_cd.div hre_cd fun z hz => (hne z hz).1).congr fun z hz => (hne z hz).2

/-- For `y ∈ [379.5, 700]`, the `t₁` ray-chart curvature satisfies `|f₁'(y)/(1+f₁(y)²)^{3/2}| ≤ 0.04/113`. -/
theorem t1_ray_curv_far {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {y : ℝ} (hy : y ∈ Icc (379.5 : ℝ) 700) :
    |derivWithin (B.f B.τ₁) (Icc yG0 700) y / (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2)| ≤ 0.04 / 113 := by
  have h1I : B.τ₁ ∈ Icc B.τ₁ σ := ⟨le_rfl, hστ⟩
  have hl := pd_lam1 hPD
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (frame_bounds hστ hFL hlam fun τ' hτ' => (hBS τ' hτ').2.1.2.1).1 B.τ₁ h1I |>.2⟩
  have hymax : B.Ymax B.τ₁ = 700 := ymax_τ₁ hl
  have hray := pd_ray hPD
  -- First prove on the interior `Ico 379.5 700`, then extend to `y = 700` by continuity.
  have hIco : ∀ y' ∈ Ico (379.5 : ℝ) 700,
      |derivWithin (B.f B.τ₁) (Icc yG0 700) y'| / (1 + B.f B.τ₁ y' ^ 2) ^ ((3 : ℝ) / 2) ≤ 0.04 / 113 := by
    intro y' hy'
    have hyI : y' ∈ Icc yG0 (B.Ymax B.τ₁) :=
      ⟨by unfold yG0; linarith [hy'.1], by rw [hymax]; exact hy'.2.le⟩
    have hy_phys : B.lam B.τ₁ * y' / B.lam1 = y' := by
      have e : B.lam B.τ₁ = B.lam1 := rfl
      rw [e]; field_simp [hl.ne']
    have hcov : MemberCovAt γ B.t1 (B.P B.τ₁).t B.lam1 B.ϑ₁ farFam (if y' ≤ 600.5 then 490 else 650.25) 0.00093 devF
        (B.ϑ (B.τ₁, y')) := by
      by_cases h600 : y' ≤ 600.5
      · rw [if_pos h600]
        exact cov_far490 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax h1I hyI
          (by rw [hy_phys]; exact hy'.1) (by rw [hy_phys]; exact h600)
      · rw [if_neg h600]
        exact cov_far65025 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar h1I hyI
          (by rw [hy_phys]; exact le_of_not_ge h600) (by rw [hy_phys]; exact hy'.2.le)
    obtain ⟨C, um, up, ac, bc, hmc⟩ := hcov
    have he_t1 : (B.P B.τ₁).t = B.t1 := rfl
    have hL : C.L = 113 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [farFam]
    have hJ0 : GraphArc γ C B.t1 B.t1 um up := by
      have := hmc.hJ; rw [he_t1] at this; exact this
    have hθ0 : B.ϑ₁ (if y' ≤ 600.5 then 490 else 650.25) ∈ Icc (um B.t1) (up B.t1) := hmc.hθ
    have hu0 : B.ϑ₁ y' ∈ Icc (um B.t1) (up B.t1) := by
      have := hmc.hu; rw [he_t1] at this
      rw [hPD.theta1 y' ⟨by unfold yG0; linarith [hy'.1], hy'.2.le⟩]; exact this
    have hτ_zero : (B.t1 - B.t1) / C.L ^ 4 = 0 := by rw [sub_self, zero_div]
    obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJ0 ⟨le_rfl, le_rfl⟩) hmc.hArc.1 hθ0 hmc.hArc.2
    have hA0 : LemmaO.HypA C.X ((B.t1 - B.t1) / C.L ^ 4) 0.04 farFam.n3 (graphFn γ C B.t1 um up) := by
      rw [hτ_zero]
      refine ⟨fun τ'' hτ'' x hx => ?_, fun τ'' hτ'' x hx => ?_, fun τ'' hτ'' => ?_⟩
      · have he0 : τ'' = 0 := le_antisymm hτ''.2 hτ''.1
        rw [he0, dx_zero hma hpb 1 x]
        exact (hmc.hOD.slope x hx).trans (by norm_num [farFam])
      · have he0 : τ'' = 0 := le_antisymm hτ''.2 hτ''.1
        rw [he0, dx_zero hma hpb 2 x]
        exact (hmc.hOD.curv x hx).trans (by norm_num [farFam])
      · have he0 : τ'' = 0 := le_antisymm hτ''.2 hτ''.1
        have efn : (fun x => dx C.X (graphFn γ C B.t1 um up) 3 0 x ^ 2) =
            fun x => dx C.X (h0Fn γ C B.t1 ac bc) 3 0 x ^ 2 := by
          funext x; rw [dx_zero hma hpb 3 x]
          rfl
        rw [he0, efn]
        exact hmc.hOD.l2
    have hcurv_raw := FarCurvArc.abs_curv_le_of_arc hγ le_rfl ht1 hJ0 hA0 (B.ϑ₁ y') hu0
    have hcurv_sc : |curv ((B.P B.τ₁).curve γ) (B.ϑ₁ y')| = B.lam1 * |curv (fun θ => γ (B.t1, θ)) (B.ϑ₁ y')| := by
      have hm : ((B.lam1 : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hl.ne')
      have haff := Gauge.curv_affine ((B.P B.τ₁).xi : ℂ) (hγ.slice_contDiff ht1) (hγ.reg B.t1 ht1) hm (B.ϑ₁ y')
      have he_c : (B.P B.τ₁).curve γ = fun θ => (γ (B.t1, θ) - ((B.P B.τ₁).xi : ℂ)) * ((B.lam1 : ℂ)⁻¹) := by
        funext θ; unfold FramePt.curve BSData.t1 BSData.lam1; ring
      have hnm : ‖(B.lam1 : ℂ)⁻¹‖ = B.lam1⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      rw [he_c, haff, hnm, div_inv_eq_mul, abs_mul, abs_of_pos hl, mul_comm]
    have hcurv_frame : |curv ((B.P B.τ₁).curve γ) (B.ϑ₁ y')| ≤ 0.04 / 113 := by
      rw [hcurv_sc]
      calc B.lam1 * |curv (fun θ => γ (B.t1, θ)) (B.ϑ₁ y')|
          ≤ B.lam1 * (0.04 / C.L) := mul_le_mul_of_nonneg_left hcurv_raw hl.le
        _ = 0.04 / 113 := by rw [hL]; field_simp [hl.ne']
    have hy_in : y' ∈ Ioo yG0 700 := ⟨by unfold yG0; linarith [hy'.1], hy'.2⟩
    have hreq := abs_curv_rayChart_eq (FarCurvRay.frame_curve_contDiff hγ ht1) hray hy_in
    have hfeq : B.f B.τ₁ = derivWithin (fun y => B.h (B.τ₁, y)) (Icc yG0 700) := by
      funext z; show slopeOf (B.Ymax B.τ₁) (fun y => B.h (B.τ₁, y)) z = _; rw [hymax]; rfl
    rw [hfeq, hreq]
    rw [hPD.theta1 y' (Ioo_subset_Icc_self hy_in)] at hcurv_frame
    exact hcurv_frame
  have hmain : |derivWithin (B.f B.τ₁) (Icc yG0 700) y| / (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2) ≤ 0.04 / 113 := by
    rcases hy.2.lt_or_eq with hlt | rfl
    · exact hIco y ⟨hy.1, hlt⟩
    · have hbig : yG0 < (700 : ℝ) := by norm_num [yG0]
      have hU : UniqueDiffOn ℝ (Icc yG0 700) := uniqueDiffOn_Icc hbig
      have hfeq : B.f B.τ₁ = derivWithin (fun z => B.h (B.τ₁, z)) (Icc yG0 700) := by
        funext z; show slopeOf (B.Ymax B.τ₁) _ z = _; rw [hymax]; rfl
      have hf_cd : ContDiffOn ℝ 1 (B.f B.τ₁) (Icc yG0 700) := by
        rw [hfeq]; exact rayChart_f_contDiffOn (FarCurvRay.frame_curve_contDiff hγ ht1) hbig hray
      have hcd1 : ContinuousOn (B.f B.τ₁) (Icc yG0 700) := hf_cd.continuousOn
      have hcd2 : ContinuousOn (derivWithin (B.f B.τ₁) (Icc yG0 700)) (Icc yG0 700) :=
        hf_cd.continuousOn_derivWithin hU le_rfl
      have hfun_c : ContinuousOn
          (fun z => |derivWithin (B.f B.τ₁) (Icc yG0 700) z| / (1 + B.f B.τ₁ z ^ 2) ^ ((3 : ℝ) / 2))
          (Icc yG0 700) := by
        refine (hcd2.abs).div ((continuousOn_const.add (hcd1.pow 2)).rpow continuousOn_const fun z _ => ?_)
          fun z _ => (Real.rpow_pos_of_pos (by positivity) _).ne'
        exact Or.inl (by positivity : (1 + B.f B.τ₁ z ^ 2) ≠ 0)
      have h700 : (700 : ℝ) ∈ Icc yG0 700 := ⟨hbig.le, le_rfl⟩
      have htend' : Filter.Tendsto
          (fun z => |derivWithin (B.f B.τ₁) (Icc yG0 700) z| / (1 + B.f B.τ₁ z ^ 2) ^ ((3 : ℝ) / 2))
          (𝓝[Ico 379.5 700] 700)
          (𝓝 (|derivWithin (B.f B.τ₁) (Icc yG0 700) 700| / (1 + B.f B.τ₁ 700 ^ 2) ^ ((3 : ℝ) / 2))) :=
        (hfun_c 700 h700).tendsto.mono_left (nhdsWithin_mono 700 fun z hz => ⟨by unfold yG0; linarith [hz.1], hz.2.le⟩)
      have : (𝓝[Ico (379.5 : ℝ) 700] 700).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num)]
        infer_instance
      exact le_of_tendsto htend' (eventually_nhdsWithin_of_forall fun z hz => hIco z hz)
  have hQ_pos : 0 < (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rwa [abs_div, abs_of_pos hQ_pos]

/-- Chained far `t₁` tangent angle bound on `[379.5, 700]`:
`|arctan(f₁(y))| ≤ arctan(F₀(379.6875)) + (0.04/113) √(5/4) (y - 379.5)`. -/
theorem t1_far_angle_le {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {y : ℝ} (hy : y ∈ Icc (379.5 : ℝ) 700) :
    |Real.arctan (B.f B.τ₁ y)| ≤
      Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) + (0.04 / 113) * √(5 / 4) * (y - 379.5) := by
  have hl := pd_lam1 hPD
  have hymax : B.Ymax B.τ₁ = 700 := ymax_τ₁ hl
  have hray := pd_ray hPD
  have hbig : yG0 < (700 : ℝ) := by norm_num [yG0]
  have hU : UniqueDiffOn ℝ (Icc yG0 700) := uniqueDiffOn_Icc hbig
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (frame_bounds hστ hFL hlam fun τ' hτ' => (hBS τ' hτ').2.1.2.1).1 B.τ₁ ⟨le_rfl, hστ⟩ |>.2⟩
  have hfeq : B.f B.τ₁ = derivWithin (fun z => B.h (B.τ₁, z)) (Icc yG0 700) := by
    funext z; show slopeOf (B.Ymax B.τ₁) _ z = _; rw [hymax]; rfl
  have hf_cd : ContDiffOn ℝ 1 (B.f B.τ₁) (Icc yG0 700) := by
    rw [hfeq]; exact rayChart_f_contDiffOn (FarCurvRay.frame_curve_contDiff hγ ht1) hbig hray
  set ψ : ℝ → ℝ := fun z => Real.arctan (B.f B.τ₁ z) with hψ
  have hsubY : Icc (379.5 : ℝ) 700 ⊆ Icc yG0 700 := Icc_subset_Icc (by unfold yG0; norm_num) le_rfl
  have hψ_c : ContinuousOn ψ (Icc 379.5 700) :=
    Real.continuous_arctan.continuousOn.comp (hf_cd.continuousOn.mono hsubY) (mapsTo_univ _ _)
  have hψ_diff : ∀ z ∈ Ioo (379.5 : ℝ) 700,
      HasDerivAt ψ (derivWithin (B.f B.τ₁) (Icc yG0 700) z / (1 + B.f B.τ₁ z ^ 2)) z := by
    intro z hz
    have hzI : Icc yG0 700 ∈ 𝓝 z := Icc_mem_nhds (by unfold yG0; linarith [hz.1]) hz.2
    have hz_in : z ∈ Icc yG0 700 := mem_of_mem_nhds hzI
    have hfd' : DifferentiableAt ℝ (B.f B.τ₁) z := (hf_cd.differentiableOn one_ne_zero z hz_in).differentiableAt hzI
    have hfd2 : HasDerivAt (B.f B.τ₁) (derivWithin (B.f B.τ₁) (Icc yG0 700) z) z := by
      rw [derivWithin_of_mem_nhds hzI]; exact hfd'.hasDerivAt
    exact ((Real.hasDerivAt_arctan (B.f B.τ₁ z)).comp z hfd2).congr_deriv (by ring)
  have hdiff_bound : |ψ y - ψ 379.5| ≤ (0.04 / 113) * √(5 / 4) * (y - 379.5) := by
    rcases hy.1.eq_or_lt with rfl | hlt
    · simp
    · have hsub : Icc (379.5 : ℝ) y ⊆ Icc (379.5 : ℝ) 700 := Icc_subset_Icc_right hy.2
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope ψ _ hlt (hψ_c.mono hsub)
        (fun z hz => hψ_diff z ⟨hz.1, hz.2.trans_le hy.2⟩)
      have hcb : |derivWithin (B.f B.τ₁) (Icc yG0 700) c / (1 + B.f B.τ₁ c ^ 2)| ≤ (0.04 / 113) * √(5 / 4) := by
        have hcurv := t1_ray_curv_far hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar
          ⟨hc.1.le, hc.2.le.trans hy.2⟩
        have hQ : 0 < 1 + B.f B.τ₁ c ^ 2 := by positivity
        have hsr : 0 < √(1 + B.f B.τ₁ c ^ 2) := Real.sqrt_pos.2 hQ
        have heq : derivWithin (B.f B.τ₁) (Icc yG0 700) c / (1 + B.f B.τ₁ c ^ 2) =
            (derivWithin (B.f B.τ₁) (Icc yG0 700) c / (1 + B.f B.τ₁ c ^ 2) ^ ((3 : ℝ) / 2)) *
              √(1 + B.f B.τ₁ c ^ 2) := by
          rw [FC.rpow32 hQ.le]; field_simp
        have hsl : |B.f B.τ₁ c| ≤ 1 / 2 := by
          rw [hfeq]; exact pd_slope hPD c ⟨by unfold yG0; linarith [hc.1], hc.2.le.trans hy.2⟩
        have hsq : √(1 + B.f B.τ₁ c ^ 2) ≤ √(5 / 4) := by
          refine Real.sqrt_le_sqrt ?_
          have h2 : B.f B.τ₁ c ^ 2 ≤ (1 / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsl 2
          linarith
        rw [heq, abs_mul, abs_of_pos hsr]
        exact mul_le_mul hcurv hsq hsr.le (by positivity)
      have hsub_pos : 0 < y - 379.5 := sub_pos.2 hlt
      rw [hce, abs_div, abs_of_pos hsub_pos, div_le_iff₀ hsub_pos] at hcb
      exact hcb
  have h379 := (t1_H3_bounds hγ ht hid H (W := 6075 / 16) (y₁ := 379.5) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩).2.2.1
  have hψ0 : |ψ 379.5| ≤ Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) := by
    obtain ⟨hlo, hhi⟩ := abs_le.1 h379
    rw [hψ]
    exact abs_le.2 ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono.monotone hlo,
      Real.arctan_strictMono.monotone hhi⟩
  calc |ψ y| = |ψ 379.5 + (ψ y - ψ 379.5)| := congrArg abs (by ring)
    _ ≤ |ψ 379.5| + |ψ y - ψ 379.5| := abs_add_le _ _
    _ ≤ _ := add_le_add hψ0 hdiff_bound

/-- Chained far `|y f_y(t₁, y)|` bound on `[379.5, 700]`:
`|B.fD B.τ₁ y| ≤ (0.04/113) * p32(sq1(B.f B.τ₁ y)) * y`. -/
theorem t1_far_fD_le {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {y : ℝ} (hy : y ∈ Icc (379.5 : ℝ) 700) :
    |B.fD B.τ₁ y| ≤ (0.04 / 113) * p32 (sq1 (B.f B.τ₁ y)) * y := by
  have hl := pd_lam1 hPD
  have hymax : B.Ymax B.τ₁ = 700 := ymax_τ₁ hl
  have hcurv := t1_ray_curv_far hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hy
  have hQ0 : 0 < 1 + B.f B.τ₁ y ^ 2 := by positivity
  have hp32 : (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2) = p32 (sq1 (B.f B.τ₁ y)) := by
    rw [FC.rpow32 hQ0.le]; rfl
  have efd : B.fD B.τ₁ y = y * derivWithin (B.f B.τ₁) (Icc yG0 700) y := by
    show slopeD (B.Ymax B.τ₁) (fun z => B.h (B.τ₁, z)) y = _
    unfold slopeD BSData.f
    rw [hymax]
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hg2 : |derivWithin (B.f B.τ₁) (Icc yG0 700) y| ≤ (0.04 / 113) * p32 (sq1 (B.f B.τ₁ y)) := by
    rw [hp32] at hcurv
    have hp0 : 0 < p32 (sq1 (B.f B.τ₁ y)) := by unfold p32 sq1; positivity
    rwa [abs_div, abs_of_pos hp0, div_le_iff₀ hp0] at hcurv
  rw [efd, abs_mul, abs_of_nonneg hy0, mul_comm y]
  exact mul_le_mul_of_nonneg_right hg2 hy0

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.t1_H3_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_H3_bounds

/-- info: 'CWFlow.Hairclip.Glue.Z3D.F0_3796875_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms F0_3796875_le

/-- info: 'CWFlow.Hairclip.Glue.Z3D.abs_curv_rayChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_rayChart_eq

/-- info: 'CWFlow.Hairclip.Glue.Z3D.t1_ray_curv_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_ray_curv_far

/-- info: 'CWFlow.Hairclip.Glue.Z3D.t1_far_angle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_far_angle_le

/-- info: 'CWFlow.Hairclip.Glue.Z3D.t1_far_fD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_far_fD_le

end CWFlow.Hairclip.Glue.Z3D
