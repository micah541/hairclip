import CWFlow.Hairclip.Z3D.Arith
import CWFlow.Hairclip.Z3D.Member
import CWFlow.Hairclip.Z3D.T1Slope
import CWFlow.Hairclip.Z3D.Box
import CWFlow.Hairclip.Zone3V2.ConePoint
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# D5A Wave 2, U5: Pointwise Zone-III bounds (`boxIII` and `boxOutIII`)

Implements the exact rational-verified pointwise bounds (`U0b`) using Route `R1` (`H6.devC`, `H6.devF`),
`tanAdd_sharp`, continuous `(H3)` windows (`t1_H3_bounds`), and chained `t₁` far bounds (`t1_ray_curv_far`,
`t1_far_angle_le`, `t1_far_fD_le`):

* `z3_point_cone`: pointwise transfer on a single `(a, b, W)` cone cell for `|f|`, `|v|`, `|y f_y|`;
* `zoneIIIBox_of_bs`: `LemmaU.zoneIIIBox_input B σ` (`|f| ≤ 0.10032`, `|y f_y| ≤ 0.42016`, `|v| ≤ 0.014306`
  on `r/λ₁ ∈ [253, 379.5]`) via a 2-piece split at `331.5` (`W = 332` and `W = 6075/16`);
* `boxOutIII_of_bs`: `Z3D.boxOutIII_input B σ` (`|f| ≤ 2/5`, `|y f_y| ≤ 9/10` on `y ∈ [350, 700]`,
  `r/λ₁ ≥ 253`).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI)

/-! ### Pure calculus & geometry helpers -/

/-- `|tan ψ - tan ψ₁| ≤ (1 + b0 ^ 2) * |ψ - ψ₁|` when `|ψ|, |ψ₁| < π/2` and `|tan ψ|, |tan ψ₁| ≤ b0`. -/
theorem tan_sub_le {ψ ψ₁ b0 : ℝ} (_hb0 : 0 ≤ b0) (hψ : |ψ| < π / 2) (hψ1 : |ψ₁| < π / 2)
    (ht : |Real.tan ψ| ≤ b0) (ht1 : |Real.tan ψ₁| ≤ b0) :
    |Real.tan ψ - Real.tan ψ₁| ≤ (1 + b0 ^ 2) * |ψ - ψ₁| := by
  have helper : ∀ {a b : ℝ}, a ≤ b → |a| < π / 2 → |b| < π / 2 → |Real.tan b| ≤ b0 → |Real.tan a| ≤ b0 →
      |Real.tan b - Real.tan a| ≤ (1 + b0 ^ 2) * |b - a| := by
    intro a b hab ha hb htb hta
    have hIoo : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ =>
      ⟨lt_of_lt_of_le (abs_lt.1 ha).1 hθ.1, lt_of_le_of_lt hθ.2 (abs_lt.1 hb).2⟩
    have hdiff : ∀ θ ∈ Icc a b, DifferentiableAt ℝ Real.tan θ := fun θ hθ =>
      Real.differentiableAt_tan.2 (Real.cos_pos_of_mem_Ioo (hIoo hθ)).ne'
    have hder : ∀ θ ∈ Icc a b, ‖deriv Real.tan θ‖ ≤ 1 + b0 ^ 2 := by
      intro θ hθ
      have hθo := hIoo hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθo).ne'
      have hd : deriv Real.tan θ = 1 + Real.tan θ ^ 2 := by
        rw [(Real.hasDerivAt_tan hcos).deriv, Real.tan_eq_sin_div_cos]
        field_simp [hcos]
        linarith [Real.sin_sq_add_cos_sq θ]
      have hta' : Real.tan a ≤ Real.tan θ :=
        Real.strictMonoOn_tan.monotoneOn (hIoo ⟨le_rfl, hab⟩) hθo hθ.1
      have htb' : Real.tan θ ≤ Real.tan b :=
        Real.strictMonoOn_tan.monotoneOn hθo (hIoo ⟨hab, le_rfl⟩) hθ.2
      have htan : |Real.tan θ| ≤ b0 :=
        abs_le.2 ⟨le_trans (abs_le.1 hta).1 hta', le_trans htb' (abs_le.1 htb).2⟩
      have hsq : Real.tan θ ^ 2 ≤ b0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htan 2
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have hm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hder
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa only [Real.norm_eq_abs] using hm
  rcases le_total ψ₁ ψ with h | h
  · exact helper h hψ1 hψ ht ht1
  · rw [abs_sub_comm ψ ψ₁, abs_sub_comm (Real.tan ψ) (Real.tan ψ₁)]
    exact helper h hψ hψ1 ht1 ht

/-- Profile increment: `|U(α, r₁) - U(α, r₂)| ≤ (pExp * U(α₁, W) / W) * |r₁ - r₂|` on `(0, W]`. -/
theorem Uprof_sub_le {α W r₁ r₂ : ℝ} (hα : |α| ≤ alpha1) (hW : 0 < W)
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hw1 : r₁ ≤ W) (hw2 : r₂ ≤ W) :
    |Uprof α r₁ - Uprof α r₂| ≤ pExp * Uprof alpha1 W / W * |r₁ - r₂| := by
  have helper : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ W →
      |Uprof α b - Uprof α a| ≤ pExp * Uprof alpha1 W / W * |b - a| := by
    intro a b ha0 hab hbW
    let g : ℝ → ℝ := fun r => cU * α * r ^ pExp
    have hdiff : ∀ r ∈ Icc a b, DifferentiableAt ℝ g r := fun r hr =>
      ((Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha0 hr.1).ne')).const_mul (cU * α)).differentiableAt
    have hcU : 0 < cU := by norm_num [cU]
    have ha10 : 0 ≤ alpha1 := by norm_num [alpha1]
    have hp0 : 0 < pExp := by norm_num [pExp]
    have hp1 : 0 ≤ pExp - 1 := by norm_num [pExp]
    have hder : ∀ r ∈ Icc a b, ‖deriv g r‖ ≤ pExp * Uprof alpha1 W / W := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le ha0 hr.1
      have hrW : r ≤ W := hr.2.trans hbW
      have hd : HasDerivAt g (cU * α * (pExp * r ^ (pExp - 1))) r :=
        (Real.hasDerivAt_rpow_const (Or.inl hr0.ne')).const_mul (cU * α)
      have hpow : r ^ (pExp - 1) ≤ W ^ pExp / W := by
        calc r ^ (pExp - 1) ≤ W ^ (pExp - 1) := Real.rpow_le_rpow hr0.le hrW hp1
          _ = W ^ pExp / W := by rw [Real.rpow_sub hW, Real.rpow_one]
      rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hcU, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have hpow0 : 0 ≤ W ^ pExp / W := div_nonneg (Real.rpow_nonneg hW.le _) hW.le
      have hmul : cU * |α| * (pExp * r ^ (pExp - 1)) ≤ cU * alpha1 * (pExp * (W ^ pExp / W)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα hcU.le)
          (mul_le_mul_of_nonneg_left hpow hp0.le) (mul_nonneg hp0.le (Real.rpow_nonneg hr0.le _))
          (mul_nonneg hcU.le ha10)
      calc cU * |α| * (pExp * r ^ (pExp - 1))
          ≤ cU * alpha1 * (pExp * (W ^ pExp / W)) := hmul
        _ = pExp * Uprof alpha1 W / W := by unfold Uprof; ring
    have hm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hder
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa only [g, Uprof, Real.norm_eq_abs] using hm
  rcases le_total r₂ r₁ with h | h
  · exact helper hr2 h hw1
  · rw [abs_sub_comm r₁ r₂, abs_sub_comm (Uprof α r₁) (Uprof α r₂)]
    exact helper hr1 h hw2

/-- Difference of curvatures:
`|k₁ / (1 + u₁²)^{3/2} - k₀ / (1 + u₀²)^{3/2}| ≤ d2 + m2 * (3/2) * d1 * (2 * s0 + d1)`. -/
theorem curv_ratio_sub_le {u₀ u₁ k₀ k₁ s0 d1 m2 d2 : ℝ}
    (_hs0 : 0 ≤ s0) (hd1 : 0 ≤ d1) (hm2 : 0 ≤ m2) (_hd2 : 0 ≤ d2)
    (hu0 : |u₀| ≤ s0) (hdu : |u₁ - u₀| ≤ d1) (hk0 : |k₀| ≤ m2) (hdk : |k₁ - k₀| ≤ d2) :
    |k₁ / (1 + u₁ ^ 2) ^ ((3 : ℝ) / 2) - k₀ / (1 + u₀ ^ 2) ^ ((3 : ℝ) / 2)| ≤
      d2 + m2 * (3 / 2) * d1 * (2 * s0 + d1) := by
  let Q : ℝ → ℝ := fun u => (1 + u ^ 2) ^ ((3 : ℝ) / 2)
  have hQ1 : 1 ≤ Q u₁ := one_le_rpow32 u₁
  have hQ0 : 1 ≤ Q u₀ := one_le_rpow32 u₀
  have hQ1p : 0 < Q u₁ := by linarith
  have hQ0p : 0 < Q u₀ := by linarith
  have hterm1 : |(k₁ - k₀) / Q u₁| ≤ d2 :=
    (abs_curv_le u₁ (k₁ - k₀)).trans hdk
  have hinv_diff : |(Q u₁)⁻¹ - (Q u₀)⁻¹| ≤ (3 / 2) * |u₁ ^ 2 - u₀ ^ 2| := by
    let g : ℝ → ℝ := fun t => (1 + t) ^ (-(3 : ℝ) / 2)
    have hg : ∀ u : ℝ, (Q u)⁻¹ = g (u ^ 2) := fun u => by
      simp only [Q, g]
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
    have helper : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |g b - g a| ≤ (3 / 2) * |b - a| := by
      intro a b ha0 hab
      have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t := fun t ht =>
        ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).comp t
          ((hasDerivAt_id t).const_add 1)).differentiableAt
      have hder : ∀ t ∈ Icc a b, ‖deriv g t‖ ≤ 3 / 2 := by
        intro t ht
        have ht1 : 1 ≤ 1 + t := by linarith [ht.1]
        have hd : HasDerivAt g ((-(3 : ℝ) / 2) * (1 + t) ^ (-(3 : ℝ) / 2 - 1) * 1) t :=
          (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).comp t ((hasDerivAt_id t).const_add 1)
        have hrpow : (1 + t) ^ (-(3 : ℝ) / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
        have hneg : |(-(3 : ℝ) / 2)| = 3 / 2 := by norm_num
        rw [hd.deriv, mul_one, Real.norm_eq_abs, abs_mul, hneg,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        nlinarith
      have hm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hder
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      simpa only [Real.norm_eq_abs] using hm
    rw [hg, hg]
    rcases le_total (u₀ ^ 2) (u₁ ^ 2) with h | h
    · exact helper (sq_nonneg u₀) h
    · rw [abs_sub_comm (u₁ ^ 2) (u₀ ^ 2), abs_sub_comm (g (u₁ ^ 2)) (g (u₀ ^ 2))]
      exact helper (sq_nonneg u₁) h
  have husq : |u₁ ^ 2 - u₀ ^ 2| ≤ d1 * (2 * s0 + d1) := by
    have e : u₁ ^ 2 - u₀ ^ 2 = (u₁ - u₀) * ((u₁ - u₀) + 2 * u₀) := by ring
    have h2 : |(u₁ - u₀) + 2 * u₀| ≤ d1 + 2 * s0 := by
      calc |(u₁ - u₀) + 2 * u₀| ≤ |u₁ - u₀| + |2 * u₀| := abs_add_le _ _
        _ = |u₁ - u₀| + 2 * |u₀| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ d1 + 2 * s0 := by linarith
    rw [e, abs_mul]
    exact (mul_le_mul hdu h2 (abs_nonneg _) hd1).trans_eq (by ring)
  have hsplit : k₁ / Q u₁ - k₀ / Q u₀ = (k₁ - k₀) / Q u₁ + k₀ * ((Q u₁)⁻¹ - (Q u₀)⁻¹) := by
    field_simp; ring
  have hterm2 : |k₀ * ((Q u₁)⁻¹ - (Q u₀)⁻¹)| ≤ m2 * (3 / 2) * d1 * (2 * s0 + d1) := by
    rw [abs_mul]
    calc |k₀| * |(Q u₁)⁻¹ - (Q u₀)⁻¹|
        ≤ m2 * ((3 / 2) * |u₁ ^ 2 - u₀ ^ 2|) :=
          mul_le_mul hk0 hinv_diff (abs_nonneg _) hm2
      _ ≤ m2 * ((3 / 2) * (d1 * (2 * s0 + d1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left husq (by norm_num)) hm2
      _ = m2 * (3 / 2) * d1 * (2 * s0 + d1) := by ring
  calc |k₁ / Q u₁ - k₀ / Q u₀|
      = |(k₁ - k₀) / Q u₁ + k₀ * ((Q u₁)⁻¹ - (Q u₀)⁻¹)| := congrArg abs hsplit
    _ ≤ |(k₁ - k₀) / Q u₁| + |k₀ * ((Q u₁)⁻¹ - (Q u₀)⁻¹)| := abs_add_le _ _
    _ ≤ d2 + m2 * (3 / 2) * d1 * (2 * s0 + d1) := add_le_add hterm1 hterm2

/-- `tq (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj (s * rayDir)) = B.f τ y` along any ray chart. -/
theorem ray_tq_eq {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData} {τ y s : ℝ}
    (hγ : IsCDF I γ) (htI : (B.P τ).t ∈ I) (hlτ : 0 < B.lam τ)
    (hY : yG0 < B.Ymax τ) (hray : IsRayChart S ((B.P τ).curve γ) yG0 (B.Ymax τ)
      (fun z => B.h (τ, z)) (fun z => B.ϑ (τ, z)))
    (hy : y ∈ Icc yG0 (B.Ymax τ)) (hs : s = 1 ∨ s = -1) :
    tq (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj ((s : ℂ) * S.rayDir)) = B.f τ y := by
  have hlτ' : (B.lam τ : ℂ) ≠ 0 := by exact_mod_cast hlτ.ne'
  have hc : HasDerivAt ((B.P τ).curve γ) (pθ γ ((B.P τ).t, B.ϑ (τ, y)) / (B.lam τ : ℂ)) (B.ϑ (τ, y)) := by
    have hd := (((hγ.slice_contDiff htI).differentiable (by simp)) (B.ϑ (τ, y))).hasDerivAt
    exact (hd.sub_const ((B.P τ).xi : ℂ)).div_const (B.lam τ : ℂ)
  obtain ⟨e1, e2, hne⟩ := Glue.ray_conj_mul S hY hray hy hc (B.lam τ) s
  have e3 : ((B.lam τ : ℝ) : ℂ) * (pθ γ ((B.P τ).t, B.ϑ (τ, y)) / (B.lam τ : ℂ)) =
      pθ γ ((B.P τ).t, B.ϑ (τ, y)) := mul_div_cancel₀ _ hlτ'
  rw [e3] at e1 e2
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hden : s * B.lam τ * S.rayY (pθ γ ((B.P τ).t, B.ϑ (τ, y)) / (B.lam τ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 hlτ.ne') hne
  unfold tq
  rw [e1, e2, mul_div_cancel_right₀ _ hden]
  rfl

/-- If `(B.P τ).t = B.t1` for `τ ∈ [τ₁, σ]` under `FrameLaw` and `λ > 0`, then `τ = B.τ₁`. -/
theorem t_eq_t1_iff {B : BSData} {σ τ : ℝ} (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ')
    (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ') (hτ : τ ∈ Icc B.τ₁ σ) (ht : (B.P τ).t = B.t1) :
    τ = B.τ₁ := by
  by_contra hne
  have hlt : B.τ₁ < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne)
  have hsub : Icc B.τ₁ τ ⊆ Icc B.τ₁ σ := Icc_subset_Icc_right hτ.2
  have hc : ContinuousOn (fun s => (B.P s).t) (Icc B.τ₁ τ) := fun s hs =>
    (hFL s (hsub hs)).t_deriv.continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Ioo B.τ₁ τ, HasDerivAt (fun s => (B.P s).t) (B.lam s ^ 4) s := fun s hs =>
    (hFL s (hsub (Ioo_subset_Icc_self hs))).t_deriv
  obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (B.P s).t) _ hlt hc hd
  have hpos : 0 < B.lam c ^ 4 := pow_pos (hlam c (hsub (Ioo_subset_Icc_self hcI))) 4
  have he : ((B.P τ).t - (B.P B.τ₁).t) / (τ - B.τ₁) = 0 := by
    have e1 : (B.P B.τ₁).t = B.t1 := rfl
    rw [ht, e1, sub_self, zero_div]
  linarith

private theorem curv_graph_inv_eq' {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {φ k : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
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

/-- Exact curvature magnitude equality at any interior point `|C.xi (γ(s, u))| ≤ C.L` of an arc with `1 < C.X`. -/
theorem abs_curv_on_arc {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {C : Cyl} {ta tb : ℝ}
    {um up : ℝ → ℝ} (_hlt : ta < tb) (htsub : Icc ta tb ⊆ I) (hJ : GraphArc γ C ta tb um up)
    (hX1 : 1 < C.X) {s u : ℝ} (hs : s ∈ Icc ta tb) (hu : u ∈ Icc (um s) (up s))
    (hx1 : |C.xi (γ (s, u))| ≤ C.L) :
    |dx C.X (graphFn γ C ta um up) 2 ((s - ta) / C.L ^ 4) (C.xi (γ (s, u)) / C.L)| /
        (1 + dx C.X (graphFn γ C ta um up) 1 ((s - ta) / C.L ^ 4)
          (C.xi (γ (s, u)) / C.L) ^ 2) ^ ((3 : ℝ) / 2) =
      C.L * |curv (fun θ => γ (s, θ)) u| := by
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  set T := (s - ta) / C.L ^ 4 with hT
  have hTt : ta + C.L ^ 4 * T = s := by rw [hT]; field_simp; ring
  have hTmem : T ∈ Icc 0 ((tb - ta) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 hs.1) hL4.le, div_le_div_of_nonneg_right (sub_le_sub_right hs.2 ta) hL4.le⟩
  have htI : s ∈ I := htsub hs
  have hM := Gauge.monoArc_std C hJ
  set g : ℝ → ℂ := fun θ => γ (s, θ)
  have hgs : ContDiff ℝ ∞ g := hγ.slice_contDiff htI
  have hreg : ∀ θ, deriv g θ ≠ 0 := hγ.reg s htI
  set c : ℝ → ℂ := fun θ => (g θ - C.z0) * ((starRingEnd ℂ) C.e / (C.L : ℂ)) with hc
  have hcs : ContDiff ℝ ∞ c := (hgs.sub contDiff_const).mul contDiff_const
  have hcd : Differentiable ℝ c := hcs.differentiable (by simp)
  have hmult_ne : (starRingEnd ℂ) C.e / (C.L : ℂ) ≠ 0 := by
    refine div_ne_zero ?_ (by exact_mod_cast hL.ne')
    intro h0
    have hn := C.norm_e
    have h0' : C.e = 0 := by simpa using congrArg (starRingEnd ℂ) h0
    simp [h0'] at hn
  have hnorm_mult : ‖(starRingEnd ℂ) C.e / (C.L : ℂ)‖ = C.L⁻¹ := by
    rw [norm_div, Complex.norm_conj, C.norm_e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, one_div]
  have hcurv : curv c u = curv g u * C.L := by
    rw [hc, Gauge.curv_affine C.z0 hgs hreg hmult_ne u, hnorm_mult, div_inv_eq_mul]
  have hstd : ∀ θ, Gauge.stdCurve γ C ta (T, θ) = c θ := fun θ => by
    simp only [Gauge.stdCurve, hc, g, hTt, mul_div_assoc]
  have hXi : ∀ θ, Gauge.stdXi γ C ta (T, θ) = (c θ).re := fun θ => by
    show (Gauge.stdCurve γ C ta (T, θ)).re = _; rw [hstd]
  have hea : Gauge.stdEnd C ta um T = um s := by simp only [Gauge.stdEnd, hTt]
  have heb : Gauge.stdEnd C ta up T = up s := by simp only [Gauge.stdEnd, hTt]
  have hpθ : ∀ θ, pθ (Gauge.stdXi γ C ta) (T, θ) = (deriv c θ).re := fun θ => by
    have e : (fun θ' => Gauge.stdXi γ C ta (T, θ')) = fun θ' => (c θ').re := funext hXi
    show deriv (fun θ' => Gauge.stdXi γ C ta (T, θ')) θ = _; rw [e]
    exact (FarCurvRay.hasDerivAt_re_comp (hcd θ).hasDerivAt).deriv
  have hpos : ∀ v ∈ Icc (um s) (up s), 0 < (deriv c v).re := fun v hv => by
    have := hM.pos T hTmem v (by rw [hea, heb]; exact hv)
    rwa [hpθ] at this
  have hSM : StrictMonoOn (fun v => (c v).re) (Icc (um s) (up s)) := by
    have := hM.strictMonoOn hTmem
    rwa [hea, heb, show (fun v => Gauge.stdXi γ C ta (T, v)) = fun v => (c v).re from funext hXi] at this
  have hleft : (c (um s)).re = -C.X := by have := hM.left T hTmem; rwa [hea, hXi] at this
  have hright : (c (up s)).re = C.X := by have := hM.right T hTmem; rwa [heb, hXi] at this
  have hle : um s ≤ up s := by have := hM.le T hTmem; rwa [hea, heb] at this
  set φ : ℝ → ℝ := fun z => invCoord (Gauge.stdXi γ C ta) (Gauge.stdEnd C ta um) (Gauge.stdEnd C ta up) T z
  set k : ℝ → ℝ := fun z => graphFn γ C ta um up (T, z)
  have hkφ : ∀ z, (c (φ z)).im = k z := fun z => by
    have e : k z = (Gauge.stdCurve γ C ta (T, φ z)).im := rfl
    rw [e, hstd]
  have hφmem : ∀ z ∈ Icc (-C.X) C.X, φ z ∈ Icc (um s) (up s) := fun z hz => by
    have := hM.invCoord_mem hTmem hz; rwa [hea, heb] at this
  have hφeq : ∀ z ∈ Icc (-C.X) C.X, (c (φ z)).re = z := fun z hz => by
    have := hM.invCoord_eq hTmem hz; rwa [hXi] at this
  have hφinv : ∀ v ∈ Icc (um s) (up s), (c v).re ∈ Icc (-C.X) C.X ∧ φ ((c v).re) = v := by
    intro v hv
    have h1 : (c (um s)).re ≤ (c v).re := hSM.monotoneOn ⟨le_rfl, hle⟩ hv hv.1
    have h2 : (c v).re ≤ (c (up s)).re := hSM.monotoneOn hv ⟨hle, le_rfl⟩ hv.2
    have hx : (c v).re ∈ Icc (-C.X) C.X := ⟨by rw [← hleft]; exact h1, by rw [← hright]; exact h2⟩
    exact ⟨hx, (hM.eq_invCoord hTmem hx (by rw [hea, heb]; exact hv) (hXi v)).symm⟩
  have hφmono : MonotoneOn φ (Icc (-C.X) C.X) := by
    intro x1 hx1 x2 hx2 h12
    by_contra hcon; rw [not_le] at hcon
    have := hSM (hφmem x2 hx2) (hφmem x1 hx1) hcon
    simp only [hφeq x1 hx1, hφeq x2 hx2] at this; linarith
  have himg : φ '' Icc (-C.X) C.X = Icc (um s) (up s) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩; exact hφmem z hz
    · intro v hv; exact ⟨(c v).re, (hφinv v hv).1, (hφinv v hv).2⟩
  have hφIoo : ∀ z ∈ Ioo (-C.X) C.X, φ z ∈ Ioo (um s) (up s) := by
    intro z hz
    have hm := hφmem z (Ioo_subset_Icc_self hz)
    have he := hφeq z (Ioo_subset_Icc_self hz)
    refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
    · rw [← h, hleft] at he; linarith [hz.1]
    · rw [h, hright] at he; linarith [hz.2]
  have hφc : ∀ z ∈ Ioo (-C.X) C.X, ContinuousAt φ z := fun z hz =>
    continuousAt_of_monotoneOn_of_image_mem_nhds hφmono (Icc_mem_nhds hz.1 hz.2)
      (by rw [himg]; exact Icc_mem_nhds (hφIoo z hz).1 (hφIoo z hz).2)
  set x := C.xi (γ (s, u)) / C.L with hxdef
  have hx1' : |x| ≤ 1 := by
    rw [hxdef, abs_div, abs_of_pos hL, div_le_one hL]; exact hx1
  have hxo : x ∈ Ioo (-C.X) C.X := ⟨by linarith [(abs_le.1 hx1').1], by linarith [(abs_le.1 hx1').2]⟩
  have hx_eq : (c u).re = x := by
    show ((g u - C.z0) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).re = _
    have : (g u - C.z0) * ((starRingEnd ℂ) C.e / (C.L : ℂ)) =
        ((g u - C.z0) * (starRingEnd ℂ) C.e) / (C.L : ℂ) := by ring
    rw [this, Complex.div_ofReal_re]; rfl
  have hφu : φ x = u := by
    rw [← hx_eq]; exact (hφinv u hu).2
  obtain ⟨D, hD, heq⟩ := curv_graph_inv_eq' hcs isOpen_Ioo hφc
    (fun z hz => hφeq z (Ioo_subset_Icc_self hz)) (fun z _ => hkφ z)
    (fun z hz => (hpos _ (hφmem z (Ioo_subset_Icc_self hz))).ne') hxo
  have hdx1 : dx C.X (graphFn γ C ta um up) 1 T x = deriv k x := by
    show iteratedDerivWithin 1 k (Icc (-C.X) C.X) x = deriv k x
    rw [iteratedDerivWithin_one]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hxo.1 hxo.2)
  have hdx2 : dx C.X (graphFn γ C ta um up) 2 T x = D := by
    show iteratedDerivWithin 2 k (Icc (-C.X) C.X) x = D
    have e2 : iteratedDeriv 2 k = deriv (deriv k) := by rw [iteratedDeriv_eq_iterate]; rfl
    rw [FarCurvArc.iteratedDerivWithin_Icc_eq' 2 hxo, e2, hD.deriv]
  rw [hdx1, hdx2, heq, hφu, hcurv, abs_mul, abs_of_pos hL, mul_comm]

/-! ### Cone pointwise transfer `z3_point_cone` -/

private lemma curv_frame_eq {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData} {τ θ : ℝ}
    (hγ : IsCDF I γ) (htI : (B.P τ).t ∈ I) (hlτ : 0 < B.lam τ) :
    |curv ((B.P τ).curve γ) θ| = B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) θ| := by
  have hm : ((B.lam τ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hlτ.ne')
  have haff := Gauge.curv_affine ((B.P τ).xi : ℂ) (hγ.slice_contDiff htI)
    (hγ.reg (B.P τ).t htI) hm θ
  have he_c : (B.P τ).curve γ =
      fun θ' => (γ ((B.P τ).t, θ') - ((B.P τ).xi : ℂ)) * ((B.lam τ : ℂ)⁻¹) := by
    funext θ'; unfold FramePt.curve BSData.lam; ring
  have hnm : ‖(B.lam τ : ℂ)⁻¹‖ = (B.lam τ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlτ]
  rw [he_c, haff, hnm, div_inv_eq_mul, abs_mul, abs_of_pos hlτ, mul_comm]

private lemma rpow32_sq1_le {x b0 : ℝ} (h : |x| ≤ b0) :
    (1 + x ^ 2) ^ ((3 : ℝ) / 2) ≤ p32 (sq1 b0) := by
  rw [FC.rpow32 (add_nonneg zero_le_one (sq_nonneg x))]
  unfold p32 sq1
  have h1 : 1 + x ^ 2 ≤ 1 + b0 ^ 2 := by
    have hx2 : x ^ 2 ≤ b0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
    linarith
  exact mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (add_nonneg zero_le_one (sq_nonneg b0))

private lemma cone_t1_match {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    {τ y a b W : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hrlo : a ≤ B.lam τ * y / B.lam1) (hrhi : B.lam τ * y / B.lam1 ≤ b)
    (ha : 253 ≤ a) (hb : b ≤ 379.5)
    (hWlo : b + 11351 / 100000 ≤ W) (hWhi : W ≤ 379.6875) (hWwin : W / (3 / 2) ≤ a - 11351 / 100000)
    (hlt_t1 : B.t1 < (B.P τ).t) :
    ∃ (yc : ℝ) (C : Cyl) (um up : ℝ → ℝ) (ac bc u' y₁ : ℝ),
      yc ∈ Icc yG0 700 ∧
      |B.f B.τ₁ yc| ≤ AXcone ∧
      MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)) C um up ac bc ∧
      u' ∈ Icc (um B.t1) (up B.t1) ∧
      C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) ∧
      u' = B.ϑ₁ y₁ ∧
      |y₁ - B.lam τ * y / B.lam1| ≤ 11351 / 100000 ∧
      y₁ ∈ Icc (W / (3 / 2)) W ∧
      y₁ ∈ Icc yG0 700 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have hWlo' : 50 * (3 / 2) ≤ W := by linarith [ha, hrlo, hrhi, hWlo]
  set yc : ℝ := if B.lam τ * y / B.lam1 ≤ 331.5 then 300 else 380 with hyc_def
  have hyc : yc ∈ Icc yG0 700 := by
    by_cases h331 : B.lam τ * y / B.lam1 ≤ 331.5 <;>
      simp [yc, h331, yG0] <;> norm_num
  have hcov : MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)) := by
    by_cases h331 : B.lam τ * y / B.lam1 ≤ 331.5
    · rw [hyc_def, if_pos h331]
      exact cov_cone300 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hy
        (by linarith [hrlo, ha]) h331
    · rw [hyc_def, if_neg h331]
      exact cov_cone380 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hy
        (le_of_not_ge h331) (by linarith [hrhi, hb])
  obtain ⟨C, um, up, ac, bc, hmc⟩ := hcov
  have hCL : C.L = 50 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [coneFam]
  have hCX : C.X = 3 := by rw [hmc.hC.2.2.2]; norm_num [coneFam]
  have hCLp : 0 < C.L := C.L_pos
  have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
  have hτ0_def : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨le_rfl, div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le⟩
  set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L with hxM_def
  have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
    rw [hxM_def]
    exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
           by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
  have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
  obtain ⟨u', hu', _, hxi'⟩ := arc_pt hmc.hJ hτ0_def hxMX
  simp only [mul_zero, add_zero] at hu' hxi'
  set y₁ := Yh S B (γ (B.t1, u')) with hy₁_def
  obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨hq0, hq⟩ := hax_fn yc hyc hmc.hC
  set Ed := dCyl S B s hs
  have hq0' : 0 < (C.e * conj Ed.e).re := hq0
  have hq' : |(C.e * conj Ed.e).im| ≤ |B.f B.τ₁ yc| * (C.e * conj Ed.e).re := hq
  have hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) := by
    rw [hxi', hxM_def]; field_simp [hCLp.ne']
  have hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 11351 / 100000 := by
    have h1 : Yh S B (γ (B.t1, u')) - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) =
        (Ed.xi (γ (B.t1, u')) - Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y)))) / (s * B.lam1) := by
      rw [dCyl_xi hl1 hs _, dCyl_xi hl1 hs _]
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      field_simp [hl1.ne', hs0]
    have heta_p : C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) =
        C.L * graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) :=
      eta_at hmc.hJ ⟨httτ, le_rfl⟩ hmc.hu (y := xM) (by rw [hxM_def]; field_simp [hCLp.ne'])
    have heta_0 : C.eta (γ (B.t1, u')) = C.L * graphFn γ C B.t1 um up (0, xM) := by
      have := eta_at hmc.hJ ⟨le_rfl, httτ⟩ hu' (y := xM) hxi'
      rwa [sub_self, zero_div] at this
    have hdiff_xi : Ed.xi (γ (B.t1, u')) - Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y))) =
        -(C.L * (graphFn γ C B.t1 um up (0, xM) -
          graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM)) * (C.e * conj Ed.e).im) := by
      have hsub := xi_sub_eq_of_cyl C Ed (γ (B.t1, u')) (γ ((B.P τ).t, B.ϑ (τ, y)))
      rw [hCxi_eq, sub_self, zero_mul, zero_sub, heta_0, heta_p] at hsub
      linear_combination hsub
    have hCn : ‖C.e * conj Ed.e‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, C.norm_e, Ed.norm_e, one_mul]
    have him_le1 : |(C.e * conj Ed.e).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans hCn.le
    have hc0 := hmc.hC0 _ hτM_def xM hxM
    have hYh_diff : |y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ 0.1135 := by
      rw [hy₁_def, h1, hdiff_xi, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hCLp,
        abs_mul, show |s| = 1 from by rcases hs with rfl | rfl <;> simp, one_mul, abs_of_pos hl1]
      rw [abs_sub_comm (graphFn γ C B.t1 um up (0, xM))]
      have hnum : C.L * |graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) -
          graphFn γ C B.t1 um up (0, xM)| * |(C.e * conj Ed.e).im| ≤ C.L * 0.00227 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc0 hCLp.le) him_le1 (abs_nonneg _)
          (mul_nonneg hCLp.le (by norm_num))
      rw [div_le_iff₀ hl1]
      calc C.L * |graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) -
              graphFn γ C B.t1 um up (0, xM)| * |(C.e * conj Ed.e).im|
          ≤ C.L * 0.00227 * 1 := hnum
        _ = 0.1135 * B.lam1 := by rw [hCL]; ring
    have hdrift := Yh_sub_phys hFL hlam hF2 hBS hτ hy
    calc |y₁ - B.lam τ * y / B.lam1|
        = |(y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))) +
            (Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1)| := congrArg abs (by ring)
      _ ≤ |y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))| +
            |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1| := abs_add_le _ _
      _ ≤ 0.1135 + 1 / 100000 := add_le_add hYh_diff hdrift
      _ = 11351 / 100000 := by norm_num
  have hy1_W : y₁ ∈ Icc (W / (3 / 2)) W :=
    ⟨by linarith [(abs_le.1 hy1_dist).1, hrlo, hWwin], by linarith [(abs_le.1 hy1_dist).2, hrhi, hWlo]⟩
  have hy1_I : y₁ ∈ Icc yG0 700 :=
    ⟨by unfold yG0; linarith [hy1_W.1, hWlo'], by linarith [hy1_W.2, hWhi]⟩
  have hAM : |B.f B.τ₁ yc| ≤ AXcone := by
    by_cases h331 : B.lam τ * y / B.lam1 ≤ 331.5
    · rw [hyc_def, if_pos h331]
      exact (axis_300_le hax).trans (by norm_num [AX300, AXcone])
    · rw [hyc_def, if_neg h331]
      exact axis_380_le hax
  have hu'_eq : u' = B.ϑ₁ y₁ := by
    have hqAM : |(C.e * conj Ed.e).im| ≤ AXcone * (C.e * conj Ed.e).re :=
      hq'.trans (mul_le_mul_of_nonneg_right hAM hq0'.le)
    have hdist_yc : |y₁ - yc| ≤ 49 := by
      by_cases h331 : B.lam τ * y / B.lam1 ≤ 331.5
      · rw [hyc_def, if_pos h331]
        have h1 : |B.lam τ * y / B.lam1 - 300| ≤ 47 := abs_le.2 ⟨by linarith [hrlo, ha], by linarith [h331]⟩
        calc |y₁ - 300| ≤ |y₁ - B.lam τ * y / B.lam1| + |B.lam τ * y / B.lam1 - 300| :=
              abs_sub_le _ _ _
          _ ≤ 11351 / 100000 + 47 := add_le_add hy1_dist h1
          _ ≤ 49 := by norm_num
      · rw [hyc_def, if_neg h331]
        have h1 : |B.lam τ * y / B.lam1 - 380| ≤ 48.5 := abs_le.2 ⟨by linarith [le_of_not_ge h331], by linarith [hrhi, hb]⟩
        calc |y₁ - 380| ≤ |y₁ - B.lam τ * y / B.lam1| + |B.lam τ * y / B.lam1 - 380| :=
              abs_sub_le _ _ _
          _ ≤ 11351 / 100000 + 48.5 := add_le_add hy1_dist h1
          _ ≤ 49 := by norm_num
    have hϑ1_mem : B.ϑ₁ y₁ ∈ Icc (um B.t1) (up B.t1) := by
      refine chart_mem_arc hPD hs hyc hy1_I (by norm_num [AXcone]) hmc.hC hq0 hqAM hmc.hJ ⟨le_rfl, httτ⟩ hmc.hθ ?_
      have h1 : |y₁ - yc| * (1 + AXcone / 2) ≤ 49 * (1 + AXcone / 2) :=
        mul_le_mul_of_nonneg_right hdist_yc (by norm_num [AXcone])
      have h2 : 49 * (1 + AXcone / 2) < coneFam.X * coneFam.Lrel := by norm_num [coneFam, AXcone]
      exact h1.trans_lt h2
    obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
    have hpos_Ed : ∀ v ∈ Icc (um B.t1) (up B.t1), 0 < pθ (xiOf Ed γ) (B.t1, v) := by
      intro v hv
      have hv' : v ∈ Icc ac bc := by simpa [hma, hpb] using hv
      obtain ⟨hw, hws⟩ := slope_ratio_at_t1 hγ ht1 hmc.hArc.1 hmc.hOD.slope hv'
      have hws' : |(pθ γ (B.t1, v) * conj C.e).im| ≤ (pθ γ (B.t1, v) * conj C.e).re / 4 := by
        have hs0c : coneFam.s0 ≤ 1 / 4 := by norm_num [coneFam]
        calc |(pθ γ (B.t1, v) * conj C.e).im| ≤ coneFam.s0 * (pθ γ (B.t1, v) * conj C.e).re := hws
          _ ≤ 1 / 4 * (pθ γ (B.t1, v) * conj C.e).re := mul_le_mul_of_nonneg_right hs0c hw.le
          _ = (pθ γ (B.t1, v) * conj C.e).re / 4 := by ring
      rw [Gauge.pθ_xiOf hγ ht1 v]
      have he : pθ γ (B.t1, v) * conj Ed.e = (pθ γ (B.t1, v) * conj C.e) * (C.e * conj Ed.e) := by
        calc pθ γ (B.t1, v) * conj Ed.e = pθ γ (B.t1, v) * (conj C.e * C.e) * conj Ed.e := by
              rw [conj_mul_self_unit C, mul_one]
          _ = _ := by ring
      rw [he]
      have hang : |(C.e * conj Ed.e).im| < 4 * (C.e * conj Ed.e).re :=
        lt_of_le_of_lt hqAM (mul_lt_mul_of_pos_right (by norm_num [AXcone]) hq0')
      exact re_mul_pos hw hws' hang
    have hEd_eq : Ed.xi (γ (B.t1, u')) = Ed.xi (γ (B.t1, B.ϑ₁ y₁)) := by
      rw [dCyl_xi hl1 hs _, dCyl_xi hl1 hs _, ← hy₁_def, Yh_chart hPD hy1_I]
    by_contra hne
    have hder_xi : ∀ v, HasDerivAt (fun θ' => Ed.xi (γ (B.t1, θ'))) (pθ (xiOf Ed γ) (B.t1, v)) v := by
      intro v
      rw [Gauge.pθ_xiOf hγ ht1 v]
      exact FarCurvRay.hasDerivAt_re_comp (((hγ.slice_contDiff ht1).differentiable (by simp) v).hasDerivAt.sub_const
        Ed.z0 |>.mul_const (conj Ed.e))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : Icc u' (B.ϑ₁ y₁) ⊆ Icc (um B.t1) (up B.t1) := Icc_subset_Icc hu'.1 hϑ1_mem.2
      obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope (fun θ' => Ed.xi (γ (B.t1, θ'))) _ hlt
        (fun v _ => (hder_xi v).continuousAt.continuousWithinAt) (fun v _ => hder_xi v)
      have hp := hpos_Ed c (hsub (Ioo_subset_Icc_self hcI))
      rw [hEd_eq, sub_self, zero_div] at hce
      linarith
    · have hsub : Icc (B.ϑ₁ y₁) u' ⊆ Icc (um B.t1) (up B.t1) := Icc_subset_Icc hϑ1_mem.1 hu'.2
      obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope (fun θ' => Ed.xi (γ (B.t1, θ'))) _ hlt
        (fun v _ => (hder_xi v).continuousAt.continuousWithinAt) (fun v _ => hder_xi v)
      have hp := hpos_Ed c (hsub (Ioo_subset_Icc_self hcI))
      rw [hEd_eq, sub_self, zero_div] at hce
      linarith
  exact ⟨yc, C, um, up, ac, bc, u', y₁, hyc, hAM, hmc, hu', hCxi_eq, hu'_eq, hy1_dist, hy1_W, hy1_I⟩

private lemma cone_slope_transfer {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ)
    {τ y a b W b0 yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc u' y₁ : ℝ}
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hrlo : a ≤ B.lam τ * y / B.lam1) (hrhi : B.lam τ * y / B.lam1 ≤ b) (ha : 253 ≤ a)
    (hWlo : b + 11351 / 100000 ≤ W) (hWlo' : 50 * (3 / 2) ≤ W) (hWhi : W ≤ 379.6875)
    (hb00 : 0 ≤ b0) (hb0 : tanAdd (Uprof alpha1 W + S0H3 W) devC.d1 ≤ b0)
    (hpi : Real.arctan (Uprof alpha1 W + S0H3 W) + devC.d1 < π / 2)
    (hlt_t1 : B.t1 < (B.P τ).t)
    (hyc : yc ∈ Icc yG0 700) (hAM : |B.f B.τ₁ yc| ≤ AXcone)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))))
    (hu'_eq : u' = B.ϑ₁ y₁) (hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 11351 / 100000)
    (hy1_W : y₁ ∈ Icc (W / (3 / 2)) W) (hy1_I : y₁ ∈ Icc yG0 700) :
    |B.f τ y| ≤ b0 ∧
    |B.v τ y| ≤ (1 + b0 ^ 2) * devC.d1 + S0H3 W + pExp * Uprof alpha1 W / W * (11351 / 100000) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have htI : (B.P τ).t ∈ I := hwinσ (htm τ hτ)
  have hW0 : 0 < W := by linarith [hWlo']
  have hS00 : 0 ≤ S0H3 W := Real.sqrt_nonneg _
  have hU0 : 0 ≤ Uprof alpha1 W := by unfold Uprof cU alpha1; positivity
  have hF00 : 0 ≤ Uprof alpha1 W + S0H3 W := add_nonneg hU0 hS00
  have hF0_b0 : Uprof alpha1 W + S0H3 W ≤ b0 := by
    have e : Uprof alpha1 W + S0H3 W = tanAdd (Uprof alpha1 W + S0H3 W) 0 := by
      unfold tanAdd; rw [add_zero, Real.tan_arctan]
    have hmon := tanAdd_mono hF00 le_rfl le_rfl (by norm_num [devC]) hpi
    rw [← e] at hmon
    exact hmon.trans hb0
  have hCX : C.X = 3 := by rw [hmc.hC.2.2.2]; norm_num [coneFam]
  have hCLp : 0 < C.L := C.L_pos
  have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
  set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L with hxM_def
  have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
    rw [hxM_def]
    exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
           by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
  have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
  obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨hq0, hq⟩ := hax_fn yc hyc hmc.hC
  set Ed := dCyl S B s hs
  have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
  have hq0' : 0 < (C.e * conj Ed.e).re := hq0
  have hq' : |(C.e * conj Ed.e).im| ≤ |B.f B.τ₁ yc| * (C.e * conj Ed.e).re := hq
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hYτ : yG0 < B.Ymax τ := by
    have h700 : 700 ≤ B.Ymax τ := by
      unfold BSData.Ymax
      rw [le_div_iff₀ hlτ]
      exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
    unfold yG0; linarith
  have hray1 := pd_ray hPD
  have hu_pos : 0 < (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj C.e).re := by
    rw [← Gauge.pθ_xiOf hγ htI _]; exact hmc.hJ.pos _ ⟨httτ, le_rfl⟩ _ hmc.hu
  have hu'_pos : 0 < (pθ γ (B.t1, u') * conj C.e).re := by
    rw [← Gauge.pθ_xiOf hγ ht1 _]; exact hmc.hJ.pos _ ⟨le_rfl, httτ⟩ _ hu'
  have hsl_τ : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
      tq (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj C.e) := by
    have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨httτ, le_rfl⟩ hmc.hu
    rwa [← hxM_def] at this
  have hsl_0 : dx C.X (graphFn γ C B.t1 um up) 1 0 xM = tq (pθ γ (B.t1, u') * conj C.e) := by
    have hx' : C.xi (γ (B.t1, u')) / C.L = xM := by rw [hCxi_eq, hxM_def]
    have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨le_rfl, httτ⟩ hu'
    rwa [sub_self, zero_div, hx'] at this
  have hdx0_le : |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| ≤ 0.08 := by
    obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
    rw [dx_zero hma hpb 1 xM]
    exact (hmc.hOD.slope xM hxMX).trans (by norm_num [coneFam])
  have hdev1 := (hmc.hdev _ hτM_def).1 xM hxM
  have hdxτ_le : |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤ 1 := by
    have e : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
        dx C.X (graphFn γ C B.t1 um up) 1 0 xM +
          (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
            dx C.X (graphFn γ C B.t1 um up) 1 0 xM) := by ring
    have hb : |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤
        |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| + devC.d1 :=
      calc _ = |dx C.X (graphFn γ C B.t1 um up) 1 0 xM +
              (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                dx C.X (graphFn γ C B.t1 um up) 1 0 xM)| := congrArg abs e
        _ ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| +
              |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                dx C.X (graphFn γ C B.t1 um up) 1 0 xM| := abs_add_le _ _
        _ ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| + devC.d1 := add_le_add le_rfl hdev1.1
    linarith [show devC.d1 = 0.007481 by rfl, hb, hdx0_le]
  have hq_tq_le : |tq (C.e * conj Ed.e)| ≤ 1 / 2 := by
    unfold tq
    rw [abs_div, abs_of_pos hq0', div_le_iff₀ hq0']
    exact hq'.trans (mul_le_mul_of_nonneg_right (hAM.trans (by norm_num [AXcone])) hq0'.le)
  have hprod_lt : ∀ w, |tq w| ≤ 1 → tq w * tq (C.e * conj Ed.e) < 1 := by
    intro w hw
    have h1 : |tq w * tq (C.e * conj Ed.e)| ≤ 1 * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul hw hq_tq_le (abs_nonneg _) zero_le_one
    linarith [le_abs_self (tq w * tq (C.e * conj Ed.e)), h1]
  have e_mul_τ : pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj Ed.e =
      (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj C.e) * (C.e * conj Ed.e) := by
    calc pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj Ed.e =
          pθ γ ((B.P τ).t, B.ϑ (τ, y)) * (conj C.e * C.e) * conj Ed.e := by
            rw [conj_mul_self_unit C, mul_one]
      _ = _ := by ring
  have e_mul_0 : pθ γ (B.t1, u') * conj Ed.e =
      (pθ γ (B.t1, u') * conj C.e) * (C.e * conj Ed.e) := by
    calc pθ γ (B.t1, u') * conj Ed.e =
          pθ γ (B.t1, u') * (conj C.e * C.e) * conj Ed.e := by
            rw [conj_mul_self_unit C, mul_one]
      _ = _ := by ring
  have hang_τ := (ang_mul hu_pos hq0' (hprod_lt _ (hsl_τ ▸ hdxτ_le))).2
  have hang_0 := (ang_mul hu'_pos hq0' (hprod_lt _ (hsl_0 ▸ (hdx0_le.trans (by norm_num))))).2
  rw [← e_mul_τ, hEe, ray_tq_eq hγ htI hlτ hYτ hrayτ hy hs] at hang_τ
  have hrtq1 : tq (pθ γ (B.t1, u') * conj Ed.e) = B.f B.τ₁ y₁ := by
    rw [hu'_eq, hPD.theta1 y₁ hy1_I, hEe]
    have hY1 : yG0 < B.Ymax B.τ₁ := by rw [ymax_τ₁ hl1]; norm_num [yG0]
    have hray1' : IsRayChart S ((B.P B.τ₁).curve γ) yG0 (B.Ymax B.τ₁) (fun z => B.h (B.τ₁, z))
        (fun z => B.ϑ (B.τ₁, z)) := by rw [ymax_τ₁ hl1]; exact hray1
    have hy1_I1 : y₁ ∈ Icc yG0 (B.Ymax B.τ₁) := by rw [ymax_τ₁ hl1]; exact hy1_I
    exact ray_tq_eq hγ ht1 hl1 hY1 hray1' hy1_I1 hs
  rw [← e_mul_0, hrtq1] at hang_0
  have hang_diff : |Real.arctan (B.f τ y) - Real.arctan (B.f B.τ₁ y₁)| ≤ devC.d1 := by
    rw [hang_τ, hang_0, ← hEe]
    have e : Real.arctan (tq (pθ γ ((B.P τ).t, B.ϑ (τ, y)) * conj C.e)) + Real.arctan (tq (C.e * conj Ed.e)) -
        (Real.arctan (tq (pθ γ (B.t1, u') * conj C.e)) + Real.arctan (tq (C.e * conj Ed.e))) =
        Real.arctan (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM) -
          Real.arctan (dx C.X (graphFn γ C B.t1 um up) 1 0 xM) := by
      rw [hsl_τ, hsl_0]; ring
    rw [e]
    exact (arctan_lip _ _).trans hdev1.1
  obtain ⟨hv1, _, hf1, _⟩ := t1_H3_bounds hγ ht hid H hWlo' hWhi hy1_W
  have hf_ang : |Real.arctan (B.f τ y)| ≤ Real.arctan (Uprof alpha1 W + S0H3 W) + devC.d1 := by
    have ha1 : |Real.arctan (B.f B.τ₁ y₁)| ≤ Real.arctan (Uprof alpha1 W + S0H3 W) := by
      rw [abs_arctan]; exact Real.arctan_strictMono.monotone hf1
    calc |Real.arctan (B.f τ y)|
        = |Real.arctan (B.f B.τ₁ y₁) + (Real.arctan (B.f τ y) - Real.arctan (B.f B.τ₁ y₁))| :=
          congrArg abs (by ring)
      _ ≤ |Real.arctan (B.f B.τ₁ y₁)| + |Real.arctan (B.f τ y) - Real.arctan (B.f B.τ₁ y₁)| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add ha1 hang_diff
  have hf_le : |B.f τ y| ≤ b0 :=
    (abs_le_tan hpi hf_ang).trans (by unfold tanAdd at hb0; exact hb0)
  have hv_le : |B.v τ y| ≤ (1 + b0 ^ 2) * devC.d1 + S0H3 W + pExp * Uprof alpha1 W / W * (11351 / 100000) := by
    have htan_diff : |B.f τ y - B.f B.τ₁ y₁| ≤ (1 + b0 ^ 2) * devC.d1 := by
      have hψ' : |Real.arctan (B.f τ y)| < π / 2 := by
        rw [abs_arctan]; exact Real.arctan_lt_pi_div_two _
      have hψ1' : |Real.arctan (B.f B.τ₁ y₁)| < π / 2 := by
        rw [abs_arctan]; exact Real.arctan_lt_pi_div_two _
      have hm := tan_sub_le hb00 hψ' hψ1' (by rwa [Real.tan_arctan])
        (by rw [Real.tan_arctan]; exact hf1.trans hF0_b0)
      rw [Real.tan_arctan, Real.tan_arctan] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hang_diff (by positivity))
    have hU_diff : |Uprof P₁.alpha y₁ - Uprof P₁.alpha (B.lam τ * y / B.lam1)| ≤
        pExp * Uprof alpha1 W / W * (11351 / 100000) := by
      have hy1_pos : 0 < y₁ := by linarith [hy1_I.1, show (14 : ℝ) = yG0 from rfl]
      have hr_pos : 0 < B.lam τ * y / B.lam1 := by linarith [hrlo, ha]
      have hr_W : B.lam τ * y / B.lam1 ≤ W := by linarith [hrhi, hWlo]
      have hcoeff0 : 0 ≤ pExp * Uprof alpha1 W / W :=
        div_nonneg (mul_nonneg (by norm_num [pExp]) hU0) hW0.le
      exact (Uprof_sub_le H.h1_alpha hW0 hy1_pos hr_pos hy1_W.2 hr_W).trans
        (mul_le_mul_of_nonneg_left hy1_dist hcoeff0)
    have hv_split : B.v τ y = (B.f τ y - B.f B.τ₁ y₁) + B.v B.τ₁ y₁ +
        (Uprof P₁.alpha y₁ - Uprof P₁.alpha (B.lam τ * y / B.lam1)) := by
      have e1 : B.v τ y = B.f τ y - Uprof P₁.alpha (B.lam τ * y / B.lam1) := by
        unfold BSData.v U1At U1 Uprof
        rw [hid.alpha_eq]
      have e2 : B.v B.τ₁ y₁ = B.f B.τ₁ y₁ - Uprof P₁.alpha y₁ := by
        unfold BSData.v U1At U1 Uprof
        rw [hid.alpha_eq]
        have el : B.lam B.τ₁ = B.lam1 := rfl
        rw [el, mul_div_cancel_left₀ _ hl1.ne']
      linarith [e1, e2]
    rw [hv_split]
    calc |(B.f τ y - B.f B.τ₁ y₁) + B.v B.τ₁ y₁ + (Uprof P₁.alpha y₁ - Uprof P₁.alpha (B.lam τ * y / B.lam1))|
        ≤ |(B.f τ y - B.f B.τ₁ y₁) + B.v B.τ₁ y₁| +
            |Uprof P₁.alpha y₁ - Uprof P₁.alpha (B.lam τ * y / B.lam1)| := abs_add_le _ _
      _ ≤ (|B.f τ y - B.f B.τ₁ y₁| + |B.v B.τ₁ y₁|) +
            |Uprof P₁.alpha y₁ - Uprof P₁.alpha (B.lam τ * y / B.lam1)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add htan_diff hv1) hU_diff
  exact ⟨hf_le, hv_le⟩

private lemma abs_div_rpow32 (k u : ℝ) :
    |k / (1 + u ^ 2) ^ ((3 : ℝ) / 2)| = |k| / (1 + u ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)) _)]

private lemma cone_D_bound {r y₁ a b κt κ0 F1 D1 Kdev : ℝ}
    (hrlo : a ≤ r) (hrhi : r ≤ b) (ha : 253 ≤ a)
    (hy1_dist : |y₁ - r| ≤ 11351 / 100000) (hy1p : 0 < y₁)
    (hD10 : 0 ≤ D1) (hF1 : F1 ≤ D1)
    (hκ0_fD : |κ0| / 50 ≤ F1 / y₁) (hκ_diff : |κt - κ0| ≤ Kdev) :
    r * (|κt| / 50) ≤ D1 * (a / (a - 11351 / 100000)) + (b / 50) * Kdev := by
  have hr0 : 0 ≤ r := by linarith
  have h2 : |κt| ≤ |κ0| + |κt - κ0| := by
    calc |κt| = |κ0 + (κt - κ0)| := congrArg abs (by ring)
      _ ≤ |κ0| + |κt - κ0| := abs_add_le _ _
  have h3 : r * (|κt| / 50) ≤ r * (|κ0| / 50) + (r / 50) * |κt - κ0| := by
    have : r * (|κt| / 50) ≤ r * ((|κ0| + |κt - κ0|) / 50) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by norm_num)) hr0
    linarith
  have h4 : r / y₁ ≤ a / (a - 11351 / 100000) := by
    have hsub_pos : 0 < a - 11351 / 100000 := by linarith
    have hy1_lo : r - 11351 / 100000 ≤ y₁ := by linarith [(abs_le.1 hy1_dist).1]
    have hr_sub_pos : 0 < r - 11351 / 100000 := by linarith
    calc r / y₁ ≤ r / (r - 11351 / 100000) := div_le_div_of_nonneg_left hr0 hr_sub_pos hy1_lo
      _ ≤ a / (a - 11351 / 100000) := by
          rw [div_le_div_iff₀ hr_sub_pos hsub_pos]
          nlinarith
  have h5 : r * (|κ0| / 50) ≤ D1 * (a / (a - 11351 / 100000)) := by
    calc r * (|κ0| / 50) ≤ r * (F1 / y₁) := mul_le_mul_of_nonneg_left hκ0_fD hr0
      _ = F1 * (r / y₁) := by ring
      _ ≤ D1 * (a / (a - 11351 / 100000)) := mul_le_mul hF1 h4 (div_nonneg hr0 hy1p.le) hD10
  have h6 : (r / 50) * |κt - κ0| ≤ (b / 50) * Kdev :=
    mul_le_mul (div_le_div_of_nonneg_right hrhi (by norm_num)) hκ_diff (abs_nonneg _) (by linarith)
  linarith

private lemma cone_curv_transfer {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ)
    {τ y a b W b0 yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc u' y₁ : ℝ}
    (hτ : τ ∈ Icc B.τ₁ σ) (hrlo : a ≤ B.lam τ * y / B.lam1) (hrhi : B.lam τ * y / B.lam1 ≤ b)
    (ha : 253 ≤ a) (hb : b ≤ 379.5) (hWlo' : 50 * (3 / 2) ≤ W) (hWhi : W ≤ 379.6875)
    (hlt_t1 : B.t1 < (B.P τ).t)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))))
    (hu'_eq : u' = B.ϑ₁ y₁) (hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 11351 / 100000)
    (hy1_W : y₁ ∈ Icc (W / (3 / 2)) W) (hy1_I : y₁ ∈ Icc yG0 700) (hf_le : |B.f τ y| ≤ b0) :
    |B.fD τ y| ≤ p32 (sq1 b0) *
      ((pExp * Uprof alpha1 W + S1H3 W) * (a / (a - 11351 / 100000)) +
        (b / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have htI : (B.P τ).t ∈ I := hwinσ (htm τ hτ)
  have hS10 : 0 ≤ S1H3 W := Real.sqrt_nonneg _
  have hU0 : 0 ≤ Uprof alpha1 W := by unfold Uprof cU alpha1; positivity
  have hCL : C.L = 50 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [coneFam]
  have hCX : C.X = 3 := by rw [hmc.hC.2.2.2]; norm_num [coneFam]
  have hCLp : 0 < C.L := C.L_pos
  have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
  set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L with hxM_def
  have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
    rw [hxM_def]
    exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
           by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
  have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hray1 := pd_ray hPD
  obtain ⟨-, -, -, hfD1⟩ := t1_H3_bounds hγ ht hid H hWlo' hWhi hy1_W
  have hy_in : y ∈ Ioo yG0 (B.Ymax τ) := by
    refine ⟨?_, ?_⟩
    · have : B.lam τ * 253 ≤ B.lam τ * y := by
        calc B.lam τ * 253 ≤ B.lam1 * 253 := mul_le_mul_of_nonneg_right hlτ_le (by norm_num)
          _ ≤ B.lam τ * y := by rw [mul_comm, ← le_div_iff₀ hl1]; linarith [hrlo, ha]
      have h253 : 253 ≤ y := le_of_mul_le_mul_left this hlτ
      unfold yG0; linarith [h253]
    · unfold BSData.Ymax
      rw [lt_div_iff₀ hlτ]
      have h1 : B.lam τ * y ≤ 379.5 * B.lam1 := by rw [← div_le_iff₀ hl1]; linarith [hrhi, hb]
      linarith [h1, hl1]
  have hreqτ := abs_curv_rayChart_eq (FarCurvRay.frame_curve_contDiff hγ htI) hrayτ hy_in
  have efdτ : B.fD τ y = y * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y := by
    show slopeD (B.Ymax τ) (fun z => B.h (τ, z)) y = _
    unfold slopeD BSData.f; rfl
  have hcurv_rel : |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| =
      B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))| :=
    curv_frame_eq hγ htI hlτ
  have hx_le : |C.xi (γ (B.t1, u'))| ≤ C.L := hCxi_eq.symm ▸ hmc.hx1
  have hκt := abs_curv_on_arc hγ hlt_t1 hwinτ hmc.hJ (by rw [hCX]; norm_num)
    ⟨httτ, le_rfl⟩ hmc.hu hmc.hx1
  have hκ0 := abs_curv_on_arc hγ hlt_t1 hwinτ hmc.hJ (by rw [hCX]; norm_num)
    ⟨le_rfl, httτ⟩ hu' hx_le
  have hx' : C.xi (γ (B.t1, u')) / C.L = xM := by rw [hCxi_eq, hxM_def]
  rw [sub_self, zero_div, hx'] at hκ0
  rw [← hxM_def] at hκt
  set κt := dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM /
    (1 + dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM ^ 2) ^ ((3 : ℝ) / 2)
  set κ0 := dx C.X (graphFn γ C B.t1 um up) 2 0 xM /
    (1 + dx C.X (graphFn γ C B.t1 um up) 1 0 xM ^ 2) ^ ((3 : ℝ) / 2)
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
  have hdx0_le : |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| ≤ 0.08 := by
    rw [dx_zero hma hpb 1 xM]
    exact (hmc.hOD.slope xM hxMX).trans (by norm_num [coneFam])
  have hdev1 := (hmc.hdev _ hτM_def).1 xM hxM
  have hκ_diff : |κt - κ0| ≤ devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1) := by
    have hk0 : |dx C.X (graphFn γ C B.t1 um up) 2 0 xM| ≤ 0.03 := by
      rw [dx_zero hma hpb 2 xM]
      exact (hmc.hOD.curv xM hxMX).trans (by norm_num [coneFam])
    exact curv_ratio_sub_le (by norm_num) (by norm_num [devC]) (by norm_num) (by norm_num [devC])
      hdx0_le hdev1.1 hk0 hdev1.2
  have hcurv1_rel : B.lam1 * |curv (fun θ' => γ (B.t1, θ')) u'| =
      |curv ((B.P B.τ₁).curve γ) (B.ϑ (B.τ₁, y₁))| := by
    rw [hu'_eq, hPD.theta1 y₁ hy1_I]
    exact (curv_frame_eq hγ ht1 hl1).symm
  have hy1_in : y₁ ∈ Ioo yG0 700 :=
    ⟨by unfold yG0; linarith [hy1_W.1, hWlo'], by linarith [hy1_W.2, hWhi]⟩
  have hκ0_fD : |κ0| / 50 ≤ |B.fD B.τ₁ y₁| / y₁ := by
    have h1 : |κ0| / 50 = B.lam1 * |curv (fun θ' => γ (B.t1, θ')) u'| := by
      have hκ0_abs : |κ0| = C.L * |curv (fun θ' => γ (B.t1, θ')) u'| := by
        dsimp only [κ0]; rw [abs_div_rpow32]; exact hκ0
      rw [hκ0_abs, hCL]; ring
    have hreq1 := abs_curv_rayChart_eq (FarCurvRay.frame_curve_contDiff hγ ht1) hray1 hy1_in
    have hfeq1 : B.f B.τ₁ = derivWithin (fun z => B.h (B.τ₁, z)) (Icc yG0 700) := by
      funext z; show slopeOf (B.Ymax B.τ₁) _ z = _; rw [ymax_τ₁ hl1]; rfl
    have efd1 : B.fD B.τ₁ y₁ = y₁ * derivWithin (B.f B.τ₁) (Icc yG0 700) y₁ := by
      show slopeD (B.Ymax B.τ₁) (fun z => B.h (B.τ₁, z)) y₁ = _
      unfold slopeD BSData.f; rw [ymax_τ₁ hl1]
    have hy1p : 0 < y₁ := by unfold yG0 at hy1_in; linarith [hy1_in.1]
    rw [h1, hcurv1_rel, ← hreq1, ← hfeq1]
    calc |derivWithin (B.f B.τ₁) (Icc yG0 700) y₁| / (1 + B.f B.τ₁ y₁ ^ 2) ^ ((3 : ℝ) / 2)
        ≤ |derivWithin (B.f B.τ₁) (Icc yG0 700) y₁| :=
          div_le_self (abs_nonneg _) (one_le_rpow32 (B.f B.τ₁ y₁))
      _ = |B.fD B.τ₁ y₁| / y₁ := by
          rw [efd1, abs_mul, abs_of_pos hy1p, mul_div_cancel_left₀ _ hy1p.ne']
  have hlam_curv : B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))| =
      (B.lam τ / B.lam1) * (|κt| / 50) := by
    have : |κt| = 50 * B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))| := by
      have hκt_abs : |κt| = C.L * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))| := by
        dsimp only [κt]; rw [abs_div_rpow32]; exact hκt
      rw [hκt_abs, hCL]
    rw [this]; field_simp [hl1.ne']
  have hy0 : 0 < y := by unfold yG0 at hy_in; linarith [hy_in.1]
  have hQ_le : (1 + B.f τ y ^ 2) ^ ((3 : ℝ) / 2) ≤ p32 (sq1 b0) :=
    rpow32_sq1_le hf_le
  have hD_part : y * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))|) ≤
      (pExp * Uprof alpha1 W + S1H3 W) * (a / (a - 11351 / 100000)) +
        (b / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) := by
    have h1 : y * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))|) =
        (B.lam τ * y / B.lam1) * (|κt| / 50) := by
      rw [hlam_curv]; ring
    have hy1p : 0 < y₁ := by unfold yG0 at hy1_in; linarith [hy1_in.1]
    have hD10 : 0 ≤ pExp * Uprof alpha1 W + S1H3 W :=
      add_nonneg (mul_nonneg (by norm_num [pExp]) hU0) hS10
    rw [h1]
    exact cone_D_bound hrlo hrhi ha hy1_dist hy1p hD10 hfD1 hκ0_fD hκ_diff
  have hfd_abs : |B.fD τ y| = (1 + B.f τ y ^ 2) ^ ((3 : ℝ) / 2) *
      (y * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))|)) := by
    have hfeqτ : B.f τ = derivWithin (fun z => B.h (τ, z)) (Icc yG0 (B.Ymax τ)) := rfl
    have hQ0 : 0 < (1 + B.f τ y ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _
    have hdrv : |derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y| =
        (1 + B.f τ y ^ 2) ^ ((3 : ℝ) / 2) * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, y))|) := by
      rw [← hcurv_rel, ← hreqτ, ← hfeqτ]
      field_simp [hQ0.ne']
    rw [efdτ, abs_mul, abs_of_pos hy0, hdrv]
    ring
  rw [hfd_abs]
  exact mul_le_mul hQ_le hD_part (mul_nonneg hy0.le (mul_nonneg hlτ.le (abs_nonneg _)))
    (mul_nonneg (sq1_nonneg b0) (Real.sqrt_nonneg _))

/-- Pointwise cone cell bound (`|f|`, `|v|`, `|y f_y|`) over one continuous `(H3)` window `[W/(3/2), W]`. -/
theorem z3_point_cone {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    {τ y a b W b0 : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hrlo : a ≤ B.lam τ * y / B.lam1) (hrhi : B.lam τ * y / B.lam1 ≤ b)
    (ha : 253 ≤ a) (hb : b ≤ 379.5)
    (hWlo : b + 11351 / 100000 ≤ W) (hWhi : W ≤ 379.6875) (hWwin : W / (3 / 2) ≤ a - 11351 / 100000)
    (hb00 : 0 ≤ b0) (hb0 : tanAdd (Uprof alpha1 W + S0H3 W) devC.d1 ≤ b0)
    (hpi : Real.arctan (Uprof alpha1 W + S0H3 W) + devC.d1 < π / 2) :
    |B.f τ y| ≤ b0 ∧
    |B.v τ y| ≤ (1 + b0 ^ 2) * devC.d1 + S0H3 W + pExp * Uprof alpha1 W / W * (11351 / 100000) ∧
    |B.fD τ y| ≤ p32 (sq1 b0) *
      ((pExp * Uprof alpha1 W + S1H3 W) * (a / (a - 11351 / 100000)) +
        (b / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
  have hWlo' : 50 * (3 / 2) ≤ W := by linarith [ha, hrlo, hrhi, hWlo]
  have hW0 : 0 < W := by linarith [hWlo']
  have hS00 : 0 ≤ S0H3 W := Real.sqrt_nonneg _
  have hS10 : 0 ≤ S1H3 W := Real.sqrt_nonneg _
  have hU0 : 0 ≤ Uprof alpha1 W := by unfold Uprof cU alpha1; positivity
  have hF00 : 0 ≤ Uprof alpha1 W + S0H3 W := add_nonneg hU0 hS00
  have hF0_b0 : Uprof alpha1 W + S0H3 W ≤ b0 := by
    have e : Uprof alpha1 W + S0H3 W = tanAdd (Uprof alpha1 W + S0H3 W) 0 := by
      unfold tanAdd; rw [add_zero, Real.tan_arctan]
    have hmon := tanAdd_mono hF00 le_rfl le_rfl (by norm_num [devC]) hpi
    rw [← e] at hmon
    exact hmon.trans hb0
  rcases eq_or_lt_of_le httτ with he_t1 | hlt_t1
  · -- Base case `t = t₁`, hence `τ = τ₁` and `r / λ₁ = y`
    obtain rfl : τ = B.τ₁ := t_eq_t1_iff hFL hlam hτ he_t1.symm
    have hy1 : B.lam B.τ₁ * y / B.lam1 = y := by
      have e : B.lam B.τ₁ = B.lam1 := rfl; rw [e]; field_simp [hl1.ne']
    rw [hy1] at hrlo hrhi
    have hyW : y ∈ Icc (W / (3 / 2)) W := ⟨by linarith, by linarith⟩
    obtain ⟨hv0, _, hf, hfD⟩ := t1_H3_bounds hγ ht hid H hWlo' hWhi hyW
    have hp32_ge : 1 ≤ p32 (sq1 b0) := by
      have h1 : 1 ≤ sq1 b0 := by unfold sq1; nlinarith [sq_nonneg b0]
      unfold p32
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ sq1 b0 * √(sq1 b0) := mul_le_mul h1 (Real.one_le_sqrt.2 h1) zero_le_one (by positivity)
    have hratio : 1 ≤ a / (a - 11351 / 100000) := by
      rw [one_le_div (by linarith)]; linarith
    have hkdev0 : 0 ≤ (b / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) := by
      norm_num [devC]; nlinarith
    have hD10 : 0 ≤ pExp * Uprof alpha1 W + S1H3 W := by
      have hp : 0 ≤ pExp := by norm_num [pExp]
      exact add_nonneg (mul_nonneg hp hU0) hS10
    refine ⟨hf.trans hF0_b0, hv0.trans (by
      have h1 : 0 ≤ (1 + b0 ^ 2) * devC.d1 := by norm_num [devC]; positivity
      have h2 : 0 ≤ pExp * Uprof alpha1 W / W * (11351 / 100000) := by
        have hp : 0 ≤ pExp := by norm_num [pExp]
        positivity
      linarith), hfD.trans ?_⟩
    calc pExp * Uprof alpha1 W + S1H3 W
        ≤ (pExp * Uprof alpha1 W + S1H3 W) * (a / (a - 11351 / 100000)) :=
          le_mul_of_one_le_right hD10 hratio
      _ ≤ (pExp * Uprof alpha1 W + S1H3 W) * (a / (a - 11351 / 100000)) +
            (b / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) :=
          le_add_of_nonneg_right hkdev0
      _ ≤ p32 (sq1 b0) * _ := le_mul_of_one_le_left (add_nonneg (mul_nonneg hD10 (by linarith)) hkdev0) hp32_ge
  · -- Propagated case `t₁ < (B.P τ).t`
    obtain ⟨yc, C, um, up, ac, bc, u', y₁, hyc, hAM, hmc, hu', hCxi_eq, hu'_eq,
        hy1_dist, hy1_W, hy1_I⟩ :=
      cone_t1_match hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hy
        hrlo hrhi ha hb hWlo hWhi hWwin hlt_t1
    obtain ⟨hf_le, hv_le⟩ :=
      cone_slope_transfer hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hPD hτ hy
        hrlo hrhi ha hWlo hWlo' hWhi hb00 hb0 hpi hlt_t1 hyc hAM hmc hu' hCxi_eq hu'_eq
        hy1_dist hy1_W hy1_I
    have hfD_le :=
      cone_curv_transfer hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hPD hτ
        hrlo hrhi ha hb hWlo' hWhi hlt_t1 hmc hu' hCxi_eq hu'_eq
        hy1_dist hy1_W hy1_I hf_le
    exact ⟨hf_le, hv_le, hfD_le⟩

/-! ### Zone III box `LemmaU.zoneIIIBox_input` (`U5`) -/

/-- **Pointwise Zone-III box (`U5`)**: for `r ∈ [253λ₁, 379.5λ₁]`, `|f| ≤ 0.10032`, `|y f_y| ≤ 0.42016`,
`|v| ≤ 0.014306` (`LemmaU.zoneIIIBox_input B σ`) via a 2-piece continuous `(H3)` split at `331.5`. -/
theorem zoneIIIBox_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) :
    LemmaU.zoneIIIBox_input B σ := by
  intro τ hτ y hrlo hrhi
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hy : y ∈ Icc yG0 (B.Ymax τ) := by
    refine ⟨?_, ?_⟩
    · have h253 : B.lam τ * 253 ≤ B.lam τ * y := by
        calc B.lam τ * 253 ≤ 253 * B.lam1 := by
              rw [mul_comm (B.lam τ) 253]
              exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
          _ ≤ B.lam τ * y := by rw [show rChi = (253 : ℝ) from rfl] at hrlo; exact hrlo
      have : 253 ≤ y := le_of_mul_le_mul_left h253 hlτ
      unfold yG0; linarith
    · unfold BSData.Ymax
      rw [le_div_iff₀ hlτ]
      linarith
  have hrlo' : 253 ≤ B.lam τ * y / B.lam1 := by
    rw [le_div_iff₀ hl1]; simpa [rChi] using hrlo
  have hrhi' : B.lam τ * y / B.lam1 ≤ 379.5 := by
    rw [div_le_iff₀ hl1]; exact hrhi
  have hp0 : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  rcases le_or_gt (B.lam τ * y / B.lam1) 331.5 with hsplit | hsplit
  · -- Piece 1: `r/λ₁ ∈ [253, 331.5]`, `W = 332`, `b0 = 8881072 / 10^8`
    have hU : Uprof alpha1 ((332 : ℕ) / (1 : ℕ)) ≤ cU * alpha1 * (((332 : ℕ) / (1 : ℕ)) * ((11535064 : ℕ) / 10 ^ 7)) :=
      Uprof_cert_rat (a := 332) (b := 1) (m := 11535064) (k := 7) (by norm_num) (by norm_num) (by decide +kernel)
    have hU' : Uprof alpha1 332 ≤ cU * alpha1 * (332 * (11535064 / 10 ^ 7)) := by
      simpa using hU
    have hS0 : S0H3 332 ≤ 627581 / 100000000 := by
      unfold S0H3
      exact sob_H3_le (W := 332) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
        (r := 627581 / 100000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
        (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
    have hS1 : S1H3 332 ≤ 575313 / 25000000 := by
      unfold S1H3
      exact sob_H3_le (W := 332) (t0 := H3thr 1) (t1 := H3thr 2) (s := 1 / 100000)
        (r := 575313 / 25000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
        (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
    have hU0 : 0 ≤ Uprof alpha1 332 := by unfold Uprof cU alpha1; positivity
    have hF0 : Uprof alpha1 332 + S0H3 332 ≤ cU * alpha1 * (332 * (11535064 / 10 ^ 7)) + 627581 / 100000000 :=
      add_le_add hU' hS0
    have hF00 : 0 ≤ Uprof alpha1 332 + S0H3 332 := add_nonneg hU0 (Real.sqrt_nonneg _)
    set Fup := cU * alpha1 * (332 * ((11535064 : ℝ) / 10 ^ 7)) + 627581 / 100000000
    have hpi_up : Real.arctan Fup + devC.d1 < π / 2 :=
      arctan_add_lt_pi_div_two (by norm_num [Fup, cU, alpha1]) (by norm_num [devC]) (by norm_num [devC])
        (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])
    have hpi : Real.arctan (Uprof alpha1 332 + S0H3 332) + devC.d1 < π / 2 := by
      have : Real.arctan (Uprof alpha1 332 + S0H3 332) ≤ Real.arctan Fup := Real.arctan_strictMono.monotone hF0
      linarith
    have htan : tanAdd (Uprof alpha1 332 + S0H3 332) devC.d1 ≤ 8881072 / 100000000 := by
      have h1 := tanAdd_mono hF00 hF0 (by norm_num [devC]) le_rfl hpi_up
      have h2 := (tanAdd_sharp (s := Fup) (d := devC.d1) (by norm_num [Fup, cU, alpha1]) (by norm_num [devC])
        (by norm_num [devC]) (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])).2
      have h3 : (Fup + devC.d1 / (1 - devC.d1 ^ 2 / 2)) / (1 - Fup * (devC.d1 / (1 - devC.d1 ^ 2 / 2))) ≤
          8881072 / 100000000 := by norm_num [Fup, cU, alpha1, devC]
      exact h1.trans (h2.trans h3)
    obtain ⟨hf, hv, hfD⟩ := z3_point_cone hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hτ hy
      (a := 253) (b := 331.5) (W := 332) (b0 := 8881072 / 100000000)
      hrlo' hsplit le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) htan hpi
    have hp32 : p32 (sq1 (8881072 / 100000000)) ≤
        sq1 (8881072 / 100000000) * (100393593 / 100000000) := by
      refine p32_le (y := 100393593 / 100000000) (sq1_nonneg _) (by norm_num)
        (sqrt_le_q (by norm_num) (by norm_num [sq1]))
    have hf_ok : |B.f τ y| ≤ 0.10032 := hf.trans (by norm_num)
    have hv_ok : |B.v τ y| ≤ 0.014306 := by
      calc |B.v τ y| ≤ (1 + (8881072 / 100000000) ^ 2) * devC.d1 + S0H3 332 +
              pExp * Uprof alpha1 332 / 332 * (11351 / 100000) := hv
        _ ≤ (1 + (8881072 / 100000000) ^ 2) * devC.d1 + (627581 / 100000000) +
              pExp * (cU * alpha1 * (332 * (11535064 / 10 ^ 7))) / 332 * (11351 / 100000) := by
            gcongr
        _ ≤ 0.014306 := by norm_num [devC, pExp, cU, alpha1]
    have hfD_ok : |B.fD τ y| ≤ 0.42016 := by
      have hfac0 : 0 ≤ (pExp * Uprof alpha1 332 + S1H3 332) * ((253 : ℝ) / (253 - 11351 / 100000)) +
          (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) := by
        have hd0 : 0 ≤ devC.d1 := by norm_num [devC]
        have hd2 : 0 ≤ devC.d2 := by norm_num [devC]
        have hS10 : 0 ≤ S1H3 332 := Real.sqrt_nonneg _
        positivity
      calc |B.fD τ y| ≤ p32 (sq1 (8881072 / 100000000)) *
              ((pExp * Uprof alpha1 332 + S1H3 332) * ((253 : ℝ) / (253 - 11351 / 100000)) +
                (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := hfD
        _ ≤ (sq1 (8881072 / 100000000) * (100393593 / 100000000)) *
              ((pExp * (cU * alpha1 * (332 * (11535064 / 10 ^ 7))) + 575313 / 25000000) *
                ((253 : ℝ) / (253 - 11351 / 100000)) +
                (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := by
            refine mul_le_mul hp32 ?_ hfac0 (by norm_num [sq1])
            gcongr
        _ ≤ 0.42016 := by norm_num [sq1, pExp, cU, alpha1, devC]
    exact ⟨hf_ok, hfD_ok, hv_ok⟩
  · -- Piece 2: `r/λ₁ ∈ [331.5, 379.5]`, `W = 6075 / 16`, `b0 = 10031834 / 10^8`
    have hU : Uprof alpha1 ((6075 : ℕ) / 16) ≤ cU * alpha1 * (((6075 : ℕ) / 16) * ((11573212 : ℕ) / 10 ^ 7)) :=
      Uprof_cert_rat (a := 6075) (b := 16) (m := 11573212) (k := 7) (by norm_num) (by norm_num) (by decide +kernel)
    have hU' : Uprof alpha1 (6075 / 16) ≤ cU * alpha1 * ((6075 / 16) * (11573212 / 10 ^ 7)) := by
      simpa using hU
    have hS0 : S0H3 (6075 / 16) ≤ 671141 / 100000000 := by
      unfold S0H3
      exact sob_H3_le (W := 6075 / 16) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
        (r := 671141 / 100000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
        (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
    have hS1 : S1H3 (6075 / 16) ≤ 2460981 / 100000000 := by
      unfold S1H3
      exact sob_H3_le (W := 6075 / 16) (t0 := H3thr 1) (t1 := H3thr 2) (s := 1 / 100000)
        (r := 2460981 / 100000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
        (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
    have hU0 : 0 ≤ Uprof alpha1 (6075 / 16) := by unfold Uprof cU alpha1; positivity
    have hF0 : Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16) ≤
        cU * alpha1 * ((6075 / 16) * (11573212 / 10 ^ 7)) + 671141 / 100000000 :=
      add_le_add hU' hS0
    have hF00 : 0 ≤ Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16) := add_nonneg hU0 (Real.sqrt_nonneg _)
    set Fup := cU * alpha1 * ((6075 / 16 : ℝ) * (11573212 / 10 ^ 7)) + 671141 / 100000000
    have hpi_up : Real.arctan Fup + devC.d1 < π / 2 :=
      arctan_add_lt_pi_div_two (by norm_num [Fup, cU, alpha1]) (by norm_num [devC]) (by norm_num [devC])
        (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])
    have hpi : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) + devC.d1 < π / 2 := by
      have : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) ≤ Real.arctan Fup :=
        Real.arctan_strictMono.monotone hF0
      linarith
    have htan : tanAdd (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) devC.d1 ≤ 10031834 / 100000000 := by
      have h1 := tanAdd_mono hF00 hF0 (by norm_num [devC]) le_rfl hpi_up
      have h2 := (tanAdd_sharp (s := Fup) (d := devC.d1) (by norm_num [Fup, cU, alpha1]) (by norm_num [devC])
        (by norm_num [devC]) (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])).2
      have h3 : (Fup + devC.d1 / (1 - devC.d1 ^ 2 / 2)) / (1 - Fup * (devC.d1 / (1 - devC.d1 ^ 2 / 2))) ≤
          10031834 / 100000000 := by norm_num [Fup, cU, alpha1, devC]
      exact h1.trans (h2.trans h3)
    obtain ⟨hf, hv, hfD⟩ := z3_point_cone hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hτ hy
      (a := 331.5) (b := 379.5) (W := 6075 / 16) (b0 := 10031834 / 100000000)
      hsplit.le hrhi' (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) htan hpi
    have hp32 : p32 (sq1 (10031834 / 100000000)) ≤
        sq1 (10031834 / 100000000) * (100501929 / 100000000) := by
      refine p32_le (y := 100501929 / 100000000) (sq1_nonneg _) (by norm_num)
        (sqrt_le_q (by norm_num) (by norm_num [sq1]))
    have hf_ok : |B.f τ y| ≤ 0.10032 := hf.trans (by norm_num)
    have hv_ok : |B.v τ y| ≤ 0.014306 := by
      calc |B.v τ y| ≤ (1 + (10031834 / 100000000) ^ 2) * devC.d1 + S0H3 (6075 / 16) +
              pExp * Uprof alpha1 (6075 / 16) / (6075 / 16) * (11351 / 100000) := hv
        _ ≤ (1 + (10031834 / 100000000) ^ 2) * devC.d1 + (671141 / 100000000) +
              pExp * (cU * alpha1 * ((6075 / 16) * (11573212 / 10 ^ 7))) / (6075 / 16) * (11351 / 100000) := by
            gcongr
        _ ≤ 0.014306 := by norm_num [devC, pExp, cU, alpha1]
    have hfD_ok : |B.fD τ y| ≤ 0.42016 := by
      have hfac0 : 0 ≤ (pExp * Uprof alpha1 (6075 / 16) + S1H3 (6075 / 16)) * (331.5 / (331.5 - 11351 / 100000)) +
          (379.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) := by
        have hd0 : 0 ≤ devC.d1 := by norm_num [devC]
        have hd2 : 0 ≤ devC.d2 := by norm_num [devC]
        have hS10 : 0 ≤ S1H3 (6075 / 16) := Real.sqrt_nonneg _
        positivity
      calc |B.fD τ y| ≤ p32 (sq1 (10031834 / 100000000)) *
              ((pExp * Uprof alpha1 (6075 / 16) + S1H3 (6075 / 16)) * (331.5 / (331.5 - 11351 / 100000)) +
                (379.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := hfD
        _ ≤ (sq1 (10031834 / 100000000) * (100501929 / 100000000)) *
              ((pExp * (cU * alpha1 * ((6075 / 16) * (11573212 / 10 ^ 7))) + 2460981 / 100000000) *
                (331.5 / (331.5 - 11351 / 100000)) +
                (379.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := by
            refine mul_le_mul hp32 ?_ hfac0 (by norm_num [sq1])
            gcongr
        _ ≤ 0.42016 := by norm_num [sq1, pExp, cU, alpha1, devC]
    exact ⟨hf_ok, hfD_ok, hv_ok⟩

/-! ### Zone III outer box `Z3D.boxOutIII_input` (`U5`) -/

/-- **Outer Zone-III box (`U5`)**: on `y ∈ [350, 700]` with `λ(τ) y ≥ 253 λ₁`, `|f| ≤ 2/5` and `|y f_y| ≤ 9/10`
(`Z3D.boxOutIII_input B σ`). -/
theorem boxOutIII_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) :
    boxOutIII_input B σ := by
  intro τ hτ y hy hrlo
  by_cases hcone : B.lam τ * y ≤ 379.5 * B.lam1
  · obtain ⟨hf, hfD, -⟩ := zoneIIIBox_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax τ hτ y hrlo hcone
    exact ⟨hf.trans (by norm_num), hfD.trans (by norm_num)⟩
  · push Not at hcone
    have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
    have hlτ : 0 < B.lam τ := hlam τ hτ
    have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
    have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
    obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
    have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
    have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
    have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
    have htI : (B.P τ).t ∈ I := hwinσ (htm τ hτ)
    have h700Y : 700 ≤ B.Ymax τ := by
      unfold BSData.Ymax; rw [le_div_iff₀ hlτ]; exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
    have hyI : y ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hy.1], hy.2.trans h700Y⟩
    have hr_lo : 379.5 ≤ B.lam τ * y / B.lam1 := by rw [le_div_iff₀ hl1]; linarith
    have hr_hi : B.lam τ * y / B.lam1 ≤ 700 := by
      rw [div_le_iff₀ hl1]
      calc B.lam τ * y ≤ B.lam1 * y := mul_le_mul_of_nonneg_right hlτ_le (by linarith [hy.1])
        _ ≤ B.lam1 * 700 := mul_le_mul_of_nonneg_left hy.2 hl1.le
        _ = 700 * B.lam1 := by ring
    have hp32_25 : p32 (sq1 (2 / 5 : ℝ)) ≤ (116 / 100) * (10771 / 10000) := by
      refine (p32_le (y := 10771 / 10000) (sq1_nonneg _) (by norm_num)
        (sqrt_le_q (by norm_num) (by norm_num [sq1]))).trans ?_
      norm_num [sq1]
    rcases eq_or_lt_of_le httτ with he_t1 | hlt_t1
    · -- Base case `t = t₁` (`τ = τ₁`)
      obtain rfl : τ = B.τ₁ := t_eq_t1_iff hFL hlam hτ he_t1.symm
      have hy1 : B.lam B.τ₁ * y / B.lam1 = y := by
        have e : B.lam B.τ₁ = B.lam1 := rfl; rw [e]; field_simp [hl1.ne']
      rw [hy1] at hr_lo hr_hi
      have hy_far : y ∈ Icc (379.5 : ℝ) 700 := ⟨hr_lo, hr_hi⟩
      have hang := t1_far_angle_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hy_far
      have hF0 := F0_3796875_le
      have hF00 : 0 ≤ Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16) := by
        unfold Uprof cU alpha1 S0H3; positivity
      have ha_le : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) ≤ 927676 / 10000000 := by
        have h1 := arctan_lip (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) 0
        rw [Real.arctan_zero, sub_zero, sub_zero, abs_of_nonneg hF00,
          abs_of_nonneg (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hF00)] at h1
        exact h1.trans hF0
      have hs54 : √(5 / 4 : ℝ) ≤ 1118034 / 1000000 := sqrt_le_q (by norm_num) (by norm_num)
      have hang22 : |Real.arctan (B.f B.τ₁ y)| ≤ 22 / 100 := by
        calc |Real.arctan (B.f B.τ₁ y)| ≤ 927676 / 10000000 + (0.04 / 113) * (1118034 / 1000000) * (700 - 379.5) := by
              have : (0.04 / 113) * √(5 / 4) * (y - 379.5) ≤ (0.04 / 113) * (1118034 / 1000000) * (700 - 379.5) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hs54 (by norm_num)) (by linarith [hy_far.2])
                  (by linarith [hy_far.1]) (by positivity)
              linarith
          _ ≤ 22 / 100 := by norm_num
      have hf_le : |B.f B.τ₁ y| ≤ 2 / 5 := by
        refine (abs_le_tan (by linarith [Real.two_le_pi]) hang22).trans ?_
        have htan := (tanAdd_sharp (s := 0) (d := 22 / 100) le_rfl (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).2
        have hteq : Real.tan (22 / 100) = tanAdd 0 (22 / 100) := by
          unfold tanAdd; rw [Real.arctan_zero, zero_add]
        rw [hteq]
        exact htan.trans (by norm_num)
      have hfD_le : |B.fD B.τ₁ y| ≤ 9 / 10 := by
        have hfD1 := t1_far_fD_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hy_far
        have hp_mono : p32 (sq1 (B.f B.τ₁ y)) ≤ p32 (sq1 (2 / 5 : ℝ)) := by
          have hs_sq : sq1 (B.f B.τ₁ y) ≤ sq1 (2 / 5 : ℝ) := by
            unfold sq1
            have : B.f B.τ₁ y ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
            linarith
          unfold p32; exact mul_le_mul hs_sq (Real.sqrt_le_sqrt hs_sq) (Real.sqrt_nonneg _) (sq1_nonneg _)
        calc |B.fD B.τ₁ y| ≤ (0.04 / 113) * p32 (sq1 (B.f B.τ₁ y)) * y := hfD1
          _ ≤ (0.04 / 113) * ((116 / 100) * (10771 / 10000)) * 700 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hp_mono.trans hp32_25) (by norm_num))
                hy.2 (by linarith [hy.1]) (by positivity)
          _ ≤ 9 / 10 := by norm_num
      exact ⟨hf_le, hfD_le⟩
    · -- Propagated case `t₁ < (B.P τ).t`: reuse helper at any `(z, hz)` with `z ∈ [350, 700]` and `r(z)/λ₁ ∈ [379.5, 700]`
      have hpoint_far : ∀ z ∈ Icc (350 : ℝ) 700, 379.5 ≤ B.lam τ * z / B.lam1 →
          |B.f τ z| ≤ 2 / 5 ∧ (z < B.Ymax τ → |B.fD τ z| ≤ 9 / 10) := by
        intro z hz hz_lo
        have hzI : z ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1], hz.2.trans h700Y⟩
        have hz_hi : B.lam τ * z / B.lam1 ≤ 700 := by
          rw [div_le_iff₀ hl1]
          calc B.lam τ * z ≤ B.lam1 * z := mul_le_mul_of_nonneg_right hlτ_le (by linarith [hz.1])
            _ ≤ B.lam1 * 700 := mul_le_mul_of_nonneg_left hz.2 hl1.le
            _ = 700 * B.lam1 := by ring
        set yc : ℝ := if B.lam τ * z / B.lam1 ≤ 600.5 then 490 else 650.25 with hyc_def
        have hyc : yc ∈ Icc yG0 700 := by
          by_cases h600 : B.lam τ * z / B.lam1 ≤ 600.5 <;> simp [yc, h600, yG0] <;> norm_num
        have hcov : MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, z)) := by
          by_cases h600 : B.lam τ * z / B.lam1 ≤ 600.5
          · rw [hyc_def, if_pos h600]
            exact cov_far490 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hzI hz_lo h600
          · rw [hyc_def, if_neg h600]
            exact cov_far65025 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hτ hzI
              (le_of_not_ge h600) hz_hi
        obtain ⟨C, um, up, ac, bc, hmc⟩ := hcov
        have hCL : C.L = 113 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [farFam]
        have hCX : C.X = 2 := by rw [hmc.hC.2.2.2]; norm_num [farFam]
        have hCLp : 0 < C.L := C.L_pos
        have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
          ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
        set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, z))) / C.L with hxM_def
        have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
          rw [hxM_def]
          exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
                 by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
        have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
        obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
        obtain ⟨hq0, hq⟩ := hax_fn yc hyc hmc.hC
        set Ed := dCyl S B s hs
        have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
        have hq0' : 0 < (C.e * conj Ed.e).re := hq0
        have hq' : |(C.e * conj Ed.e).im| ≤ |B.f B.τ₁ yc| * (C.e * conj Ed.e).re := hq
        have hrayτ := (hBS τ hτ).1.2.1.ray
        have hYτ : yG0 < B.Ymax τ := by unfold yG0; linarith
        have hu_pos : 0 < (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e).re := by
          rw [← Gauge.pθ_xiOf hγ htI _]; exact hmc.hJ.pos _ ⟨httτ, le_rfl⟩ _ hmc.hu
        have hsl_τ : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
            tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) := by
          have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨httτ, le_rfl⟩ hmc.hu
          rwa [← hxM_def] at this
        obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
        have hdev := (hmc.hdev _ hτM_def).1 xM hxM
        have hdxτ_le : |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤ 0.0843727 := by
          have h0 : |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| ≤ 0.08 := by
            rw [dx_zero hma hpb 1 xM]; exact (hmc.hOD.slope xM hxMX).trans (by norm_num [farFam])
          have e : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
              dx C.X (graphFn γ C B.t1 um up) 1 0 xM +
                (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                  dx C.X (graphFn γ C B.t1 um up) 1 0 xM) := by ring
          calc |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM|
              = |dx C.X (graphFn γ C B.t1 um up) 1 0 xM +
                    (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                      dx C.X (graphFn γ C B.t1 um up) 1 0 xM)| := congrArg abs e
            _ ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| +
                  |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                    dx C.X (graphFn γ C B.t1 um up) 1 0 xM| := abs_add_le _ _
            _ ≤ 0.08 + devF.d1 := add_le_add h0 hdev.1
            _ = 0.0843727 := by norm_num [devF]
        have hAM : |B.f B.τ₁ yc| ≤ AX700 := by
          by_cases h600 : B.lam τ * z / B.lam1 ≤ 600.5
          · rw [hyc_def, if_pos h600]; exact (axis_490_le hax).trans (by norm_num [AX490, AX700])
          · rw [hyc_def, if_neg h600]; exact axis_65025_le hax
        have hq_tq : |tq (C.e * conj Ed.e)| ≤ AX700 := by
          unfold tq
          rw [abs_div, abs_of_pos hq0', div_le_iff₀ hq0']
          exact hq'.trans (mul_le_mul_of_nonneg_right hAM hq0'.le)
        have hprod_lt : tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e) < 1 := by
          have : |tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e)| ≤ 0.0843727 * AX700 := by
            rw [abs_mul]; exact mul_le_mul (hsl_τ ▸ hdxτ_le) hq_tq (abs_nonneg _) (by norm_num)
          linarith [le_abs_self (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e)),
            show (0.0843727 : ℝ) * AX700 < 1 by norm_num [AX700]]
        have e_mul : pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj Ed.e =
            (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * (C.e * conj Ed.e) := by
          calc pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj Ed.e =
                pθ γ ((B.P τ).t, B.ϑ (τ, z)) * (conj C.e * C.e) * conj Ed.e := by
                  rw [conj_mul_self_unit C, mul_one]
            _ = _ := by ring
        have hang := (ang_mul hu_pos hq0' hprod_lt).2
        rw [← e_mul, hEe, ray_tq_eq hγ htI hlτ hYτ hrayτ hzI hs] at hang
        have ha1 : |Real.arctan (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e))| ≤ 0.0843727 := by
          have h1 := arctan_lip (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e)) 0
          rw [Real.arctan_zero, sub_zero, sub_zero] at h1
          exact h1.trans (hsl_τ ▸ hdxτ_le)
        have ha2 : |Real.arctan (tq (C.e * conj Ed.e))| ≤ Real.arctan AX700 := by
          rw [abs_arctan]; exact Real.arctan_strictMono.monotone hq_tq
        have hang_le : |Real.arctan (B.f τ z)| ≤ Real.arctan AX700 + 0.0843727 := by
          rw [hang, ← hEe, add_comm]
          exact (abs_add_le _ _).trans (add_le_add ha2 ha1)
        have hpi_f : Real.arctan AX700 + 0.0843727 < π / 2 :=
          arctan_add_lt_pi_div_two (by norm_num [AX700]) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [AX700])
        have hf_z : |B.f τ z| ≤ 2 / 5 := by
          refine (abs_le_tan hpi_f hang_le).trans ?_
          have h1 := (tanAdd_sharp (s := AX700) (d := 0.0843727) (by norm_num [AX700]) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [AX700])).2
          exact h1.trans (by norm_num [AX700])
        refine ⟨hf_z, fun hz_lt => ?_⟩
        have hz_in : z ∈ Ioo yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1], hz_lt⟩
        have hreq := abs_curv_rayChart_eq (FarCurvRay.frame_curve_contDiff hγ htI) hrayτ hz_in
        have efd : B.fD τ z = z * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z := by
          show slopeD (B.Ymax τ) (fun w => B.h (τ, w)) z = _; unfold slopeD BSData.f; rfl
        have hcurv_rel : |curv ((B.P τ).curve γ) (B.ϑ (τ, z))| =
            B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| :=
          curv_frame_eq hγ htI hlτ
        have hκ := abs_curv_on_arc hγ hlt_t1 hwinτ hmc.hJ (by rw [hCX]; norm_num)
          ⟨httτ, le_rfl⟩ hmc.hu hmc.hx1
        rw [← hxM_def] at hκ
        have hdx2_le : |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤ 0.078095 := by
          have h0 : |dx C.X (graphFn γ C B.t1 um up) 2 0 xM| ≤ 0.04 := by
            rw [dx_zero hma hpb 2 xM]; exact (hmc.hOD.curv xM hxMX).trans (by norm_num [farFam])
          have e : dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
              dx C.X (graphFn γ C B.t1 um up) 2 0 xM +
                (dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                  dx C.X (graphFn γ C B.t1 um up) 2 0 xM) := by ring
          calc |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM|
              = |dx C.X (graphFn γ C B.t1 um up) 2 0 xM +
                    (dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                      dx C.X (graphFn γ C B.t1 um up) 2 0 xM)| := congrArg abs e
            _ ≤ |dx C.X (graphFn γ C B.t1 um up) 2 0 xM| +
                  |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                    dx C.X (graphFn γ C B.t1 um up) 2 0 xM| := abs_add_le _ _
            _ ≤ 0.04 + devF.d2 := add_le_add h0 hdev.2
            _ = 0.078095 := by norm_num [devF]
        have hcurv_arc : B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| ≤ 0.078095 / 113 := by
          have h1 : |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM| /
              (1 + dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM ^ 2) ^ ((3 : ℝ) / 2) ≤
              0.078095 :=
            (div_le_self (abs_nonneg _) (one_le_rpow32 _)).trans hdx2_le
          rw [hκ, hCL] at h1
          calc B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|
              = (113 * B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) / 113 := by ring
            _ ≤ 0.078095 / 113 := div_le_div_of_nonneg_right h1 (by norm_num)
        have hQ_le : (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) ≤ p32 (sq1 (2 / 5 : ℝ)) :=
          rpow32_sq1_le hf_z
        have hfeqτ : B.f τ = derivWithin (fun w => B.h (τ, w)) (Icc yG0 (B.Ymax τ)) := rfl
        have hQ0 : 0 < (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
        have hz0 : 0 < z := by linarith [hz.1]
        have hdrv : |derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z| =
            (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) := by
          rw [← hcurv_rel, ← hreq, ← hfeqτ]; field_simp [hQ0.ne']
        have h1 : B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| ≤
            B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| :=
          mul_le_mul_of_nonneg_right hlτ_le (abs_nonneg _)
        have hr_z : z * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) ≤ 700 * (0.078095 / 113) :=
          mul_le_mul hz.2 (h1.trans hcurv_arc) (by positivity) (by norm_num)
        rw [efd, abs_mul, abs_of_pos hz0, hdrv]
        calc z * ((1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|))
            = (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (z * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|)) := by ring
          _ ≤ ((116 / 100) * (10771 / 10000)) * (700 * (0.078095 / 113)) :=
              mul_le_mul (hQ_le.trans hp32_25) hr_z (mul_nonneg hz0.le (mul_nonneg hlτ.le (abs_nonneg _))) (by norm_num)
          _ ≤ 9 / 10 := by norm_num
      have hmain := hpoint_far y hy hr_lo
      refine ⟨hmain.1, ?_⟩
      rcases lt_or_eq_of_le hyI.2 with hy_lt | hy_eq
      · exact hmain.2 hy_lt
      · -- At endpoint `y = B.Ymax τ`, extend from `Ico (379.5 * B.lam1 / B.lam τ) 700` by continuity
        have hY700 : B.Ymax τ = 700 := le_antisymm (hy_eq ▸ hy.2) h700Y
        have hrayτ := (hBS τ hτ).1.2.1.ray
        have hbig : yG0 < B.Ymax τ := by unfold yG0; linarith
        have hf_cd : ContDiffOn ℝ 1 (B.f τ) (Icc yG0 (B.Ymax τ)) :=
          rayChart_f_contDiffOn (FarCurvRay.frame_curve_contDiff hγ htI) hbig hrayτ
        have hU : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hbig
        have hcd2 : ContinuousOn (derivWithin (B.f τ) (Icc yG0 (B.Ymax τ))) (Icc yG0 (B.Ymax τ)) :=
          hf_cd.continuousOn_derivWithin hU le_rfl
        have hfd_c : ContinuousOn (fun z => |B.fD τ z|) (Icc yG0 (B.Ymax τ)) := by
          have e : (fun z => |B.fD τ z|) = fun z => |z * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z| := rfl
          rw [e]; exact (continuousOn_id.mul hcd2).abs
        have ha_lt : max (350 : ℝ) (379.5 * B.lam1 / B.lam τ) < 700 := by
          rw [max_lt_iff]
          refine ⟨by norm_num, ?_⟩
          have h1 : B.lam1 = B.lam τ := by
            have e : 700 * B.lam1 / B.lam τ = 700 := hY700
            rw [div_eq_iff hlτ.ne'] at e; linarith
          rw [h1, mul_div_cancel_right₀ _ hlτ.ne']; norm_num
        have h700_mem : (700 : ℝ) ∈ Icc yG0 (B.Ymax τ) := by rw [hY700]; exact ⟨by unfold yG0; norm_num, le_rfl⟩
        have htend : Filter.Tendsto (fun z => |B.fD τ z|)
            (𝓝[Ico (max 350 (379.5 * B.lam1 / B.lam τ)) 700] 700) (𝓝 |B.fD τ 700|) :=
          (hfd_c 700 h700_mem).tendsto.mono_left (nhdsWithin_mono 700 fun z hz =>
            ⟨by unfold yG0; linarith [(le_max_left _ _).trans hz.1], by rw [hY700]; exact hz.2.le⟩)
        have : (𝓝[Ico (max (350 : ℝ) (379.5 * B.lam1 / B.lam τ)) 700] 700).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ha_lt]; infer_instance
        have hle700 : |B.fD τ 700| ≤ 9 / 10 := by
          refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun z hz => ?_)
          have hzI : z ∈ Icc (350 : ℝ) 700 := ⟨(le_max_left _ _).trans hz.1, hz.2.le⟩
          have hz_lo : 379.5 ≤ B.lam τ * z / B.lam1 := by
            have h1 : 379.5 * B.lam1 / B.lam τ ≤ z := (le_max_right _ _).trans hz.1
            rw [div_le_iff₀ hlτ] at h1
            rw [le_div_iff₀ hl1]; linarith
          exact (hpoint_far z hzI hz_lo).2 (by rw [hY700]; exact hz.2)
        rwa [hy_eq, hY700]

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.z3_point_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms z3_point_cone

/-- info: 'CWFlow.Hairclip.Glue.Z3D.zoneIIIBox_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zoneIIIBox_of_bs

/-- info: 'CWFlow.Hairclip.Glue.Z3D.boxOutIII_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxOutIII_of_bs

end CWFlow.Hairclip.Glue.Z3D

