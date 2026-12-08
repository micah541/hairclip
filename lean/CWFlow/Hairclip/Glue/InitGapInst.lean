import CWFlow.Hairclip.Glue.ChartReg
import CWFlow.Hairclip.SA.Hyp

/-!
# `init_gap` at `τ₁`: the far-field indices from the hand-off

`GAPS.md`, G1 field `init_gap` (`Glue/BootstrapInst.lean :: init_gap_statement`). By `scalar_iff`, `init_gap` is
`∀ i : BSIdx, bsQ S Ds B i B.τ₁ ≤ bsC K i`, i.e. (non-strict) `≤` at `τ₁` for the 7 indices:

| index | quantity at `τ₁` | status here |
|---|---|---|
| `.b1c` | B1(c) box of `w(τ₁)` (tip chart) | OPEN except the `α`-parts (`b1c_alpha_τ₁_of_handOff`, G6b) |
| `.f2` | `|a(τ₁)|, |b(τ₁)| ≤ 10⁻⁶` | OPEN (modulation lemma at the hand-off state) |
| `.b2core` | B2′ `s0, s1, f0, f1` | `s0, f0, f1` PROVED (`memB2_core_far_τ₁`); `s1` (`sup y|w″|`) OPEN |
| `.b2E j` (×3) | `E^A_j(τ₁) ≤ 2Ê^A_j` | PROVED modulo the (K6) numbers `hK6` |
| `.b3bc` | B3U(b,c) | PROVED (`memB3Ubc_τ₁_of_handOff`), no numeric premise |

## Premises and their provenance
* `HandOffId B P₁ u θ h ϑ θend` (G6b; holds for `bsOfHandOff`/`bsCanon` by `handOffId_bsCanon`), `HandOffWith …`
  (the Cert4-side hand-off at the single time `t₁`), `IsCDF I γ` and `P₁.t ∈ I` (flow side, G6a `flowIend_of_maxCDF`).
* `hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j`: fixed numbers (the (H2)/(H2f) thresholds against the certified
  `Ê^A`; `bootstrap_v44.tex:39`, `numbers_A_v44.tex`; with `Ê^A = (1.2004·10⁻⁶, 1.0442·10⁻⁴, 0.056789)` it reads
  `1.01·10⁻⁶ ≤ 2.4008·10⁻⁶`, `6·10⁻⁶ ≤ 2.0884·10⁻⁴`, `1.01·10⁻³ ≤ 0.113578`). No verifier under `certificates/`.
* `hDP : SA.DProfFacts Ds`: the `d` tables, a statement about the fixed slow-manifold data `Ds` only (certificate
  `s1spec/step4/p2/out_v33/b0_dprof.json`, constants `dC0…` of `SA/Consts.lean` with `@cert` pins); used for `s0`
  through `sup_{[28,60]} |d| ≤ dC0 = 4.22·10⁻⁵`.

## Method
1D Sobolev (`Toolkit2.abs_le_of_energy`) applied to `s ↦ v(e^s)`, `v = f(τ₁) − U(α₁, ·)`, at levels `j = 0` on
`[ln 14, ln 60]` ((H2) only, weight `28/y ≥ 28/60`: `sup |v| ≤ 10⁻³`, needed for `s0 ≤ 0.0153`) and `j = 1` on
`[ln 14, ln 700]` ((H2)+(H2f): `sup |∂_s v| ≤ 0.07`), plus `y f_y = ∂_s v + p U` and `|U(α, y)| ≤ 2 c_U α₁ y`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### Generic 1D facts -/

/-- On the open interior, the derivative of the `j`-th derivative within `[A, B]` is the `(j+1)`-th. -/
theorem hasDerivAt_iterWithin {g : ℝ → ℝ} {A B : ℝ} (hAB : A < B) (hg : ContDiffOn ℝ ∞ g (Icc A B))
    (j : ℕ) {z : ℝ} (hz : z ∈ Ioo A B) :
    HasDerivAt (iteratedDerivWithin j g (Icc A B)) (iteratedDerivWithin (j + 1) g (Icc A B) z) z := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin j g (Icc A B)) (Icc A B) :=
    hg.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
      (uniqueDiffOn_Icc hAB)
  have hda : DifferentiableAt ℝ (iteratedDerivWithin j g (Icc A B)) z :=
    (hd z (Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  exact hda.hasDerivAt

/-- Sobolev sup bound for the `j`-th derivative within `[A, B]` on a sub-interval `[a, b]`. -/
theorem sup_iterWithin_le {g : ℝ → ℝ} {A B a b E0 E1 : ℝ} (hAB : A < B) (hg : ContDiffOn ℝ ∞ g (Icc A B))
    (ha : A ≤ a) (hab : a < b) (hb : b ≤ B) (j : ℕ)
    (h0 : (∫ s in a..b, iteratedDerivWithin j g (Icc A B) s ^ 2) ≤ E0)
    (h1 : (∫ s in a..b, iteratedDerivWithin (j + 1) g (Icc A B) s ^ 2) ≤ E1) :
    ∀ s ∈ Icc a b, |iteratedDerivWithin j g (Icc A B) s| ≤ √(E0 / (b - a) + 2 * √(E0 * E1)) := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha hb
  exact Toolkit2.abs_le_of_energy hab
    ((hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hAB)).mono hsub)
    ((hg.continuousOn_iteratedDerivWithin (m := j + 1) (by exact_mod_cast le_top)
      (uniqueDiffOn_Icc hAB)).mono hsub)
    (fun z hz => hasDerivAt_iterWithin hAB hg j ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩) h0 h1

/-- Unweighted energy on a sub-shell `[ln y₀, ln y₁] ⊆ [ln 14, ln 700]` `≤ (y₁/28) ×` the shell energy. -/
theorem unweighted_le_shell_sub {v : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    {y0 y1 : ℝ} (h14 : 14 ≤ y0) (h01 : y0 < y1) (h7 : y1 ≤ 700) (j : ℕ) :
    ∫ s in Real.log y0..Real.log y1,
        iteratedDerivWithin j (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s ^ 2
      ≤ y1 / 28 * shellE v j y0 y1 := by
  have hy0 : 0 < y0 := by linarith
  have hab : Real.log y0 < Real.log y1 := Real.log_lt_log hy0 h01
  have hA : Real.log 14 ≤ Real.log y0 := Real.log_le_log (by norm_num) h14
  have hB : Real.log y1 ≤ Real.log 700 := Real.log_le_log (by linarith) h7
  have hsub : Icc (Real.log y0) (Real.log y1) ⊆ Icc (Real.log 14) (Real.log 700) := Icc_subset_Icc hA hB
  have hAB : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hint := shell_integrable hab (hg.mono hsub) j
  have hc : ContinuousOn (fun s => iteratedDerivWithin j (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) (uIcc (Real.log y0) (Real.log y1)) := by
    rw [uIcc_of_le hab.le]
    exact ((hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top)
      (uniqueDiffOn_Icc hAB)).mono hsub).pow 2
  unfold shellE
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le hc.intervalIntegrable (hint.const_mul _)
    fun s hs => ?_
  have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨lt_of_le_of_lt hA hs.1, lt_of_lt_of_le hs.2 hB⟩
  rw [iteratedDerivWithin_Icc_eq j hs']
  have hs7 : Real.exp s ≤ y1 := by
    have := Real.exp_le_exp.2 hs.2.le; rwa [Real.exp_log (by linarith)] at this
  have hq : 1 ≤ y1 / Real.exp s := by rw [le_div_iff₀ (Real.exp_pos s)]; linarith
  have hX : 0 ≤ iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := sq_nonneg _
  have e : y1 / 28 * (28 / Real.exp s * sDer j v s ^ 2) =
      y1 / Real.exp s * iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := by
    simp only [sDer]; ring
  rw [e]; nlinarith

/-- `|U(α, y)| ≤ 2 c_U α₁ y` for `|α| ≤ α₁`, `0 < y ≤ 700` (`y^{p−1} ≤ 700^{0.0246} ≤ 2`). -/
theorem abs_Uprof_le_lin {α y : ℝ} (hα : |α| ≤ alpha1) (hy0 : 0 < y) (hy : y ≤ 700) :
    |Uprof α y| ≤ 2 * cU * alpha1 * y := by
  have hp : y ^ pExp ≤ y * 2 := by
    have e : y ^ pExp = y * y ^ (123 / 5000 : ℝ) := by
      rw [show pExp = 1 + 123 / 5000 by norm_num [pExp], Real.rpow_add hy0, Real.rpow_one]
    have h1 : y ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ (123 / 5000 : ℝ) :=
      Real.rpow_le_rpow hy0.le hy (by norm_num)
    have h3 : (700 : ℝ) ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h4
    have h5 : y ^ (123 / 5000 : ℝ) ≤ 2 := by linarith
    rw [e]; exact mul_le_mul_of_nonneg_left h5 hy0.le
  have hpos : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
  have hc : (0 : ℝ) < cU := by norm_num [cU]
  unfold Uprof
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hpos]
  have := mul_le_mul hα hp hpos (by unfold alpha1; norm_num)
  nlinarith

/-- `∂_s U(α, e^s) = p U(α, e^s)`. -/
theorem hasDerivAt_Uexp (α s : ℝ) :
    HasDerivAt (fun s => Uprof α (Real.exp s)) (pExp * Uprof α (Real.exp s)) s := by
  have he := (Real.exp_pos s).ne'
  have h := ((Real.hasDerivAt_exp s).rpow_const (p := pExp) (Or.inl he)).const_mul (cU * α)
  have e : cU * α * (Real.exp s * pExp * Real.exp s ^ (pExp - 1)) = pExp * Uprof α (Real.exp s) := by
    unfold Uprof
    rw [Real.rpow_sub_one he]
    field_simp
  exact h.congr_deriv e

/-- `y f_y` from an `s`-derivative: if `s ↦ F(e^s)` has derivative `d` at `ln y`, `y ∈ (14, 700)`, then
`y · (F′ within [14, 700])(y) = d`. -/
theorem mul_derivWithin_eq_of_hasDerivAt {F : ℝ → ℝ} {y d : ℝ} (hy : y ∈ Ioo (14 : ℝ) 700)
    (hd : HasDerivAt (fun s => F (Real.exp s)) d (Real.log y)) :
    y * derivWithin F (Icc yG0 700) y = d := by
  have hy0 : 0 < y := by linarith [hy.1]
  have h1 : HasDerivAt (fun z => F (Real.exp (Real.log z))) (d * y⁻¹) y :=
    hd.comp y (Real.hasDerivAt_log hy0.ne')
  have hev : (fun z => F (Real.exp (Real.log z))) =ᶠ[𝓝 y] F := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    rw [Real.exp_log hz]
  have h2 : HasDerivAt F (d * y⁻¹) y := h1.congr_of_eventuallyEq hev.symm
  have hmem : y ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hy.1], hy.2.le⟩
  rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num [yG0]) y hmem)]
  rw [mul_comm d, ← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul]

/-! ### Sobolev bounds at `τ₁` from (H2), (H2f) -/

section tau1

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
  {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`sup_{[14,60]} |f(τ₁) − U(α₁, ·)| ≤ 10⁻³`** from (H2) at levels `j = 0, 1` alone (true value ≈ 6.7·10⁻⁴). -/
theorem sup_v_core_τ₁ (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    ∀ y ∈ Icc (14 : ℝ) 60, |slopeOf 700 h y - Uprof P₁.alpha y| ≤ 1e-3 := by
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    vexp_τ₁_contDiffOn hγ ht H
  have hAB : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hab : Real.log 14 < Real.log 60 := Real.log_lt_log (by norm_num) (by norm_num)
  have hb : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hE0 := unweighted_le_shell_sub hg le_rfl (by norm_num : (14 : ℝ) < 60) (by norm_num) 0
  have hE1 := unweighted_le_shell_sub hg le_rfl (by norm_num : (14 : ℝ) < 60) (by norm_num) 1
  have h20 : shellE v 0 14 60 ≤ 1e-8 := H.h2 0 (by norm_num)
  have h21 : shellE v 1 14 60 ≤ 1e-6 := H.h2 1 (by norm_num)
  have hB0 := hE0.trans (mul_le_mul_of_nonneg_left h20 (by norm_num))
  have hB1 := hE1.trans (mul_le_mul_of_nonneg_left h21 (by norm_num))
  have hS := sup_iterWithin_le hAB hg le_rfl hab hb 0 hB0 hB1
  have hlen : (0.76 : ℝ) ≤ Real.log 60 - Real.log 14 := by
    have e : Real.log 60 - Real.log 14 = Real.log (30 / 7) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 30 / 7 by norm_num)
    rw [e]; norm_num at this ⊢; linarith
  have hq : (60 : ℝ) / 28 * 1e-8 / (Real.log 60 - Real.log 14) ≤ 3e-8 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsq : √((60 : ℝ) / 28 * 1e-8 * (60 / 28 * 1e-6)) ≤ 2.2e-7 := by
    rw [show (2.2e-7 : ℝ) = √((2.2e-7) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htot : √((60 : ℝ) / 28 * 1e-8 / (Real.log 60 - Real.log 14) +
      2 * √(60 / 28 * 1e-8 * (60 / 28 * 1e-6))) ≤ 1e-3 := by
    rw [show (1e-3 : ℝ) = √((1e-3) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  intro y hy
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hs : Real.log y ∈ Icc (Real.log 14) (Real.log 60) :=
    ⟨Real.log_le_log (by norm_num) hy.1, Real.log_le_log hy0 hy.2⟩
  have := (hS _ hs).trans htot
  simp only [iteratedDerivWithin_zero, Real.exp_log hy0] at this
  exact this

/-- **`sup_{[ln 14, ln 700]} |∂_s (f(τ₁) − U(α₁, ·))(e^s)| ≤ 0.07`** from (H2), (H2f) at levels `j = 1, 2`. -/
theorem sup_sv_τ₁ (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    ∀ s ∈ Icc (Real.log 14) (Real.log 700),
      |iteratedDerivWithin 1 (fun s => slopeOf 700 h (Real.exp s) - Uprof P₁.alpha (Real.exp s))
        (Icc (Real.log 14) (Real.log 700)) s| ≤ 0.07 := by
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    vexp_τ₁_contDiffOn hγ ht H
  have hAB : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hE1 := unweighted_le_shells (v := v) hg 1
  have hE2 := unweighted_le_shells (v := v) hg 2
  have h21 : shellE v 1 14 60 ≤ 1e-6 := H.h2 1 (by norm_num)
  have h2f1 : shellE v 1 60 700 ≤ 5e-6 := H.h2f 1 (by norm_num)
  have h22 : shellE v 2 14 60 ≤ 1e-3 := H.h2 2 (by norm_num)
  have h2f2 : shellE v 2 60 700 ≤ 1e-5 := H.h2f 2 (by norm_num)
  have hB1 : (∫ s in Real.log 14..Real.log 700, iteratedDerivWithin 1 (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) ≤ 25 * (1e-6 + 5e-6) := by linarith
  have hB2 : (∫ s in Real.log 14..Real.log 700, iteratedDerivWithin 2 (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) ≤ 25 * (1e-3 + 1e-5) := by linarith
  have hS := sup_iterWithin_le hAB hg le_rfl hAB le_rfl 1 hB1 hB2
  have hlen : (0.98 : ℝ) ≤ Real.log 700 - Real.log 14 := by
    have e : Real.log 700 - Real.log 14 = Real.log 50 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 50 by norm_num)
    rw [e]; norm_num at this ⊢; linarith
  have hq : (25 : ℝ) * (1e-6 + 5e-6) / (Real.log 700 - Real.log 14) ≤ 1.6e-4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsq : √((25 : ℝ) * (1e-6 + 5e-6) * (25 * (1e-3 + 1e-5))) ≤ 2e-3 := by
    rw [show (2e-3 : ℝ) = √((2e-3) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htot : √((25 : ℝ) * (1e-6 + 5e-6) / (Real.log 700 - Real.log 14) +
      2 * √(25 * (1e-6 + 5e-6) * (25 * (1e-3 + 1e-5)))) ≤ 0.07 := by
    rw [show (0.07 : ℝ) = √((0.07) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  intro s hs
  exact (hS s hs).trans htot

/-- **`|y f_y(τ₁)| ≤ 0.07 + p |U(α₁, y)|`** on `(14, 700)` (`y f_y = ∂_s v + p U`). -/
theorem slopeD_τ₁_le (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {y : ℝ}
    (hy : y ∈ Ioo (14 : ℝ) 700) : |slopeD 700 h y| ≤ 0.07 + pExp * |Uprof P₁.alpha y| := by
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    vexp_τ₁_contDiffOn hγ ht H
  have hAB : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hy0 : 0 < y := by linarith [hy.1]
  have hs : Real.log y ∈ Ioo (Real.log 14) (Real.log 700) :=
    ⟨Real.log_lt_log (by norm_num) hy.1, Real.log_lt_log hy0 hy.2⟩
  have hv' := hasDerivAt_iterWithin hAB hg 0 hs
  rw [iteratedDerivWithin_zero] at hv'
  have hU := hasDerivAt_Uexp P₁.alpha (Real.log y)
  have hsum : HasDerivAt (fun s => slopeOf 700 h (Real.exp s)) _ (Real.log y) :=
    (hv'.add hU).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [hv, Pi.add_apply]; ring)
  have heq := mul_derivWithin_eq_of_hasDerivAt (F := slopeOf 700 h) hy hsum
  have hb := sup_sv_τ₁ hγ ht H (Real.log y) (Ioo_subset_Icc_self hs)
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  unfold slopeD
  rw [heq, Real.exp_log hy0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp]
  exact add_le_add hb le_rfl

end tau1

/-! ### The bootstrap quantities at `τ₁` -/

section bs

variable {S : Shrinker} {D Ds : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

theorem fD_τ₁_of_handOff (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    B.fD B.τ₁ = slopeD 700 h := by
  simp only [BSData.fD, Ymax_τ₁_of_handOff hI H, hI.2.2.2.1]

/-- **B3U(b,c) at `τ₁`** from the hand-off and the flow; no numeric premise. On `56 ≤ y < r_χ = 253`:
`|f| ≤ 0.02 + 0.1 ≤ 0.15`, `|y f_y| ≤ 0.07 + 1.0246·0.1 ≤ 0.52`, `|v| ≤ 0.02 ≤ 0.16`. -/
theorem memB3Ubc_τ₁_of_handOff (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) : MemB3Ubc B B.τ₁ := by
  intro y hy56 hyr
  have hl := lam1_pos_of_handOff hI H
  have hy253 : y < 253 := by
    have e : B.lam B.τ₁ = B.lam1 := rfl
    rw [e] at hyr; unfold rChi at hyr
    by_contra hc
    have hc' : 253 ≤ y := not_lt.1 hc
    nlinarith
  have hy0 : 0 < y := by linarith
  have hyI : y ∈ Icc yG0 700 := ⟨by unfold yG0; linarith, by linarith⟩
  have hU := abs_Uprof_le_lin H.h1_alpha hy0 (by linarith : y ≤ 700)
  have hv := sup_v_τ₁ hγ ht H y hyI
  have hUn : 2 * cU * alpha1 * y ≤ 0.1 := by unfold cU alpha1; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [f_τ₁_of_handOff hI H]
    have : |slopeOf 700 h y| ≤ |slopeOf 700 h y - Uprof P₁.alpha y| + |Uprof P₁.alpha y| := by
      calc |slopeOf 700 h y| = |(slopeOf 700 h y - Uprof P₁.alpha y) + Uprof P₁.alpha y| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · rw [fD_τ₁_of_handOff hI H]
    have := slopeD_τ₁_le (y := y) hγ ht H ⟨by linarith, by linarith⟩
    have hp : pExp * |Uprof P₁.alpha y| ≤ 1.0246 * 0.1 := by unfold pExp; linarith
    linarith
  · simp only [v_τ₁_of_handOff hI H]; linarith

/-- **B2′ at `τ₁` without `s1`** (`s0`, `f0`, `f1`) from the hand-off, the flow and the `d` tables `hDP` (a fact
about `Ds` only). `s0`: `10⁻³ + dC0 ≤ 0.0153`; `f0`: `|f| ≤ 10⁻³ + 0.0235 ≤ 0.11`; `f1`: `|y f_y| ≤ 0.07 + 0.025`. -/
theorem memB2_core_far_τ₁ (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hDP : SA.DProfFacts Ds) :
    (∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
        |B.vA B.τ₁ y| + |dProf Ds (B.alpha B.τ₁) y'| ≤ 0.0153) ∧
      (∀ y ∈ Icc (28 : ℝ) 60, |B.f B.τ₁ y| ≤ 0.11) ∧ (∀ y ∈ Icc (28 : ℝ) 60, |B.fD B.τ₁ y| ≤ 0.52) := by
  have hcore : ∀ y ∈ Icc (28 : ℝ) 60, |slopeOf 700 h y - Uprof P₁.alpha y| ≤ 1e-3 := fun y hy =>
    sup_v_core_τ₁ hγ ht H y ⟨by linarith [hy.1], hy.2⟩
  have hU60 : ∀ y ∈ Icc (28 : ℝ) 60, |Uprof P₁.alpha y| ≤ 0.024 := fun y hy => by
    have := abs_Uprof_le_lin H.h1_alpha (by linarith [hy.1]) (by linarith [hy.2])
    have h2 : 2 * cU * alpha1 * y ≤ 0.024 := by unfold cU alpha1; linarith [hy.2]
    linarith
  refine ⟨fun y hy y' hy' => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp only [vA_τ₁_of_handOff hI H]
    have h1 := hcore y hy
    have hα : |B.alpha B.τ₁| ≤ alpha1 := by rw [hI.alpha_eq]; exact H.h1_alpha
    have hd := hDP.core _ hα 0 y' hy'
    have hy'0 : (0 : ℝ) < y' := by linarith [hy'.1]
    simp only [Fin.val_zero, sDer_zero, Real.exp_log hy'0, SA.dCore, Matrix.cons_val_zero] at hd
    have hc : SA.dC0 ≤ 4.3e-5 := by unfold SA.dC0; norm_num
    linarith
  · rw [f_τ₁_of_handOff hI H]
    have h1 := hcore y hy
    have h2 := hU60 y hy
    have : |slopeOf 700 h y| ≤ |slopeOf 700 h y - Uprof P₁.alpha y| + |Uprof P₁.alpha y| := by
      calc |slopeOf 700 h y| = |(slopeOf 700 h y - Uprof P₁.alpha y) + Uprof P₁.alpha y| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · rw [fD_τ₁_of_handOff hI H]
    have := slopeD_τ₁_le (y := y) hγ ht H ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 := hU60 y hy
    have hp : pExp * |Uprof P₁.alpha y| ≤ 1.0246 * 0.024 := by unfold pExp; linarith
    linarith

/-- **Index `.b3bc` of `init_gap`.** -/
theorem bsQ_b3bc_τ₁ (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) : bsQ S Ds B .b3bc B.τ₁ ≤ bsC K .b3bc :=
  (qB3bc_le_one B.τ₁).2 (memB3Ubc_τ₁_of_handOff hI H hγ ht)

/-- **Indices `.b2E j` of `init_gap`**, modulo the (K6) numbers `hK6`. -/
theorem bsQ_b2E_τ₁ (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j) (j : Fin 3) :
    bsQ S Ds B (.b2E j) B.τ₁ ≤ bsC K (.b2E j) :=
  memB2_energy_τ₁_flow hI H hγ ht hK6 j j.2

/-- **Index `.b2core` of `init_gap`, reduced to `s1`** (`sup_{[34.25,60]} y|w″(τ₁)| ≤ 0.6`, a tip-chart bound
of the hand-off state; OPEN, not a certificate fact — see PROGRESS_LOG §32). -/
theorem bsQ_b2core_τ₁_of_s1 (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hDP : SA.DProfFacts Ds)
    (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w Ds B.τ₁) x| ≤ 0.6) :
    bsQ S Ds B .b2core B.τ₁ ≤ bsC K .b2core := by
  obtain ⟨h0, h1, h2⟩ := memB2_core_far_τ₁ hI H hγ ht hDP
  exact (qB2core_le_one B.τ₁).2 ⟨h0, hs1, h1, h2⟩

/-- **`init_gap`, the far-field indices** (`.b3bc` and the three `.b2E j`): from the hand-off identification, the
hand-off, the flow (`IsCDF`, `t₁ ∈ I`) and the (K6) numbers. -/
theorem init_gap_far_of_handOff (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j) :
    bsQ S Ds B .b3bc B.τ₁ ≤ bsC K .b3bc ∧ ∀ j : Fin 3, bsQ S Ds B (.b2E j) B.τ₁ ≤ bsC K (.b2E j) :=
  ⟨bsQ_b3bc_τ₁ hI H hγ ht, bsQ_b2E_τ₁ hI H hγ ht hK6⟩

end bs

/-- **The same for the canonical bootstrap data `bsCanon`** (hand-off frame `toFP (P τ₁) = P₁`). -/
theorem init_gap_far_bsCanon {S : Shrinker} {D Ds : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ τ₁ : ℝ}
    {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {K : BSConsts} {P₁ : FramePt} (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j) :
    bsQ S Ds (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend) .b3bc τ₁ ≤ bsC K .b3bc ∧
      ∀ j : Fin 3, bsQ S Ds (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend) (.b2E j) τ₁ ≤ bsC K (.b2E j) :=
  init_gap_far_of_handOff (handOffId_bsCanon hP) H hγ ht hK6

/-- info: 'CWFlow.Hairclip.Glue.sup_v_core_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_v_core_τ₁

/-- info: 'CWFlow.Hairclip.Glue.slopeD_τ₁_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeD_τ₁_le

/-- info: 'CWFlow.Hairclip.Glue.memB3Ubc_τ₁_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB3Ubc_τ₁_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.memB2_core_far_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB2_core_far_τ₁

/-- info: 'CWFlow.Hairclip.Glue.bsQ_b2core_τ₁_of_s1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bsQ_b2core_τ₁_of_s1

/-- info: 'CWFlow.Hairclip.Glue.init_gap_far_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_gap_far_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.init_gap_far_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_gap_far_bsCanon

end CWFlow.Hairclip.Glue
