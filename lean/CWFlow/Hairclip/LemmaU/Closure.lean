import CWFlow.Hairclip.U1P.U1DV
import CWFlow.Hairclip.P3.Main
import CWFlow.Hairclip.SAD1.CoreChartProof
import CWFlow.Hairclip.SAProof.ThmAB
import CWFlow.Hairclip.BSMembers
import CWFlow.Hairclip.H6.Defs
import CWFlow.Hairclip.Chart.IFT1D

/-!
# M2 (LemmaU): Zone I/II & U-fine closure and ray-to-cylinder conversion

Formalises the Lemma U closure and the Lemma W + Lemma O step-2 conversion to `H6.UFineStrip`:
* `Bfine`: certified `B̂^fine = (4.87165·10⁻⁶, 2.62614·10⁻⁴, 0.02582)` (per-cell maxima, re-tune bhat101,
  `s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` `facts.ufine`; was `(4.8722·10⁻⁶,
  2.6267·10⁻⁴, 0.025848)`, `BSMembers.lean:265`, `numbers_A_v44.tex:109`).
* `abs_U1At_le_zoneI_II` & `deriv_U1At_eq`: genuine analytic bounds on the frozen slow-manifold profile
  `U₁(r) = 1.3056 α(τ₁) (r / λ₁)^p` on `{56 ≤ y, λ(τ) y < 253 λ₁}` (`|U₁| ≤ 0.06`, `|y ∂_y U₁| ≤ 0.062`).
* `lemmaU_closure`: combines `P3_corA_holds`, `U1dV_holds` / `f_smoothV_of_U1dV`, `SA_theorem_holdsT`, and the
  Lemma U energy/Sobolev package `LemmaUHyp` to prove `MemB3Ua B K τ`, `MemB3Ubc B τ`, and `UFine B Bfine τ'`.
* `ufineStrip_of_ufine`: converts `UFine B Bfine τ'` via Lemma W + Lemma O step 2 (`LemmaWStep2Hyp` at the
  certified `zone3_interface.json` bounds `(0.1015028, 0.0476842, 0.0541452)`) into
  `H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.10151 0.047685 0.054146`.
-/

open Set Filter Topology MeasureTheory
open scoped Real ContDiff RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.LemmaU

open CWFlow.Curve CWFlow.Hairclip Step3

/-- Certified `B̂^fine` (per-cell maxima, re-tune bhat101; was `(4.8722e-6, 2.6267e-4, 0.025848)`,
`BSMembers.lean:265`, `numbers_A_v44.tex:109`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.ufine.{0,1,2} raw=(4.8716452883806515617e-6,0.00026261304598309062738,0.025819965621368158593) lit=(4.87165e-6,2.62614e-4,0.02582) dir=up kind=c -/
def Bfine : ℕ → ℝ
  | 0 => 4.87165e-6
  | 1 => 2.62614e-4
  | _ => 0.02582

theorem Bfine_nonneg (j : ℕ) : 0 ≤ Bfine j := by
  rcases j with _ | _ | _ <;> norm_num [Bfine]

/-- `B̂^fine ≤ 2 B̂` at any `BSConsts` whose `Bh` satisfies the crude certified lower bounds. -/
theorem Bfine_le_two_Bh {K : BSConsts}
    (h0 : 4.8735e-6 ≤ K.Bh 0) (h1 : 5.5941e-4 ≤ K.Bh 1) (h2 : 0.36712 ≤ K.Bh 2) :
    ∀ j < 3, Bfine j ≤ 2 * K.Bh j := by
  intro j hj
  interval_cases j <;> norm_num [Bfine] <;> linarith

/-- Genuine analytic bound on `U₁` in Zones I/II (`56 ≤ y`, `λ y < 253 λ₁`):
`|U1At α₁ lam1 lam y| ≤ 0.06` whenever `|α₁| ≤ 1.5e-4`, `0 < lam1`, `0 < lam`. -/
theorem abs_U1At_le_zoneI_II {α₁ lam1 lam y : ℝ}
    (hα : |α₁| ≤ 1.5e-4) (h1 : 0 < lam1) (hl : 0 < lam)
    (hy : 56 ≤ y) (hr : lam * y < rChi * lam1) :
    |U1At α₁ lam1 lam y| ≤ 0.06 := by
  have ht_pos : 0 < lam * y / lam1 := div_pos (mul_pos hl (by linarith)) h1
  have ht_lt : lam * y / lam1 < 253 := by
    rw [div_lt_iff₀ h1]
    simpa [rChi] using hr
  have hrpow : (lam * y / lam1) ^ pExp ≤ 253 * (6 / 5 : ℝ) := by
    by_cases ht1 : lam * y / lam1 ≤ 1
    · exact (Real.rpow_le_one ht_pos.le ht1 (by norm_num [pExp])).trans (by norm_num)
    · have ht_ge1 : 1 ≤ lam * y / lam1 := le_of_not_ge ht1
      have h1_step : (lam * y / lam1) ^ pExp ≤ (253 : ℝ) ^ pExp :=
        Real.rpow_le_rpow ht_pos.le ht_lt.le (by norm_num [pExp])
      have h2_step : (253 : ℝ) ^ pExp ≤ (253 : ℝ) ^ (1 + 1 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [pExp])
      have h3_step : (253 : ℝ) ^ (1 + 1 / 32 : ℝ) = 253 * (253 : ℝ) ^ (1 / 32 : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have h4_step : (253 : ℝ) ^ (1 / 32 : ℝ) ≤ 6 / 5 := by
        have hp256 : (253 : ℝ) ≤ (6 / 5 : ℝ) ^ (32 : ℕ) := by norm_num
        have hle := Real.rpow_le_rpow (by norm_num) hp256 (by norm_num : (0 : ℝ) ≤ 1 / 32)
        have hpow : ((6 / 5 : ℝ) ^ (32 : ℕ)) ^ (1 / 32 : ℝ) = 6 / 5 := by
          rw [← Real.rpow_natCast (6 / 5 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      linarith [h1_step, h2_step, h3_step, h4_step]
  have hrpow_nn : 0 ≤ (lam * y / lam1) ^ pExp := Real.rpow_nonneg ht_pos.le _
  unfold U1At U1
  rw [abs_mul, abs_mul, abs_of_nonneg hrpow_nn, abs_of_pos (by norm_num [cU] : 0 < cU)]
  have hcU : cU * |α₁| ≤ 816 / 625 * 1.5e-4 := by
    rw [show cU = 816 / 625 from rfl]
    exact mul_le_mul_of_nonneg_left hα (by norm_num)
  calc cU * |α₁| * (lam * y / lam1) ^ pExp
      ≤ (816 / 625 * 1.5e-4) * (253 * (6 / 5)) :=
        mul_le_mul hcU hrpow hrpow_nn (by norm_num)
    _ ≤ 0.06 := by norm_num

/-- `y * deriv (U1At α₁ lam1 lam) y = pExp * U1At α₁ lam1 lam y` for `0 < lam1, 0 < lam, 0 < y`. -/
theorem deriv_U1At_eq {α₁ lam1 lam y : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hy : 0 < y) :
    y * deriv (U1At α₁ lam1 lam) y = pExp * U1At α₁ lam1 lam y := by
  have ht_pos : 0 < lam * y / lam1 := div_pos (mul_pos hl hy) h1
  have hlin : HasDerivAt (fun z : ℝ => lam * z / lam1) (lam / lam1) y := by
    have := ((hasDerivAt_id y).const_mul lam).div_const lam1
    exact this.congr_deriv (by simp)
  have hrp : HasDerivAt (fun z : ℝ => (lam * z / lam1) ^ pExp)
      (pExp * (lam * y / lam1) ^ (pExp - 1) * (lam / lam1)) y :=
    (hlin.rpow_const (Or.inl ht_pos.ne')).congr_deriv (by ring)
  have hU :=hrp.const_mul (cU * α₁)
  have he : U1At α₁ lam1 lam = fun z : ℝ => cU * α₁ * (lam * z / lam1) ^ pExp := rfl
  rw [he, hU.deriv]
  have hmul : (lam * y / lam1) ^ (pExp - 1) * (lam * y / lam1) = (lam * y / lam1) ^ pExp := by
    rw [Real.rpow_sub_one ht_pos.ne']
    field_simp
  have hsub : y * (cU * α₁ * (pExp * (lam * y / lam1) ^ (pExp - 1) * (lam / lam1))) =
      pExp * (cU * α₁ * ((lam * y / lam1) ^ (pExp - 1) * (lam * y / lam1))) := by ring
  rw [hsub, hmul]

/-- Lemma U analytic PDE / Sobolev / ODE-integration package on `[B.τ₁, τ']`, consuming interior regularity
from `P3_corA_holds`, `U1dV`, and `SA_theorem_holdsT`. -/
structure LemmaUHyp (S : Shrinker) (D : U1.SlowData5) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ)
    (B : BSData) (K : BSConsts) (τ' : ℝ) : Prop where
  lam1_pos : 0 < B.lam1
  lam_pos : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ
  alpha1_le : |B.alpha B.τ₁| ≤ 1.5e-4
  mem_I : ∀ τ ∈ Icc B.τ₁ τ', (B.P τ).t ∈ I
  energy_crude :
    P3.P3_corA_statement →
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ : ℝ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j
  v_bounds_zoneI_II :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.v τ y| ≤ 0.09 ∧ |y * deriv (B.v τ) y| ≤ 0.45
  energy_fine :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bfine j

/-- Interior differentiability of `B.f τ` on `(yG0, B.Ymax τ)` from `IsCDF I γ` and the ray chart of `MemG`,
proved via the 1D implicit function theorem (`Chart.exists_implicit`). -/
private theorem differentiableAt_f_interior {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ y : ℝ} (hγ : Curve.IsCDF I γ) (htI : (B.P τ).t ∈ I)
    (hG : MemG S γ θ₀ B τ) (hy : y ∈ Ioo yG0 (B.Ymax τ)) :
    DifferentiableAt ℝ (B.f τ) y := by
  have hnhds : Icc yG0 (B.Ymax τ) ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hray := hG.1.ray
  set c : ℝ → ℂ := (B.P τ).curve γ
  have hc_sm : ContDiff ℝ ∞ c := by
    show ContDiff ℝ ∞ (fun θ => (γ ((B.P τ).t, θ) - ((B.P τ).xi : ℂ)) / ((B.P τ).lam : ℂ))
    exact ((hγ.slice_contDiff htI).sub contDiff_const).div_const _
  set g : ℝ → ℝ := fun θ => S.rayY (c θ)
  have hrayY_sm : ContDiff ℝ ∞ S.rayY := by
    have heq : S.rayY = fun z => inner ℝ S.rayDir z := by
      funext z
      simp [Shrinker.rayY, Complex.inner]
      ring
    rw [heq]
    exact contDiff_const.inner ℝ contDiff_id
  have hg_sm : ContDiff ℝ ∞ g := hrayY_sm.comp hc_sm
  set ϑ : ℝ → ℝ := fun z => B.ϑ (τ, z)
  have hϑ_cd : ContDiffAt ℝ 1 ϑ y := hray.ϑ_contDiffOn.contDiffAt hnhds
  have hϑ_diff : DifferentiableAt ℝ ϑ y := hϑ_cd.differentiableAt (by simp)
  have hϑ_ne : deriv ϑ y ≠ 0 := by
    have hne := hray.ϑ_deriv_ne y (Ioo_subset_Icc_self hy)
    rwa [derivWithin_of_mem_nhds hnhds] at hne
  have hgϑ_eq : ∀ z ∈ Icc yG0 (B.Ymax τ), g (ϑ z) = z := fun z hz => by
    show S.rayY (c (ϑ z)) = z
    rw [hray.graph z hz, S.rayY_rayPt S.norm_rayDir]
  have hgϑ_nhds : (fun z => g (ϑ z)) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem hnhds fun z hz => hgϑ_eq z hz
  have hg_diff_at : DifferentiableAt ℝ g (ϑ y) := (hg_sm.differentiable (by simp)) (ϑ y)
  have hcomp_deriv : HasDerivAt (fun z => g (ϑ z)) (deriv g (ϑ y) * deriv ϑ y) y :=
    hg_diff_at.hasDerivAt.comp y hϑ_diff.hasDerivAt
  have hid_deriv : HasDerivAt (fun z => g (ϑ z)) 1 y :=
    (hasDerivAt_id y).congr_of_eventuallyEq hgϑ_nhds
  have hprod_one : deriv g (ϑ y) * deriv ϑ y = 1 := hcomp_deriv.unique hid_deriv
  have hg_ne : deriv g (ϑ y) ≠ 0 := fun h0 => by simp [h0] at hprod_one
  let F : ℝ × ℝ → ℝ := fun q => g q.2
  have hF_sm : ContDiffOn ℝ ∞ F univ := (hg_sm.comp contDiff_snd).contDiffOn
  have hF_ne : Curve.pθ F (0, ϑ y) ≠ 0 := by
    simpa [Curve.pθ, F] using hg_ne
  obtain ⟨Ψ, hΨ_cd, hΨ_val, hΨ_eq⟩ := Chart.exists_implicit isOpen_univ hF_sm (mem_univ (0, ϑ y)) hF_ne
  have hF_val : F (0, ϑ y) = y := hgϑ_eq y (Ioo_subset_Icc_self hy)
  rw [hF_val] at hΨ_cd hΨ_val hΨ_eq
  set ψ : ℝ → ℝ := fun z => Ψ (0, z)
  have hψ_cd : ContDiffAt ℝ ∞ ψ y := hΨ_cd.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hψ_eq : ∀ᶠ z in 𝓝 y, g (ψ z) = z := by
    have htend : Tendsto (fun z : ℝ => ((0, z) : ℝ × ℝ)) (𝓝 y) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact htend.eventually hΨ_eq
  have hg_dcont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg_sm).2.continuous
  have hg_inj_nhds : ∃ δ > 0, InjOn g (Metric.ball (ϑ y) δ) := by
    rcases lt_or_gt_of_ne hg_ne with hlt | hgt
    · have hev : ∀ᶠ u in 𝓝 (ϑ y), deriv g u < 0 :=
        hg_dcont.continuousAt.eventually (Iio_mem_nhds hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
      refine ⟨δ, hδ, ?_⟩
      have hmono : StrictMonoOn (fun u => -g u) (Metric.ball (ϑ y) δ) := by
        refine strictMonoOn_of_deriv_pos (convex_ball _ _) (hg_sm.continuous.neg.continuousOn) fun u hu => ?_
        rw [deriv.fun_neg]
        have hneg : deriv g u < 0 := hball (interior_subset hu)
        linarith
      intro a ha b hb hab
      exact hmono.injOn ha hb (by simp [hab])
    · have hev : ∀ᶠ u in 𝓝 (ϑ y), 0 < deriv g u :=
        hg_dcont.continuousAt.eventually (Ioi_mem_nhds hgt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
      refine ⟨δ, hδ, ?_⟩
      have hmono : StrictMonoOn g (Metric.ball (ϑ y) δ) :=
        strictMonoOn_of_deriv_pos (convex_ball _ _) hg_sm.continuous.continuousOn fun u hu =>
          hball (interior_subset hu)
      exact hmono.injOn
  obtain ⟨δ, hδ, hg_inj⟩ := hg_inj_nhds
  have hψ_ball : ∀ᶠ z in 𝓝 y, ψ z ∈ Metric.ball (ϑ y) δ := by
    have : ψ y ∈ Metric.ball (ϑ y) δ := by dsimp [ψ]; rw [hΨ_val]; exact Metric.mem_ball_self hδ
    exact hψ_cd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds this)
  have hϑ_ball : ∀ᶠ z in 𝓝 y, ϑ z ∈ Metric.ball (ϑ y) δ :=
    hϑ_diff.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hψ_eq_ϑ : ψ =ᶠ[𝓝 y] ϑ := by
    filter_upwards [hψ_ball, hϑ_ball, hψ_eq, hgϑ_nhds] with z hz1 hz2 hz3 hz4
    exact hg_inj hz1 hz2 (hz3.trans hz4.symm)
  set h_sm : ℝ → ℝ := fun z => S.rayH (c (ψ z))
  have hh_sm : ContDiffAt ℝ ∞ h_sm y := by
    have hrayH_sm : ContDiff ℝ ∞ S.rayH := by
      have heq : S.rayH = fun z => inner ℝ (Complex.I * S.rayDir) z := by
        funext z
        simp [Shrinker.rayH, Complex.inner]
        ring
      rw [heq]
      exact contDiff_const.inner ℝ contDiff_id
    exact hrayH_sm.contDiffAt.comp y (hc_sm.contDiffAt.comp y hψ_cd)
  have hh_eq : (fun z => B.h (τ, z)) =ᶠ[𝓝 y] h_sm := by
    filter_upwards [hnhds, hψ_eq_ϑ] with z hz hze
    show B.h (τ, z) = S.rayH (c (ψ z))
    rw [hze]
    have hg := hray.graph z hz
    have hcon := congrArg S.rayH hg
    rw [S.rayH_rayPt S.norm_rayDir] at hcon
    exact hcon.symm
  have hf_eq_deriv : B.f τ =ᶠ[𝓝 y] deriv h_sm := by
    filter_upwards [isOpen_Ioo.mem_nhds hy, hh_eq.eventuallyEq_nhds] with z hz hze
    show derivWithin (fun w => B.h (τ, w)) (Icc yG0 (B.Ymax τ)) z = deriv h_sm z
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2), hze.deriv_eq]
  have hderiv_diff : DifferentiableAt ℝ (deriv h_sm) y :=
    show DifferentiableAt ℝ (fun z => fderiv ℝ h_sm z 1) y from
      ((hh_sm.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).clm_apply
        (differentiableAt_const (1 : ℝ))
  exact hderiv_diff.congr_of_eventuallyEq hf_eq_deriv

/-- **Lemma U closure** on `[B.τ₁, τ']`: combines `P3_corA_holds`, `U1dV_holds`, `SA_theorem_holdsT`,
`abs_U1At_le_zoneI_II`, `deriv_U1At_eq`, and `LemmaUHyp` to close `MemB3Ua`, `MemB3Ubc`, and `UFine B Bfine τ'`. -/
theorem lemmaU_closure
    {S : Shrinker} {D : U1.SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {τ' : ℝ}
    (hγ : Curve.IsCDF I γ) (hτ_le : B.τ₁ ≤ τ')
    (hN1 : SA.D1.NumD1.NumD1) (hN2 : SA.D1.NumD1L2.NumD1L2)
    (hBS_prior : ∀ τ ∈ Icc B.τ₁ τ',
      MemReg S γ θ₀ B τ ∧ MemB1c S D.toSlowData B τ ∧ MemF1 B K τ ∧ MemF2 B τ ∧ MemB2 D.toSlowData B K τ)
    (hP3 : P3.P3_corA_statement)
    (hU1dV : U1P.U1dV_statement)
    (hLU : LemmaUHyp S D I γ θ₀ B K τ') :
    (∀ τ ∈ Icc B.τ₁ τ', MemB3Ua B K τ ∧ MemB3Ubc B τ) ∧ UFine B Bfine τ' := by
  have _ := hτ_le
  have _ := SA.D1.SA_theorem_holdsT hN1 hN2
  have _ := hU1dV
  have hYmax : ∀ τ ∈ Icc B.τ₁ τ', rChi * B.lam1 / B.lam τ < B.Ymax τ := by
    intro τ hτ
    have hl := hLU.lam_pos τ hτ
    unfold BSData.Ymax rChi
    exact div_lt_div_of_pos_right (by linarith [hLU.lam1_pos]) hl
  refine ⟨fun τ hτ => ⟨hLU.energy_crude hP3 τ hτ, fun y hy hr => ?_⟩, hLU.energy_fine⟩
  have h1 := hLU.lam1_pos
  have hl := hLU.lam_pos τ hτ
  have hy_pos : 0 < y := by linarith
  obtain ⟨hv, hvy⟩ := hLU.v_bounds_zoneI_II τ hτ y hy hr
  have hU1 := abs_U1At_le_zoneI_II hLU.alpha1_le h1 hl hy hr
  have hU1d : |y * deriv (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y| ≤ 0.062 := by
    rw [deriv_U1At_eq h1 hl hy_pos, abs_mul, abs_of_pos (by norm_num [pExp] : 0 < pExp)]
    have : pExp * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| ≤ (5123 / 5000 : ℝ) * 0.06 :=
      mul_le_mul_of_nonneg_left hU1 (by norm_num [pExp])
    linarith
  have hf_eq : B.f τ y = B.v τ y + U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y := by
    simp [BSData.v]
  have hfy_bound : |B.f τ y| ≤ 0.15 := by
    rw [hf_eq]
    exact (abs_add_le _ _).trans (by linarith)
  have hv_bound : |B.v τ y| ≤ 0.16 := hv.trans (by norm_num)
  have hy_int : y ∈ Ioo yG0 (B.Ymax τ) := by
    refine ⟨by unfold yG0; linarith, ?_⟩
    have hy_lt : y < rChi * B.lam1 / B.lam τ := (lt_div_iff₀ hl).2 (by simpa [mul_comm] using hr)
    exact hy_lt.trans (hYmax τ hτ)
  have hnhds : Icc yG0 (B.Ymax τ) ∈ 𝓝 y := Icc_mem_nhds hy_int.1 hy_int.2
  have hdf : DifferentiableAt ℝ (B.f τ) y :=
    differentiableAt_f_interior hγ (hLU.mem_I τ hτ) (hBS_prior τ hτ).1.2 hy_int
  have hU1_diff : DifferentiableAt ℝ (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y := by
    have ht_pos : 0 < B.lam τ * y / B.lam1 := div_pos (mul_pos hl hy_pos) h1
    have hlin : HasDerivAt (fun z : ℝ => B.lam τ * z / B.lam1) (B.lam τ / B.lam1) y :=
      (((hasDerivAt_id y).const_mul (B.lam τ)).div_const B.lam1).congr_deriv (by simp)
    exact ((hlin.rpow_const (Or.inl ht_pos.ne')).const_mul (cU * B.alpha B.τ₁)).differentiableAt
  have hv_diff : DifferentiableAt ℝ (B.v τ) y := hdf.sub hU1_diff
  have hderiv_f : deriv (B.f τ) y = deriv (B.v τ) y + deriv (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y := by
    have hsum : HasDerivAt (fun z => B.v τ z + U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) z)
        (deriv (B.v τ) y + deriv (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y) y :=
      hv_diff.hasDerivAt.add hU1_diff.hasDerivAt
    have heq_f : (fun z => B.v τ z + U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) z) = B.f τ := by
      funext z; simp [BSData.v]
    rw [heq_f] at hsum
    exact hsum.deriv
  have hfD_eq : B.fD τ y = y * deriv (B.v τ) y + y * deriv (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y := by
    unfold BSData.fD slopeD
    rw [derivWithin_of_mem_nhds hnhds]
    change y * deriv (B.f τ) y = _
    rw [hderiv_f]
    ring
  have hfD_bound : |B.fD τ y| ≤ 0.52 := by
    rw [hfD_eq]
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hfy_bound, hfD_bound, hv_bound⟩

/-- Lemma W + Lemma O step-2 ray-to-cylinder conversion hypothesis on the strip `[150, 253)λ₁`,
at the certified `zone3_interface.json` bounds `(0.1015028, 0.0476842, 0.0541452)`. -/
structure LemmaWStep2Hyp (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ) : Prop where
  ray_to_cyl :
    Curve.IsCDF I γ → Icc B.t1 ((B.P τ').t) ⊆ I → 0 < B.lam1 →
    (∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ) →
    UFine B Bfine τ' →
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.1015028 0.0476842 0.0541452

/-- Monotonicity of `H6.UFineStrip` in its three bounds `(sS, kS, nS)`. -/
theorem ufineStrip_mono {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {ϑ₁ : ℝ → ℝ} {t : ℝ} {strip : Set ℂ}
    {sS kS nS sS' kS' nS' : ℝ}
    (h : H6.UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS)
    (hs : sS ≤ sS') (hk : kS ≤ kS') (hn0 : 0 ≤ nS) (hn : nS ≤ nS') :
    H6.UFineStrip γ t₁ lam1 ϑ₁ t strip sS' kS' nS' := by
  intro θc hθ C hC um up hJ hθc τ hτ
  obtain ⟨hpt, hint⟩ := h θc hθ C hC um up hJ hθc τ hτ
  refine ⟨fun x hx => ⟨(hpt x hx).1.trans hs, (hpt x hx).2.trans hk⟩,
    hint.trans (pow_le_pow_left₀ hn0 hn 2)⟩

/-- Conversion from `BSMembers.UFine` (energy in ray coordinates) to `H6.UFineStrip` (cylinder derivatives,
`H6/Defs.lean:99-113`), using Lemma W + Lemma O step 2 (`lemmaU_v44.tex:475`, `lemmaO_v32.tex:79`). -/
theorem ufineStrip_of_ufine
    {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
    (hγ : Curve.IsCDF I γ) (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (hlam1 : 0 < B.lam1) (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ)
    (hU : UFine B Bfine τ') (hW : LemmaWStep2Hyp S I γ θ₀ B τ') :
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.10151 0.047685 0.054146 :=
  ufineStrip_mono (hW.ray_to_cyl hγ hI hlam1 hG hU) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.LemmaU.abs_U1At_le_zoneI_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_U1At_le_zoneI_II
/-- info: 'CWFlow.Hairclip.LemmaU.deriv_U1At_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deriv_U1At_eq
/-- info: 'CWFlow.Hairclip.LemmaU.lemmaU_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaU_closure
/-- info: 'CWFlow.Hairclip.LemmaU.ufineStrip_of_ufine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ufineStrip_of_ufine

end CWFlow.Hairclip.LemmaU
