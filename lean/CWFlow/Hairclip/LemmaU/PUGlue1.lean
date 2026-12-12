import CWFlow.Hairclip.LemmaU.UBox
import CWFlow.Hairclip.LemmaU.PUOuterCoef
import CWFlow.Hairclip.LemmaU.PUInner

/-!
# Lemma U, glue 1 (`PUGlue1`): producers for `hbox` of `OC.outerCoefPt_of_box` and `InnerHyps` of `OC.innerSpec_puTerms`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_GLUE1/`. No new numeric literal.

* `deriv_Vsl_eq_fD`: `deriv (Vsl B τ) s = B.fD τ (exp s)` on the open chart interval, from `smooth_input` only
  (chain rule for `f = Vsl ∘ log` near `y = exp s`; no `fD_eq` needed).
* `outerBox_of_inputs`: the outer-ramp base box `|V| ≤ 3/20`, `|V'| ≤ 52/100`, `|U₁| ≤ 9/100` from
  `zoneIIIBox_input` and `U1s_abs_le`.
* `innerHyps_of_inputs`: `InnerHyps` from `uBox_core`, `rho_ge56_of_launched`, `vexp_contDiffOn`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.OC

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

/-- `deriv (Vsl B τ) s = fD τ (e^s)` for `s` in the open chart interval. -/
theorem deriv_Vsl_eq_fD {B : BSData} {σ τ s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hsm : smooth_input B σ) (hτ : τ ∈ Icc B.τ₁ σ)
    (hs : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ))) :
    deriv (SA.D1.Vsl B τ) s = B.fD τ (Real.exp s) := by
  set y := Real.exp s with hy
  have hy0 : 0 < y := Real.exp_pos s
  have hsy : Real.log y = s := Real.log_exp s
  have hyI : y ∈ Ioo yG0 (B.Ymax τ) := by
    refine ⟨?_, ?_⟩
    · have := hs.1
      unfold yG0
      rwa [Real.log_lt_iff_lt_exp (by norm_num)] at this
    · have hpos : 0 < B.Ymax τ := by unfold BSData.Ymax; positivity
      have := hs.2
      rwa [Real.lt_log_iff_exp_lt hpos] at this
  have hVd : DifferentiableAt ℝ (SA.D1.Vsl B τ) s :=
    (((fexp_contDiffOn hsm hτ).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp))
  have hcomp : HasDerivAt (fun z => SA.D1.Vsl B τ (Real.log z)) (deriv (SA.D1.Vsl B τ) s * y⁻¹) y := by
    have h := (hsy ▸ hVd).hasDerivAt.comp y (Real.hasDerivAt_log hy0.ne')
    rw [hsy] at h
    exact h
  have hev : B.f τ =ᶠ[nhds y] fun z => SA.D1.Vsl B τ (Real.log z) := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    simp [SA.D1.Vsl, Real.exp_log (show (0 : ℝ) < z from hz)]
  have hfd : HasDerivAt (B.f τ) (deriv (SA.D1.Vsl B τ) s * y⁻¹) y := hcomp.congr_of_eventuallyEq hev
  have hnhds : Icc yG0 (B.Ymax τ) ∈ nhds y := Icc_mem_nhds hyI.1 hyI.2
  have hfD : B.fD τ y = y * deriv (B.f τ) y := by
    unfold BSData.fD slopeD
    rw [derivWithin_of_mem_nhds hnhds]
    rfl
  rw [hfD, hfd.deriv]
  field_simp

/-- **`hbox` of `outerCoefPt_of_box`** from `zoneIIIBox_input`, `smooth_input` and `U1s_abs_le`. -/
theorem outerBox_of_inputs {B : BSData} {σ t : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t)
    (hle : B.lam t ≤ B.lam1) (hα : |B.alpha B.τ₁| ≤ alpha1) (hsm : smooth_input B σ)
    (hZ : zoneIIIBox_input B σ) (ht : t ∈ Icc B.τ₁ σ) :
    ∀ s ∈ Ioo (outLo B t) (supTop B t), ∃ I : Set ℝ, IsOpen I ∧ s ∈ I ∧
      ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I ∧ |SA.D1.Vsl B t s| ≤ 3 / 20 ∧
      |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100 ∧ |U1s B t s| ≤ 9 / 100 := by
  intro s hs
  have hsub := supp_subset hl h1
  have hlo : Real.log 28 < s := by
    refine lt_of_le_of_lt (Real.log_le_log (by norm_num) ?_) hs.1
    rw [le_div_iff₀ hl]; nlinarith
  have hI : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) := hsub ⟨hlo, hs.2⟩
  have hy0 : 0 < Real.exp s := Real.exp_pos s
  have hr0 : rChi * B.lam1 ≤ B.lam t * Real.exp s := by
    have h := hs.1
    rw [outLo, Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hl] at h
    show 253 * B.lam1 ≤ _
    nlinarith
  have hr : B.lam t * Real.exp s ≤ 379.5 * B.lam1 := by
    have h := hs.2
    rw [supTop, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hl] at h
    nlinarith
  obtain ⟨hf, hfD, -⟩ := hZ t ht (Real.exp s) hr0 hr
  refine ⟨Ioo (Real.log 14) (Real.log (B.Ymax t)), isOpen_Ioo, hI,
    (fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self, (show |B.f t (Real.exp s)| ≤ 3 / 20 from hf.trans (by norm_num)), ?_,
    U1s_abs_le h1 hl hα hs.2.le⟩
  rw [deriv_Vsl_eq_fD h1 hl hsm ht hI]
  exact hfD.trans (by norm_num)

/-- **`InnerPtHyp` at one time** from `uBox_core` etc. -/
theorem innerPtHyp_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ t : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (ht : t ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ t ρ) : InnerPtHyp B ρ t := by
  have hIn' := hIn
  obtain ⟨h1, hα, -, -, hpos, hF, hab, hαm, hsm, -⟩ := hIn'
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  have hanti : AntitoneOn B.lam (Icc B.τ₁ t) :=
    (lam_antitoneOn hF hpos hab).mono (Icc_subset_Icc_right ht.2)
  have hY : ∀ s ∈ Ioo (Real.log 28) (Real.log 56), s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
    intro s hs
    refine ⟨lt_trans (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_trans hs.2 ?_⟩
    unfold BSData.Ymax
    exact Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hl]; nlinarith)
  have hY' : ∀ s ∈ Icc (Real.log 28) (Real.log 56), s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
    intro s hs
    refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_of_le_of_lt hs.2 ?_⟩
    unfold BSData.Ymax
    exact Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hl]; nlinarith)
  refine ⟨h1, hl, hle, rho_ge56_of_launched hL hanti hle, ?_, ?_⟩
  · intro s hs
    exact ((vexp_contDiffOn hsm ht h1 hl).contDiffAt (isOpen_Ioo.mem_nhds (hY' s hs))).of_le
      (WithTop.coe_le_coe.2 le_top)
  · intro s hs
    have hI := hY s hs
    have hy0 : 0 < Real.exp s := Real.exp_pos s
    have h28 : 28 ≤ Real.exp s := by
      have := hs.1
      rw [Real.log_lt_iff_lt_exp (by norm_num)] at this
      exact this.le
    have h56 : Real.exp s ≤ 56 := by
      have := hs.2
      rw [Real.lt_log_iff_exp_lt (by norm_num)] at this
      exact this.le
    obtain ⟨hf, hfD, hv, hz1, hU⟩ := uBox_core hBS hIn ht h28 (by linarith)
    refine ⟨Ioo (Real.log 14) (Real.log (B.Ymax t)), isOpen_Ioo, hI,
      (fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self,
      (show |B.f t (Real.exp s)| ≤ 11 / 100 by norm_num at hf ⊢; exact hf), ?_, hU h56, ?_, ?_⟩
    · rw [deriv_Vsl_eq_fD h1 hl hsm ht hI]; exact hfD.trans (by norm_num)
    · show |sDer 0 (B.v t) s| ≤ 11 / 100
      rw [sDer_zero]; exact hv.trans (by norm_num)
    · show |sDer 1 (B.v t) s| ≤ 267 / 500
      have := hz1
      rw [Real.log_exp] at this
      exact this.trans (by norm_num)

/-- **`InnerHyps`** from `uBox_core`, `rho_ge56_of_launched`: every time of `(τρ, σ)` with `ρ` launched, `τρ ≥ τ₁`. -/
theorem innerHyps_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ τρ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hτρ : B.τ₁ ≤ τρ)
    (hL : ∀ t ∈ Ioo τρ σ, Launched B.lam1 B.lam B.τ₁ t ρ) : InnerHyps B ρ τρ σ :=
  fun t ht => innerPtHyp_of_inputs hBS hIn ⟨hτρ.trans ht.1.le, ht.2.le⟩ (hL t ht)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.OC.outerBox_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerBox_of_inputs

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.OC.innerHyps_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms innerHyps_of_inputs

end CWFlow.Hairclip.Step3.LemmaU.PU.OC
