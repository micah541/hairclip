import CWFlow.Hairclip.SAD1.TheoremT
import CWFlow.Hairclip.SAProof.Leaf

/-!
# Sonnet S2: proof of `SA_rampBoxT_statement`

Statement unchanged (`SAD1/TheoremT.lean:73`).  Route: the chart identity `ChartIdC` at levels 0 and 1 gives
the `z^A_0`, `z^A_1` bounds for `y ∈ (14, 28]`; the endpoint `y = 14` is reached by continuity (closure of
`Ioc 14 28`), using the strict numerical gaps of `SA_leaf_holds`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open TR Conv

/-- The two cases of `sDer 1` of `σ ↦ w′(σ + c) + d σ`. -/
theorem sDer1_shift_case (w d : ℝ → ℝ) (c σ : ℝ) (hσ : 0 < σ) (hd : DifferentiableAt ℝ d σ) :
    (DifferentiableAt ℝ (deriv w) (σ + c) ∧
      sDer 1 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) =
        σ * iteratedDeriv 2 w (σ + c) + sDer 1 d (Real.log σ)) ∨
    sDer 1 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) = 0 := by
  have hdd : HasDerivAt (fun s : ℝ => d (Real.exp s)) (deriv d σ * σ) (Real.log σ) := by
    have h1 : HasDerivAt d (deriv d σ) (Real.exp (Real.log σ)) := by
      rw [Real.exp_log hσ]; exact hd.hasDerivAt
    have h2 := h1.comp (Real.log σ) (Real.hasDerivAt_exp _)
    rwa [Real.exp_log hσ] at h2
  by_cases h : DifferentiableAt ℝ (deriv w) (σ + c)
  · left
    refine ⟨h, ?_⟩
    have he : HasDerivAt (fun s : ℝ => Real.exp s + c) σ (Real.log σ) := by
      have := (Real.hasDerivAt_exp (Real.log σ)).add_const c
      rwa [Real.exp_log hσ] at this
    have hw : HasDerivAt (deriv w) (deriv (deriv w) (σ + c)) (Real.exp (Real.log σ) + c) := by
      rw [Real.exp_log hσ]; exact h.hasDerivAt
    have h1 : HasDerivAt (deriv w ∘ fun s : ℝ => Real.exp s + c)
        (deriv (deriv w) (σ + c) * σ) (Real.log σ) := HasDerivAt.comp (Real.log σ) hw he
    have h2 : iteratedDeriv 2 w (σ + c) = deriv (deriv w) (σ + c) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
    have e1 : sDer 1 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) =
        deriv (deriv w) (σ + c) * σ + deriv d σ * σ := by
      simp only [sDer, iteratedDeriv_one]
      exact (h1.add hdd).deriv
    have e2 : sDer 1 d (Real.log σ) = deriv d σ * σ := by
      simp only [sDer, iteratedDeriv_one]
      exact hdd.deriv
    rw [e1, e2, h2]; ring
  · right
    have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ => deriv w (Real.exp s + c) + d (Real.exp s))
        (Real.log σ) := by
      intro hdiff
      have hg : DifferentiableAt ℝ (fun s : ℝ => deriv w (Real.exp s + c)) (Real.log σ) := by
        have := hdiff.sub hdd.differentiableAt
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        simp
      have hl : DifferentiableAt ℝ (fun x : ℝ => Real.log (x - c)) (σ + c) :=
        (differentiableAt_id.sub_const c).log (by simp; exact hσ.ne')
      have hg' : DifferentiableAt ℝ (fun s : ℝ => deriv w (Real.exp s + c))
          ((fun x : ℝ => Real.log (x - c)) (σ + c)) := by
        simpa using hg
      have hcomp := hg'.comp (σ + c) hl
      have hev : (fun x : ℝ => deriv w (Real.exp (Real.log (x - c)) + c)) =ᶠ[𝓝 (σ + c)] deriv w := by
        have : ∀ᶠ x in 𝓝 (σ + c), c < x := Ioi_mem_nhds (by linarith)
        filter_upwards [this] with x hx
        rw [Real.exp_log (by linarith)]
        simp
      exact h (hcomp.congr_of_eventuallyEq hev.symm)
    simp only [sDer, iteratedDeriv_one]
    exact deriv_zero_of_not_differentiableAt hnd

theorem ws19_val : ws19 = 1 / 524288 := rfl

theorem dRamp1_nonneg : 0 ≤ dRamp 1 := by norm_num [dRamp, dR1]

theorem M1b_nonneg : 0 ≤ M1ver * (28 + ws19) / 28 := by
  rw [ws19_val]; norm_num [M1ver]

/-- The ramp values for `y ∈ (14, 28]`, from the chart identity at levels 0, 1. -/
theorem ramp_interior (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ)
    (hα : |B.alpha τ| ≤ alpha1) (hD : DProfFactsC (-S.sigmaTip) D)
    (hR : RampChartC (-S.sigmaTip) D B τ)
    (hw : ∀ x ∈ Icc (14 - ws19 + -S.sigmaTip) (28 + ws19 + -S.sigmaTip),
      |deriv (B.w D τ) x| ≤ sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ M1ver / 28)
    (y : ℝ) (hy : y ∈ Ioc (14 : ℝ) 28) :
    |B.vA τ y| ≤ sI1 + dRamp 0 + chiRamp 0 ∧
    |sDer 1 (B.vA τ) (Real.log y)| ≤ M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 := by
  obtain ⟨W, hcov, hprop, -, -⟩ := hR
  obtain ⟨σ, hσ, hY⟩ := hcov y ⟨hy.1.le, hy.2⟩
  obtain ⟨-, -, hid, -, -, -, hχ, -, -, -, -⟩ := hprop σ hσ
  have hσ1 : (14 : ℝ) - ws19 ≤ σ := hσ.1
  have hσ2 : σ ≤ 28 + ws19 := hσ.2
  have hws : ws19 = 1 / 524288 := ws19_val
  have hσpos : 0 < σ := by rw [hws] at hσ1; linarith
  have hy0 : 0 < y := by linarith [hy.1]
  obtain ⟨h0, h1, -, -⟩ := hid (by rw [hY]; exact hy.1)
  rw [hY] at h0 h1
  have hx : σ + -S.sigmaTip ∈ Icc (14 - ws19 + -S.sigmaTip) (28 + ws19 + -S.sigmaTip) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hw1, hw2⟩ := hw _ hx
  have hd0 := hD.ramp (B.alpha τ) hα 0 σ hσ
  have hd1 := hD.ramp (B.alpha τ) hα 1 σ hσ
  have hd0' : |dProfC D (B.alpha τ) (-S.sigmaTip) σ| ≤ dRamp 0 := by
    simpa [sDer_zero, Real.exp_log hσpos] using hd0
  have hd1' : |sDer 1 (dProfC D (B.alpha τ) (-S.sigmaTip)) (Real.log σ)| ≤ dRamp 1 := by
    simpa using hd1
  have hdiff : DifferentiableAt ℝ (dProfC D (B.alpha τ) (-S.sigmaTip)) σ :=
    ((dProfC_contDiffOn D (B.alpha τ) (-S.sigmaTip)).contDiffAt (Ioi_mem_nhds hσpos)).differentiableAt
      (by norm_num)
  constructor
  · simp only [sDer_zero, Real.exp_log hy0, Real.exp_log hσpos] at h0
    rw [h0]
    have := abs_add_three (deriv (B.w D τ) (σ + -S.sigmaTip)) (dProfC D (B.alpha τ) (-S.sigmaTip) σ)
      (W.χ 0 σ)
    linarith [hχ 0]
  · rw [h1]
    rcases sDer1_shift_case (B.w D τ) (dProfC D (B.alpha τ) (-S.sigmaTip)) (-S.sigmaTip) σ hσpos
      hdiff with ⟨-, he⟩ | he
    · rw [he]
      have hσw : |σ * iteratedDeriv 2 (B.w D τ) (σ + -S.sigmaTip)| ≤ M1ver * (28 + ws19) / 28 := by
        rw [abs_mul, abs_of_pos hσpos]
        calc σ * |iteratedDeriv 2 (B.w D τ) (σ + -S.sigmaTip)|
            ≤ (28 + ws19) * (M1ver / 28) :=
              mul_le_mul hσ2 hw2 (abs_nonneg _) (by rw [hws]; norm_num)
          _ = M1ver * (28 + ws19) / 28 := by ring
      have := abs_add_three (σ * iteratedDeriv 2 (B.w D τ) (σ + -S.sigmaTip))
        (sDer 1 (dProfC D (B.alpha τ) (-S.sigmaTip)) (Real.log σ)) (W.χ 1 σ)
      linarith [hχ 1, hd1']
    · rw [he, zero_add]
      linarith [hχ 1, dRamp1_nonneg, M1b_nonneg]

theorem chiRamp1_nonneg : 0 ≤ chiRamp 1 := by norm_num [chiRamp, chiR1]

theorem Uprof_abs_le (α y : ℝ) (hα : |α| ≤ alpha1) (hy0 : 0 ≤ y) (hy : y ≤ 28) :
    |Uprof α y| ≤ cU * alpha1 * (28 : ℝ) ^ pExp := by
  unfold Uprof
  have hc : (0 : ℝ) < cU := by norm_num [cU]
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have hyp : y ^ pExp ≤ (28 : ℝ) ^ pExp := Real.rpow_le_rpow hy0 hy hp
  have hyp0 : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0 _
  have ha0 : 0 ≤ alpha1 := (abs_nonneg α).trans hα
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hyp0]
  calc cU * |α| * y ^ pExp ≤ cU * alpha1 * y ^ pExp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hc.le) hyp0
    _ ≤ cU * alpha1 * (28 : ℝ) ^ pExp := mul_le_mul_of_nonneg_left hyp (mul_nonneg hc.le ha0)

/-- **Theorem A:thm:A (d), true reading.** -/
theorem SA_rampBoxT_holds : SA_rampBoxT_statement := by
  intro S D B τ hF hY hα hD hR hw y hy
  obtain ⟨-, -, -, -, -, -, -, -, hl1, hl2, hl3, hl4⟩ := SA_leaf_holds
  have hl700 : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl28 : Real.log 14 < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl2870 : Real.log 28 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hcl14 : closure (Ioc (14 : ℝ) 28) = Icc 14 28 := closure_Ioc (by norm_num)
  have hI := ramp_interior S D B τ hα hD hR hw
  -- `f` is `C²` on `[14, 700]`
  have hfcd : ContDiffOn ℝ 2 (B.f τ) (Icc (14 : ℝ) 700) := by
    have hlog : ContDiffOn ℝ 2 Real.log (Icc (14 : ℝ) 700) :=
      Real.contDiffOn_log.mono (fun x hx => by
        have : (14 : ℝ) ≤ x := hx.1
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h; linarith)
    have hmaps : MapsTo Real.log (Icc (14 : ℝ) 700) (Icc (Real.log 14) (Real.log 700)) :=
      fun x hx => ⟨Real.log_le_log (by norm_num) hx.1, Real.log_le_log (by linarith [hx.1]) hx.2⟩
    refine (hF.comp hlog hmaps).congr (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp [Function.comp, Real.exp_log hx0]
  -- Part A: `|v_A| ≤ b0` on `[14, 28]` (closure from `(14, 28]`)
  have hUc : ContinuousOn (fun y => Uprof (B.alpha τ) y) (Icc (14 : ℝ) 28) := by
    unfold Uprof
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const (fun x _ => Or.inr (by norm_num [pExp])) :
        ContinuousOn (fun y : ℝ => y ^ pExp) _)
  have hvC : ContinuousOn (B.vA τ) (Icc (14 : ℝ) 28) :=
    (hfcd.continuousOn.mono (Icc_subset_Icc le_rfl (by norm_num))).sub hUc
  have hA : ∀ y ∈ Icc (14 : ℝ) 28, |B.vA τ y| ≤ sI1 + dRamp 0 + chiRamp 0 := by
    intro y hy'
    refine le_on_closure (f := fun y => |B.vA τ y|) (g := fun _ => sI1 + dRamp 0 + chiRamp 0)
      (s := Ioc (14 : ℝ) 28) (fun x hx => (hI x hx).1) ?_ continuousOn_const
      (by rw [hcl14]; exact hy')
    rw [hcl14]; exact hvC.abs
  -- Part B: `|sDer 1 v_A| ≤ b1` on `[14, 28]` (closure in `s = log y`)
  have hUs : ContDiff ℝ 2 (fun s : ℝ => Uprof (B.alpha τ) (Real.exp s)) := by
    unfold Uprof
    exact contDiff_const.mul (Real.contDiff_exp.rpow_const_of_ne (fun x => (Real.exp_pos x).ne'))
  have hV : ContDiffOn ℝ 2 (fun s : ℝ => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    hF.sub hUs.contDiffOn
  have hDv : ContinuousOn
      (derivWithin (fun s : ℝ => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
      (Icc (Real.log 14) (Real.log 700)) :=
    hV.continuousOn_derivWithin (uniqueDiffOn_Icc hl700) (by norm_num)
  have hdw : ∀ s ∈ Ioc (Real.log 14) (Real.log 28),
      |derivWithin (fun s : ℝ => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s| ≤
        M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 := by
    intro s hs
    have hy1 : (14 : ℝ) < Real.exp s := (Real.log_lt_iff_lt_exp (by norm_num)).1 hs.1
    have hy2 : Real.exp s ≤ 28 := (Real.le_log_iff_exp_le (by norm_num)).1 hs.2
    have hs700 : s < Real.log 700 := lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by norm_num))
    have hdiffV : DifferentiableAt ℝ (fun s : ℝ => B.vA τ (Real.exp s)) s :=
      ((hV.differentiableOn (by norm_num)) s ⟨hs.1.le, hs700.le⟩).differentiableAt
        (Icc_mem_nhds hs.1 hs700)
    have h1 := (hI (Real.exp s) ⟨hy1, hy2⟩).2
    rw [Real.log_exp] at h1
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs700)]
    simpa [sDer, iteratedDeriv_one] using h1
  have hdw' : ∀ s ∈ Icc (Real.log 14) (Real.log 28),
      |derivWithin (fun s : ℝ => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s| ≤
        M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 := by
    intro s hs
    have hcl : closure (Ioc (Real.log 14) (Real.log 28)) = Icc (Real.log 14) (Real.log 28) :=
      closure_Ioc hl28.ne
    refine le_on_closure
      (f := fun s => |derivWithin (fun s : ℝ => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s|)
      (g := fun _ => M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1)
      (s := Ioc (Real.log 14) (Real.log 28)) hdw ?_ continuousOn_const (by rw [hcl]; exact hs)
    rw [hcl]
    exact (hDv.mono (Icc_subset_Icc le_rfl hl2870)).abs
  have hB : ∀ y ∈ Icc (14 : ℝ) 28,
      |sDer 1 (B.vA τ) (Real.log y)| ≤ M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 := by
    intro y hy'
    have hy0 : 0 < y := by linarith [hy'.1]
    have hs : Real.log y ∈ Icc (Real.log 14) (Real.log 28) :=
      ⟨Real.log_le_log (by norm_num) hy'.1, Real.log_le_log hy0 hy'.2⟩
    have hb1nn : 0 ≤ M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 := by
      linarith [dRamp1_nonneg, M1b_nonneg, chiRamp1_nonneg]
    simp only [sDer, iteratedDeriv_one]
    by_cases hd : DifferentiableAt ℝ (fun s : ℝ => B.vA τ (Real.exp s)) (Real.log y)
    · rw [← hd.derivWithin ((uniqueDiffOn_Icc hl700) _ ⟨hs.1, hs.2.trans hl2870⟩)]
      exact hdw' _ hs
    · rw [deriv_zero_of_not_differentiableAt hd]
      simpa using hb1nn
  -- Part C: `f_D = y f_y`
  have hfDeq : ∀ y ∈ Icc (14 : ℝ) 28,
      B.fD τ y = y * derivWithin (B.f τ) (Icc (14 : ℝ) 700) y := by
    intro y hy'
    have hYm : Icc (14 : ℝ) 700 = Icc 14 (B.Ymax τ) ∩ Iic 700 := by
      ext x
      simp only [mem_Icc, mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hY⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    show y * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y = _
    rw [hYm, derivWithin_inter (Iic_mem_nhds (by linarith [hy'.2]))]
    rfl
  have hfDc : ContinuousOn (B.fD τ) (Icc (14 : ℝ) 28) := by
    have h1 : ContinuousOn (derivWithin (B.f τ) (Icc (14 : ℝ) 700)) (Icc 14 700) :=
      hfcd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
    have h2 : ContinuousOn (fun y => y * derivWithin (B.f τ) (Icc (14 : ℝ) 700) y) (Icc 14 28) :=
      continuousOn_id.mul (h1.mono (Icc_subset_Icc le_rfl (by norm_num)))
    exact h2.congr (fun y hy' => hfDeq y hy')
  have hrel : ∀ y ∈ Ioc (14 : ℝ) 28,
      B.fD τ y = sDer 1 (B.vA τ) (Real.log y) + pExp * Uprof (B.alpha τ) y := by
    intro y hy'
    have hy0 : 0 < y := by linarith [hy'.1]
    have hyI : y ∈ Icc (14 : ℝ) 700 := ⟨hy'.1.le, by linarith [hy'.2]⟩
    have hyint : Icc (14 : ℝ) 700 ∈ 𝓝 y := Icc_mem_nhds hy'.1 (by linarith [hy'.2])
    have hfd : DifferentiableAt ℝ (B.f τ) y :=
      ((hfcd.differentiableOn (by norm_num)) y hyI).differentiableAt hyint
    have hF' : HasDerivAt (fun s : ℝ => B.f τ (Real.exp s)) (deriv (B.f τ) y * y) (Real.log y) := by
      have h1 : HasDerivAt (B.f τ) (deriv (B.f τ) y) (Real.exp (Real.log y)) := by
        rw [Real.exp_log hy0]; exact hfd.hasDerivAt
      have h2 := h1.comp (Real.log y) (Real.hasDerivAt_exp _)
      rwa [Real.exp_log hy0] at h2
    have hU' : HasDerivAt (fun s : ℝ => Uprof (B.alpha τ) (Real.exp s))
        (pExp * Uprof (B.alpha τ) y) (Real.log y) := by
      have heq : (fun s : ℝ => Uprof (B.alpha τ) (Real.exp s)) =
          fun s => cU * B.alpha τ * Real.exp (s * pExp) := by
        funext s; simp only [Uprof]; rw [Real.exp_mul]
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => s * pExp) pExp (Real.log y) := by
        simpa using (hasDerivAt_id (Real.log y)).mul_const pExp
      have h2 := h1.exp.const_mul (cU * B.alpha τ)
      refine h2.congr_deriv ?_
      simp only [Uprof]
      rw [Real.rpow_def_of_pos hy0]; ring
    have hV' : HasDerivAt (fun s : ℝ => B.vA τ (Real.exp s))
        (deriv (B.f τ) y * y - pExp * Uprof (B.alpha τ) y) (Real.log y) := hF'.sub hU'
    have hsd : sDer 1 (B.vA τ) (Real.log y) = deriv (B.f τ) y * y - pExp * Uprof (B.alpha τ) y := by
      simp only [sDer, iteratedDeriv_one]; exact hV'.deriv
    rw [hfDeq y ⟨hy'.1.le, hy'.2⟩, derivWithin_of_mem_nhds hyint, hsd]; ring
  have hfD : ∀ y ∈ Icc (14 : ℝ) 28, |B.fD τ y| ≤
      (M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1) + pExp * (cU * alpha1 * (28 : ℝ) ^ pExp) := by
    intro y hy'
    refine le_on_closure (f := fun y => |B.fD τ y|)
      (g := fun _ => (M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1) +
        pExp * (cU * alpha1 * (28 : ℝ) ^ pExp))
      (s := Ioc (14 : ℝ) 28) ?_ ?_ continuousOn_const (by rw [hcl14]; exact hy')
    · intro x hx
      have hx' : x ∈ Icc (14 : ℝ) 28 := ⟨hx.1.le, hx.2⟩
      show |B.fD τ x| ≤ _
      rw [hrel x hx]
      have h1 := hB x hx'
      have h2 := Uprof_abs_le (B.alpha τ) x hα (by linarith [hx.1]) hx.2
      have hp : 0 ≤ pExp := by norm_num [pExp]
      have h3 := abs_add_le (sDer 1 (B.vA τ) (Real.log x)) (pExp * Uprof (B.alpha τ) x)
      rw [abs_mul, abs_of_nonneg hp] at h3
      linarith [mul_le_mul_of_nonneg_left h2 hp]
    · rw [hcl14]; exact hfDc.abs
  -- Assemble the strict box
  unfold BoxAtStrict
  refine ⟨?_, lt_of_le_of_lt (hfD y hy) hl4, lt_of_le_of_lt (hA y hy) hl2,
    lt_of_le_of_lt (hB y hy) hl3⟩
  have hU := Uprof_abs_le (B.alpha τ) y hα (by linarith [hy.1]) hy.2
  have hfeq : B.f τ y = B.vA τ y + Uprof (B.alpha τ) y := by simp [BSData.vA]
  rw [hfeq]
  have h3 := abs_add_le (B.vA τ y) (Uprof (B.alpha τ) y)
  linarith [hA y hy]

end CWFlow.Hairclip.Step3.SA.D1

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_rampBoxT_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Step3.SA.D1.SA_rampBoxT_holds
