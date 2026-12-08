import CWFlow.Hairclip.MaxCDF
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# C-1 §2: Normalized-arclength tangent-angle PDE (`C1_identification_v44.tex`, eq. `C1:eq:P1` & Lemma `C1:lem:gauge`)

Formalizes Step 4's normalized-arclength gauge equation (`C1:eq:P1`):
`th_σ = −th'''' − th'' − (v² + v³/3)' + (1 + v) P(w² − ⟨w²⟩)` (`v = th'`, `w = th''`)
and proves the exact symbolic & parity identities Y2–Y7 (`C1_sym.py`) for arbitrary smooth `2π`-periodic odd functions
(eliminating gap item 6 of `C1_identification_v44.tex:183`, where parity/mean-zero of `∫₀^α (w² − ⟨w²⟩)` was checked
only on degree-3 trigonometric polynomials).
-/

open Set Real MeasureTheory intervalIntegral Function
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.C1

/-- Mean `(1 / 2π) ∫₀^{2π} f(α) dα` over one `2π`-period. -/
def meanPer (f : ℝ → ℝ) : ℝ := (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f α

/-- Step 4's zero-mean antiderivative operator `P(f)(α) = ∫₀^α f(u) du − ⟨∫₀^· f⟩`. -/
def antiZeroMean (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..α, f u) - meanPer (fun β => ∫ u in (0 : ℝ)..β, f u)

/-- Cubic/quadratic local flux `g(v) = v² + v³/3` of `C1:eq:P1`. -/
def nlFlux (v : ℝ) : ℝ := v ^ 2 + v ^ 3 / 3

/-- Nonlinearity `N(th) = −(v² + v³/3)' + (1 + v) P(w² − ⟨w²⟩)` of `C1:eq:P1`, with `v = th'`, `w = th''`. -/
def P1Nl (th : ℝ → ℝ) (α : ℝ) : ℝ :=
  -deriv (fun β => nlFlux (deriv th β)) α +
    (1 + deriv th α) * antiZeroMean (fun β => iteratedDeriv 2 th β ^ 2 - meanPer (fun γ => iteratedDeriv 2 th γ ^ 2)) α

/-- Full right-hand side `−th'''' − th'' + N(th)` of Step 4's P1 equation (`C1:eq:P1`). -/
def P1RHS (th : ℝ → ℝ) (α : ℝ) : ℝ :=
  -iteratedDeriv 4 th α - iteratedDeriv 2 th α + P1Nl th α

/-! ### General parity & periodic-integral identities (closing C-1 gap item 6 for all continuous periodic functions) -/

/-- Any continuous odd `2π`-periodic function has zero mean on `[0, 2π]`. -/
theorem meanPer_eq_zero_of_odd_periodic {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f (2 * Real.pi))
    (hodd : ∀ α, f (-α) = -f α) : meanPer f = 0 := by
  unfold meanPer
  suffices h0 : (∫ α in (0 : ℝ)..(2 * Real.pi), f α) = 0 by rw [h0, mul_zero]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  simp only [zero_add] at hshift
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Real.pi) 0) (hf.intervalIntegrable 0 Real.pi)]
  have hleft : (∫ α in (-Real.pi)..0, f α) = ∫ α in (0 : ℝ)..Real.pi, f (-α) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
    simp only [neg_zero] at hcomp
    exact hcomp.symm
  have hneg : (∫ α in (0 : ℝ)..Real.pi, f (-α)) = -∫ α in (0 : ℝ)..Real.pi, f α := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  rw [hleft, hneg, neg_add_cancel]

/-- Y6b–d (`C1_sym.py:98–102`, proved for *every* continuous even `2π`-periodic zero-mean function `g`):
`F(α) = ∫₀^α g(u) du` is odd, `2π`-periodic, and has zero mean, hence `antiZeroMean g α = ∫₀^α g(u) du`. -/
theorem antiZeroMean_eq_integral_of_even_zero_mean {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g (2 * Real.pi)) (heven : ∀ α, g (-α) = g α) (hmean : meanPer g = 0) (α : ℝ) :
    antiZeroMean g α = ∫ u in (0 : ℝ)..α, g u := by
  have hint0 : (∫ u in (0 : ℝ)..(2 * Real.pi), g u) = 0 := by
    unfold meanPer at hmean
    have h2pi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero Real.two_pi_pos.ne'
    exact (mul_eq_zero.1 hmean).resolve_left h2pi
  set F : ℝ → ℝ := fun β => ∫ u in (0 : ℝ)..β, g u with hF_def
  have hFc : Continuous F := intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have hFodd : ∀ β, F (-β) = -F β := by
    intro β
    simp only [hF_def]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := β)
    simp only [neg_zero, heven] at hcomp
    rw [intervalIntegral.integral_symm (-β) 0, hcomp]
  have hFper : Periodic F (2 * Real.pi) := by
    intro β
    simp only [hF_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 β) (hg.intervalIntegrable β (β + 2 * Real.pi))]
    have hshift := hper.intervalIntegral_add_eq β 0
    simp only [zero_add] at hshift
    rw [hshift, hint0, add_zero]
  unfold antiZeroMean
  rw [show (fun β => ∫ u in (0 : ℝ)..β, g u) = F from rfl, meanPer_eq_zero_of_odd_periodic hFc hFper hFodd, sub_zero]

/-- Subtracting `meanPer f` produces a zero-mean function on `[0, 2π]`. -/
theorem meanPer_sub_meanPer {f : ℝ → ℝ} (hf : Continuous f) :
    meanPer (fun α => f α - meanPer f) = 0 := by
  unfold meanPer
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.two_pi_pos.ne']
  ring

/-! ### Identities Y3, Y5a, Y5b (`C1_sym.py:68–89`) -/

/-- Y3 (`C1_sym.py:68`): `d/dα [(1 + th') th''] = (1 + th') th''' + (th'')²`. -/
theorem hasDerivAt_one_add_v_mul_w {th : ℝ → ℝ} (hth : ContDiff ℝ 3 th) (α : ℝ) :
    HasDerivAt (fun β => (1 + deriv th β) * iteratedDeriv 2 th β)
      ((1 + deriv th α) * iteratedDeriv 3 th α + iteratedDeriv 2 th α ^ 2) α := by
  have hd1 : HasDerivAt (deriv th) (iteratedDeriv 2 th α) α := by
    have h1 := (hth.differentiable_iteratedDeriv 1 (by norm_num) α).hasDerivAt
    rw [iteratedDeriv_one] at h1
    rwa [show iteratedDeriv 2 th α = deriv (deriv th) α by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hd2 : HasDerivAt (iteratedDeriv 2 th) (iteratedDeriv 3 th α) α := by
    have h2 := (hth.differentiable_iteratedDeriv 2 (by norm_num) α).hasDerivAt
    rwa [show iteratedDeriv 3 th α = deriv (iteratedDeriv 2 th) α by rw [iteratedDeriv_succ]]
  have hprod := ((hasDerivAt_const α (1 : ℝ)).add hd1).mul hd2
  refine hprod.congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- Y5b (`C1_sym.py:88`): `(1 + th')² th'' = th'' + d/dα (v² + v³/3)`. -/
theorem one_add_v_sq_mul_w {th : ℝ → ℝ} (hth : ContDiff ℝ 2 th) (α : ℝ) :
    (1 + deriv th α) ^ 2 * iteratedDeriv 2 th α =
      iteratedDeriv 2 th α + deriv (fun β => nlFlux (deriv th β)) α := by
  have hd1 : HasDerivAt (deriv th) (iteratedDeriv 2 th α) α := by
    have h1 := (hth.differentiable_iteratedDeriv 1 (by norm_num) α).hasDerivAt
    rw [iteratedDeriv_one] at h1
    rwa [show iteratedDeriv 2 th α = deriv (deriv th) α by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hflux : HasDerivAt nlFlux ((2 * deriv th α + deriv th α ^ 2)) (deriv th α) := by
    unfold nlFlux
    have h2 := (hasDerivAt_pow 2 (deriv th α))
    have h3 := (hasDerivAt_pow 3 (deriv th α)).div_const 3
    refine (h2.add h3).congr_deriv ?_
    ring
  rw [show (fun β => nlFlux (deriv th β)) = nlFlux ∘ deriv th from rfl, (hflux.comp α hd1).deriv]
  ring

/-- Oddness of `th` forces `th''(0) = 0` (`Y6e`, `C1_sym.py:103`) and `th''` odd. -/
theorem iteratedDeriv_two_even_odd {th : ℝ → ℝ} (hth : ContDiff ℝ 2 th) (hodd : ∀ α, th (-α) = -th α) :
    (∀ α, iteratedDeriv 2 th (-α) = -iteratedDeriv 2 th α) ∧ iteratedDeriv 2 th 0 = 0 := by
  have hd1_even : ∀ α, deriv th (-α) = deriv th α := by
    intro α
    have h1 : HasDerivAt (fun x => th (-x)) (deriv th (-α) * (-1)) α :=
      (hth.differentiable (by norm_num) (-α)).hasDerivAt.comp α (hasDerivAt_id α).neg
    have h2 : HasDerivAt (fun x => -th x) (-deriv th α) α :=
      (hth.differentiable (by norm_num) α).hasDerivAt.neg
    have heq : (fun x => th (-x)) = (fun x => -th x) := funext hodd
    rw [heq] at h1
    have := h1.unique h2
    linarith
  have hd2_odd : ∀ α, iteratedDeriv 2 th (-α) = -iteratedDeriv 2 th α := by
    intro α
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hdiff1 : Differentiable ℝ (deriv th) := hth.differentiable_deriv_two
    have h1 : HasDerivAt (fun x => deriv th (-x)) (deriv (deriv th) (-α) * (-1)) α :=
      (hdiff1 (-α)).hasDerivAt.comp α (hasDerivAt_id α).neg
    have h2 : HasDerivAt (deriv th) (deriv (deriv th) α) α := (hdiff1 α).hasDerivAt
    have heq : (fun x => deriv th (-x)) = deriv th := funext hd1_even
    rw [heq] at h1
    have := h1.unique h2
    linarith
  refine ⟨hd2_odd, ?_⟩
  have h0 := hd2_odd 0
  simp only [neg_zero] at h0
  linarith

/-- **Y5a + Y6 (`C1_identification_v44.tex:77–78`)**: for any `C⁴` odd `2π`-periodic `th`, the kinematic normal-flow +
normalized-arclength drift expression `−th'''' − (F + α⟨w²⟩)(1 + th')` with `F(α) = ∫₀^α (1 + th') th'''` equals
`P1RHS th α` identically. -/
theorem kinematic_angle_eq_P1RHS {th : ℝ → ℝ} (hth : ContDiff ℝ 4 th)
    (hper : Periodic th (2 * Real.pi)) (hodd : ∀ α, th (-α) = -th α) (α : ℝ) :
    -iteratedDeriv 4 th α -
      ((∫ u in (0 : ℝ)..α, (1 + deriv th u) * iteratedDeriv 3 th u) +
        α * meanPer (fun γ => iteratedDeriv 2 th γ ^ 2)) * (1 + deriv th α) =
      P1RHS th α := by
  have hth3 : ContDiff ℝ 3 th := hth.of_le (by norm_num)
  have hth2 : ContDiff ℝ 2 th := hth.of_le (by norm_num)
  obtain ⟨hw_odd, hw0⟩ := iteratedDeriv_two_even_odd hth2 hodd
  have hwc : Continuous (iteratedDeriv 2 th) := hth.continuous_iteratedDeriv 2 (by norm_num)
  have hw3c : Continuous (iteratedDeriv 3 th) := hth.continuous_iteratedDeriv 3 (by norm_num)
  have hv_c : Continuous (deriv th) := (hth2.deriv' (n := 1)).continuous
  -- Y3 integrated from 0 to α using `w(0) = 0`:
  have hF : (∫ u in (0 : ℝ)..α, (1 + deriv th u) * iteratedDeriv 3 th u) =
      (1 + deriv th α) * iteratedDeriv 2 th α - ∫ u in (0 : ℝ)..α, iteratedDeriv 2 th u ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun β => (1 + deriv th β) * iteratedDeriv 2 th β)
      (fun β _ => hasDerivAt_one_add_v_mul_w hth3 β)
      ((((continuous_const.add hv_c).mul hw3c).add (hwc.pow 2)).intervalIntegrable 0 α)
    have hi1 : IntervalIntegrable (fun u => (1 + deriv th u) * iteratedDeriv 3 th u) volume 0 α :=
      (((continuous_const (y := (1 : ℝ))).add hv_c).mul hw3c).intervalIntegrable 0 α
    have hi2 : IntervalIntegrable (fun u => iteratedDeriv 2 th u ^ 2) volume 0 α :=
      (hwc.pow 2).intervalIntegrable 0 α
    have hadd := intervalIntegral.integral_add hi1 hi2
    rw [hadd] at hftc
    rw [hw0, mul_zero, sub_zero] at hftc
    linarith
  -- Periodicity of `w = th''`:
  have hw_per : Periodic (iteratedDeriv 2 th) (2 * Real.pi) := by
    have hp1 : Periodic (deriv th) (2 * Real.pi) := by
      intro x
      have h1 : HasDerivAt (fun y => th (y + 2 * Real.pi)) (deriv th (x + 2 * Real.pi)) x :=
        ((hth2.differentiable (by norm_num) (x + 2 * Real.pi)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
      have h2 : HasDerivAt th (deriv th x) x := (hth2.differentiable (by norm_num) x).hasDerivAt
      rw [show (fun y => th (y + 2 * Real.pi)) = th from funext hper] at h1
      exact h1.unique h2
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hdiff1 : Differentiable ℝ (deriv th) := hth2.differentiable_deriv_two
    have h1 : HasDerivAt (fun y => deriv th (y + 2 * Real.pi)) (deriv (deriv th) (x + 2 * Real.pi)) x := by
      simpa [Function.comp_def] using ((hdiff1 (x + 2 * Real.pi)).hasDerivAt.comp x
        ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
    have h2 : HasDerivAt (deriv th) (deriv (deriv th) x) x := (hdiff1 x).hasDerivAt
    rw [show (fun y => deriv th (y + 2 * Real.pi)) = deriv th from funext hp1] at h1
    exact h1.unique h2
  -- Even zero-mean property of `g(β) = w(β)² − ⟨w²⟩`:
  set Wm := meanPer (fun γ => iteratedDeriv 2 th γ ^ 2)
  set g : ℝ → ℝ := fun β => iteratedDeriv 2 th β ^ 2 - Wm
  have hgc : Continuous g := (hwc.pow 2).sub continuous_const
  have hg_per : Periodic g (2 * Real.pi) := fun β => by simp only [g, hw_per β]
  have hg_even : ∀ β, g (-β) = g β := fun β => by simp only [g, hw_odd β, neg_sq]
  have hg_mean : meanPer g = 0 := meanPer_sub_meanPer (hwc.pow 2)
  have hP : antiZeroMean g α = (∫ u in (0 : ℝ)..α, iteratedDeriv 2 th u ^ 2) - α * Wm := by
    rw [antiZeroMean_eq_integral_of_even_zero_mean hgc hg_per hg_even hg_mean α]
    simp only [g]
    have h1 : IntervalIntegrable (fun u => iteratedDeriv 2 th u ^ 2) volume 0 α :=
      (hwc.pow 2).intervalIntegrable 0 α
    have h2 : IntervalIntegrable (fun _ => Wm) volume 0 α := intervalIntegrable_const
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  unfold P1RHS P1Nl
  change -iteratedDeriv 4 th α - ((∫ u in (0 : ℝ)..α, (1 + deriv th u) * iteratedDeriv 3 th u) + α * Wm) *
      (1 + deriv th α) =
    -iteratedDeriv 4 th α - iteratedDeriv 2 th α + (-deriv (fun β => nlFlux (deriv th β)) α +
      (1 + deriv th α) * antiZeroMean g α)
  rw [hF, hP]
  have hy5b := one_add_v_sq_mul_w hth2 α
  linarith

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.C1.meanPer_eq_zero_of_odd_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meanPer_eq_zero_of_odd_periodic
/-- info: 'CWFlow.Hairclip.C1.antiZeroMean_eq_integral_of_even_zero_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms antiZeroMean_eq_integral_of_even_zero_mean
/-- info: 'CWFlow.Hairclip.C1.meanPer_sub_meanPer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meanPer_sub_meanPer
/-- info: 'CWFlow.Hairclip.C1.hasDerivAt_one_add_v_mul_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_one_add_v_mul_w
/-- info: 'CWFlow.Hairclip.C1.one_add_v_sq_mul_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_add_v_sq_mul_w
/-- info: 'CWFlow.Hairclip.C1.iteratedDeriv_two_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDeriv_two_even_odd
/-- info: 'CWFlow.Hairclip.C1.kinematic_angle_eq_P1RHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kinematic_angle_eq_P1RHS

end CWFlow.Hairclip.C1
