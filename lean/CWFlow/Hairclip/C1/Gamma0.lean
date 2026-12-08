import CWFlow.Hairclip.C1.Gamma0Data
import CWFlow.Hairclip.HandOff
import Mathlib.Topology.Order.IntermediateValue

/-!
# C-1 §1: Explicit initial "hair clip" curve `Γ₀` (`C1_identification_v44.tex`, Lemma `C1:lem:G0`)

Defines the initial curve `X⁰(α)` explicitly from the 3,761 exact IEEE-754 dyadic sine modes of `Gamma0Data.lean`
(`s1spec/step4/t2/gamma0_final.json`) plus the `n = 2` closure mode `b₂`, and proves:

1. `exists_b2_closure_zero`: by the Intermediate Value Theorem, opposite signs of the closure integral
   `C(b₂) = ∫₀^π cos(α + th₀(b₂, α)) dα` at `b2_lo_q` and `b2_hi_q` yield a root `b₂* ∈ [b2_lo_q, b2_hi_q]` with
   `closureInt b₂* = 0`;
2. `contDiff_X0Curve`, `deriv_X0Curve_ne_zero`, `norm_deriv_X0Curve`: `X⁰` is `C^∞` with constant non-zero speed
   `|X⁰_α| = L₀ / (2π) > 0`;
3. `X0Curve_symm`: `X⁰(−α) = conj (X⁰(α))` (reflection symmetry across the real axis, fixing `α = 0` and `α = ±π`);
4. `X0Curve_periodic`: whenever `closureInt b₂ = 0`, `X⁰(α + 2π) = X⁰(α)` (`2π`-periodicity);
5. `X0Curve_H6`: `X⁰` satisfies `Step3.H6` at `θ₀ = 0`.

Kept light (no `CWFlow.Curve.N1` / manifold imports); the lift to `Circle → ℂ` and the maximal flow `C1:lem:max` live
in `CWFlow/HairclipGlue/C1Main.lean`.
-/

open Set Real MeasureTheory intervalIntegral Function
open scoped ContDiff ComplexConjugate Topology

noncomputable section

namespace CWFlow.Hairclip.C1

/-- Real value `m · 2^e` of a dyadic mode tuple `(n, m, e)`. -/
def modeCoeff (m e : ℤ) : ℝ := (m : ℝ) * (2 : ℝ) ^ e

/-- Finite sine series `∑ (m · 2^e) sin(n α)` evaluated recursively over a mode list. -/
def sinSum : List (ℕ × ℤ × ℤ) → ℝ → ℝ
  | [] => fun _ => 0
  | (n, m, e) :: rest => fun α => modeCoeff m e * Real.sin ((n : ℝ) * α) + sinSum rest α

theorem contDiff_sinSum (l : List (ℕ × ℤ × ℤ)) : ContDiff ℝ ∞ (sinSum l) := by
  induction l with
  | nil => exact contDiff_const
  | cons p rest ih =>
    rcases p with ⟨n, m, e⟩
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add ih

theorem sinSum_zero (l : List (ℕ × ℤ × ℤ)) : sinSum l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, m, e⟩
    simp [sinSum, ih]

theorem sinSum_neg (l : List (ℕ × ℤ × ℤ)) (α : ℝ) : sinSum l (-α) = -sinSum l α := by
  induction l with
  | nil => simp [sinSum]
  | cons p rest ih =>
    rcases p with ⟨n, m, e⟩
    have hsin : Real.sin ((n : ℝ) * (-α)) = -Real.sin ((n : ℝ) * α) := by
      rw [mul_neg, Real.sin_neg]
    simp only [sinSum, hsin, ih]
    ring

theorem sinSum_periodic (l : List (ℕ × ℤ × ℤ)) : Periodic (sinSum l) (2 * Real.pi) := by
  induction l with
  | nil => intro α; rfl
  | cons p rest ih =>
    rcases p with ⟨n, m, e⟩
    intro α
    have hsin : Real.sin ((n : ℝ) * (α + 2 * Real.pi)) = Real.sin ((n : ℝ) * α) := by
      rw [show (n : ℝ) * (α + 2 * Real.pi) = (n : ℝ) * α + n * (2 * Real.pi) by ring]
      exact Real.sin_periodic.nat_mul n ((n : ℝ) * α)
    simp only [sinSum, hsin, ih α]

/-- `th₀(b₂, α) = b₂ sin(2α) + ∑_{n ≠ 2} b_n sin(nα)`. -/
def th0 (b2 α : ℝ) : ℝ := b2 * Real.sin (2 * α) + sinSum gamma0Modes α

/-- `φ₀(b₂, α) = α + th₀(b₂, α)`. -/
def phi0 (b2 α : ℝ) : ℝ := α + th0 b2 α

/-- Tangent angle `θ₀(b₂, α) = −π/2 + φ₀(b₂, α)` (`C1_identification_v44.tex:39`). -/
def theta0 (b2 α : ℝ) : ℝ := -Real.pi / 2 + phi0 b2 α

/-- Closure functional `C(b₂) = ∫₀^π cos(θ₀(b₂, α) + π/2) dα = ∫₀^π cos(φ₀(b₂, α)) dα`. -/
def closureInt (b2 : ℝ) : ℝ := ∫ α in (0 : ℝ)..Real.pi, Real.cos (phi0 b2 α)

/-- Unit tangent `e^{i θ₀(b₂, α)}` as `exp(θ₀ · I)`. -/
def unitCis (b2 α : ℝ) : ℂ := Complex.exp ((theta0 b2 α : ℂ) * Complex.I)

/-- The initial "hair clip" curve `X⁰(b₂, α) = X₀(0) + (L₀ / 2π) ∫₀^α e^{i θ₀(b₂, u)} du` (`C1_identification_v44.tex:39`). -/
def X0Curve (b2 α : ℝ) : ℂ :=
  ((X0_re_q : ℝ) : ℂ) + (((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..α, unitCis b2 u

theorem L0_pos : (0 : ℝ) < (L0_q : ℝ) := by
  have h : (0 : ℚ) < L0_q := by decide +kernel
  exact_mod_cast h

theorem b2_lo_le_hi : (b2_lo_q : ℝ) ≤ (b2_hi_q : ℝ) := by
  have h : b2_lo_q ≤ b2_hi_q := by decide +kernel
  exact_mod_cast h

theorem contDiff_th0 (b2 : ℝ) : ContDiff ℝ ∞ (th0 b2) :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add (contDiff_sinSum gamma0Modes)

theorem th0_neg (b2 α : ℝ) : th0 b2 (-α) = -th0 b2 α := by
  unfold th0
  rw [show (2 : ℝ) * (-α) = -(2 * α) by ring, Real.sin_neg, sinSum_neg]
  ring

theorem th0_periodic (b2 : ℝ) : Periodic (th0 b2) (2 * Real.pi) := by
  intro α
  unfold th0
  have h2 : Real.sin (2 * (α + 2 * Real.pi)) = Real.sin (2 * α) := by
    rw [show (2 : ℝ) * (α + 2 * Real.pi) = 2 * α + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_periodic.nat_mul 2 (2 * α)
  rw [h2, sinSum_periodic gamma0Modes α]

theorem contDiff_theta0 (b2 : ℝ) : ContDiff ℝ ∞ (theta0 b2) :=
  contDiff_const.add (contDiff_id.add (contDiff_th0 b2))

/-- Y10a (`C1_sym.py:146`): `θ₀(−α) = −π − θ₀(α)` because `th₀` is odd. -/
theorem theta0_neg (b2 α : ℝ) : theta0 b2 (-α) = -Real.pi - theta0 b2 α := by
  unfold theta0 phi0
  rw [th0_neg]
  ring

theorem theta0_add_two_pi (b2 α : ℝ) : theta0 b2 (α + 2 * Real.pi) = theta0 b2 α + 2 * Real.pi := by
  unfold theta0 phi0
  rw [th0_periodic b2 α]
  ring

theorem contDiff_unitCis (b2 : ℝ) : ContDiff ℝ ∞ (unitCis b2) := by
  unfold unitCis
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_theta0 b2)).mul contDiff_const)

theorem norm_unitCis (b2 α : ℝ) : ‖unitCis b2 α‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (theta0 b2 α)

/-- Y10b (`C1_sym.py:147`): `e^{i θ₀(−α)} = −conj(e^{i θ₀(α)})`. -/
theorem unitCis_neg (b2 α : ℝ) : unitCis b2 (-α) = -conj (unitCis b2 α) := by
  unfold unitCis
  rw [theta0_neg]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
      show -Real.pi - theta0 b2 α = -(theta0 b2 α + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
      show -Real.pi - theta0 b2 α = -(theta0 b2 α + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi]

theorem unitCis_periodic (b2 : ℝ) : Periodic (unitCis b2) (2 * Real.pi) := by
  intro α
  unfold unitCis
  rw [theta0_add_two_pi]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_add_two_pi]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_add_two_pi]

theorem unitCis_neg_add (b2 α : ℝ) :
    unitCis b2 (-α) + unitCis b2 α = ((-2 : ℂ) * Complex.I) * (Real.cos (phi0 b2 α) : ℂ) := by
  rw [unitCis_neg]
  have hsin : Real.sin (theta0 b2 α) = -Real.cos (phi0 b2 α) := by
    unfold theta0
    rw [show -Real.pi / 2 + phi0 b2 α = phi0 b2 α - Real.pi / 2 by ring,
      Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  unfold unitCis
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im, hsin, Complex.cos_ofReal_re]
    ring

/-- Continuity of the closure functional `b₂ ↦ C(b₂)`. -/
theorem continuous_closureInt : Continuous closureInt := by
  unfold closureInt phi0 th0
  have hc : Continuous (fun p : ℝ × ℝ => Real.cos (p.2 + (p.1 * Real.sin (2 * p.2) + sinSum gamma0Modes p.2))) := by
    have hsinSum : Continuous (sinSum gamma0Modes) := (contDiff_sinSum gamma0Modes).continuous
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun b2 α => Real.cos (α + (b2 * Real.sin (2 * α) + sinSum gamma0Modes α))) hc 0 Real.pi

/-- Existence of a closure root `b₂* ∈ [b2_lo_q, b2_hi_q]` from opposite signs at the endpoints (IVT). -/
theorem exists_b2_closure_zero
    (hsign : (closureInt b2_lo_q ≤ 0 ∧ 0 ≤ closureInt b2_hi_q) ∨
      (closureInt b2_hi_q ≤ 0 ∧ 0 ≤ closureInt b2_lo_q)) :
    ∃ b2 ∈ Icc (b2_lo_q : ℝ) (b2_hi_q : ℝ), closureInt b2 = 0 := by
  rcases hsign with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
  · exact intermediate_value_Icc b2_lo_le_hi continuous_closureInt.continuousOn ⟨hlo, hhi⟩
  · exact intermediate_value_Icc' b2_lo_le_hi continuous_closureInt.continuousOn ⟨hhi, hlo⟩

/-! ### C-1 Lemma 1.1 (`C1:lem:G0`): smoothness, regularity, symmetry, and periodicity of `X⁰` -/

theorem hasDerivAt_X0Curve (b2 α : ℝ) :
    HasDerivAt (X0Curve b2) ((((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * unitCis b2 α) α := by
  unfold X0Curve
  have hc : Continuous (unitCis b2) := (contDiff_unitCis b2).continuous
  have hint := intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable 0 α) (hc.stronglyMeasurableAtFilter volume (𝓝 α)) hc.continuousAt
  simpa using (hint.hasDerivAt.const_mul (((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ)).const_add ((X0_re_q : ℝ) : ℂ)

theorem deriv_X0Curve (b2 α : ℝ) :
    deriv (X0Curve b2) α = (((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * unitCis b2 α :=
  (hasDerivAt_X0Curve b2 α).deriv

theorem contDiff_X0Curve (b2 : ℝ) : ContDiff ℝ ∞ (X0Curve b2) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun α => (hasDerivAt_X0Curve b2 α).differentiableAt, ?_⟩
  have heq : deriv (X0Curve b2) = fun α => (((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * unitCis b2 α :=
    funext (deriv_X0Curve b2)
  rw [heq]
  exact contDiff_const.mul (contDiff_unitCis b2)

theorem norm_deriv_X0Curve (b2 α : ℝ) : ‖deriv (X0Curve b2) α‖ = (L0_q : ℝ) / (2 * Real.pi) := by
  have hpos : 0 < (L0_q : ℝ) / (2 * Real.pi) := div_pos L0_pos Real.two_pi_pos
  rw [deriv_X0Curve, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_unitCis, mul_one]

theorem deriv_X0Curve_ne_zero (b2 α : ℝ) : deriv (X0Curve b2) α ≠ 0 := by
  intro h0
  have hn := norm_deriv_X0Curve b2 α
  rw [h0, norm_zero] at hn
  linarith [div_pos L0_pos Real.two_pi_pos]

/-- Reflection symmetry: `X⁰(−α) = conj (X⁰(α))`. -/
theorem X0Curve_symm (b2 α : ℝ) : X0Curve b2 (-α) = conj (X0Curve b2 α) := by
  unfold X0Curve
  have hsubC : (∫ u in (0 : ℝ)..(-α), unitCis b2 u) = -(∫ u in (0 : ℝ)..α, unitCis b2 (-u)) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := unitCis b2) (a := 0) (b := α)
    simp only [neg_zero] at hcomp
    calc (∫ u in (0 : ℝ)..(-α), unitCis b2 u)
        = -(∫ u in (-α)..0, unitCis b2 u) := intervalIntegral.integral_symm _ _
      _ = -(∫ u in (0 : ℝ)..α, unitCis b2 (-u)) := by rw [hcomp]
  rw [hsubC]
  have hneg : (∫ u in (0 : ℝ)..α, unitCis b2 (-u)) = -conj (∫ u in (0 : ℝ)..α, unitCis b2 u) := by
    simp_rw [unitCis_neg, intervalIntegral.integral_neg]
    congr 1
    have hconj := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) ((contDiff_unitCis b2).continuous.intervalIntegrable 0 α)
    simpa [Complex.conjCLE_apply] using hconj
  rw [hneg, neg_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Periodicity from the closure condition `closureInt b₂ = 0` (`C1:lem:G0`). -/
theorem X0Curve_periodic {b2 : ℝ} (hcl : closureInt b2 = 0) : Periodic (X0Curve b2) (2 * Real.pi) := by
  intro α
  have hc : Continuous (unitCis b2) := (contDiff_unitCis b2).continuous
  have hper0 : (∫ u in (0 : ℝ)..(2 * Real.pi), unitCis b2 u) = 0 := by
    have hshift := (unitCis_periodic b2).intervalIntegral_add_eq 0 (-Real.pi)
    simp only [zero_add] at hshift
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have hleft : (∫ u in (-Real.pi)..0, unitCis b2 u) = ∫ u in (0 : ℝ)..Real.pi, (unitCis b2 ∘ Neg.neg) u := by
      have hcomp := intervalIntegral.integral_comp_neg (f := unitCis b2) (a := 0) (b := Real.pi)
      simp only [neg_zero] at hcomp
      exact hcomp.symm
    rw [hleft, ← intervalIntegral.integral_add
      ((hc.comp continuous_neg).intervalIntegrable 0 Real.pi) (hc.intervalIntegrable 0 Real.pi)]
    simp_rw [Function.comp_apply, unitCis_neg_add]
    rw [intervalIntegral.integral_const_mul]
    have hreal : (∫ u in (0 : ℝ)..Real.pi, (Real.cos (phi0 b2 u) : ℂ)) = (closureInt b2 : ℂ) := by
      unfold closureInt
      have hcos : Continuous (fun u => Real.cos (phi0 b2 u)) := by
        unfold phi0; exact Real.continuous_cos.comp (continuous_id.add (contDiff_th0 b2).continuous)
      exact Complex.ofRealCLM.intervalIntegral_comp_comm (hcos.intervalIntegrable 0 Real.pi)
    rw [hreal, hcl, Complex.ofReal_zero, mul_zero]
  have hperα : (∫ u in α..(α + 2 * Real.pi), unitCis b2 u) = 0 := by
    have hshift := (unitCis_periodic b2).intervalIntegral_add_eq α 0
    rw [zero_add] at hshift
    exact hshift.trans hper0
  unfold X0Curve
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 α) (hc.intervalIntegrable α (α + 2 * Real.pi)), hperα, add_zero]

/-- `X⁰` satisfies `Step3.H6` at `θ₀ = 0` whenever `closureInt b₂ = 0`. -/
theorem X0Curve_H6 {b2 : ℝ} (hcl : closureInt b2 = 0) : Step3.H6 (X0Curve b2) 0 where
  smooth := contDiff_X0Curve b2
  periodic := X0Curve_periodic hcl
  immersed := deriv_X0Curve_ne_zero b2
  sym θ := by simpa using X0Curve_symm b2 θ

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.C1.L0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L0_pos
/-- info: 'CWFlow.Hairclip.C1.b2_lo_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b2_lo_le_hi
/-- info: 'CWFlow.Hairclip.C1.exists_b2_closure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_b2_closure_zero
/-- info: 'CWFlow.Hairclip.C1.contDiff_X0Curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiff_X0Curve
/-- info: 'CWFlow.Hairclip.C1.norm_deriv_X0Curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms norm_deriv_X0Curve
/-- info: 'CWFlow.Hairclip.C1.deriv_X0Curve_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deriv_X0Curve_ne_zero
/-- info: 'CWFlow.Hairclip.C1.X0Curve_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X0Curve_symm
/-- info: 'CWFlow.Hairclip.C1.X0Curve_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X0Curve_periodic
/-- info: 'CWFlow.Hairclip.C1.X0Curve_H6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X0Curve_H6

end CWFlow.Hairclip.C1
