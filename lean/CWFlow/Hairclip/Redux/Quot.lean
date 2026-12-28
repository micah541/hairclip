import CWFlow.Hairclip.E02S.NumE0T
import CWFlow.Hairclip.DefsEnergy

/-!
# REDUX, review R_LEAN23 F-2: `NumE0N.ra2`, `rb2` from an explicit quotient by `α²`

With `u₀ = αψ + α²h`, `al = 1 − k u₀`: `A₁(u₀) + α(ψ − qψ′) = α²(−h + q E)`, `B₁(u₀) − αψ′ cos θ = α² cos θ · E`,
`E = h′ + k(ψ + αh)(ψ′ + αh′)/al`. The quotients do not vanish at `α = 0`; their norms are bounded for all `|α| ≤ 2.5·10⁻⁴`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable (S : Shrinker) (D : SlowData)

/-- `E(α, x)`. -/
def quE (α x : ℝ) : ℝ :=
  deriv D.h2 x + S.k x * (D.psi3 x + α * D.h2 x) * (deriv D.psi3 x + α * deriv D.h2 x)
    / (1 - S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x))

theorem deriv_u0_eq (α x : ℝ) : deriv (u0 D α) x = α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x := by
  have h1 : HasDerivAt D.psi3 (deriv D.psi3 x) x := (D.psi3_contDiff.differentiable (by norm_num) x).hasDerivAt
  have h2 : HasDerivAt D.h2 (deriv D.h2 x) x := (D.h2_contDiff.differentiable (by norm_num) x).hasDerivAt
  have : HasDerivAt (u0 D α) (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x) x := by
    have e : u0 D α = fun y => α * D.psi3 y + α ^ 2 * D.h2 y := by funext y; simp [u0]
    rw [e]; exact (h1.const_mul α).add (h2.const_mul (α ^ 2))
  exact this.deriv

variable {S D}

theorem nrm_scale {f g : ℝ → ℝ} {α c : ℝ} (hX : 0 ≤ S.xChi1) (e : ∀ x ∈ Icc 0 S.xChi1, f x = α ^ 2 * g x) (h : nrm S g ≤ c) :
    nrm S f ≤ c * α ^ 2 := by
  have h1 : normRhoSq S f = (α ^ 2) ^ 2 * normRhoSq S g := by
    unfold normRhoSq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX] at hx
    simp only [e x hx]; ring
  unfold nrm at h ⊢
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm c]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem al_ne {α x : ℝ} (hk : |S.k x * u0 D α x| < 1) :
    (1 : ℝ) - S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) ≠ 0 ∧ alG (S.k x) (u0 D α x) = 1 - S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) := by
  have e : u0 D α x = α * D.psi3 x + α ^ 2 * D.h2 x := by simp [u0]
  rw [e] at hk ⊢
  exact ⟨by have := (abs_lt.1 hk).2; intro h; linarith, by unfold alG; ring⟩

/-- **`NumE0N.ra2`.** -/
theorem ra2_of_quot {C : E02C} (hX : 0 ≤ S.xChi1) (hk : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 → |S.k x * u0 D α x| < 1)
    (h : ∀ α : ℝ, |α| ≤ 2.5e-4 → nrm S (fun x => S.chi x * (-D.h2 x + S.q x * quE S D α x)) ≤ C.RA2) :
    ∀ α : ℝ, |α| ≤ 2.5e-4 →
      nrm S (fun x => S.chi x * A1 (S.k x) (S.q x) (u0 D α x) (deriv (u0 D α) x) + α * E02S.gA S D x) ≤ C.RA2 * α ^ 2 := by
  intro α hα
  refine nrm_scale hX (fun x hx => ?_) (h α hα)
  obtain ⟨h0, e⟩ := al_ne (hk x hx α hα)
  simp only [GraphOp.A1, E02S.gA, quE]
  rw [e, deriv_u0_eq, show u0 D α x = α * D.psi3 x + α ^ 2 * D.h2 x by simp [u0]]
  generalize hA : (1 : ℝ) - S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) = A at h0 ⊢
  have h1 : 1 / A = 1 + S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) / A := by field_simp; linarith
  linear_combination S.chi x * S.q x * (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x) * h1

/-- **`NumE0N.rb2`.** -/
theorem rb2_of_quot {C : E02C} (hX : 0 ≤ S.xChi1) (hk : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 → |S.k x * u0 D α x| < 1)
    (h : ∀ α : ℝ, |α| ≤ 2.5e-4 → nrm S (fun x => S.chi x * cosTh S x * quE S D α x) ≤ C.RB2) :
    ∀ α : ℝ, |α| ≤ 2.5e-4 →
      nrm S (fun x => S.chi x * B1 (S.k x) (cosTh S x) (u0 D α x) (deriv (u0 D α) x) - α * E02S.gB S D x) ≤ C.RB2 * α ^ 2 := by
  intro α hα
  refine nrm_scale hX (fun x hx => ?_) (h α hα)
  obtain ⟨h0, e⟩ := al_ne (hk x hx α hα)
  simp only [GraphOp.B1, E02S.gB, quE]
  rw [e, deriv_u0_eq]
  generalize hA : (1 : ℝ) - S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) = A at h0 ⊢
  have h1 : 1 / A = 1 + S.k x * (α * D.psi3 x + α ^ 2 * D.h2 x) / A := by field_simp; linarith
  linear_combination S.chi x * cosTh S x * (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x) * h1

/-- info: 'CWFlow.Hairclip.Redux.ra2_of_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ra2_of_quot
/-- info: 'CWFlow.Hairclip.Redux.rb2_of_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rb2_of_quot

end CWFlow.Hairclip.Redux
