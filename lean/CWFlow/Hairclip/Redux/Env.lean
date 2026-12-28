import CWFlow.Hairclip.Redux.Fields

/-!
# REDUX R5a: monotonicity in `|α|`

The programs evaluate `A|ψ⁽ʲ⁾| + A²|h⁽ʲ⁾|` at the largest `A`; here: this implies the statements for all `|α| ≤ A`.
`drift_of_max` gives the field `NumE0T.drift` exactly.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- `|αa + α²b| ≤ A|a| + A²|b|`. -/
theorem abs_quad_le {α A a b : ℝ} (h : |α| ≤ A) : |α * a + α ^ 2 * b| ≤ A * |a| + A ^ 2 * |b| := by
  have h0 := abs_nonneg α
  have h2 : α ^ 2 ≤ A ^ 2 := by rw [← sq_abs α]; exact pow_le_pow_left₀ h0 h 2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)]
  exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- Same for a sum of two such terms (the rows `|u₀| + …`). -/
theorem abs_quad_add_le {α A a b a' b' : ℝ} (h : |α| ≤ A) :
    |α * a + α ^ 2 * b| + |α * a' + α ^ 2 * b'| ≤ A * (|a| + |a'|) + A ^ 2 * (|b| + |b'|) := by
  have := add_le_add (abs_quad_le (a := a) (b := b) h) (abs_quad_le (a := a') (b := b') h); linarith

/-- `(αa + α²b)² ≤ A²a² + 2A³|ab| + A⁴b²` (the `W`-integrals). -/
theorem sq_quad_le {α A a b : ℝ} (h : |α| ≤ A) : (α * a + α ^ 2 * b) ^ 2 ≤ A ^ 2 * a ^ 2 + 2 * A ^ 3 * |a * b| + A ^ 4 * b ^ 2 := by
  have h1 := abs_quad_le (a := a) (b := b) h
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
  rw [abs_mul, ← sq_abs a, ← sq_abs b]; ring

variable {S : Shrinker} {D : SlowData}

/-- `A|ψ⁽ʲ⁾| + A²|h⁽ʲ⁾|`, `A = 2.5·10⁻⁴`. -/
def uMax (D : SlowData) (x : ℝ) (j : ℕ) : ℝ := 2.5e-4 * |iteratedDeriv j D.psi3 x| + 2.5e-4 ^ 2 * |iteratedDeriv j D.h2 x|

theorem u0d_le {α x : ℝ} {j : ℕ} (hj : j ≤ 4) (h : |α| ≤ 2.5e-4) : |u0d D α x j| ≤ uMax D x j := by
  rw [u0d_alpha D x hj α]; exact abs_quad_le h

/-- **`NumE0T.drift` from its values at the largest `|α|`.** -/
theorem drift_of_max {C : E02C} (hA : 0 < C.AG_MIN)
    (h : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      C.AG_MIN ≤ 1 - |S.k x| * (uMax D x 0 + 0.02) ∧
      |S.q x| * |S.k x| / (4 * (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2) ≤ C.CD1 ∧
      |S.q x| * uMax D x 1 * S.k x ^ 2 / (4 * (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 3) ≤ C.CD0 ∧
      |S.q x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ≤ C.CA1 ∧
      |S.q x| * uMax D x 1 * |S.k x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2 ≤ C.CA0 ∧
      uMax D x 1 * |S.k x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2 ≤ C.CB0) :
    ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
      C.AG_MIN ≤ 1 - |S.k x| * (|u0d D α x 0| + 0.02) ∧
      |S.q x| * |S.k x| / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2) ≤ C.CD1 ∧
      |S.q x| * |u0d D α x 1| * S.k x ^ 2 / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 3) ≤ C.CD0 ∧
      |S.q x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ≤ C.CA1 ∧
      |S.q x| * |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CA0 ∧
      |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CB0 := by
  intro x hx α hα
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h x hx
  have u0 := u0d_le (D := D) (x := x) (j := 0) (by norm_num) hα
  have u1 := u0d_le (D := D) (x := x) (j := 1) (by norm_num) hα
  have p0 : 0 ≤ uMax D x 1 := (abs_nonneg _).trans u1
  have ag : 1 - |S.k x| * (uMax D x 0 + 0.02) ≤ 1 - |S.k x| * (|u0d D α x 0| + 0.02) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right u0 0.02) (abs_nonneg (S.k x)); nlinarith [this, abs_nonneg (S.k x)]
  have g0 : 0 < 1 - |S.k x| * (uMax D x 0 + 0.02) := hA.trans_le h1
  refine ⟨h1.trans ag, le_trans ?_ h2, le_trans ?_ h3, le_trans ?_ h4, le_trans ?_ h5, le_trans ?_ h6⟩
  all_goals gcongr

/-- info: 'CWFlow.Hairclip.Redux.drift_of_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drift_of_max

end CWFlow.Hairclip.Redux
