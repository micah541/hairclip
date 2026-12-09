import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# TipRay A4, part 0: polynomial expressions over named atoms and their total derivative

A tiny reflection layer used to keep the chart jets of A4 *atomised*: an expression `e : CE α` is a polynomial
(integer constants, `+`, `*`) in atoms `a : α`; `e.eval v` evaluates it, and `e.d R` is its total derivative when each
atom `a` has derivative `R a` (sum and product rules, no simplification). One theorem, `hasDerivAt_eval`: if every
atom function `σ ↦ v σ a` has derivative `(R a).eval (v σ₀)` at `σ₀`, then `σ ↦ e.eval (v σ)` has derivative
`(e.d R).eval (v σ₀)`. Iterating `d` therefore gives all derivatives of an atomised object *by definition*; no
expression is ever expanded.

Records `writeup/lean_wp/TAKEOVER/W1A/` (A4 section).
-/

noncomputable section

namespace CWFlow.Hairclip.TipRay

/-- Polynomial expressions with integer coefficients over atoms `α`. -/
inductive CE (α : Type) where
  | atom : α → CE α
  | const : ℤ → CE α
  | add : CE α → CE α → CE α
  | mul : CE α → CE α → CE α

namespace CE

variable {α : Type}

/-- Evaluation at an atom valuation. -/
def eval (v : α → ℝ) : CE α → ℝ
  | atom a => v a
  | const c => (c : ℝ)
  | add e f => eval v e + eval v f
  | mul e f => eval v e * eval v f

/-- Total derivative for the atom rules `R` (sum and product rules). -/
def d (R : α → CE α) : CE α → CE α
  | atom a => R a
  | const _ => const 0
  | add e f => add (d R e) (d R f)
  | mul e f => add (mul (d R e) f) (mul e (d R f))

/-- `-e`, `e - f` as expressions. -/
def neg (e : CE α) : CE α := mul (const (-1)) e
def sub (e f : CE α) : CE α := add e (neg f)

@[simp] theorem eval_atom (v : α → ℝ) (a : α) : (atom a).eval v = v a := rfl
@[simp] theorem eval_const (v : α → ℝ) (c : ℤ) : (const c : CE α).eval v = c := rfl
@[simp] theorem eval_add (v : α → ℝ) (e f : CE α) : (add e f).eval v = e.eval v + f.eval v := rfl
@[simp] theorem eval_mul (v : α → ℝ) (e f : CE α) : (mul e f).eval v = e.eval v * f.eval v := rfl
@[simp] theorem eval_neg (v : α → ℝ) (e : CE α) : (neg e).eval v = -e.eval v := by
  simp [neg, eval]
@[simp] theorem eval_sub (v : α → ℝ) (e f : CE α) : (sub e f).eval v = e.eval v - f.eval v := by
  simp [sub, eval_neg]; ring

/-- **Derivative of an evaluated expression.** -/
theorem hasDerivAt_eval (R : α → CE α) (v : ℝ → α → ℝ) {σ₀ : ℝ}
    (hv : ∀ a, HasDerivAt (fun σ => v σ a) ((R a).eval (v σ₀)) σ₀) :
    ∀ e : CE α, HasDerivAt (fun σ => e.eval (v σ)) ((e.d R).eval (v σ₀)) σ₀ := by
  intro e
  induction e with
  | atom a => exact hv a
  | const c =>
    have h := hasDerivAt_const σ₀ (c : ℝ)
    simpa [eval, d] using h
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf

/-- info: 'CWFlow.Hairclip.TipRay.CE.hasDerivAt_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_eval

end CE

end CWFlow.Hairclip.TipRay
