import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# P2W 1: functions given by finite tables

`pw t f n`: piece `f i` on `[t i, t (i+1))`, `i ≤ n` (the first piece also to the left, the last one also to the right).  `stp`: constant pieces, `pol8`: polynomials
of degree `7` around the centres `m i`.  `rodd rn N`: the odd continuous piecewise linear function with increments `rn (j+1) - rn j` between the nodes `j/16`.
Integrability, continuity and oddness hold for all tables.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.P2W

def pw (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f 0 x
  | n + 1, x => if t (n + 1) ≤ x then f (n + 1) x else pw t f n x

/-- Step function: value `v i` on `[t i, t (i+1))`. -/
def stp (t v : ℕ → ℝ) (n : ℕ) : ℝ → ℝ := pw t (fun i _ => v i) n
/-- Piecewise polynomial: `∑_{k<8} c i k (x - m i)^k` on `[t i, t (i+1))`. -/
def pol8 (t m : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ → ℝ := pw t (fun i x => ∑ k ∈ Finset.range 8, c i k * (x - m i) ^ k) n

theorem pw_ii {t : ℕ → ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (a b : ℝ) : ∀ n, IntervalIntegrable (pw t f n) volume a b
  | 0 => (hf 0).intervalIntegrable a b
  | n + 1 => by
    have h1 := (hf (n + 1)).intervalIntegrable (μ := volume) a b
    have h2 := pw_ii (t := t) hf a b n
    rw [intervalIntegrable_iff] at h1 h2 ⊢
    have e : pw t f (n + 1) = (Ici (t (n + 1))).piecewise (f (n + 1)) (pw t f n) := by
      funext x; simp only [pw, piecewise, mem_Ici]
    rw [e]
    exact Integrable.piecewise measurableSet_Ici h1.integrableOn h2.integrableOn

theorem stp_ii (t v : ℕ → ℝ) (n : ℕ) (a b : ℝ) : IntervalIntegrable (stp t v n) volume a b := pw_ii (fun _ => continuous_const) a b n
theorem pol8_ii (t m : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) (a b : ℝ) : IntervalIntegrable (pol8 t m c n) volume a b :=
  pw_ii (fun _ => by fun_prop) a b n

/-- What the table means: on a cell between increasing knots the function is its piece. -/
theorem pw_eq {t : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {n i : ℕ} (hi : i ≤ n) (ht : ∀ j < n, t j ≤ t (j + 1)) {x : ℝ} (h0 : i = 0 ∨ t i ≤ x)
    (h1 : i = n ∨ x < t (i + 1)) : pw t f n x = f i x := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    have hm : ∀ j k, j ≤ k → k ≤ n + 1 → t j ≤ t k := by
      intro j k hjk
      induction k, hjk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ihk => exact fun h => (ihk (by omega)).trans (ht k (by omega))
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · have hx : x < t (i + 1) := h1.resolve_left (by omega)
      have hx' : ¬ t (n + 1) ≤ x := not_le.2 (hx.trans_le (hm _ _ (by omega) le_rfl))
      simp only [pw, if_neg hx']
      exact ih (by omega) (fun j hj => ht j (by omega)) (Or.inr hx)
    · simp only [pw, if_pos (h0.resolve_left (by omega))]

/-- Piecewise linear interpolation on `[0, N/16]`, `0` at `0` and to the left, constant to the right. -/
def plin (rn : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range N, (rn (j + 1) - rn j) * max 0 (min 1 (16 * x - j))
def rodd (rn : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := plin rn N x - plin rn N (-x)

theorem plin_cont (rn : ℕ → ℝ) (N : ℕ) : Continuous (plin rn N) := by unfold plin; fun_prop
theorem rodd_cont (rn : ℕ → ℝ) (N : ℕ) : Continuous (rodd rn N) := (plin_cont rn N).sub ((plin_cont rn N).comp continuous_neg)
theorem rodd_odd (rn : ℕ → ℝ) (N : ℕ) (x : ℝ) : rodd rn N (-x) = -rodd rn N x := by unfold rodd; rw [neg_neg]; ring

/-- The interpolation property. -/
theorem rodd_eq {rn : ℕ → ℝ} (r0 : rn 0 = 0) {N i : ℕ} (hi : i < N) {x : ℝ} (h0 : (i : ℝ) / 16 ≤ x) (h1 : x ≤ (i + 1 : ℝ) / 16) :
    rodd rn N x = rn i + (rn (i + 1) - rn i) * (16 * x - i) := by
  have x0 : 0 ≤ x := le_trans (by positivity) h0
  have e0 : plin rn N (-x) = 0 := Finset.sum_eq_zero fun j _ => by
    have : 16 * -x - (j : ℝ) ≤ 0 := by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    rw [max_eq_left ((min_le_right _ _).trans this), mul_zero]
  have key : ∀ M, i < M → plin rn M x = rn i + (rn (i + 1) - rn i) * (16 * x - i) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      unfold plin
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun j => rn (j + 1) - rn j) (fun j hj => ?_), Finset.sum_range_sub, r0, sub_zero,
        min_eq_right (by linarith), max_eq_right (by linarith)]
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hj
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    | succ M hM ih =>
      have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hM
      unfold plin at ih ⊢
      rw [Finset.sum_range_succ, ih, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero]
  unfold rodd
  rw [key N hi, e0, sub_zero]

/-- info: 'CWFlow.Hairclip.P2W.pw_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pw_ii
/-- info: 'CWFlow.Hairclip.P2W.rodd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rodd_eq

end CWFlow.Hairclip.P2W
