import CWFlow.Hairclip.SDDef.BasisFacts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# SDDEF unit Herm: polynomials in an affine variable and the Hermite corrections of `c4fun.py`

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`.

* `polyA N c a L x = ∑_{i<N} c_i ((x − a)/L)^i`; `iteratedDeriv_polyA`: its `k`-th derivative.
* `corr Hl Hr a L`: the degree-9 Hermite correction `∑_d Hl_d L^d φL_d(h) + Hr_d L^d φR_d(h)`, `h = (x − a)/L`
  (`c4fun.py`, `C4.corr`). `corr_jet_left` / `corr_jet_right`: its jets of order `k ≤ 4` at `a` and `a + L` are
  `Hl k` and `Hr k`. The 100 basis facts are finite rational computations.
-/

open Set Finset Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.SDDef

theorem ff_succ (i k : ℕ) : ff i (k + 1) = ff i k * ((i : ℝ) - k) := by
  simp [ff, prod_range_succ]

theorem ff_eq_zero {i k : ℕ} (h : i < k) : ff i k = 0 := by
  unfold ff
  exact prod_eq_zero (mem_range.2 h) (by simp)

/-- A polynomial in the affine variable `(x − a)/L`. -/
def polyA (N : ℕ) (c : ℕ → ℝ) (a L : ℝ) (x : ℝ) : ℝ := ∑ i ∈ range N, c i * ((x - a) / L) ^ i

theorem hasDerivAt_term (c a L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => c * ((x - a) / L) ^ n) (c * ((n : ℝ) * ((x - a) / L) ^ (n - 1) * (1 / L))) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - a) / L) (1 / L) x := ((hasDerivAt_id' x).sub_const a).div_const L
  exact (h1.pow n).const_mul c

theorem iteratedDeriv_polyA (N : ℕ) (c : ℕ → ℝ) (a L : ℝ) (k : ℕ) :
    iteratedDeriv k (polyA N c a L) = fun x => ∑ i ∈ range N, c i * ff i k / L ^ k * ((x - a) / L) ^ (i - k) := by
  induction k with
  | zero => funext x; simp [polyA, ff]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : HasDerivAt (fun x => ∑ i ∈ range N, c i * ff i k / L ^ k * ((x - a) / L) ^ (i - k))
        (∑ i ∈ range N, c i * ff i k / L ^ k * (((i - k : ℕ) : ℝ) * ((x - a) / L) ^ (i - k - 1) * (1 / L))) x :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_term _ a L (i - k) x
    rw [hd.deriv]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge i (k + 1) with h | h
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h' | h'
      · rw [ff_eq_zero h', ff_eq_zero (by omega : i < k + 1)]; ring
      · subst h'; rw [ff_eq_zero (Nat.lt_succ_self i)]; simp
    · rw [ff_succ, Nat.cast_sub (by omega : k ≤ i), show i - k - 1 = i - (k + 1) by omega]
      ring

theorem contDiff_polyA (N : ℕ) (c : ℕ → ℝ) (a L : ℝ) : ContDiff ℝ ∞ (polyA N c a L) := by
  unfold polyA
  exact ContDiff.sum fun i _ => by fun_prop

theorem polyA_jet_left (N : ℕ) (c : ℕ → ℝ) (a L : ℝ) {k : ℕ} (hk : k < N) :
    iteratedDeriv k (polyA N c a L) a = c k * ff k k / L ^ k := by
  rw [iteratedDeriv_polyA]
  simp only [sub_self, zero_div]
  rw [sum_eq_single k]
  · simp
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · rw [ff_eq_zero h]; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; exact absurd (mem_range.2 hk) h

theorem polyA_jet_right (N : ℕ) (c : ℕ → ℝ) (a L : ℝ) (k : ℕ) (hL : L ≠ 0) :
    iteratedDeriv k (polyA N c a L) (a + L) = ∑ i ∈ range N, c i * ff i k / L ^ k := by
  rw [iteratedDeriv_polyA]
  simp [div_self hL]

/-! ### The Hermite basis facts (finite rational computations) -/

theorem phiL_low {d k : ℕ} (hd : d < 5) (hk : k < 5) : phiL d k * ff k k = if d = k then 1 else 0 := by
  interval_cases d <;> interval_cases k <;> norm_num [phiL, ff, prod_range_succ]

theorem phiR_low {d k : ℕ} (hd : d < 5) (hk : k < 5) : phiR d k = 0 := by
  interval_cases d <;> interval_cases k <;> simp [phiR]

theorem phiL_high {d k : ℕ} (hd : d < 5) (hk : k < 5) : ∑ i ∈ range 10, phiL d i * ff i k = 0 := by
  interval_cases d <;> interval_cases k
  all_goals first
    | exact phiL_high_0_0 | exact phiL_high_0_1 | exact phiL_high_0_2 | exact phiL_high_0_3 | exact phiL_high_0_4
    | exact phiL_high_1_0 | exact phiL_high_1_1 | exact phiL_high_1_2 | exact phiL_high_1_3 | exact phiL_high_1_4
    | exact phiL_high_2_0 | exact phiL_high_2_1 | exact phiL_high_2_2 | exact phiL_high_2_3 | exact phiL_high_2_4
    | exact phiL_high_3_0 | exact phiL_high_3_1 | exact phiL_high_3_2 | exact phiL_high_3_3 | exact phiL_high_3_4
    | exact phiL_high_4_0 | exact phiL_high_4_1 | exact phiL_high_4_2 | exact phiL_high_4_3 | exact phiL_high_4_4

theorem phiR_high {d k : ℕ} (hd : d < 5) (hk : k < 5) :
    ∑ i ∈ range 10, phiR d i * ff i k = if d = k then 1 else 0 := by
  split_ifs with h
  · subst h
    interval_cases d
    all_goals first | exact phiR_high_0_0 | exact phiR_high_1_1 | exact phiR_high_2_2 | exact phiR_high_3_3 | exact phiR_high_4_4
  · interval_cases d <;> interval_cases k
    all_goals first | exact absurd rfl h | exact phiR_high_0_1 | exact phiR_high_0_2 | exact phiR_high_0_3 | exact phiR_high_0_4 | exact phiR_high_1_0 | exact phiR_high_1_2 | exact phiR_high_1_3 | exact phiR_high_1_4 | exact phiR_high_2_0 | exact phiR_high_2_1 | exact phiR_high_2_3 | exact phiR_high_2_4 | exact phiR_high_3_0 | exact phiR_high_3_1 | exact phiR_high_3_2 | exact phiR_high_3_4 | exact phiR_high_4_0 | exact phiR_high_4_1 | exact phiR_high_4_2 | exact phiR_high_4_3

/-! ### The correction -/

/-- Monomial coefficient `i` of the correction. -/
def cc (Hl Hr : ℕ → ℝ) (L : ℝ) (i : ℕ) : ℝ :=
  ∑ d ∈ range 5, (Hl d * L ^ d * phiL d i + Hr d * L ^ d * phiR d i)

/-- **The Hermite correction of `c4fun.py`** (`C4.corr`): on a piece `[a, a + L]`,
`∑_{d ≤ 4} Hl_d L^d φL_d((x − a)/L) + Hr_d L^d φR_d((x − a)/L)`, written in monomials of `h = (x − a)/L`. -/
def corr (Hl Hr : ℕ → ℝ) (a L : ℝ) : ℝ → ℝ := polyA 10 (cc Hl Hr L) a L

theorem contDiff_corr (Hl Hr : ℕ → ℝ) (a L : ℝ) : ContDiff ℝ ∞ (corr Hl Hr a L) := contDiff_polyA _ _ _ _

theorem corr_jet_left (Hl Hr : ℕ → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (corr Hl Hr a L) a = Hl k := by
  unfold corr
  rw [polyA_jet_left _ _ _ _ (by omega : k < 10)]
  unfold cc
  have hrow : ∀ d ∈ range 5, (Hl d * L ^ d * phiL d k + Hr d * L ^ d * phiR d k) * ff k k / L ^ k
      = if d = k then Hl k else 0 := by
    intro d hd
    have hd5 := mem_range.1 hd
    rw [phiR_low hd5 hk]
    have h := phiL_low hd5 hk
    have e1 : (Hl d * L ^ d * phiL d k + Hr d * L ^ d * 0) * ff k k / L ^ k
        = Hl d * (phiL d k * ff k k) * (L ^ d / L ^ k) := by ring
    rw [e1, h]
    split_ifs with hdk
    · subst hdk; rw [div_self (pow_ne_zero _ hL)]; ring
    · ring
  rw [sum_mul, sum_div, sum_congr rfl hrow]
  simp [hk]

theorem corr_jet_right (Hl Hr : ℕ → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (corr Hl Hr a L) (a + L) = Hr k := by
  unfold corr
  rw [polyA_jet_right _ _ _ _ _ hL]
  unfold cc
  have hrow : ∀ d ∈ range 5, ∑ i ∈ range 10,
      (Hl d * L ^ d * phiL d i + Hr d * L ^ d * phiR d i) * ff i k / L ^ k = if d = k then Hr k else 0 := by
    intro d hd
    have hd5 := mem_range.1 hd
    have e : ∑ i ∈ range 10, (Hl d * L ^ d * phiL d i + Hr d * L ^ d * phiR d i) * ff i k / L ^ k
        = (Hl d * L ^ d / L ^ k) * (∑ i ∈ range 10, phiL d i * ff i k)
          + (Hr d * L ^ d / L ^ k) * (∑ i ∈ range 10, phiR d i * ff i k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, phiL_high hd5 hk, phiR_high hd5 hk]
    split_ifs with hdk
    · subst hdk; field_simp; ring
    · ring
  simp only [sum_mul, sum_div]
  rw [sum_comm, sum_congr rfl hrow]
  simp [hk]

/-- info: 'CWFlow.Hairclip.SDDef.iteratedDeriv_polyA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDeriv_polyA
/-- info: 'CWFlow.Hairclip.SDDef.corr_jet_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corr_jet_left
/-- info: 'CWFlow.Hairclip.SDDef.corr_jet_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corr_jet_right

end CWFlow.Hairclip.SDDef
