import CWFlow.Hairclip.P2K.Plug
import CWFlow.Hairclip.P2W.Major

/-!
# P2W2 1: from bounds on cells to suprema and integrals

Cells `[x j, x (j+1)]`.  `CellInt`: a sum of cell bounds.  Monotonicity of the weight, of `σ`,
of the cut-off; `Uc_le`: the pointwise majorant from the two end values.  `EW`: the constant of the outer weight, `w(x)² x⁵ = EW`, with rational bounds.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip CWFlow.Hairclip.K6 P2K P2W
open CWFlow.Hairclip.P2 hiding sg_cont

/-! ### Cells -/

/-- **A sum of cell bounds**: on the cells `[x j, x (j+1)]`, `p ≤ j < q`, the integral of `g` is at most `v j`, and `∑ v j ≤ B`. -/
def CellInt (x : ℕ → ℝ) (p q : ℕ) (g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ j, p ≤ j → j < q → ∫ y in x j..x (j + 1), g y ≤ v j) ∧ ∑ j ∈ Finset.Ico p q, v j ≤ B

theorem CellInt.le {x : ℕ → ℝ} {p q : ℕ} {g : ℝ → ℝ} {B : ℝ} (h : CellInt x p q g B) (hpq : p ≤ q)
    (gi : ∀ j, p ≤ j → j < q → IntervalIntegrable g volume (x j) (x (j + 1))) : ∫ y in x p..x q, g y ≤ B := by
  obtain ⟨v, h1, h2⟩ := h
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hpq fun k hk => gi k hk.1 hk.2]
  exact (Finset.sum_le_sum fun j hj => h1 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2).trans h2

/-- One cell: supremum times length. -/
theorem cell_sup {g : ℝ → ℝ} {a b V : ℝ} (hab : a ≤ b) (gi : IntervalIntegrable g volume a b) (hV : ∀ y ∈ Ioo a b, g y ≤ V) : ∫ y in a..b, g y ≤ V * (b - a) :=
  (integral_mono_on_of_le_Ioo hab gi intervalIntegrable_const hV).trans (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])

/-- One cell: a factor `≤ V` times a function `≥ 0` whose integral is `≤ I`. -/
theorem cell_mul {g f G : ℝ → ℝ} {a b V I : ℝ} (hab : a ≤ b) (gi : IntervalIntegrable g volume a b) (fi : IntervalIntegrable f volume a b)
    (V0 : 0 ≤ V) (hg : ∀ y ∈ Ioo a b, g y ≤ G y * f y) (hG : ∀ y ∈ Ioo a b, G y ≤ V) (f0 : ∀ y, 0 ≤ f y) (hI : ∫ y in a..b, f y ≤ I) : ∫ y in a..b, g y ≤ V * I := by
  refine (integral_mono_on_of_le_Ioo hab gi (fi.const_mul V) fun y hy => (hg y hy).trans (mul_le_mul_of_nonneg_right (hG y hy) (f0 y))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI V0

/-- Every point of `[x p, x q)` lies in a cell `[x j, x (j+1))`. -/
theorem cell_of {x : ℕ → ℝ} {p q : ℕ} {y : ℝ} (h1 : x p ≤ y) (h2 : y < x q) (hpq : p ≤ q) : ∃ j, p ≤ j ∧ j < q ∧ y ∈ Ico (x j) (x (j + 1)) := by
  induction q, hpq using Nat.le_induction with
  | base => exact absurd h1 (not_le.2 h2)
  | succ q hq ih =>
    rcases lt_or_ge y (x q) with h | h
    · obtain ⟨j, a, b, c⟩ := ih h
      exact ⟨j, a, by omega, c⟩
    · exact ⟨q, hq, by omega, h, h2⟩

/-! ### Monotonicity -/

theorem wa_pos (x : ℝ) : 0 < wA rW x := pow_pos (rW_pos x) 2
theorem wa_cont : Continuous (wA rW) := (continuous_iff_continuousAt.2 fun x => (rW_der x).continuousAt).pow 2
theorem wa_le {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : wA rW y ≤ wA rW x := wA_anti h0 (h0.trans h) h
theorem sg_le {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : sg x ≤ sg y := by
  unfold sg; have := pow_le_pow_left₀ h0 h 2; linarith

theorem cz_anti {l x y : ℝ} (hl : 0 < l) (h : x ≤ y) : cz l y ≤ cz l x :=
  antitone_of_deriv_nonpos (fun z => (cz_der l z).differentiableAt) (fun z => by rw [(cz_der l z).deriv]; exact cz1_nonpos hl z) h

/-- **The majorant from the end values of a cell.** -/
theorem Uc_le {J : Maj} {a : ℕ} {p q x u : ℝ} (hp : 0 ≤ p) (h1 : p ≤ x) (h2 : x ≤ q) (hu : 0 ≤ u)
    (h : CUs J a ≤ wA rW q * sg p ^ a * √(sg p) * u ^ 2) : Uc J rW a x ≤ u := by
  have x0 := hp.trans h1
  have hs := sg_le hp h1
  have hq : 0 < wA rW x * sg x ^ a * √(sg x) := mul_pos (mul_pos (wa_pos x) (pow_pos (sg_pos x) _)) (Real.sqrt_pos.2 (sg_pos x))
  unfold Uc
  refine Real.sqrt_le_iff.2 ⟨hu, ?_⟩
  rw [div_le_iff₀ hq, mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg u))
  exact mul_le_mul (mul_le_mul (wa_le x0 h2) (pow_le_pow_left₀ (sg_pos p).le hs a) (pow_nonneg (sg_pos p).le _) (wa_pos x).le) (Real.sqrt_le_sqrt hs)
    (Real.sqrt_nonneg _) (mul_nonneg (wa_pos x).le (pow_nonneg (sg_pos x).le _))

/-! ### The outer weight -/

/-- `w(x)² x⁵` for `x ≥ 16`. -/
def EW : ℝ := exp (-(5222 / 320)) * 16 ^ 5
theorem EW_eq {x : ℝ} (hx : 16 ≤ x) : wA rW x ^ 2 * x ^ 5 = EW := by rw [EW, ← rW_outer hx]; unfold wA; ring

theorem EW_lo : (8579398 / 100000000 : ℝ) ≤ EW := by
  have h1 : exp 16 ≤ (2.7182818286 : ℝ) ^ 16 := by
    have := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 16
    rwa [← exp_nat_mul, show ((16 : ℕ) : ℝ) * 1 = 16 by norm_num] at this
  have h2 := Real.exp_bound' (x := 51 / 160) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  have h3 : exp (5222 / 320) = exp 16 * exp (51 / 160) := by rw [← exp_add]; norm_num
  unfold EW
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _), h3]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (exp_pos _).le (by norm_num)) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem EW_hi : EW ≤ (8579399 / 100000000 : ℝ) := by
  have h1 : (2.7182818283 : ℝ) ^ 16 ≤ exp 16 := by
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 16
    rwa [← exp_nat_mul, show ((16 : ℕ) : ℝ) * 1 = 16 by norm_num] at this
  have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 51 / 160 by norm_num) 9
  have h3 : exp (5222 / 320) = exp 16 * exp (51 / 160) := by rw [← exp_add]; norm_num
  unfold EW
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), h3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => by positivity) (exp_pos _).le) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- info: 'CWFlow.Hairclip.P2W2.CellInt.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CellInt.le
/-- info: 'CWFlow.Hairclip.P2W2.Uc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uc_le
/-- info: 'CWFlow.Hairclip.P2W2.EW_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EW_lo

end CWFlow.Hairclip.P2W2
