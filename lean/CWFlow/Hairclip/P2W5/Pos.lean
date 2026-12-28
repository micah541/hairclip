import CWFlow.Hairclip.P2W4.TipE

/-!
# P2W5 1: the position of the base from polynomials of its angle on cells

`expC c`: Taylor coefficients of `exp (i (c₁ z + … + c₁₁ z¹¹))` by their recursion; `exp_taylor`: remainder on `|t| ≤ 1` by Cauchy's estimate on the circle of radius `Rr`.
`PosT`, `PosD`: cells `[x k, x (k+1)]` with a polynomial `θP` of the angle in the normalised variable, a printed value `G k` of the position at `x k`, and error numbers; all clauses except `jc` are
comparisons of numbers.  `gP`: explicit polynomial of the position.  Proved: `|gt - gP| ≤ eg` on every cell (`PosD.pos`).
`cB`: the arc with angle EXACTLY `θP` (`gt` starts at `G k`): a base without joints; `cB_pos`: `|gt - gP| ≤ eg` for it as well.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ComplexConjugate Nat

noncomputable section

namespace CWFlow.Hairclip.P2W5

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T P2W3 P2W4
open CWFlow.Hairclip.P2 hiding sg_cont

/-! ### The exponential of a polynomial -/

/-- `c₁ z + … + c₁₁ z¹¹`. -/
def qz (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range 11, (c (i + 1) : ℂ) * z ^ (i + 1)
def qz' (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range 11, ((c (i + 1) : ℂ) * ((i : ℂ) + 1)) * z ^ i

/-- Taylor coefficients of `exp (i qz)`. -/
def expC (c : ℕ → ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => Complex.I / ((n : ℂ) + 1) * ∑ i : Fin (n + 1), if (i : ℕ) < 11 then ((c (i + 1) : ℂ) * (((i : ℕ) : ℂ) + 1)) * expC c (n - i) else 0
termination_by n => n
decreasing_by omega

theorem qz_der (c : ℕ → ℝ) (z : ℂ) : HasDerivAt (qz c) (qz' c z) z := by
  unfold qz qz'
  refine HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow (i + 1) z).const_mul _).congr_deriv ?_
  rw [Nat.add_sub_cancel]; push_cast; ring

def fE (c : ℕ → ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * qz c z)

theorem fE_der (c : ℕ → ℝ) (z : ℂ) : HasDerivAt (fE c) (Complex.I * qz' c z * fE c z) z :=
  (((qz_der c z).const_mul Complex.I).cexp).congr_deriv (by unfold fE; ring)

theorem fE_diff (c : ℕ → ℝ) : Differentiable ℂ (fE c) := fun z => (fE_der c z).differentiableAt
theorem qz'_diff (c : ℕ → ℝ) : Differentiable ℂ (qz' c) := by unfold qz'; fun_prop

theorem iter_poly (a : ℕ → ℂ) (N k : ℕ) : iteratedDeriv k (fun z : ℂ => ∑ i ∈ Finset.range N, a i * z ^ i) 0 = if k < N then (k ! : ℂ) * a k else 0 := by
  have h : ∀ k, iteratedDeriv k (fun z : ℂ => ∑ i ∈ Finset.range N, a i * z ^ i) = fun z => ∑ i ∈ Finset.range N, a i * (i.descFactorial k : ℂ) * z ^ (i - k) := by
    intro k
    induction k with
    | zero => funext z; simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      refine HasDerivAt.deriv (HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow (i - k) z).const_mul _).congr_deriv ?_)
      rw [Nat.descFactorial_succ, show i - (k + 1) = i - k - 1 by omega]; push_cast; ring
  rw [h]
  beta_reduce
  have z0 : ∀ i ∈ Finset.range N, i ≠ k → a i * (i.descFactorial k : ℂ) * (0 : ℂ) ^ (i - k) = 0 := fun i _ hi => by
    rcases Nat.lt_or_gt_of_ne hi with h1 | h1
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h1]; simp
    · rw [zero_pow (by omega), mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) z0, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, mul_comm]
  · exact Finset.sum_eq_zero fun i hi => z0 i hi (by have := Finset.mem_range.1 hi; omega)

theorem iter_fE (c : ℕ → ℝ) : ∀ n, iteratedDeriv n (fE c) 0 = (n ! : ℂ) * expC c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [iteratedDeriv_zero, fE, qz, expC]
    · have e : deriv (fE c) = (fun z => Complex.I * qz' c z) * fE c := funext fun z => (fE_der c z).deriv
      have d1 : ContDiffAt ℂ n (fun z => Complex.I * qz' c z) 0 := (((qz'_diff c).const_mul Complex.I).contDiff).contDiffAt
      rw [iteratedDeriv_succ', e, iteratedDeriv_mul d1 (fE_diff c).contDiff.contDiffAt, expC, Finset.sum_range (n := n + 1), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ n := by have := i.2; omega
      have e1 : iteratedDeriv i (fun z => Complex.I * qz' c z) 0 = Complex.I * if (i : ℕ) < 11 then ((i : ℕ) ! : ℂ) * ((c (i + 1) : ℂ) * (((i : ℕ) : ℂ) + 1)) else 0 := by
        rw [iteratedDeriv_const_mul_field]; congr 1
        exact iter_poly (fun i => (c (i + 1) : ℂ) * ((i : ℂ) + 1)) 11 i
      rw [e1, ih (n - i) (by omega)]
      split_ifs
      · have f : ((n + 1)! : ℂ) = ((n : ℂ) + 1) * ((n.choose i : ℂ) * ((i : ℕ) ! : ℂ) * ((n - i) ! : ℂ)) := by
          rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hi]; push_cast; ring
        have n0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [f]; field_simp
      · simp

/-- `exp (∑ |c_i| Rr^i)`: bound on the circle. -/
def Mc (c : ℕ → ℝ) (Rr : ℝ) : ℝ := Real.exp (∑ i ∈ Finset.range 11, |c (i + 1)| * Rr ^ (i + 1))

theorem expC_le (c : ℕ → ℝ) {Rr : ℝ} (hR : 0 < Rr) (n : ℕ) : ‖expC c n‖ ≤ Mc c Rr / Rr ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := Mc c Rr) n hR (fE_diff c).diffContOnCl fun z hz => by
    have nz : ‖z‖ = Rr := by simpa using hz
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_pow, nz, Complex.norm_real, Real.norm_eq_abs]
  have f0 : (0 : ℝ) < (n ! : ℝ) := by positivity
  rw [iter_fE, norm_mul, Complex.norm_natCast, mul_div_assoc] at h
  exact le_of_mul_le_mul_left h f0

/-- **Taylor polynomial with Cauchy remainder.** -/
theorem exp_taylor (c : ℕ → ℝ) {Rr : ℝ} (hR : 2 ≤ Rr) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp (((∑ i ∈ Finset.range 11, c (i + 1) * t ^ (i + 1) : ℝ) : ℂ) * Complex.I) - ∑ i ∈ Finset.range n, expC c i * (t : ℂ) ^ i‖ ≤ 2 * Mc c Rr / Rr ^ n := by
  have R0 : 0 < Rr := by linarith
  have hs := Complex.hasSum_taylorSeries_of_entire (fE_diff c) 0 (t : ℂ)
  have hs' : HasSum (fun i => expC c i * (t : ℂ) ^ i) (fE c t) := by
    refine hs.congr_fun fun i => ?_
    have : ((i ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    rw [iter_fE, sub_zero, smul_eq_mul, smul_eq_mul]; field_simp
  have e : Complex.exp (((∑ i ∈ Finset.range 11, c (i + 1) * t ^ (i + 1) : ℝ) : ℂ) * Complex.I) = fE c t := by unfold fE qz; push_cast; rw [mul_comm]
  have tl := (hasSum_nat_add_iff' n).2 hs'
  rw [e]
  have M0 : 0 < Mc c Rr := Real.exp_pos _
  have g := (hasSum_geometric_of_lt_one (inv_pos.2 R0).le (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (Mc c Rr / Rr ^ n)
  refine (tl.norm_le_of_bounded g fun i => ?_).trans ?_
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (expC_le c R0 (i + n)) (pow_le_one₀ (abs_nonneg _) ht) (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [pow_add, inv_pow]; field_simp
  · have : (1 - Rr⁻¹)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by have := inv_lt_one_of_one_lt₀ (by linarith : 1 < Rr); linarith) two_pos]
      have := inv_anti₀ two_pos hR; linarith
    calc _ ≤ Mc c Rr / Rr ^ n * 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-! ### The chain of cells -/

/-- Numbers of a chain; `n`: number of Taylor terms. -/
structure PosT where
  x : ℕ → ℝ
  m : ℕ → ℝ
  h : ℕ → ℝ
  c : ℕ → ℕ → ℝ
  G : ℕ → ℂ
  r : ℕ → ℝ
  Rr : ℕ → ℝ
  ε : ℕ → ℕ → ℝ
  τ : ℕ → ℝ
  eg : ℕ → ℝ
  n : ℕ

namespace PosT
variable (P : PosT)

/-- Cell `k`: `|x - m| ≤ h`. -/
def J (k : ℕ) : Set ℝ := Icc (P.m k - P.h k) (P.m k + P.h k)
/-- The polynomial of the angle with its derivatives. -/
def θP (k j : ℕ) (x : ℝ) : ℝ := ej (P.c k) j ((x - P.m k) / P.h k) / P.h k ^ j
/-- Integral of the Taylor polynomial of `e^{iθ}`. -/
def Q (k : ℕ) (x : ℝ) : ℂ := Complex.exp ((P.c k 0 : ℂ) * Complex.I) * (P.h k : ℂ) * ∑ i ∈ Finset.range P.n, expC (P.c k) i / ((i : ℂ) + 1) * (((x - P.m k) / P.h k : ℝ) : ℂ) ^ (i + 1)
/-- **The explicit position on cell `k`.** -/
def gP (k : ℕ) (x : ℝ) : ℂ := P.G k + (P.Q k x - P.Q k (P.x k))

theorem θP_der {k : ℕ} (hh : 0 < P.h k) (j : ℕ) (x : ℝ) : HasDerivAt (P.θP k j) (P.θP k (j + 1) x) x := by
  unfold θP
  refine (((ej_der (P.c k) j _).comp x (((hasDerivAt_id x).sub_const (P.m k)).div_const (P.h k))).div_const (P.h k ^ j)).congr_deriv ?_
  simp only [id]; field_simp; ring

theorem Q_der {k : ℕ} (hh : 0 < P.h k) (x : ℝ) :
    HasDerivAt (P.Q k) (Complex.exp ((P.c k 0 : ℂ) * Complex.I) * ∑ i ∈ Finset.range P.n, expC (P.c k) i * (((x - P.m k) / P.h k : ℝ) : ℂ) ^ i) x := by
  have t : HasDerivAt (fun x : ℝ => (((x - P.m k) / P.h k : ℝ) : ℂ)) ((((P.h k)⁻¹ : ℝ)) : ℂ) x :=
    (((hasDerivAt_id x).sub_const (P.m k)).div_const (P.h k)).ofReal_comp.congr_deriv (by rw [one_div])
  have hc : (P.h k : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold Q
  refine ((HasDerivAt.fun_sum fun i _ => ((t.pow (i + 1)).const_mul (expC (P.c k) i / ((i : ℂ) + 1)))).const_mul _).congr_deriv ?_
  rw [mul_assoc, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [Nat.add_sub_cancel]; push_cast; field_simp

/-- `e^{iθP}` against the derivative of `Q`. -/
theorem exp_near {k : ℕ} (hh : 0 < P.h k) (hR : 2 ≤ P.Rr k) (hτ : 2 * Mc (P.c k) (P.Rr k) / P.Rr k ^ P.n ≤ P.τ k) {x : ℝ} (hx : x ∈ P.J k) :
    ‖Complex.exp ((P.θP k 0 x : ℂ) * Complex.I) - Complex.exp ((P.c k 0 : ℂ) * Complex.I) * ∑ i ∈ Finset.range P.n, expC (P.c k) i * (((x - P.m k) / P.h k : ℝ) : ℂ) ^ i‖ ≤ P.τ k := by
  have ht : |(x - P.m k) / P.h k| ≤ 1 := by
    rw [abs_div, abs_of_pos hh, div_le_one hh]; exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e : P.θP k 0 x = P.c k 0 + ∑ i ∈ Finset.range 11, P.c k (i + 1) * ((x - P.m k) / P.h k) ^ (i + 1) := by
    simp [θP, ej, Finset.sum_range_succ' _ 11]; ring
  rw [e, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (exp_taylor _ hR _ ht).trans hτ
end PosT

/-- The angle `f` and its first derivatives against a polynomial on a cell. -/
theorem expI_lip (a b : ℝ) : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The position of the base on the cells `k ≤ N`.**  `jc` (joints): on the whole cell `J k`, also beyond a joint of the base, the angle and its derivatives are within `ε k j` of the polynomial. -/
structure PosD (b : Base) (P : PosT) (N jm : ℕ) : Prop where
  h0 : ∀ k ≤ N, 0 < P.h k ∧ P.x k ≤ P.x (k + 1) ∧ P.x k ∈ P.J k ∧ P.x (k + 1) ∈ P.J k
  jc : ∀ k ≤ N, ∀ j ≤ jm, ∀ x ∈ P.J k, |b.ft j x - P.θP k j x| ≤ P.ε k j
  rem : ∀ k ≤ N, 2 ≤ P.Rr k ∧ 2 * Mc (P.c k) (P.Rr k) / P.Rr k ^ P.n ≤ P.τ k
  x0 : P.x 0 = 0
  start : ‖P.G 0‖ ≤ P.r 0
  step : ∀ k < N, ‖P.gP k (P.x (k + 1)) - P.G (k + 1)‖ + P.r k + (P.ε k 0 + P.τ k) * (P.x (k + 1) - P.x k) ≤ P.r (k + 1)
  eg : ∀ k ≤ N, P.r k + (P.ε k 0 + P.τ k) * (2 * P.h k) ≤ P.eg k

/-- Two antiderivatives with near derivatives. -/
theorem near_of_der {F H : ℝ → ℂ} {F' H' : ℝ → ℂ} {a b C : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hH : ∀ x, HasDerivAt H (H' x) x) (hC : ∀ x ∈ Icc a b, ‖F' x - H' x‖ ≤ C) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : ‖(F y - H y) - (F x - H x)‖ ≤ C * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => F x - H x) (C := C) (s := Icc a b) (fun z _ => ((hF z).sub (hH z)).hasDerivWithinAt) hC (convex_Icc _ _) hx hy
  simpa [Real.norm_eq_abs] using this

section
variable {b : Base} {P : PosT} {N jm : ℕ}

theorem J_diam {k : ℕ} {x y : ℝ} (hx : x ∈ P.J k) (hy : y ∈ P.J k) : |y - x| ≤ 2 * P.h k := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

theorem PosD.near (h : PosD b P N jm) (hb : BaseReg b) {k : ℕ} (hk : k ≤ N) {x y : ℝ} (hx : x ∈ P.J k) (hy : y ∈ P.J k) :
    ‖(b.gt y - P.Q k y) - (b.gt x - P.Q k x)‖ ≤ (P.ε k 0 + P.τ k) * |y - x| := by
  have hh := (h.h0 k hk).1
  refine near_of_der hb.gt_der (P.Q_der hh) (fun z hz => ?_) hx hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp ((P.θP k 0 z : ℂ) * Complex.I)) _).trans (add_le_add ?_ (P.exp_near hh (h.rem k hk).1 (h.rem k hk).2 hz))
  exact (expI_lip _ _).trans (h.jc k hk 0 (Nat.zero_le _) z hz)

theorem PosD.node (h : PosD b P N jm) (hb : BaseReg b) (g0 : b.gt 0 = 0) : ∀ k ≤ N, ‖b.gt (P.x k) - P.G k‖ ≤ P.r k := by
  intro k
  induction k with
  | zero => intro _; rw [h.x0, g0, zero_sub, norm_neg]; exact h.start
  | succ k ih =>
    intro hk
    obtain ⟨-, a1, a2, a3⟩ := h.h0 k (by omega)
    have n1 := h.near hb (by omega : k ≤ N) a2 a3
    rw [abs_of_nonneg (by linarith)] at n1
    have e : b.gt (P.x (k + 1)) - P.G (k + 1) = (b.gt (P.x k) - P.G k) + ((b.gt (P.x (k + 1)) - P.Q k (P.x (k + 1))) - (b.gt (P.x k) - P.Q k (P.x k))) + (P.gP k (P.x (k + 1)) - P.G (k + 1)) := by
      unfold PosT.gP; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    linarith [ih (by omega), h.step k (by omega)]

/-- **Position lemma.** -/
theorem PosD.pos (h : PosD b P N jm) (hb : BaseReg b) (g0 : b.gt 0 = 0) {k : ℕ} (hk : k ≤ N) {x : ℝ} (hx : x ∈ P.J k) : ‖b.gt x - P.gP k x‖ ≤ P.eg k := by
  obtain ⟨-, a1, a2, a3⟩ := h.h0 k hk
  have n1 := h.near hb hk a2 hx
  have e0 : 0 ≤ P.ε k 0 := (abs_nonneg _).trans (h.jc k hk 0 (Nat.zero_le _) _ hx)
  have t0 : 0 ≤ P.τ k := le_trans (div_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) (pow_nonneg (by linarith [(h.rem k hk).1]) _)) (h.rem k hk).2
  have e : b.gt x - P.gP k x = (b.gt (P.x k) - P.G k) + ((b.gt x - P.Q k x) - (b.gt (P.x k) - P.Q k (P.x k))) := by unfold PosT.gP; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (h.node hb g0 k hk) (n1.trans (mul_le_mul_of_nonneg_left (J_diam a2 hx) (by linarith)))).trans (h.eg k hk))

/-- **The arc of cell `k`**: angle exactly `θP k`. -/
def cB (b : Base) (P : PosT) (k : ℕ) : Base where
  ft := P.θP k
  gt x := P.G k + ∫ y in P.x k..x, Complex.exp ((P.θP k 0 y : ℂ) * Complex.I)
  U := b.U
  dg := b.dg
  XB := b.XB

theorem cB_reg (hb : BaseReg b) {k : ℕ} (hh : 0 < P.h k) : BaseReg (cB b P k) where
  ft_der j _ x := P.θP_der hh j x
  gt_der x := by
    have cE : Continuous fun y : ℝ => Complex.exp ((P.θP k 0 y : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun y => (P.θP_der hh 0 y).continuousAt)).mul continuous_const)
    exact (intervalIntegral.integral_hasDerivAt_right (cE.intervalIntegrable _ _) cE.stronglyMeasurable.stronglyMeasurableAtFilter cE.continuousAt).const_add _
  dg_mono := hb.dg_mono
  dg_nn := hb.dg_nn

theorem PosD.r_nn (h : PosD b P N jm) : ∀ k ≤ N, 0 ≤ P.r k := by
  intro k
  induction k with
  | zero => intro _; exact (norm_nonneg _).trans h.start
  | succ k ih =>
    intro hk
    obtain ⟨hh, b1, b2, b3⟩ := h.h0 k (by omega)
    have e0 : 0 ≤ P.ε k 0 := (abs_nonneg _).trans (h.jc k (by omega) 0 (Nat.zero_le _) _ b2)
    have t0 : 0 ≤ P.τ k := (norm_nonneg _).trans (P.exp_near hh (h.rem k (by omega)).1 (h.rem k (by omega)).2 b2)
    linarith [ih (by omega), h.step k (by omega), norm_nonneg (P.gP k (P.x (k + 1)) - P.G (k + 1)), mul_nonneg (add_nonneg e0 t0) (sub_nonneg.2 b1)]

theorem PosD.cpos (h : PosD b P N jm) (hb : BaseReg b) {k : ℕ} (hk : k ≤ N) {x : ℝ} (hx : x ∈ P.J k) : ‖(cB b P k).gt x - P.gP k x‖ ≤ P.eg k := by
  obtain ⟨hh, a1, a2, a3⟩ := h.h0 k hk
  have n1 := near_of_der (cB_reg (P := P) hb hh).gt_der (P.Q_der hh) (fun z hz => P.exp_near hh (h.rem k hk).1 (h.rem k hk).2 hz) a2 hx
  have g0 : (cB b P k).gt (P.x k) = P.G k := by simp [cB]
  have e0 : 0 ≤ P.ε k 0 := (abs_nonneg _).trans (h.jc k hk 0 (Nat.zero_le _) _ hx)
  have t0 : 0 ≤ P.τ k := (norm_nonneg _).trans (P.exp_near hh (h.rem k hk).1 (h.rem k hk).2 hx)
  have r0 := h.r_nn k hk
  have e : (cB b P k).gt x - P.gP k x = ((cB b P k).gt x - P.Q k x) - ((cB b P k).gt (P.x k) - P.Q k (P.x k)) := by rw [g0]; unfold PosT.gP; ring
  rw [e]
  refine n1.trans ((mul_le_mul_of_nonneg_left (J_diam a2 hx) t0).trans (le_trans ?_ (h.eg k hk)))
  nlinarith [mul_nonneg e0 hh.le]
end

/-- info: 'CWFlow.Hairclip.P2W5.PosD.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PosD.pos
/-- info: 'CWFlow.Hairclip.P2W5.PosD.cpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PosD.cpos

end CWFlow.Hairclip.P2W5
