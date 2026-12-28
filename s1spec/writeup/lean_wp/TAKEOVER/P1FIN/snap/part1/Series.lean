import CWFlow.Hairclip.P1F.Laur
import CWFlow.Hairclip.P1X.Time
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# P1F 2: finite sine series with coefficients polynomial in time

`SS M a j x = ∑_{n=1}^M a_n n^j sin (n x + jπ/2)`: the `j`-th derivative of `∑ a_n sin nx`.  Orthogonality gives the `L²` norm (`nm_SS`), `|sin| ≤ 1` the sup.
`Slab`: exact dyadic coefficients `C k n / 2^pr` of `T_k(s) sin nx`, `s = 2(σ - s0)/h - 1`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology Polynomial

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X

/-! ### Sine series -/

/-- The `j`-th derivative of `∑ a_n sin nx`. -/
def SS (M : ℕ) (a : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 M, a n * (n : ℝ) ^ j * sin (n * x + j * (π / 2))

theorem SS_SJ (M : ℕ) (a : ℕ → ℝ) : SJ (SS M a) := fun j x => by
  unfold SS
  refine HasDerivAt.fun_sum fun n _ => ?_
  have h := ((((hasDerivAt_id x).const_mul (n : ℝ)).add_const ((j : ℝ) * (π / 2))).sin).const_mul (a n * (n : ℝ) ^ j)
  refine h.congr_deriv ?_
  have : (n : ℝ) * x + ((j + 1 : ℕ) : ℝ) * (π / 2) = n * x + j * (π / 2) + π / 2 := by push_cast; ring
  rw [this, sin_add_pi_div_two]; simp only [id]; ring

theorem SS_PEnd (M : ℕ) (a : ℕ → ℝ) : PEnd (SS M a) := fun i => by
  unfold SS
  constructor
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [show (n : ℝ) * 0 + ((2 * i : ℕ) : ℝ) * (π / 2) = i * π by push_cast; ring, sin_nat_mul_pi, mul_zero]
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [show (n : ℝ) * π + ((2 * i : ℕ) : ℝ) * (π / 2) = ((n + i : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi, mul_zero]

theorem SS_sub (M : ℕ) (a b : ℕ → ℝ) (j : ℕ) (x : ℝ) : SS M a j x - SS M b j x = SS M (fun n => a n - b n) j x := by
  unfold SS; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
theorem SS_add (M : ℕ) (a b : ℕ → ℝ) (j : ℕ) (x : ℝ) : SS M a j x + SS M b j x = SS M (fun n => a n + b n) j x := by
  unfold SS; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
/-- More modes, zero coefficients. -/
theorem SS_mono {M M' : ℕ} (h : M ≤ M') {a : ℕ → ℝ} (h0 : ∀ n, M < n → a n = 0) (j : ℕ) (x : ℝ) : SS M a j x = SS M' a j x := by
  unfold SS
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h) fun n h1 h2 => ?_
  rw [Finset.mem_Icc] at h1 h2
  rw [h0 n (by omega)]; ring

theorem SS_abs (M : ℕ) (a : ℕ → ℝ) (j : ℕ) (x : ℝ) : |SS M a j x| ≤ ∑ n ∈ Finset.Icc 1 M, |a n| * (n : ℝ) ^ j := by
  unfold SS
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ j)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

theorem int_cos_nat {k : ℤ} (hk : k ≠ 0) (j : ℕ) : I0 (fun x => cos (k * x + j * π)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h : ∀ x ∈ uIcc (0 : ℝ) π, HasDerivAt (fun x : ℝ => sin ((k : ℝ) * x + j * π) / k) (cos (k * x + j * π)) x := fun x _ => by
    have := ((((hasDerivAt_id x).const_mul (k : ℝ)).add_const ((j : ℝ) * π)).sin).div_const (k : ℝ)
    exact this.congr_deriv (by simp only [id]; field_simp)
  unfold I0
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show (k : ℝ) * π + j * π = ((k + j : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi, mul_zero, zero_add, sin_nat_mul_pi]; simp

theorem orth {m n : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    I0 (fun x => sin (m * x + j * (π / 2)) * sin (n * x + j * (π / 2))) = if m = n then π / 2 else 0 := by
  have e : ∀ x : ℝ, sin (m * x + j * (π / 2)) * sin (n * x + j * (π / 2)) =
      (1 / 2) * cos (((m - n : ℤ) : ℝ) * x + ((0 : ℕ) : ℝ) * π) - (1 / 2) * cos (((m + n : ℤ) : ℝ) * x + j * π) := fun x => by
    have h1 := cos_sub (m * x + j * (π / 2)) (n * x + j * (π / 2))
    have h2 := cos_add (m * x + j * (π / 2)) (n * x + j * (π / 2))
    rw [show (m : ℝ) * x + j * (π / 2) - (n * x + j * (π / 2)) = ((m - n : ℤ) : ℝ) * x + ((0 : ℕ) : ℝ) * π by push_cast; ring] at h1
    rw [show (m : ℝ) * x + j * (π / 2) + (n * x + j * (π / 2)) = ((m + n : ℤ) : ℝ) * x + j * π by push_cast; ring] at h2
    rw [h1, h2]; ring
  rw [I0_congr e, I0_sub (by fun_prop) (by fun_prop), I0_mul, I0_mul, int_cos_nat (k := (m + n : ℤ)) (by omega)]
  split_ifs with h
  · subst h; simp [I0]; ring
  · rw [int_cos_nat (by omega)]; ring

theorem I0_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, Continuous (f i)) : I0 (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, I0 (f i) :=
  integral_finsetSum fun i hi => (h i hi).intervalIntegrable _ _

/-- **Orthogonality.** -/
theorem I0_SS_sq (M : ℕ) (a : ℕ → ℝ) (j : ℕ) : I0 (fun x => SS M a j x ^ 2) = π / 2 * ∑ n ∈ Finset.Icc 1 M, a n ^ 2 * (n : ℝ) ^ (2 * j) := by
  have e : ∀ x, SS M a j x ^ 2 = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, (a m * (m : ℝ) ^ j * (a n * (n : ℝ) ^ j)) *
      (sin (m * x + j * (π / 2)) * sin (n * x + j * (π / 2))) := fun x => by
    rw [sq]; unfold SS; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [I0_congr e, I0_sum _ fun m _ => by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [I0_sum _ fun n _ => by fun_prop, Finset.sum_eq_single m]
  · rw [I0_mul, orth (Finset.mem_Icc.1 hm).1, if_pos rfl]; ring
  · intro n _ hne; rw [I0_mul, orth (Finset.mem_Icc.1 hm).1, if_neg hne.symm, mul_zero]
  · intro h; exact absurd hm h

theorem nm_SS (M : ℕ) (a : ℕ → ℝ) (j : ℕ) : nm (SS M a j) = √(π / 2 * ∑ n ∈ Finset.Icc 1 M, a n ^ 2 * (n : ℝ) ^ (2 * j)) := by
  unfold nm; rw [I0_SS_sq]

/-! ### Slabs -/

/-- Data of one time slab. -/
structure Slab where
  K : ℕ
  M : ℕ
  pr : ℕ
  C : ℕ → ℕ → ℤ
  s0 : ℚ
  h : ℚ

namespace Slab
variable (S : Slab)

/-- Coefficient of `T_k(s) sin nx`. -/
def cf (k n : ℕ) : ℝ := (S.C k n : ℝ) / 2 ^ S.pr
/-- The normalised time. -/
def tau (σ : ℝ) : ℝ := 2 * (σ - S.s0) / S.h - 1
/-- `T_k`. -/
def _root_.CWFlow.Hairclip.P1F.Tk (k : ℕ) (s : ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ k).eval s
/-- `T_k'`. -/
def _root_.CWFlow.Hairclip.P1F.Dk (k : ℕ) (s : ℝ) : ℝ := (Polynomial.derivative (Polynomial.Chebyshev.T ℝ k)).eval s
/-- `c_n` as a function of `s`. -/
def cn (n : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.range (S.K + 1), S.cf k n * Tk k s
/-- `d c_n/dσ` as a function of `s`. -/
def cd (n : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.range (S.K + 1), S.cf k n * Dk k s * (2 / S.h)
/-- The centre and its `x`-derivatives. -/
def c (j : ℕ) (σ x : ℝ) : ℝ := SS S.M (fun n => S.cn n (S.tau σ)) j x
/-- Its time derivative. -/
def cs (j : ℕ) (σ x : ℝ) : ℝ := SS S.M (fun n => S.cd n (S.tau σ)) j x

theorem tau_cont : Continuous S.tau := by unfold tau; fun_prop
theorem cn_cont (n : ℕ) : Continuous (S.cn n) := by
  unfold cn; exact continuous_finsetSum _ fun k _ => continuous_const.mul (Polynomial.differentiable _).continuous
theorem cd_cont (n : ℕ) : Continuous (S.cd n) := by
  unfold cd; exact continuous_finsetSum _ fun k _ => (continuous_const.mul (Polynomial.differentiable _).continuous).mul continuous_const

theorem JF_of {a : ℕ → ℝ → ℝ} (M : ℕ) (h : ∀ n, Continuous (a n)) : JF fun j σ x => SS M (fun n => a n σ) j x where
  sj σ := SS_SJ M _
  pe σ := SS_PEnd M _
  jc j := by
    unfold SS
    refine continuous_finsetSum _ fun n _ => ?_
    have := h n
    fun_prop

theorem c_JF : JF S.c := JF_of (a := fun n σ => S.cn n (S.tau σ)) S.M fun n => (S.cn_cont n).comp S.tau_cont
theorem cs_JF : JF S.cs := JF_of (a := fun n σ => S.cd n (S.tau σ)) S.M fun n => (S.cd_cont n).comp S.tau_cont

theorem tau_der (σ : ℝ) : HasDerivAt S.tau (2 / S.h) σ := by
  have := ((((hasDerivAt_id σ).sub_const (S.s0 : ℝ)).const_mul 2).div_const (S.h : ℝ)).sub_const 1
  exact this.congr_deriv (by simp)
theorem cn_der (n : ℕ) (σ : ℝ) : HasDerivAt (fun σ => S.cn n (S.tau σ)) (S.cd n (S.tau σ)) σ := by
  unfold cn cd
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := (((Polynomial.Chebyshev.T ℝ k).hasDerivAt (S.tau σ)).comp σ (S.tau_der σ)).const_mul (S.cf k n)
  exact this.congr_deriv (by simp only [Dk]; ring)
theorem dc (j : ℕ) (σ x : ℝ) : HasDerivAt (fun s => S.c j s x) (S.cs j σ x) σ := by
  unfold c cs SS
  exact HasDerivAt.fun_sum fun n _ => ((S.cn_der n σ).mul_const _).mul_const _

/-- The slab as a time interval. -/
theorem tau_mem (hh : 0 < S.h) {σ : ℝ} (h1 : (S.s0 : ℝ) ≤ σ) (h2 : σ ≤ S.s0 + S.h) : S.tau σ ∈ Icc (-1 : ℝ) 1 := by
  have h0 : (0 : ℝ) < S.h := by exact_mod_cast hh
  unfold tau
  constructor
  · have : 0 ≤ 2 * (σ - S.s0) / (S.h : ℝ) := div_nonneg (by linarith) h0.le
    linarith
  · have : 2 * (σ - S.s0) / (S.h : ℝ) ≤ 2 := by rw [div_le_iff₀ h0]; linarith
    linarith
end Slab

theorem Tk_abs (k : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |Tk k s| ≤ 1 := Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.2 hs)

namespace Slab
variable (S : Slab)

theorem cn_abs (n : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |S.cn n s| ≤ ∑ k ∈ Finset.range (S.K + 1), |S.cf k n| := by
  unfold cn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Tk_abs k hs)

/-- The coefficient sum for `sup |k_j|`. -/
def l1T (j : ℕ) : ℝ := (if j = 0 then 1 else 0) + ∑ n ∈ Finset.Icc 1 S.M, (∑ k ∈ Finset.range (S.K + 1), |S.cf k n|) * (n : ℝ) ^ (j + 1)

theorem kj_abs (j : ℕ) {σ : ℝ} (hs : S.tau σ ∈ Icc (-1 : ℝ) 1) (x : ℝ) : |kj S.c j σ x| ≤ S.l1T j := by
  unfold kj l1T
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · exact (SS_abs _ _ _ _).trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (S.cn_abs n hs) (by positivity))

/-- Gram matrix of `k_1`. -/
def Gr (k l : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 S.M, S.cf k n * S.cf l n * (n : ℝ) ^ 4

theorem k1_sq (σ : ℝ) : I0 (fun x => kj S.c 1 σ x ^ 2) =
    π / 2 * ∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), S.Gr k l * (Tk k (S.tau σ) * Tk l (S.tau σ)) := by
  have h : I0 (fun x => kj S.c 1 σ x ^ 2) = I0 fun x => SS S.M (fun n => S.cn n (S.tau σ)) 2 x ^ 2 := I0_congr fun x => by simp [kj, c]
  rw [h, I0_SS_sq]
  congr 1
  unfold Gr cn
  simp only [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem nm_k1 {σ : ℝ} (hs : S.tau σ ∈ Icc (-1 : ℝ) 1) :
    nm (kj S.c 1 σ) ≤ √(π / 2 * ∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), |S.Gr k l|) := by
  unfold nm
  refine sqrt_le_sqrt ?_
  rw [S.k1_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (Tk_abs k hs) (abs_nonneg _) (Tk_abs l hs))
end Slab

/-! ### The integral of `mm` over a piece -/

/-- A primitive of `T_m` (`x/0 = 0` makes `m = ±1` right too). -/
def PT (m : ℤ) (s : ℝ) : ℝ := ((Polynomial.Chebyshev.T ℝ (m + 1)).eval s / ((m : ℝ) + 1) - (Polynomial.Chebyshev.T ℝ (m - 1)).eval s / ((m : ℝ) - 1)) / 2

theorem T_div_der (n : ℤ) (s : ℝ) : HasDerivAt (fun s => (Polynomial.Chebyshev.T ℝ n).eval s / (n : ℝ)) ((Polynomial.Chebyshev.U ℝ (n - 1)).eval s) s := by
  have h := ((Polynomial.Chebyshev.T ℝ n).hasDerivAt s).div_const (n : ℝ)
  refine h.congr_deriv ?_
  rw [Polynomial.Chebyshev.T_derivative_eq_U]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [mul_div_assoc]; field_simp

theorem PT_der (m : ℤ) (s : ℝ) : HasDerivAt (PT m) ((Polynomial.Chebyshev.T ℝ m).eval s) s := by
  have h := ((T_div_der (m + 1) s).sub (T_div_der (m - 1) s)).div_const 2
  have e := congrArg (Polynomial.eval s) (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (m - 2))
  rw [show m - 2 + 2 = m by ring] at e
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat] at e
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  · rw [show m + 1 - 1 = m by ring, show m - 1 - 1 = m - 2 by ring]; linarith
  · simp only [PT, Pi.sub_apply]; push_cast; ring

/-- `∫ T_k T_l`. -/
def PP (k l : ℕ) (s : ℝ) : ℝ := (PT ((k : ℤ) + l) s + PT ((k : ℤ) - l) s) / 2

theorem PP_der (k l : ℕ) (s : ℝ) : HasDerivAt (PP k l) (Tk k s * Tk l s) s := by
  have h := ((PT_der ((k : ℤ) + l) s).add (PT_der ((k : ℤ) - l) s)).div_const 2
  refine h.congr_deriv ?_
  have e := congrArg (Polynomial.eval s) (Polynomial.Chebyshev.T_mul_T ℝ (k : ℤ) l)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat] at e
  unfold Tk; linarith

namespace Slab
variable (S : Slab)

/-- The integral of `mm` over `[a, b]` as a finite sum. -/
def mean (a b : ℝ) : ℝ := (S.h : ℝ) / 4 * ∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), S.Gr k l * (PP k l (S.tau b) - PP k l (S.tau a))

theorem mean_eq (hh : 0 < S.h) (a b : ℝ) : (∫ σ in a..b, mm fun j => kj S.c j σ) = S.mean a b := by
  have h0 : (S.h : ℝ) ≠ 0 := by have : (0 : ℝ) < S.h := by exact_mod_cast hh
                                exact this.ne'
  have hd : ∀ σ ∈ uIcc a b, HasDerivAt (fun σ => (S.h : ℝ) / 4 * ∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), S.Gr k l * PP k l (S.tau σ))
      (mm fun j => kj S.c j σ) σ := fun σ _ => by
    have h1 : HasDerivAt (fun σ => ∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), S.Gr k l * PP k l (S.tau σ))
        (∑ k ∈ Finset.range (S.K + 1), ∑ l ∈ Finset.range (S.K + 1), S.Gr k l * (Tk k (S.tau σ) * Tk l (S.tau σ) * (2 / S.h))) σ :=
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ((PP_der k l (S.tau σ)).comp σ (S.tau_der σ)).const_mul _
    refine (h1.const_mul _).congr_deriv ?_
    unfold mm
    rw [S.k1_sq]
    have : ∀ k l, S.Gr k l * (Tk k (S.tau σ) * Tk l (S.tau σ) * (2 / S.h)) = (2 / S.h) * (S.Gr k l * (Tk k (S.tau σ) * Tk l (S.tau σ))) := fun k l => by ring
    simp only [this, ← Finset.mul_sum]
    field_simp
    ring
  have hc : Continuous fun σ => mm fun j => kj S.c j σ := (int_joint (f := fun σ x => kj S.c 1 σ x ^ 2) ((kj_joint S.c_JF 1).pow 2)).div_const π
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), ← mul_sub, ← Finset.sum_sub_distrib]
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring
end Slab

/-- info: 'CWFlow.Hairclip.P1F.Slab.mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Slab.mean_eq
/-- info: 'CWFlow.Hairclip.P1F.Slab.nm_k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Slab.nm_k1

end CWFlow.Hairclip.P1F
