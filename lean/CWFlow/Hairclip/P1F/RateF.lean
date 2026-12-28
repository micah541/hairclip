import CWFlow.Hairclip.P1F.RateQ

/-!
# P1F 6: `P1X.Rate` on a time cell from finitely many numbers

Time: `T_k(sm + dl u)` is a polynomial in `u`; terms of degree `≥ 2` go to the error.  Space: Taylor polynomials of degree 5 at the cell centres.
`P`: quintic Hermite polynomials from nodal data, hence continuous.  `RD.OK` is the finite clause.
-/

open Set Real MeasureTheory
open scoped Topology Polynomial

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X Polynomial

/-! ### Taylor polynomials with a uniform remainder -/

theorem grow {f f' : ℝ → ℝ} {r A : ℝ} {n : ℕ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f r = 0) (hb : ∀ y, |f' y| ≤ A * |y - r| ^ n) (x : ℝ) :
    |f x| ≤ A * |x - r| ^ (n + 1) / (n + 1) := by
  have hg : ∀ τ : ℝ, HasDerivAt (fun τ => f (r + τ * (x - r))) (f' (r + τ * (x - r)) * (x - r)) τ := fun τ => by
    have h := (hf (r + τ * (x - r))).comp τ (((hasDerivAt_id τ).mul_const (x - r)).const_add r)
    exact h.congr_deriv (by simp)
  have hB : ∀ τ : ℝ, HasDerivAt (fun τ => A * |x - r| ^ (n + 1) / (n + 1) * τ ^ (n + 1)) (A * |x - r| ^ (n + 1) * τ ^ n) τ := fun τ => by
    refine ((hasDerivAt_pow (n + 1) τ).const_mul _).congr_deriv ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := fun τ => f (r + τ * (x - r))) (f' := fun τ => f' (r + τ * (x - r)) * (x - r))
    (fun τ _ => (hg τ).continuousAt.continuousWithinAt) (fun τ _ => (hg τ).hasDerivWithinAt) (by simp [h0]) hB (fun τ hτ => by
      rw [norm_eq_abs, abs_mul]
      have h1 := hb (r + τ * (x - r))
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1] at h1
      calc |f' (r + τ * (x - r))| * |x - r| ≤ A * (τ * |x - r|) ^ n * |x - r| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = _ := by rw [mul_pow, pow_succ]; ring) (right_mem_Icc.2 zero_le_one)
  simpa using this

/-- The Taylor polynomial of `z p` at `r`, `n` terms. -/
def tay (z : ℕ → ℝ → ℝ) (p n : ℕ) (r x : ℝ) : ℝ := ∑ e ∈ Finset.range n, z (p + e) r * (x - r) ^ e / e.factorial

theorem tay_err {z : ℕ → ℝ → ℝ} (hz : SJ z) (r : ℝ) : ∀ (n p : ℕ) {A : ℝ}, (∀ x, |z (p + n) x| ≤ A) → ∀ x, |z p x - tay z p n r x| ≤ A * |x - r| ^ n / n.factorial := by
  intro n
  induction n with
  | zero => intro p A h x; simpa [tay] using h x
  | succ n ih =>
    intro p A h x
    have h1 := ih (p + 1) (A := A) (fun x => by rw [show p + 1 + n = p + (n + 1) by ring]; exact h x)
    have hd : ∀ y, HasDerivAt (fun y => z p y - tay z p (n + 1) r y) (z (p + 1) y - tay z (p + 1) n r y) y := fun y => by
      refine (hz p y).sub ?_
      unfold tay
      simp only [Finset.sum_range_succ' _ n]
      have : HasDerivAt (fun y => ∑ e ∈ Finset.range n, z (p + (e + 1)) r * (y - r) ^ (e + 1) / (e + 1).factorial) (∑ e ∈ Finset.range n, z (p + 1 + e) r * (y - r) ^ e / e.factorial) y :=
        HasDerivAt.fun_sum fun e _ => by
          have h := ((((hasDerivAt_id y).sub_const r).pow (e + 1)).const_mul (z (p + (e + 1)) r)).div_const ((e + 1).factorial : ℝ)
          refine h.congr_deriv ?_
          rw [show p + 1 + e = p + (e + 1) by ring, Nat.factorial_succ]
          have a : (e.factorial : ℝ) ≠ 0 := by positivity
          have b : (e : ℝ) + 1 ≠ 0 := by positivity
          push_cast; simp only [id, Nat.add_sub_cancel]; field_simp
      simpa using this.add_const (z (p + 0) r * (y - r) ^ 0 / (Nat.factorial 0 : ℝ))
    have h2 := grow (f := fun y => z p y - tay z p (n + 1) r y) (r := r) (A := A / n.factorial) hd (by
      show z p r - tay z p (n + 1) r r = 0
      unfold tay; rw [Finset.sum_range_succ']; simp) (fun y => (h1 y).trans (le_of_eq (by ring))) x
    refine h2.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    have a : (n.factorial : ℝ) ≠ 0 := by positivity
    have b : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-! ### Time expansion -/

/-- `T_k (sm + dl X)`. -/
def Wk (sm dl : ℝ) (k : ℕ) : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp (C sm + C dl * X)
/-- Coefficients of degree `≥ 2`. -/
def t2 (p : ℝ[X]) : ℝ := ∑ e ∈ (p.support.erase 0).erase 1, |p.coeff e|

theorem t2_nonneg (p : ℝ[X]) : 0 ≤ t2 p := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem t2_bd (p : ℝ[X]) {u : ℝ} (hu : |u| ≤ 1) : |p.eval u - (p.coeff 0 + p.coeff 1 * u)| ≤ t2 p := by
  have h : p.eval u = p.coeff 0 + (p.coeff 1 * u + ∑ e ∈ (p.support.erase 0).erase 1, p.coeff e * u ^ e) := by
    rw [erase_sum p (p.support.erase 0) (fun e he => by by_cases h : e = 0 <;> simp_all) (by simp) (Finset.erase_subset _ _)]
    congr 1
    by_cases h1 : 1 ∈ p.support.erase 0
    · rw [← Finset.add_sum_erase _ _ h1, pow_one]
    · have h2 : p.coeff 1 = 0 := by simpa using h1
      rw [h2, zero_mul, zero_add, Finset.erase_eq_of_notMem h1]
  rw [h, show p.coeff 0 + (p.coeff 1 * u + ∑ e ∈ (p.support.erase 0).erase 1, p.coeff e * u ^ e) - (p.coeff 0 + p.coeff 1 * u) =
    ∑ e ∈ (p.support.erase 0).erase 1, p.coeff e * u ^ e by ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => mono_abs hu e)

namespace Slab
variable (S : Slab) (sm dl : ℝ)

def a0 (n : ℕ) : ℝ := ∑ k ∈ Finset.range (S.K + 1), S.cf k n * (Wk sm dl k).coeff 0
def a1 (n : ℕ) : ℝ := ∑ k ∈ Finset.range (S.K + 1), S.cf k n * (Wk sm dl k).coeff 1
def ar (n : ℕ) : ℝ := ∑ k ∈ Finset.range (S.K + 1), |S.cf k n| * t2 (Wk sm dl k)

theorem ar_nonneg (n : ℕ) : 0 ≤ S.ar sm dl n := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (t2_nonneg _)

theorem cn_exp (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) : |S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n)| ≤ S.ar sm dl n := by
  have e : S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n) =
      ∑ k ∈ Finset.range (S.K + 1), S.cf k n * ((Wk sm dl k).eval u - ((Wk sm dl k).coeff 0 + (Wk sm dl k).coeff 1 * u)) := by
    unfold cn a0 a1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Wk sm dl k).eval u = Tk k (sm + dl * u) := by unfold Wk Tk; simp [eval_comp]
    rw [this]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (t2_bd _ hu) (abs_nonneg _)

/-- `ℓ¹` norm of the `p`-th derivative. -/
def _root_.CWFlow.Hairclip.P1F.lp (M : ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 M, |a n| * (n : ℝ) ^ p

/-- Error of the field `u⁽ᵖ⁾` on a cell of half width `hh` centred at `r`. -/
def fe (p : ℕ) (r hh : ℝ) : ℝ := lp S.M (S.a0 sm dl) (p + 6) * hh ^ 6 / 720 +
  (|SS S.M (S.a1 sm dl) p r| + |SS S.M (S.a1 sm dl) (p + 1) r| * hh + lp S.M (S.a1 sm dl) (p + 2) * hh ^ 2 / 2) + lp S.M (S.ar sm dl) p

/-- The field `u⁽ᵖ⁾` on the cell as a polynomial in `t`. -/
def fp (p : ℕ) (r hh : ℝ) : ℝ[X] := ∑ e ∈ Finset.range 6, Polynomial.C (SS S.M (S.a0 sm dl) (p + e) r * hh ^ e / e.factorial) * X ^ e

theorem field_err (p : ℕ) {r hh u t : ℝ} (hh0 : 0 ≤ hh) (hu : |u| ≤ 1) (ht : |t| ≤ 1) :
    |SS S.M (fun n => S.cn n (sm + dl * u)) p (r + hh * t) - (S.fp sm dl p r hh).eval t| ≤ S.fe sm dl p r hh := by
  set x := r + hh * t with hx
  have hxr : |x - r| ≤ hh := by rw [hx, add_sub_cancel_left, abs_mul, abs_of_nonneg hh0]; exact mul_le_of_le_one_right hh0 ht
  have e1 : SS S.M (fun n => S.cn n (sm + dl * u)) p x = SS S.M (S.a0 sm dl) p x + u * SS S.M (S.a1 sm dl) p x +
      SS S.M (fun n => S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n)) p x := by
    unfold SS; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have b1 : |SS S.M (S.a0 sm dl) p x - (S.fp sm dl p r hh).eval t| ≤ lp S.M (S.a0 sm dl) (p + 6) * hh ^ 6 / 720 := by
    have h := tay_err (SS_SJ S.M (S.a0 sm dl)) r 6 p (fun x => SS_abs S.M (S.a0 sm dl) (p + 6) x) x
    have e : (S.fp sm dl p r hh).eval t = tay (SS S.M (S.a0 sm dl)) p 6 r x := by
      unfold fp tay
      rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, hx, add_sub_cancel_left, mul_pow]; ring
    rw [e]
    refine h.trans ?_
    have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [this]
    have h0 : 0 ≤ lp S.M (S.a0 sm dl) (p + 6) := Finset.sum_nonneg fun _ _ => by positivity
    unfold lp at h0 ⊢
    gcongr
  have b2 : |u * SS S.M (S.a1 sm dl) p x| ≤ |SS S.M (S.a1 sm dl) p r| + |SS S.M (S.a1 sm dl) (p + 1) r| * hh + lp S.M (S.a1 sm dl) (p + 2) * hh ^ 2 / 2 := by
    have h := tay_err (SS_SJ S.M (S.a1 sm dl)) r 2 p (fun x => SS_abs S.M (S.a1 sm dl) (p + 2) x) x
    have e : tay (SS S.M (S.a1 sm dl)) p 2 r x = SS S.M (S.a1 sm dl) p r + SS S.M (S.a1 sm dl) (p + 1) r * (x - r) := by simp [tay, Finset.sum_range_succ]
    rw [e] at h
    have h0 : 0 ≤ lp S.M (S.a1 sm dl) (p + 2) := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : lp S.M (S.a1 sm dl) (p + 2) * |x - r| ^ 2 / 2 ≤ lp S.M (S.a1 sm dl) (p + 2) * hh ^ 2 / 2 := by gcongr
    have h3 : |SS S.M (S.a1 sm dl) (p + 1) r * (x - r)| ≤ |SS S.M (S.a1 sm dl) (p + 1) r| * hh := by rw [abs_mul]; gcongr
    have h4 : |SS S.M (S.a1 sm dl) p x| ≤ |SS S.M (S.a1 sm dl) p r| + |SS S.M (S.a1 sm dl) (p + 1) r| * hh + lp S.M (S.a1 sm dl) (p + 2) * hh ^ 2 / 2 := by
      have h5 := abs_add_three (SS S.M (S.a1 sm dl) p r) (SS S.M (S.a1 sm dl) (p + 1) r * (x - r)) (SS S.M (S.a1 sm dl) p x - (SS S.M (S.a1 sm dl) p r + SS S.M (S.a1 sm dl) (p + 1) r * (x - r)))
      rw [show SS S.M (S.a1 sm dl) p r + SS S.M (S.a1 sm dl) (p + 1) r * (x - r) + (SS S.M (S.a1 sm dl) p x - (SS S.M (S.a1 sm dl) p r + SS S.M (S.a1 sm dl) (p + 1) r * (x - r))) =
        SS S.M (S.a1 sm dl) p x by ring] at h5
      have h6 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [h6] at h
      unfold lp at h2 ⊢
      linarith
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h4
  have b3 : |SS S.M (fun n => S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n)) p x| ≤ lp S.M (S.ar sm dl) p := by
    refine (SS_abs _ _ _ _).trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_of_nonneg (S.ar_nonneg sm dl n)]; exact S.cn_exp sm dl n hu
  rw [e1]
  have h := abs_add_three (SS S.M (S.a0 sm dl) p x - (S.fp sm dl p r hh).eval t) (u * SS S.M (S.a1 sm dl) p x)
    (SS S.M (fun n => S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n)) p x)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add b1 b2) b3))
  congr 1; ring

/-- The mean at the centre time and its variation. -/
def me : ℝ := 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.a0 sm dl n ^ 2 * (n : ℝ) ^ 4
def mv : ℝ := |∑ n ∈ Finset.Icc 1 S.M, S.a0 sm dl n * S.a1 sm dl n * (n : ℝ) ^ 4| + 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.a1 sm dl n ^ 2 * (n : ℝ) ^ 4 +
  ∑ n ∈ Finset.Icc 1 S.M, ((|S.a0 sm dl n| + |S.a1 sm dl n|) * S.ar sm dl n + 1 / 2 * S.ar sm dl n ^ 2) * (n : ℝ) ^ 4

theorem mm_err {σ u : ℝ} (hu : |u| ≤ 1) (hs : S.tau σ = sm + dl * u) : |mm (fun j => kj S.c j σ) - S.me sm dl| ≤ S.mv sm dl := by
  have e0 : mm (fun j => kj S.c j σ) = 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.cn n (sm + dl * u) ^ 2 * (n : ℝ) ^ 4 := by
    unfold mm
    have h : I0 (fun x => kj S.c 1 σ x ^ 2) = I0 fun x => SS S.M (fun n => S.cn n (S.tau σ)) 2 x ^ 2 := I0_congr fun x => by simp [kj, c]
    rw [h, I0_SS_sq, hs]; field_simp
  rw [e0]; unfold me mv
  set q := fun n => S.cn n (sm + dl * u) - (S.a0 sm dl n + u * S.a1 sm dl n) with hq
  have e1 : 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.cn n (sm + dl * u) ^ 2 * (n : ℝ) ^ 4 - 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.a0 sm dl n ^ 2 * (n : ℝ) ^ 4 =
      u * (∑ n ∈ Finset.Icc 1 S.M, S.a0 sm dl n * S.a1 sm dl n * (n : ℝ) ^ 4) + u ^ 2 * (1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.a1 sm dl n ^ 2 * (n : ℝ) ^ 4) +
      ∑ n ∈ Finset.Icc 1 S.M, ((S.a0 sm dl n + u * S.a1 sm dl n) * q n + 1 / 2 * q n ^ 2) * (n : ℝ) ^ 4 := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [hq]; ring
  rw [e1]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu
  · have h0 : 0 ≤ 1 / 2 * ∑ n ∈ Finset.Icc 1 S.M, S.a1 sm dl n ^ 2 * (n : ℝ) ^ 4 := by positivity
    rw [abs_mul, abs_of_nonneg h0, abs_pow]; exact mul_le_of_le_one_left h0 (pow_le_one₀ (abs_nonneg _) hu)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hqn : |q n| ≤ S.ar sm dl n := S.cn_exp sm dl n hu
    have h1 : |S.a0 sm dl n + u * S.a1 sm dl n| ≤ |S.a0 sm dl n| + |S.a1 sm dl n| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu))
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 hqn (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_pow]; norm_num; rw [← sq_abs (q n)]; exact pow_le_pow_left₀ (abs_nonneg _) hqn 2
end Slab

/-! ### The Riccati function -/

/-- Quintic Hermite polynomial on `[-1, 1]`: values `a, b`, first derivatives `u, v`, second `e, f`. -/
def herm (a b u v e f : ℝ) : ℝ[X] :=
  let c4 := (e + f - v + u) / 16
  let c2 := (v - u) / 4 - 2 * c4
  let c0 := (a + b) / 2 - c2 - c4
  let z := (u + v - b + a) / 2
  let c5 := ((f - e) / 2 - 3 * z) / 8
  let c3 := z / 2 - 2 * c5
  let c1 := (b - a) / 2 - c3 - c5
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5

theorem herm_ends (a b u v e f : ℝ) : (herm a b u v e f).eval (-1) = a ∧ (herm a b u v e f).eval 1 = b := by
  constructor <;> simp [herm] <;> ring

/-- Data of the certificate on one time cell: `n` cells with end points `π ξ_c / H`; nodal values, derivatives, second derivatives of `P` (used for `i ≤ j`); weights. -/
structure RD where
  n : ℕ
  H : ℕ
  ξ : ℕ → ℕ
  V : ℕ → Fin 4 → Fin 4 → ℝ
  V1 : ℕ → Fin 4 → Fin 4 → ℝ
  V2 : ℕ → Fin 4 → Fin 4 → ℝ
  q : ℕ → Fin 4 → ℝ

namespace RD
variable (R : RD)

/-- Node, centre and half width. -/
def nd (c : ℕ) : ℝ := π * R.ξ c / R.H
def xc (c : ℕ) : ℝ := π * (R.ξ c + R.ξ (c + 1)) / (2 * R.H)
def hw (c : ℕ) : ℝ := π * (R.ξ (c + 1) - R.ξ c) / (2 * R.H)
/-- `P` on a cell. -/
def Pc (c : ℕ) (i j : Fin 4) : ℝ[X] := herm (R.V c (min i j) (max i j)) (R.V (c + 1) (min i j) (max i j)) (R.hw c * R.V1 c (min i j) (max i j))
  (R.hw c * R.V1 (c + 1) (min i j) (max i j)) (R.hw c ^ 2 * R.V2 c (min i j) (max i j)) (R.hw c ^ 2 * R.V2 (c + 1) (min i j) (max i j))

/-- The cell data of `CellD` for a slab, a time cell and the rate `μ`. -/
def cell (S : Slab) (sm dl μ : ℝ) (c : ℕ) : CellD where
  pk := 1 + S.fp sm dl 1 (R.xc c) (R.hw c)
  pw := S.fp sm dl 2 (R.xc c) (R.hw c)
  pq := S.fp sm dl 3 (R.xc c) (R.hw c)
  P := R.Pc c
  ih := 1 / R.hw c
  m0 := S.me sm dl
  d0 := S.fe sm dl 1 (R.xc c) (R.hw c)
  d1 := S.fe sm dl 2 (R.xc c) (R.hw c)
  d2 := S.fe sm dl 3 (R.xc c) (R.hw c)
  dm := S.mv sm dl
  μ := μ

/-- `P` on `y₀ = y₃ = 0` is nonnegative (`s = 1`) or nonpositive (`s = -1`). -/
def EndOK (V : Fin 4 → Fin 4 → ℝ) (s : ℝ) : Prop := (0 < s * V 1 1 ∧ V 1 2 ^ 2 ≤ V 1 1 * V 2 2) ∨ (V 1 1 = 0 ∧ V 1 2 = 0 ∧ V 2 2 = 0)

/-- **The finite clause for one time cell** `s = sm + dl u`, `|u| ≤ 1`. -/
structure OK (S : Slab) (sm dl μ : ℝ) : Prop where
  H0 : 0 < R.H
  ξ0 : R.ξ 0 = 0
  ξn : R.ξ R.n = R.H
  mono : ∀ c < R.n, R.ξ c < R.ξ (c + 1)
  left : EndOK (R.V 0) (-1)
  right : EndOK (R.V R.n) 1
  cell : ∀ c < R.n, (R.cell S sm dl μ c).OK (R.q c)

/-- Local coordinate. -/
def tt (c : ℕ) (x : ℝ) : ℝ := (x - R.xc c) / R.hw c

theorem _root_.CWFlow.Hairclip.P1F.EndOK_le {V : Fin 4 → Fin 4 → ℝ} {s : ℝ} (hs : s ^ 2 = 1) (h : EndOK V s) (a b : ℝ) :
    0 ≤ s * (V 1 1 * a ^ 2 + 2 * V 1 2 * (a * b) + V 2 2 * b ^ 2) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have h3 : (s * V 1 1) * (s * (V 1 1 * a ^ 2 + 2 * V 1 2 * (a * b) + V 2 2 * b ^ 2)) = (V 1 1 * a + V 1 2 * b) ^ 2 + (V 1 1 * V 2 2 - V 1 2 ^ 2) * b ^ 2 := by
      linear_combination (V 1 1 * (V 1 1 * a ^ 2 + 2 * V 1 2 * (a * b) + V 2 2 * b ^ 2)) * hs
    have h4 : 0 ≤ (V 1 1 * a + V 1 2 * b) ^ 2 + (V 1 1 * V 2 2 - V 1 2 ^ 2) * b ^ 2 := by
      have := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg b); positivity
    rw [← h3] at h4
    exact nonneg_of_mul_nonneg_right h4 h1
  · rw [h1, h2, h3]; simp

/-- Gluing: pieces that agree at the nodes. -/
def _root_.CWFlow.Hairclip.P1F.glue (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f 0
  | m + 1 => fun x => if x ≤ t (m + 1) then glue t f m x else f (m + 1) x

theorem _root_.CWFlow.Hairclip.P1F.chain_le {t : ℕ → ℝ} {m : ℕ} (h : ∀ c < m, t c < t (c + 1)) {c e : ℕ} (hc : c ≤ e) (he : e ≤ m) : t c ≤ t e := by
  induction e, hc using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h k (by omega)).le

theorem _root_.CWFlow.Hairclip.P1F.glue_spec {t : ℕ → ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ c, Continuous (f c)) : ∀ m, (∀ c < m, t c < t (c + 1)) →
    (∀ c < m, f c (t (c + 1)) = f (c + 1) (t (c + 1))) → Continuous (glue t f m) ∧ (∀ c < m, ∀ x ∈ Icc (t c) (t (c + 1)), glue t f m x = f c x) ∧
      (∀ x, t m ≤ x → glue t f m x = f m x) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨hf 0, fun c hc => absurd hc (Nat.not_lt_zero _), fun x _ => rfl⟩
  | succ m ih =>
    intro hm hj
    obtain ⟨h1, h2, h3⟩ := ih (fun c hc => hm c (by omega)) fun c hc => hj c (by omega)
    have hd : ∀ x, glue t f (m + 1) x = if x ≤ t (m + 1) then glue t f m x else f (m + 1) x := fun _ => rfl
    have he : glue t f m (t (m + 1)) = f (m + 1) (t (m + 1)) := by rw [h3 _ (hm m (by omega)).le]; exact hj m (by omega)
    refine ⟨?_, fun c hc x hx => ?_, fun x hx => ?_⟩
    · exact Continuous.if_le h1 (hf (m + 1)) continuous_id continuous_const fun x hx => by rw [show x = t (m + 1) from hx]; exact he
    · rw [hd, if_pos (hx.2.trans (chain_le hm (by omega) le_rfl))]
      rcases Nat.lt_or_ge c m with h | h
      · exact h2 c h x hx
      · obtain rfl : c = m := by omega
        exact h3 x hx.1
    · rw [hd]
      split_ifs with h
      · rw [le_antisymm h hx]; exact he
      · rfl

variable {R}

section
variable {S : Slab} {sm dl μ : ℝ} (h : R.OK S sm dl μ)
include h

theorem OK.Hr : (0 : ℝ) < R.H := by exact_mod_cast h.H0
theorem OK.hw_pos {c : ℕ} (hc : c < R.n) : 0 < R.hw c := by
  have := h.Hr
  have h2 : (R.ξ c : ℝ) < R.ξ (c + 1) := by exact_mod_cast h.mono c hc
  unfold RD.hw; exact div_pos (mul_pos pi_pos (by linarith)) (by positivity)
theorem OK.nd_eq (c : ℕ) : R.nd c = R.xc c - R.hw c ∧ R.nd (c + 1) = R.xc c + R.hw c := by
  have := h.Hr.ne'
  unfold RD.nd RD.xc RD.hw; constructor <;> field_simp <;> ring
theorem OK.nd_lt {c : ℕ} (hc : c < R.n) : R.nd c < R.nd (c + 1) := by
  rw [(h.nd_eq c).1, (h.nd_eq c).2]; linarith [h.hw_pos hc]

/-- **`P1X.Rate` from the finite clause.** -/
theorem OK.rate {σ u : ℝ} (hu : |u| ≤ 1) (hs : S.tau σ = sm + dl * u) :
    ∃ P dP : Fin 4 → Fin 4 → ℝ → ℝ, Rate (fun j => kj S.c j σ) (1 / 1024) μ R.n R.nd P dP := by
  have hn : 0 < R.n := by
    rcases Nat.eq_zero_or_pos R.n with hz | hz
    · have h1 := h.ξn; rw [hz, h.ξ0] at h1; have := h.H0; omega
    · exact hz
  obtain ⟨m, hm⟩ : ∃ m, R.n = m + 1 := ⟨R.n - 1, by omega⟩
  set f : Fin 4 → Fin 4 → ℕ → ℝ → ℝ := fun i j c x => (R.Pc c i j).eval (R.tt c x) with hf
  have fc : ∀ i j c, Continuous (f i j c) := fun i j c => by
    have : Continuous (R.tt c) := by unfold RD.tt; fun_prop
    exact (R.Pc c i j).differentiable.continuous.comp this
  have t0 : ∀ c < R.n, R.tt c (R.nd c) = -1 := fun c hc => by
    have := (h.hw_pos hc).ne'
    unfold RD.tt; rw [(h.nd_eq c).1]; field_simp; ring
  have t1 : ∀ c < R.n, R.tt c (R.nd (c + 1)) = 1 := fun c hc => by
    have := (h.hw_pos hc).ne'
    unfold RD.tt; rw [(h.nd_eq c).2]; field_simp; ring
  have fj : ∀ i j, ∀ c < m, f i j c (R.nd (c + 1)) = f i j (c + 1) (R.nd (c + 1)) := fun i j c hc => by
    simp only [hf]; rw [t1 c (by omega), t0 (c + 1) (by omega)]; unfold RD.Pc; rw [(herm_ends _ _ _ _ _ _).2, (herm_ends _ _ _ _ _ _).1]
  have G := fun i j => glue_spec (t := R.nd) (fc i j) m (fun c hc => h.nd_lt (by omega)) (fj i j)
  set P : Fin 4 → Fin 4 → ℝ → ℝ := fun i j => glue R.nd (f i j) m with hP
  have Pv : ∀ i j, ∀ c < R.n, ∀ x ∈ Icc (R.nd c) (R.nd (c + 1)), P i j x = f i j c x := fun i j c hc x hx => by
    rcases Nat.lt_or_ge c m with hcm | hcm
    · exact (G i j).2.1 c hcm x hx
    · obtain rfl : c = m := by omega
      exact (G i j).2.2 x hx.1
  have Pd : ∀ i j, ∀ c < R.n, ∀ x ∈ Ioo (R.nd c) (R.nd (c + 1)), HasDerivAt (P i j) (1 / R.hw c * (derivative (R.Pc c i j)).eval (R.tt c x)) x := fun i j c hc x hx => by
    have h1 : HasDerivAt (R.tt c) (1 / R.hw c) x := by unfold RD.tt; exact ((hasDerivAt_id x).sub_const _).div_const _
    have h2 := ((R.Pc c i j).hasDerivAt (R.tt c x)).comp x h1
    refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using Pv i j c hc y (Ioo_subset_Icc_self hy)
  have sy : ∀ c i j, R.Pc c i j = R.Pc c j i := fun c i j => by unfold RD.Pc; rw [min_comm i j, max_comm i j]
  have n0 : R.nd 0 = 0 := by unfold RD.nd; rw [h.ξ0]; simp
  have nn : R.nd R.n = π := by unfold RD.nd; rw [h.ξn]; have := h.Hr.ne'; field_simp
  have ends : ∀ (V : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ → ℝ) (x : ℝ) (y : Fin 4 → ℝ), (∀ i j, Q i j x = V (min i j) (max i j)) → y 0 = 0 → y 3 = 0 →
      qP Q x y = V 1 1 * y 1 ^ 2 + 2 * V 1 2 * (y 1 * y 2) + V 2 2 * y 2 ^ 2 := fun V Q x y hQ y0 y3 => by
    unfold qP
    simp only [hQ, Fin.sum_univ_four, y0, y3, mul_zero, zero_mul, add_zero, zero_add]
    rw [show min (1 : Fin 4) 1 = 1 by decide, show max (1 : Fin 4) 1 = 1 by decide, show min (1 : Fin 4) 2 = 1 by decide, show max (1 : Fin 4) 2 = 2 by decide,
      show min (2 : Fin 4) 1 = 1 by decide, show max (2 : Fin 4) 1 = 2 by decide, show min (2 : Fin 4) 2 = 2 by decide, show max (2 : Fin 4) 2 = 2 by decide]
    ring
  refine ⟨P, fun i j => deriv (P i j), n0, nn, fun c hc => (h.nd_lt hc).le, fun i j => (G i j).1.continuousOn, fun c hc x hx i j => (Pd i j c hc x hx).differentiableAt.hasDerivAt,
    fun c hc x hx y v => ?_, fun y y0 y3 => ?_, fun y y0 y3 => ?_⟩
  · have hw := h.hw_pos hc
    have ht : |R.tt c x| ≤ 1 := by
      have a := hx.1; have b := hx.2
      rw [(h.nd_eq c).1] at a; rw [(h.nd_eq c).2] at b
      unfold RD.tt; rw [abs_le, le_div_iff₀ hw, div_le_iff₀ hw]; constructor <;> linarith
    have hxe : R.xc c + R.hw c * R.tt c x = x := by unfold RD.tt; field_simp; ring
    have fld : ∀ p, |S.c p σ x - (S.fp sm dl p (R.xc c) (R.hw c)).eval (R.tt c x)| ≤ S.fe sm dl p (R.xc c) (R.hw c) := fun p => by
      have := S.field_err sm dl p (r := R.xc c) hw.le hu ht
      rw [hxe] at this
      unfold Slab.c; rw [hs]; exact this
    have key := (R.cell S sm dl μ c).form (h.cell c hc) (sy c) (t := R.tt c x) (κ := kj S.c 0 σ x) (ω := kj S.c 1 σ x) (θ := kj S.c 2 σ x) (mv := mm fun j => kj S.c j σ) ht
      (by simpa [kj, RD.cell] using fld 1) (by simpa [kj, RD.cell] using fld 2) (by simpa [kj, RD.cell] using fld 3) (S.mm_err sm dl hu hs) y v
    have e1 : qP (fun i j => deriv (P i j)) x y = ∑ i, ∑ j, (R.cell S sm dl μ c).ih * (derivative ((R.cell S sm dl μ c).P i j)).eval (R.tt c x) * (y i * y j) := by
      unfold qP
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        show deriv (P i j) x * _ = _
        rw [(Pd i j c hc x hx).deriv]; rfl
    have e2 : ∀ i j, P i j x = ((R.cell S sm dl μ c).P i j).eval (R.tt c x) := fun i j => Pv i j c hc x (Ioo_subset_Icc_self hx)
    rw [e1]
    simp only [e2]
    exact key
  · have hQ : ∀ i j, P i j 0 = R.V 0 (min i j) (max i j) := fun i j => by
      have := Pv i j 0 hn (R.nd 0) (left_mem_Icc.2 (h.nd_lt hn).le)
      simp only [hf] at this
      rw [t0 0 hn, n0] at this
      rw [this]; unfold RD.Pc; rw [(herm_ends _ _ _ _ _ _).1]
    rw [ends _ _ _ _ hQ y0 y3]
    have := EndOK_le (by norm_num) h.left (y 1) (y 2)
    linarith
  · have hQ : ∀ i j, P i j π = R.V R.n (min i j) (max i j) := fun i j => by
      have := Pv i j m (by omega) (R.nd (m + 1)) (right_mem_Icc.2 (h.nd_lt (by omega)).le)
      simp only [hf] at this
      rw [t1 m (by omega), ← hm, nn] at this
      rw [this]; unfold RD.Pc; rw [(herm_ends _ _ _ _ _ _).2, hm]
    rw [ends _ _ _ _ hQ y0 y3]
    have := EndOK_le (by norm_num) h.right (y 1) (y 2)
    linarith
end
end RD

/-- info: 'CWFlow.Hairclip.P1F.RD.OK.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RD.OK.rate

end CWFlow.Hairclip.P1F
