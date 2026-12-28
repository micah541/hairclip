import CWFlow.Hairclip.P1F.Series

/-!
# P1F 5: the `form` clause of `P1X.Rate` on one cell from finitely many numbers

On a cell the fields `k₀, k₁, k₂` are polynomials in `t ∈ [-1, 1]` up to `δ₀, δ₁, δ₂`, the mean is `m₀` up to `δm`, `P` is a polynomial.  After elimination of `v` the form is
`∑ S_ij(t) y_i y_j`; `S_ij` is a polynomial plus an error `er i j`.  The clause `CellOK`: the matrix `-S_ij(0)` minus weighted row sums of the radii has positive pivots.
-/

open Set Real
open scoped Topology Polynomial

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X Polynomial

/-! ### Range of a polynomial on `[-1, 1]` -/

/-- Sum of the absolute coefficients. -/
def n1 (p : ℝ[X]) : ℝ := ∑ e ∈ p.support, |p.coeff e|
/-- The same without the constant term. -/
def tl (p : ℝ[X]) : ℝ := ∑ e ∈ p.support.erase 0, |p.coeff e|

theorem n1_nonneg (p : ℝ[X]) : 0 ≤ n1 p := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem tl_nonneg (p : ℝ[X]) : 0 ≤ tl p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mono_abs {a t : ℝ} (ht : |t| ≤ 1) (e : ℕ) : |a * t ^ e| ≤ |a| := by
  rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem n1_bd (p : ℝ[X]) {t : ℝ} (ht : |t| ≤ 1) : |p.eval t| ≤ n1 p := by
  rw [eval_eq_sum, Polynomial.sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => mono_abs ht e)

theorem erase_sum (p : ℝ[X]) (s : Finset ℕ) (hs : p.support ⊆ insert 0 s) (h0 : 0 ∉ s) (hs' : s ⊆ p.support) (t : ℝ) :
    p.eval t = p.coeff 0 + ∑ e ∈ s, p.coeff e * t ^ e := by
  rw [eval_eq_sum, Polynomial.sum]
  have h : ∑ e ∈ p.support, p.coeff e * t ^ e = ∑ e ∈ insert 0 s, p.coeff e * t ^ e := Finset.sum_subset hs fun e _ he => by rw [notMem_support_iff.1 he, zero_mul]
  rw [h, Finset.sum_insert h0]; simp

theorem tl_bd (p : ℝ[X]) {t : ℝ} (ht : |t| ≤ 1) : |p.eval t - p.coeff 0| ≤ tl p := by
  rw [erase_sum p (p.support.erase 0) (fun e he => by by_cases h : e = 0 <;> simp_all) (by simp) (Finset.erase_subset _ _), add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => mono_abs ht e)

/-! ### Positive pivots -/

/-- Quadratic form. -/
def qf (M : Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, M i j * (y i * y j)
/-- One elimination step. -/
def schur (e : Fin 4) (M : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := fun i j => M i j - M i e * M e j / M e e

theorem schur_symm {e : Fin 4} {M : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, M i j = M j i) (i j : Fin 4) : schur e M i j = schur e M j i := by
  unfold schur; rw [h i j, h i e, h e j]; ring
theorem schur_le {e : Fin 4} {M : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, M i j = M j i) (he : 0 < M e e) (y : Fin 4 → ℝ) : qf (schur e M) y ≤ qf M y := by
  have : qf M y - qf (schur e M) y = (∑ i, M i e * y i) ^ 2 / M e e := by
    unfold qf schur
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [h e j]; ring
  have h2 : 0 ≤ (∑ i, M i e * y i) ^ 2 / M e e := by positivity
  linarith
theorem schur_self {e : Fin 4} {M : Fin 4 → Fin 4 → ℝ} (he : 0 < M e e) (j : Fin 4) : schur e M e j = 0 := by unfold schur; field_simp; ring
theorem schur_zero {e f : Fin 4} {M : Fin 4 → Fin 4 → ℝ} (h : ∀ j, M f j = 0) (j : Fin 4) : schur e M f j = 0 := by unfold schur; rw [h, h]; simp

/-- The four pivots, in the order `1, 0, 2, 3`. -/
def Piv (M : Fin 4 → Fin 4 → ℝ) : Prop :=
  0 < M 1 1 ∧ 0 < schur 1 M 0 0 ∧ 0 < schur 0 (schur 1 M) 2 2 ∧ 0 < schur 2 (schur 0 (schur 1 M)) 3 3

theorem Piv.nonneg {M : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, M i j = M j i) (hp : Piv M) (y : Fin 4 → ℝ) : 0 ≤ qf M y := by
  obtain ⟨p1, p0, p2, p3⟩ := hp
  have s1 := schur_symm (e := 1) h
  have s2 := schur_symm (e := 0) s1
  have s3 := schur_symm (e := 2) s2
  have l := (schur_le s3 p3 y).trans ((schur_le s2 p2 y).trans ((schur_le s1 p0 y).trans (schur_le h p1 y)))
  refine le_trans (le_of_eq ?_) l
  have z1 := schur_zero (e := 3) (schur_zero (e := 2) (schur_zero (e := 0) (schur_self p1)))
  have z0 := schur_zero (e := 3) (schur_zero (e := 2) (schur_self p0))
  have z2 := schur_zero (e := 3) (schur_self p2)
  have z3 := schur_self p3
  unfold qf
  symm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have : schur 3 (schur 2 (schur 0 (schur 1 M))) i j = 0 := by
    fin_cases i
    · exact z0 j
    · exact z1 j
    · exact z2 j
    · exact z3 j
  rw [this, zero_mul]

/-- Centre matrix minus weighted row sums of the radii. -/
def low (m r : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => m i j - if i = j then (∑ l, (r i l + r l i) * (q l / q i)) / 2 else 0

theorem low_le {T m r : Fin 4 → Fin 4 → ℝ} {q : Fin 4 → ℝ} (hq : ∀ i, 0 < q i) (h : ∀ i j, |T i j + m i j| ≤ r i j) (y : Fin 4 → ℝ) : qf T y ≤ -qf (low m r q) y := by
  have e1 : ∀ i j, T i j * (y i * y j) ≤ -(m i j * (y i * y j)) + (r i j * (q j / q i) * y i ^ 2 + r i j * (q i / q j) * y j ^ 2) / 2 := fun i j => by
    have r0 : 0 ≤ r i j := (abs_nonneg _).trans (h i j)
    have h1 : (T i j + m i j) * (y i * y j) ≤ r i j * |y i * y j| := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
    have h2 : |y i * y j| ≤ (q j / q i * y i ^ 2 + q i / q j * y j ^ 2) / 2 := by
      have a := hq i; have b := hq j
      have : (q j / q i * y i ^ 2 + q i / q j * y j ^ 2) / 2 = ((q j * |y i|) ^ 2 + (q i * |y j|) ^ 2) / (2 * (q i * q j)) := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]; field_simp
      rw [this, le_div_iff₀ (by positivity), abs_mul]
      nlinarith [sq_nonneg (q j * |y i| - q i * |y j|)]
    nlinarith [mul_le_mul_of_nonneg_left h2 r0]
  have e2 : qf T y ≤ ∑ i, ∑ j, (-(m i j * (y i * y j)) + (r i j * (q j / q i) * y i ^ 2 + r i j * (q i / q j) * y j ^ 2) / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e1 i j
  refine e2.trans (le_of_eq ?_)
  have e3 : ∑ i, ∑ j, r i j * (q i / q j) * y j ^ 2 = ∑ i, ∑ j, r j i * (q j / q i) * y i ^ 2 := Finset.sum_comm
  have e4 : ∑ i, ∑ j, (if i = j then (∑ l, (r i l + r l i) * (q l / q i)) / 2 else 0) * (y i * y j) =
      ∑ i, ∑ j, (r i j * (q j / q i) * y i ^ 2 + r j i * (q j / q i) * y i ^ 2) / 2 := Finset.sum_congr rfl fun i _ => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  unfold qf low
  simp only [sub_mul, Finset.sum_sub_distrib, e4, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, add_div, e3]
  ring

/-! ### The matrix of the form -/

/-- Data of a cell: polynomials for `k₀, k₁, k₂`, `P`; `ih = 1 /` half width; mean; errors. -/
structure CellD where
  pk : ℝ[X]
  pw : ℝ[X]
  pq : ℝ[X]
  P : Fin 4 → Fin 4 → ℝ[X]
  ih : ℝ
  m0 : ℝ
  d0 : ℝ
  d1 : ℝ
  d2 : ℝ
  dm : ℝ
  μ : ℝ

namespace CellD
variable (D : CellD)

/-- `1/(1 - ε)`, `ε = 1/1024`. -/
def _root_.CWFlow.Hairclip.P1F.EE : ℝ := 1024 / 1023
/-- The coefficient of `2v`. -/
def pb : Fin 4 → ℝ[X] := ![D.P 1 0 - C (1 / 2) * (D.pk * D.pk), D.P 1 1, D.P 1 2 - D.pw, D.P 1 3]
/-- `P A`. -/
def pa (i : Fin 4) : Fin 4 → ℝ[X] := ![D.pk * D.P i 2, D.P i 0, D.P i 3, 0]
/-- The matrix after elimination of `v`. -/
def pS (i j : Fin 4) : ℝ[X] := C D.ih * derivative (D.P i j) + C EE * (D.pb i * D.pb j) + (D.pa i j + D.pa j i) +
  if i = 0 ∧ j = 0 then C (1 / 2) * (D.pw * D.pw) + D.pk * D.pq + C (D.m0 / 2 - D.μ) else 0
/-- Error of `pb`. -/
def eb : Fin 4 → ℝ := ![D.d0 * (2 * n1 D.pk + D.d0) / 2, 0, D.d1, 0]
/-- Error of `pS`. -/
def er (i j : Fin 4) : ℝ := EE * (D.eb i * n1 (D.pb j) + n1 (D.pb i) * D.eb j + D.eb i * D.eb j) +
  ((if j = 0 then D.d0 * n1 (D.P i 2) else 0) + if i = 0 then D.d0 * n1 (D.P j 2) else 0) +
  if i = 0 ∧ j = 0 then D.d1 * (n1 D.pw + D.d1 / 2) + n1 D.pk * D.d2 + n1 D.pq * D.d0 + D.d0 * D.d2 + D.dm / 2 else 0

/-- Centre values `-S(0)`. -/
def mc (i j : Fin 4) : ℝ := -(((D.pS i j).coeff 0 + (D.pS j i).coeff 0) / 2)
/-- Radii. -/
def rd (i j : Fin 4) : ℝ := (tl (D.pS i j) + tl (D.pS j i)) / 2 + (D.er i j + D.er j i) / 2

/-- **The finite clause of a cell.** -/
def OK (q : Fin 4 → ℝ) : Prop := (∀ i, 0 < q i) ∧ Piv (low D.mc D.rd q)
end CellD

theorem prod_err {a b α β ea eb na nb : ℝ} (h1 : |a - α| ≤ ea) (h2 : |b - β| ≤ eb) (h3 : |α| ≤ na) (h4 : |β| ≤ nb) :
    |a * b - α * β| ≤ ea * nb + na * eb + ea * eb := by
  have e : a * b - α * β = (a - α) * β + α * (b - β) + (a - α) * (b - β) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have := abs_nonneg (a - α); have := abs_nonneg (b - β); have := abs_nonneg α; have := abs_nonneg β
  gcongr <;> linarith

/-- **`form` on a cell.** -/
theorem CellD.form (D : CellD) {q : Fin 4 → ℝ} (h : D.OK q) (hP : ∀ i j, D.P i j = D.P j i) {t κ ω θ mv : ℝ} (ht : |t| ≤ 1) (h0 : |κ - D.pk.eval t| ≤ D.d0)
    (h1 : |ω - D.pw.eval t| ≤ D.d1) (h2 : |θ - D.pq.eval t| ≤ D.d2) (hm : |mv - D.m0| ≤ D.dm) (y : Fin 4 → ℝ) (v : ℝ) :
    -(1 - 1 / 1024) * v ^ 2 - (κ ^ 2 * y 0 + 2 * ω * y 2) * v + (ω ^ 2 / 2 + κ * θ + mv / 2 - D.μ) * y 0 ^ 2
      + ∑ i, ∑ j, D.ih * (derivative (D.P i j)).eval t * (y i * y j)
      + ∑ i, ∑ j, (D.P i j).eval t * (![y 1, v, κ * y 0, y 2] i * y j + y i * ![y 1, v, κ * y 0, y 2] j) ≤ 0 := by
  set p : Fin 4 → Fin 4 → ℝ := fun i j => (D.P i j).eval t with hp
  have ps : ∀ i j, p i j = p j i := fun i j => by simp only [hp, hP i j]
  set b : Fin 4 → ℝ := ![p 1 0 - 1 / 2 * (κ * κ), p 1 1, p 1 2 - ω, p 1 3] with hb
  set PA : Fin 4 → Fin 4 → ℝ := fun i => ![κ * p i 2, p i 0, p i 3, 0] with hPA
  set L : ℝ := 1 / 2 * (ω * ω) + κ * θ + (mv / 2 - D.μ) with hL
  set T : Fin 4 → Fin 4 → ℝ := fun i j => D.ih * (derivative (D.P i j)).eval t + EE * (b i * b j) + (PA i j + PA j i) + if i = 0 ∧ j = 0 then L else 0 with hT
  -- errors
  have d0n : 0 ≤ D.d0 := (abs_nonneg _).trans h0
  have hbe : ∀ i, |b i - (D.pb i).eval t| ≤ D.eb i := fun i => by
    fin_cases i
    · have h := prod_err h0 h0 (n1_bd D.pk ht) (n1_bd D.pk ht)
      simp only [hb, hp, CellD.pb, CellD.eb, Fin.zero_eta, Matrix.cons_val_zero, eval_sub, eval_mul, eval_C]
      have e : eval t (D.P 1 0) - 1 / 2 * (κ * κ) - (eval t (D.P 1 0) - 1 / 2 * (eval t D.pk * eval t D.pk)) = -(1 / 2) * (κ * κ - eval t D.pk * eval t D.pk) := by ring
      rw [e, abs_mul]; norm_num; linarith
    · simp [hb, hp, CellD.pb, CellD.eb]
    · simp only [hb, hp, CellD.pb, CellD.eb, Fin.reduceFinMk, Matrix.cons_val, eval_sub]
      rw [show eval t (D.P 1 2) - ω - (eval t (D.P 1 2) - eval t D.pw) = -(ω - eval t D.pw) by ring, abs_neg]; exact h1
    · simp [hb, hp, CellD.pb, CellD.eb]
  have hpa : ∀ i j, |PA i j - (D.pa i j).eval t| ≤ if j = 0 then D.d0 * n1 (D.P i 2) else 0 := fun i j => by
    fin_cases j
    · simp only [hPA, hp, CellD.pa, Fin.zero_eta, Matrix.cons_val_zero, eval_mul, if_true]
      rw [← sub_mul, abs_mul]
      exact mul_le_mul h0 (n1_bd _ ht) (abs_nonneg _) d0n
    · simp [hPA, hp, CellD.pa]
    · simp [hPA, hp, CellD.pa]
    · simp [hPA, CellD.pa]
  have hLe : |L - (1 / 2 * (D.pw.eval t * D.pw.eval t) + D.pk.eval t * D.pq.eval t + (D.m0 / 2 - D.μ))| ≤
      D.d1 * (n1 D.pw + D.d1 / 2) + n1 D.pk * D.d2 + n1 D.pq * D.d0 + D.d0 * D.d2 + D.dm / 2 := by
    have a := prod_err h1 h1 (n1_bd D.pw ht) (n1_bd D.pw ht)
    have c := prod_err h0 h2 (n1_bd D.pk ht) (n1_bd D.pq ht)
    rw [abs_le] at a c hm ⊢
    constructor <;> [skip; skip] <;> simp only [hL] <;> nlinarith [a.1, a.2, c.1, c.2, hm.1, hm.2]
  have hE : (0 : ℝ) ≤ EE := by unfold EE; norm_num
  have hTe : ∀ i j, |T i j - (D.pS i j).eval t| ≤ D.er i j := fun i j => by
    have a := prod_err (hbe i) (hbe j) (n1_bd (D.pb i) ht) (n1_bd (D.pb j) ht)
    have a' : |EE * (b i * b j) - EE * ((D.pb i).eval t * (D.pb j).eval t)| ≤ EE * (D.eb i * n1 (D.pb j) + n1 (D.pb i) * D.eb j + D.eb i * D.eb j) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hE]; exact mul_le_mul_of_nonneg_left a hE
    have c := (abs_add_le _ _).trans (add_le_add (hpa i j) (hpa j i))
    have d : |(if i = 0 ∧ j = 0 then L else 0) - (if i = 0 ∧ j = 0 then C (1 / 2) * (D.pw * D.pw) + D.pk * D.pq + C (D.m0 / 2 - D.μ) else 0 : ℝ[X]).eval t| ≤
        if i = 0 ∧ j = 0 then D.d1 * (n1 D.pw + D.d1 / 2) + n1 D.pk * D.d2 + n1 D.pq * D.d0 + D.d0 * D.d2 + D.dm / 2 else 0 := by
      split_ifs
      · simpa only [eval_add, eval_mul, eval_C] using hLe
      · simp
    simp only [hT, CellD.pS, CellD.er, eval_add, eval_mul, eval_C]
    refine le_trans (le_of_eq ?_) (((abs_add_three _ _ _).trans (add_le_add (add_le_add a' c) d)))
    congr 1; ring
  have hTm : ∀ i j, |(T i j + T j i) / 2 + D.mc i j| ≤ D.rd i j := fun i j => by
    have a := hTe i j; have b := hTe j i; have c := tl_bd (D.pS i j) ht; have d := tl_bd (D.pS j i) ht
    unfold CellD.mc CellD.rd
    rw [abs_le] at a b c d ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
  have hq : qf (fun i j => (T i j + T j i) / 2) y = qf T y := by
    unfold qf
    have : ∑ i, ∑ j, T j i * (y i * y j) = ∑ i, ∑ j, T i j * (y i * y j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e : ∀ i j, (T i j + T j i) / 2 * (y i * y j) = T i j * (y i * y j) / 2 + T j i * (y i * y j) / 2 := fun i j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, this]; ring
  have key : qf T y ≤ 0 := by
    rw [← hq]
    refine (low_le h.1 hTm y).trans ?_
    have := h.2.nonneg (fun i j => by
      unfold low CellD.mc CellD.rd
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]; ring) y
    linarith
  -- elimination of `v`
  set B : ℝ := ∑ i, b i * y i with hB
  have hv : -(1 - 1 / 1024 : ℝ) * v ^ 2 + 2 * B * v ≤ EE * B ^ 2 := by
    unfold EE; nlinarith [sq_nonneg (v - 1024 / 1023 * B)]
  refine le_trans (le_of_eq ?_) (add_nonpos (sub_nonpos.2 hv) key)
  have e1 : ∀ i j : Fin 4, (D.P i j).eval t = p i j := fun _ _ => rfl
  simp only [e1]
  unfold qf
  simp only [hB, hT, hb, hPA, hL, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  rw [ps 1 0, ps 2 0, ps 3 0, ps 2 1, ps 3 1, ps 3 2, hP 1 0, hP 2 0, hP 3 0, hP 2 1, hP 3 1, hP 3 2]
  have n2 : ¬ (2 : Fin 4) = 0 := by decide
  have n3 : ¬ (3 : Fin 4) = 0 := by decide
  norm_num [n2, n3]
  ring

/-- info: 'CWFlow.Hairclip.P1F.CellD.form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CellD.form

end CWFlow.Hairclip.P1F
