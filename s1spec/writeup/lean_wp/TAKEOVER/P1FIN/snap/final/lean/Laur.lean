import CWFlow.Hairclip.Prelude

/-!
# P1F 1: finite trigonometric sums, equally spaced nodes

`LS D a x = ∑_{|m| ≤ D} a_m e^{imx}` with real `a`.  Products are convolutions (`LS_mul`).  `node_sup`: a polynomial of degree `d` in `cos φ` is bounded by
`√(N/(N-d))` times its largest value at the nodes `cos (jπ/N)`, `j ≤ N`.
-/

open Set Real MeasureTheory
open scoped Topology ComplexConjugate Polynomial

noncomputable section

namespace CWFlow.Hairclip.P1F

/-- `e^{ix}`. -/
def ee (m : ℤ) (x : ℝ) : ℂ := Complex.exp ((((m : ℝ) * x : ℝ) : ℂ) * Complex.I)

theorem ee_add (m n : ℤ) (x : ℝ) : ee (m + n) x = ee m x * ee n x := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ee_zero (x : ℝ) : ee 0 x = 1 := by simp [ee]
theorem ee_norm (m : ℤ) (x : ℝ) : ‖ee m x‖ = 1 := by unfold ee; exact Complex.norm_exp_ofReal_mul_I _
theorem ee_xadd (m : ℤ) (x y : ℝ) : ee m (x + y) = ee m x * ee m y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ee_conj (m : ℤ) (x : ℝ) : conj (ee m x) = ee (-m) x := by
  unfold ee; rw [← Complex.exp_conj]; congr 1; simp
theorem ee_eq (m : ℤ) (x : ℝ) : ee m x = (cos (m * x) : ℂ) + (sin (m * x) : ℂ) * Complex.I := by
  unfold ee; rw [Complex.exp_mul_I]; push_cast; rfl
theorem ee_cont (m : ℤ) : Continuous (ee m) := by unfold ee; fun_prop

/-- `∑_{|m| ≤ D} a_m e^{imx}`. -/
def LS (D : ℕ) (a : ℤ → ℝ) (x : ℝ) : ℂ := ∑ m ∈ Finset.Icc (-(D : ℤ)) D, (a m : ℂ) * ee m x

/-- Coefficients of a product. -/
def conv (A B : ℕ) (a b : ℤ → ℝ) (m : ℤ) : ℝ := ∑ j ∈ Finset.Icc (-(A : ℤ)) A, if m - j ∈ Finset.Icc (-(B : ℤ)) B then a j * b (m - j) else 0

theorem LS_mul (A B : ℕ) (a b : ℤ → ℝ) (x : ℝ) : LS A a x * LS B b x = LS (A + B) (conv A B a b) x := by
  unfold LS conv
  rw [Finset.sum_mul_sum]
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc (-((A + B : ℕ) : ℤ)) ((A + B : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have h1 : ∀ m : ℤ, (((if m - j ∈ Finset.Icc (-(B : ℤ)) B then a j * b (m - j) else 0 : ℝ) : ℂ) * ee m x) =
      if m - j ∈ Finset.Icc (-(B : ℤ)) B then (a j : ℂ) * ee j x * ((b (m - j) : ℂ) * ee (m - j) x) else 0 := fun m => by
    split_ifs
    · rw [show ee m x = ee j x * ee (m - j) x by rw [← ee_add]; congr 1; ring]; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl fun m _ => h1 m, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => j + k) (fun k hk => ?_) (fun k _ k' _ h => by simpa using h) (fun m hm => ?_) fun k _ => by simp
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]; push_cast; constructor <;> constructor <;> linarith
  · exact ⟨m - j, (Finset.mem_filter.1 hm).2, by ring⟩

theorem LS_mono {D E : ℕ} (h : D ≤ E) (a : ℤ → ℝ) (x : ℝ) : LS D a x = LS E (fun m => if m ∈ Finset.Icc (-(D : ℤ)) D then a m else 0) x := by
  unfold LS
  have hs : Finset.Icc (-(D : ℤ)) D ⊆ Finset.Icc (-(E : ℤ)) E := Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hs (f := fun m => (((if m ∈ Finset.Icc (-(D : ℤ)) D then a m else 0 : ℝ) : ℂ) * ee m x)) fun m _ hm => by simp [hm]]
  exact Finset.sum_congr rfl fun m hm => by simp [hm]

theorem LS_add (D : ℕ) (a b : ℤ → ℝ) (x : ℝ) : LS D a x + LS D b x = LS D (fun m => a m + b m) x := by
  unfold LS; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by push_cast; ring
theorem LS_smul (D : ℕ) (c : ℝ) (a : ℤ → ℝ) (x : ℝ) : (c : ℂ) * LS D a x = LS D (fun m => c * a m) x := by
  unfold LS; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by push_cast; ring
theorem LS_cont (D : ℕ) (a : ℤ → ℝ) : Continuous (LS D a) := by
  unfold LS; exact continuous_finsetSum _ fun m _ => continuous_const.mul (ee_cont m)

/-! ### Equally spaced nodes -/

/-- `∑_{j<P} e^{im(x + 2πj/P)}` is `P e^{imx}` if `P ∣ m`, else `0`. -/
theorem node_sum {P : ℕ} (hP : 0 < P) (m : ℤ) (x : ℝ) :
    ∑ j ∈ Finset.range P, ee m (x + 2 * π * j / P) = if (P : ℤ) ∣ m then (P : ℂ) * ee m x else 0 := by
  have hP' : (P : ℝ) ≠ 0 := by positivity
  set w := ee m (2 * π / P) with hw
  have h1 : ∀ j : ℕ, ee m (x + 2 * π * j / P) = ee m x * w ^ j := fun j => by
    rw [ee_xadd, hw]; congr 1; unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hwP : w ^ P = 1 := by
    rw [hw]; unfold ee; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    have : (P : ℂ) ≠ 0 := by exact_mod_cast hP'
    push_cast; field_simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have : w = 1 := by
      rw [hw]; unfold ee; rw [Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      have : (P : ℂ) ≠ 0 := by exact_mod_cast hP'
      push_cast; field_simp
    simp [this, mul_comm]
  · have hne : w ≠ 1 := fun h1 => h (by
      rw [hw] at h1; unfold ee at h1; rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      refine ⟨q, ?_⟩
      have hI := mul_right_cancel₀ Complex.I_ne_zero (show ((((m : ℝ) * (2 * π / P) : ℝ) : ℂ)) * Complex.I = ((q : ℂ) * (2 * π)) * Complex.I by rw [hq]; ring)
      have hR : (m : ℝ) * (2 * π / P) = q * (2 * π) := by exact_mod_cast hI
      field_simp at hR
      have : (m : ℝ) = P * q := by linarith
      exact_mod_cast this)
    have := mul_neg_geom_sum w P
    rw [hwP, sub_self] at this
    rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm), mul_zero]

/-- A block of frequencies has the mean square `L` over the nodes. -/
theorem block_sq {P L : ℕ} (hP : 0 < P) (hL : L ≤ P) (q : ℤ) (y : ℝ) :
    ∑ j ∈ Finset.range P, ‖∑ p ∈ Finset.range L, ee (q + p) (y + 2 * π * j / P)‖ ^ 2 = P * L := by
  have h1 : ∀ z : ℝ, ((‖∑ p ∈ Finset.range L, ee (q + p) z‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ Finset.range L, ∑ r ∈ Finset.range L, ee ((p : ℤ) - r) z := fun z => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [ee_conj, ← ee_add]; congr 1; ring
  have h2 : ((∑ j ∈ Finset.range P, ‖∑ p ∈ Finset.range L, ee (q + p) (y + 2 * π * j / P)‖ ^ 2 : ℝ) : ℂ) = ((P * L : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => h1 _, Finset.sum_comm, Finset.sum_congr rfl fun p _ => Finset.sum_comm]
    have h3 : ∀ p ∈ Finset.range L, ∑ r ∈ Finset.range L, ∑ j ∈ Finset.range P, ee ((p : ℤ) - r) (y + 2 * π * j / P) = P := fun p hp => by
      rw [Finset.sum_congr rfl fun r _ => node_sum hP _ y, Finset.sum_eq_single p]
      · simp [ee_zero]
      · intro r hr hne
        rw [Finset.mem_range] at hp hr
        rw [if_neg]
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
        omega
      · intro h; exact absurd hp h
    rw [Finset.sum_congr rfl h3]; simp [mul_comm]
  exact_mod_cast h2

/-- **A trigonometric sum of degree `d` is bounded by its values at `P > 2d` equally spaced points**, factor `√(P/(P-2d))`. -/
theorem LS_sup {P d : ℕ} (hd : 2 * d < P) {a : ℤ → ℝ} {B : ℝ} (h : ∀ j < P, ‖LS d a (2 * π * j / P)‖ ≤ B) (x : ℝ) :
    ‖LS d a x‖ ≤ √((P : ℝ) / (P - 2 * d : ℕ)) * B := by
  have hP : 0 < P := by omega
  set m := P - 2 * d with hm
  have hm0 : 0 < m := by omega
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0 hP)
  have PR : (0 : ℝ) < P := by exact_mod_cast hP
  have MR : (0 : ℝ) < m := by exact_mod_cast hm0
  -- the two kernels, at `x - x_j`
  set D1 : ℕ → ℂ := fun j => ∑ p ∈ Finset.range m, ee (0 + p) (-x + 2 * π * j / P) with hD1
  set D2 : ℕ → ℂ := fun j => ∑ q ∈ Finset.range P, ee (-(d : ℤ) + q) (-x + 2 * π * j / P) with hD2
  -- reproduction
  have key : ∑ j ∈ Finset.range P, LS d a (2 * π * j / P) * (D1 j * conj (D2 j)) = (P * m : ℂ) * LS d a x := by
    have e1 : ∀ j : ℕ, LS d a (2 * π * j / P) * (D1 j * conj (D2 j)) = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range P,
        (a k : ℂ) * ee k x * ee (k + p + d - q) (-x + 2 * π * j / P) := fun j => by
      simp only [LS, hD1, hD2, map_sum]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have : ee k (2 * π * j / P) = ee k x * ee k (-x + 2 * π * j / P) := by rw [← ee_xadd]; congr 1; ring
      rw [this, ee_conj, show k + p + d - q = k + ((0 + p) + -(-(d : ℤ) + q)) by ring, ee_add k, ee_add (0 + (p : ℤ))]; ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    unfold LS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_comm]
    have e2 : ∀ p ∈ Finset.range m, ∑ j ∈ Finset.range P, ∑ q ∈ Finset.range P, (a k : ℂ) * ee k x * ee (k + p + d - q) (-x + 2 * π * j / P) =
        P * ((a k : ℂ) * ee k x) := fun p hp => by
      rw [Finset.mem_range] at hp
      rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum, node_sum hP]]
      obtain ⟨q0, hq0⟩ : ∃ q0 : ℕ, (q0 : ℤ) = k + p + d := ⟨(k + p + d).toNat, by omega⟩
      rw [Finset.sum_eq_single q0]
      · rw [hq0, sub_self]; simp [ee_zero]; ring
      · intro q hq hne
        rw [Finset.mem_range] at hq
        rw [if_neg, mul_zero]
        intro hd'
        have := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; omega)
        omega
      · intro hq; exact absurd (Finset.mem_range.2 (by omega)) hq
    rw [Finset.sum_congr rfl e2]; simp; ring
  have s1 : ∑ j ∈ Finset.range P, ‖D1 j‖ ^ 2 = P * m := block_sq hP (by omega) 0 (-x)
  have s2 : ∑ j ∈ Finset.range P, ‖D2 j‖ ^ 2 = P * P := block_sq hP le_rfl _ (-x)
  have cs : ∑ j ∈ Finset.range P, ‖D1 j‖ * ‖D2 j‖ ≤ √(P * m) * √(P * P) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range P) (fun j => ‖D1 j‖) (fun j => ‖D2 j‖)
    rwa [s1, s2] at this
  have b : (P * m : ℝ) * ‖LS d a x‖ ≤ B * (√(P * m) * √(P * P)) := by
    have e : (P * m : ℝ) * ‖LS d a x‖ = ‖(P * m : ℂ) * LS d a x‖ := by rw [norm_mul]; simp
    rw [e, ← key]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j hj => ?_) (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left cs hB))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.1 hj)) (by positivity)
  have e3 : B * (√(P * m) * √(P * P)) = (P * m : ℝ) * (√((P : ℝ) / m) * B) := by
    have h1 : √((P : ℝ) * P) = P := sqrt_mul_self PR.le
    have h2 : √((P : ℝ) * m) = m * √((P : ℝ) / m) := by
      rw [show (P : ℝ) * m = m ^ 2 * (P / m) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq MR.le]
    rw [h1, h2]; ring
  rw [e3] at b
  exact le_of_mul_le_mul_left b (by positivity)

/-! ### Polynomials in `cos φ` -/

/-- `f` is a polynomial of degree `≤ d`. -/
def PD (d : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ s, f s = p.eval s

theorem PD.mono {d e : ℕ} {f : ℝ → ℝ} (h : PD d f) (hde : d ≤ e) : PD e f := by obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h1.trans hde, h2⟩
theorem PD.const (d : ℕ) (c : ℝ) : PD d fun _ => c := ⟨Polynomial.C c, by simp, by simp⟩
theorem PD.add {d : ℕ} {f g : ℝ → ℝ} (hf : PD d f) (hg : PD d g) : PD d fun s => f s + g s := by
  obtain ⟨p, h1, h2⟩ := hf; obtain ⟨q, h3, h4⟩ := hg
  exact ⟨p + q, Polynomial.natDegree_add_le_of_degree_le h1 h3, fun s => by simp [h2, h4]⟩
theorem PD.mul {d e : ℕ} {f g : ℝ → ℝ} (hf : PD d f) (hg : PD e g) : PD (d + e) fun s => f s * g s := by
  obtain ⟨p, h1, h2⟩ := hf; obtain ⟨q, h3, h4⟩ := hg
  exact ⟨p * q, Polynomial.natDegree_mul_le_of_le h1 h3, fun s => by simp [h2, h4]⟩
theorem PD.smul {d : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : PD d f) : PD d fun s => c * f s := by
  have := (PD.const 0 c).mul hf; rwa [zero_add] at this
theorem PD.sum {ι : Type*} {d : ℕ} (t : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ t, PD d (f i)) : PD d fun s => ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PD.const d 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem PD.ite {d : ℕ} {f g : ℝ → ℝ} (c : Prop) [Decidable c] (hf : c → PD d f) (hg : ¬c → PD d g) : PD d fun s => if c then f s else g s := by
  by_cases h : c
  · simpa [h] using hf h
  · simpa [h] using hg h

theorem LS_one (x : ℝ) : (cos x : ℂ) = LS 1 (fun m => if m = 0 then 0 else 1 / 2) x := by
  have : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  unfold LS; rw [this]; simp [ee_eq]; ring

theorem cos_pow_LS (n : ℕ) : ∃ a : ℤ → ℝ, ∀ x : ℝ, ((cos x : ℂ)) ^ n = LS n a x := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun x => by simp [LS, ee_zero]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨_, fun x => by rw [pow_succ, ha x, LS_one x, LS_mul]⟩

theorem PD.LS {d : ℕ} {f : ℝ → ℝ} (h : PD d f) : ∃ a : ℤ → ℝ, ∀ x : ℝ, ((f (cos x) : ℝ) : ℂ) = LS d a x := by
  obtain ⟨p, h1, h2⟩ := h
  have hs : ∀ t : Finset ℕ, (∀ i ∈ t, i ≤ d) → ∃ a : ℤ → ℝ, ∀ x : ℝ, ((∑ i ∈ t, p.coeff i * cos x ^ i : ℝ) : ℂ) = P1F.LS d a x := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => 0, fun x => by simp [P1F.LS]⟩
    | insert i t hi ih =>
      intro ht
      obtain ⟨a, ha⟩ := ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
      obtain ⟨b, hb⟩ := cos_pow_LS i
      refine ⟨fun m => p.coeff i * (if m ∈ Finset.Icc (-(i : ℤ)) i then b m else 0) + a m, fun x => ?_⟩
      have e := hb x
      rw [LS_mono (ht i (Finset.mem_insert_self _ _))] at e
      rw [Finset.sum_insert hi, Complex.ofReal_add, ha x, Complex.ofReal_mul, Complex.ofReal_pow, e, LS_smul, LS_add]
  obtain ⟨a, ha⟩ := hs (Finset.range (d + 1)) fun i hi => by rw [Finset.mem_range] at hi; omega
  refine ⟨a, fun x => ?_⟩
  rw [← ha x, h2, Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]

/-- **Values at the nodes `cos (jπ/N)`, `j ≤ N`, bound a polynomial of degree `d < N` on `[-1,1]`.** -/
theorem node_sup {N d : ℕ} (hd : d < N) {f : ℝ → ℝ} (hf : PD d f) {B : ℝ} (h : ∀ j ≤ N, |f (cos (j * π / N))| ≤ B) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |f s| ≤ √((N : ℝ) / (N - d : ℕ)) * B := by
  obtain ⟨a, ha⟩ := hf.LS
  have hN : (0 : ℝ) < N := by have : 0 < N := by omega
                              exact_mod_cast this
  have h1 : ∀ j < 2 * N, ‖LS d a (2 * π * j / (2 * N : ℕ))‖ ≤ B := by
    intro j hj
    rw [← ha, Complex.norm_real, norm_eq_abs]
    have e : 2 * π * j / (2 * N : ℕ) = j * π / N := by push_cast; field_simp
    rw [e]
    rcases le_total j N with hjN | hjN
    · exact h j hjN
    · have := h (2 * N - j) (by omega)
      rw [Nat.cast_sub (by omega)] at this
      rwa [show ((2 * N : ℕ) - (j : ℝ)) * π / N = 2 * π - j * π / N by push_cast; field_simp, cos_two_pi_sub] at this
  have h2 := LS_sup (P := 2 * N) (d := d) (by omega) h1 (arccos s)
  rw [← ha, Complex.norm_real, norm_eq_abs, cos_arccos hs.1 hs.2] at h2
  have e : ((2 * N : ℕ) : ℝ) / ((2 * N - 2 * d : ℕ) : ℝ) = (N : ℝ) / (N - d : ℕ) := by
    rw [show 2 * N - 2 * d = 2 * (N - d) by omega]
    have : (0 : ℝ) < (N - d : ℕ) := by have : 0 < N - d := by omega
                                       exact_mod_cast this
    push_cast; field_simp
  rwa [e] at h2

/-- The same for the Euclidean norm of a vector of polynomials. -/
theorem node_sup_vec {ι : Type*} {N d : ℕ} (hd : d < N) {t : Finset ι} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ t, PD d (f i)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ≤ N, ∑ i ∈ t, f i (cos (j * π / N)) ^ 2 ≤ B ^ 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∑ i ∈ t, f i s ^ 2 ≤ (N : ℝ) / (N - d : ℕ) * B ^ 2 := by
  set R := ∑ i ∈ t, f i s ^ 2 with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : (0 : ℝ) ≤ (N : ℝ) / (N - d : ℕ) := by positivity
  have h1 := node_sup hd (f := fun r => ∑ i ∈ t, f i s * f i r) (PD.sum t fun i hi => (hf i hi).smul _) (B := √R * B) (fun j hj => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt R0]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left (h j hj) R0)) hs
  have e : ∑ i ∈ t, f i s * f i s = R := Finset.sum_congr rfl fun i _ => by ring
  simp only [e] at h1
  rw [abs_of_nonneg R0] at h1
  rcases R0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h2 : √R ≤ √((N : ℝ) / (N - d : ℕ)) * B := by
    have hr : 0 < √R := sqrt_pos.2 h0
    have : √R * √R ≤ √R * (√((N : ℝ) / (N - d : ℕ)) * B) := by rw [mul_self_sqrt R0]; linarith
    exact le_of_mul_le_mul_left this hr
  have h3 := pow_le_pow_left₀ (sqrt_nonneg R) h2 2
  rwa [sq_sqrt R0, mul_pow, sq_sqrt hq] at h3

/-- info: 'CWFlow.Hairclip.P1F.node_sup_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms node_sup_vec

end CWFlow.Hairclip.P1F
