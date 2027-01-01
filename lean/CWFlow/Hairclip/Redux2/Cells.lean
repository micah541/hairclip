import CWFlow.Hairclip.Redux.LamFields
import CWFlow.Hairclip.Redux.Envelope
import CWFlow.Hairclip.Redux.Multi

/-!
# REDUX2: weighted `L²` norms from finite cell tables

`l2_cells`: `∫ w G² ≤ C²` from one bound per cell and one finite sum; no regularity of `G` is needed (if `w G²` is not
integrable the Lean integral is `0`). `l2_alpha3`: the same with the bound `|α| M₁ + α² M₂ + |α|³ M₃` (Minkowski for the sums).
`taylorA3`, `taylorA1`: these bounds from the `α`-derivatives.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Redux

/-- A subdivision `a = t₀ ≤ t₁ ≤ … ≤ t_{n+1} = b`. -/
structure Grid (t : ℕ → ℝ) (n : ℕ) (a b : ℝ) : Prop where
  mono : Monotone t
  left : t 0 = a
  right : t (n + 1) = b

/-- `Σ_i M_i² ∫_{cell i} w`. -/
def sq (w : ℝ → ℝ) (t M : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), M i ^ 2 * ∫ x in (t i)..(t (i + 1)), w x

variable {w : ℝ → ℝ} {t : ℕ → ℝ} {n : ℕ} {a b : ℝ}

theorem cell_w_nn (ht : Monotone t) (hw : ∀ x, 0 ≤ w x) (i : ℕ) : 0 ≤ ∫ x in (t i)..(t (i + 1)), w x :=
  intervalIntegral.integral_nonneg (ht (Nat.le_succ i)) fun x _ => hw x

theorem sq_nonneg' (ht : Monotone t) (hw : ∀ x, 0 ≤ w x) (M : ℕ → ℝ) : 0 ≤ sq w t M n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (cell_w_nn ht hw i)

/-- `∫ w G² ≤ Σ g_i² ∫_{cell i} w`. -/
theorem l2_cells (hG : Grid t n a b) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x) (B : Finset ℝ) {G : ℝ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |G x| ≤ g i) :
    ∫ x in a..b, w x * G x ^ 2 ≤ sq w t g n := by
  obtain ⟨ht, rfl, rfl⟩ := hG
  have hab : t 0 ≤ t (n + 1) := ht (Nat.zero_le _)
  obtain ⟨i1, e1⟩ := stepF_integral (M := g) ht (· ^ 2) n (hc.intervalIntegrable _ _)
  by_cases hi : IntervalIntegrable (fun x => w x * G x ^ 2) volume (t 0) (t (n + 1))
  · refine le_trans ?_ e1.le
    refine intervalIntegral.integral_mono_ae_restrict hab hi i1 ?_
    have hB : ∀ᵐ x : ℝ, x ∉ (B : Set ℝ) := B.countable_toSet.ae_notMem volume
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hB] with x hx hxm
    obtain ⟨i, hin, hxi, e⟩ := stepF_cell (M := g) ht n hxm
    have := h i hin x hxi (by simpa using hx)
    rw [e]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2) (hw x)
  · rw [intervalIntegral.integral_undef hi]; exact sq_nonneg' ht hw g

/-- Minkowski for finite weighted sums. -/
theorem mink {ι : Type*} (s : Finset ι) {v f g : ι → ℝ} (v0 : ∀ i, 0 ≤ v i) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : ∑ i ∈ s, f i ^ 2 * v i ≤ P ^ 2) (h2 : ∑ i ∈ s, g i ^ 2 * v i ≤ Q ^ 2) :
    ∑ i ∈ s, (f i + g i) ^ 2 * v i ≤ (P + Q) ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(v i) * f i) (fun i => √(v i) * g i)
  have e1 : ∀ f : ι → ℝ, ∑ i ∈ s, (√(v i) * f i) ^ 2 = ∑ i ∈ s, f i ^ 2 * v i := fun f =>
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (v0 i), mul_comm]
  rw [e1, e1] at cs
  set X := ∑ i ∈ s, √(v i) * f i * (√(v i) * g i) with hX
  have e3 : ∑ i ∈ s, (f i + g i) ^ 2 * v i = ∑ i ∈ s, f i ^ 2 * v i + 2 * X + ∑ i ∈ s, g i ^ 2 * v i := by
    rw [hX, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.sq_sqrt (v0 i)
    rw [show √(v i) * f i * (√(v i) * g i) = √(v i) ^ 2 * (f i * g i) by ring, this]; ring
  have hXle : X ≤ P * Q := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hP hQ)
    rw [mul_pow]
    exact cs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (v0 i)) (sq_nonneg P))
  rw [e3]; nlinarith

theorem sq_add_le (ht : Monotone t) (hw : ∀ x, 0 ≤ w x) {f g : ℕ → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : sq w t f n ≤ P ^ 2) (h2 : sq w t g n ≤ Q ^ 2) : sq w t (fun i => f i + g i) n ≤ (P + Q) ^ 2 :=
  mink _ (cell_w_nn ht hw) hP hQ h1 h2

/-- Minkowski for a pair of tables. -/
theorem sq_add_le2 (ht : Monotone t) (hw : ∀ x, 0 ≤ w x) {f g f' g' : ℕ → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : sq w t f n + sq w t f' n ≤ P ^ 2) (h2 : sq w t g n + sq w t g' n ≤ Q ^ 2) :
    sq w t (fun i => f i + g i) n + sq w t (fun i => f' i + g' i) n ≤ (P + Q) ^ 2 := by
  have e : ∀ u u' : ℕ → ℝ, sq w t u n + sq w t u' n = ∑ z ∈ (Finset.range (n + 1)) ×ˢ (Finset.univ : Finset Bool),
      (if z.2 then u z.1 else u' z.1) ^ 2 * ∫ x in (t z.1)..(t (z.1 + 1)), w x := fun u u' => by
    rw [Finset.sum_product]; unfold sq; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [e] at h1 h2 ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (mink _ (fun z => cell_w_nn ht hw z.1) hP hQ h1 h2)
  cases z.2 <;> simp

theorem sq_smul (c : ℝ) (f : ℕ → ℝ) : sq w t (fun i => c * f i) n = c ^ 2 * sq w t f n := by
  unfold sq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Three orders in `α`. -/
theorem l2_alpha3 (hG : Grid t n a b) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x) (B : Finset ℝ) {G : ℝ → ℝ} {M1 M2 M3 : ℕ → ℝ}
    {N1 N2 N3 : ℝ} (n1 : 0 ≤ N1) (n2 : 0 ≤ N2) (n3 : 0 ≤ N3) (s1 : sq w t M1 n ≤ N1 ^ 2) (s2 : sq w t M2 n ≤ N2 ^ 2)
    (s3 : sq w t M3 n ≤ N3 ^ 2) {α : ℝ}
    (h : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |G x| ≤ |α| * M1 i + α ^ 2 * M2 i + |α| ^ 3 * M3 i) :
    √(∫ x in a..b, w x * G x ^ 2) ≤ N1 * |α| + N2 * α ^ 2 + N3 * |α| ^ 3 := by
  have q1 : sq w t (fun i => |α| * M1 i) n ≤ (|α| * N1) ^ 2 := by
    rw [sq_smul, mul_pow]; exact mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
  have q2 : sq w t (fun i => α ^ 2 * M2 i) n ≤ (α ^ 2 * N2) ^ 2 := by
    rw [sq_smul, mul_pow]; exact mul_le_mul_of_nonneg_left s2 (sq_nonneg _)
  have q3 : sq w t (fun i => |α| ^ 3 * M3 i) n ≤ (|α| ^ 3 * N3) ^ 2 := by
    rw [sq_smul, mul_pow]; exact mul_le_mul_of_nonneg_left s3 (sq_nonneg _)
  have k := sq_add_le hG.mono hw (by positivity) (by positivity) (sq_add_le hG.mono hw (by positivity) (by positivity) q1 q2) q3
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine ((l2_cells hG hc hw B h).trans k).trans (le_of_eq (by ring))

/-- One order in `α`, two functions. -/
theorem l2_pair (hG : Grid t n a b) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x) (B : Finset ℝ) {F G : ℝ → ℝ} {M M' : ℕ → ℝ}
    {N : ℝ} (hN : 0 ≤ N) (s : sq w t M n + sq w t M' n ≤ N ^ 2) {α : ℝ}
    (h : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |F x| ≤ |α| * M i ∧ |G x| ≤ |α| * M' i) :
    √((∫ x in a..b, w x * F x ^ 2) + ∫ x in a..b, w x * G x ^ 2) ≤ N * |α| := by
  have k1 := l2_cells hG hc hw B (fun i hi x hx hB => (h i hi x hx hB).1)
  have k2 := l2_cells hG hc hw B (fun i hi x hx hB => (h i hi x hx hB).2)
  rw [sq_smul] at k1 k2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left s (sq_nonneg |α|)
  calc _ ≤ |α| ^ 2 * (sq w t M n + sq w t M' n) := by linarith
    _ ≤ |α| ^ 2 * N ^ 2 := this
    _ = _ := by ring

/-- Three orders in `α`, two functions. -/
theorem l2_pair3 (hG : Grid t n a b) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x) (B : Finset ℝ) {F G : ℝ → ℝ}
    {M1 M2 M3 M1' M2' M3' : ℕ → ℝ} {N1 N2 N3 : ℝ} (n1 : 0 ≤ N1) (n2 : 0 ≤ N2) (n3 : 0 ≤ N3)
    (s1 : sq w t M1 n + sq w t M1' n ≤ N1 ^ 2) (s2 : sq w t M2 n + sq w t M2' n ≤ N2 ^ 2)
    (s3 : sq w t M3 n + sq w t M3' n ≤ N3 ^ 2) {α : ℝ}
    (h : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |F x| ≤ |α| * M1 i + α ^ 2 * M2 i + |α| ^ 3 * M3 i ∧
      |G x| ≤ |α| * M1' i + α ^ 2 * M2' i + |α| ^ 3 * M3' i) :
    √((∫ x in a..b, w x * F x ^ 2) + ∫ x in a..b, w x * G x ^ 2) ≤ N1 * |α| + N2 * α ^ 2 + N3 * |α| ^ 3 := by
  have q : ∀ (c : ℝ) (f f' : ℕ → ℝ) (N : ℝ), sq w t f n + sq w t f' n ≤ N ^ 2 →
      sq w t (fun i => c * f i) n + sq w t (fun i => c * f' i) n ≤ (c * N) ^ 2 := fun c f f' N h => by
    rw [sq_smul, sq_smul, ← mul_add, mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have k := sq_add_le2 hG.mono hw (by positivity) (by positivity)
    (sq_add_le2 hG.mono hw (by positivity) (by positivity) (q |α| _ _ _ s1) (q (α ^ 2) _ _ _ s2)) (q (|α| ^ 3) _ _ _ s3)
  have k1 := l2_cells hG hc hw B (fun i hi x hx hB => (h i hi x hx hB).1)
  have k2 := l2_cells hG hc hw B (fun i hi x hx hB => (h i hi x hx hB).2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  exact ((add_le_add k1 k2).trans k).trans (le_of_eq (by ring))

/-! ### Taylor in `α` -/

theorem hasDerivAt_iter {f : ℝ → ℝ} {β : ℝ} (hf : ContDiffAt ℝ ∞ f β) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f β) β := by
  have h := cd_snd_iter (p := ((0 : ℝ), β)) hf k
  have h1 : ContDiffAt ℝ ∞ (iteratedDeriv k f) β :=
    h.comp β (show ContDiffAt ℝ ∞ (fun y : ℝ => (((0 : ℝ), y) : ℝ × ℝ)) β by fun_prop)
  rw [iteratedDeriv_succ]
  exact (h1.differentiableAt (by simp)).hasDerivAt

theorem taylorA3 {f : ℝ → ℝ} {A M1 M2 M3 : ℝ} (hf : ∀ β, |β| ≤ A → ContDiffAt ℝ ∞ f β) (h0 : f 0 = 0)
    (m1 : |deriv f 0| ≤ M1) (m2 : |iteratedDeriv 2 f 0| ≤ 2 * M2) (m3 : ∀ β, |β| ≤ A → |iteratedDeriv 3 f β| ≤ 6 * M3)
    {α : ℝ} (hα : |α| ≤ A) : |f α| ≤ |α| * M1 + α ^ 2 * M2 + |α| ^ 3 * M3 := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, |t * α| ≤ A := fun t ht => by
    rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [abs_nonneg α, ht.2]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * α) α t := fun t => by simpa using (hasDerivAt_id t).mul_const α
  have d : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => α ^ k * iteratedDeriv k f (t * α))
      (α ^ (k + 1) * iteratedDeriv (k + 1) f (t * α)) t := fun k t ht => by
    have := ((hasDerivAt_iter (hf _ (hb t ht)) k).comp t (hl t)).const_mul (α ^ k)
    refine this.congr_deriv ?_; ring
  have T := taylor3 (A := |α| ^ 3 * (6 * M3)) (B := 0) (d 0) (d 1) (d 2) (fun t ht => by
    rw [abs_mul, abs_pow, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (m3 _ (hb t ht)) (by positivity))
  simp only [pow_zero, one_mul, zero_mul, iteratedDeriv_zero, pow_one, zero_add, iteratedDeriv_one, h0] at T
  have a1 : |α * deriv f 0| ≤ |α| * M1 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left m1 (abs_nonneg _)
  have a2 : |α ^ 2 * iteratedDeriv 2 f 0 / 2| ≤ α ^ 2 * M2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg α)]
    have := mul_le_mul_of_nonneg_left m2 (sq_nonneg α); linarith
  rw [abs_le] at T a1 a2 ⊢
  constructor <;> linarith [T.1, T.2, a1.1, a1.2, a2.1, a2.2]

theorem taylorA1 {f : ℝ → ℝ} {A M : ℝ} (hf : ∀ β, |β| ≤ A → ContDiffAt ℝ ∞ f β) (h0 : f 0 = 0)
    (m : ∀ β, |β| ≤ A → |deriv f β| ≤ M) {α : ℝ} (hα : |α| ≤ A) : |f α| ≤ |α| * M := by
  rw [mul_comm]
  exact abs_le_of_deriv h0 (fun β hβ => (hf β hβ).differentiableAt (by simp)) m hα

/-- info: 'CWFlow.Hairclip.Redux2.l2_alpha3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_alpha3
/-- info: 'CWFlow.Hairclip.Redux2.taylorA3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylorA3
end CWFlow.Hairclip.Redux2
