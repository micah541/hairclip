import CWFlow.Hairclip.EIS.NumT
import CWFlow.Hairclip.TipRay.ChartNum
import CWFlow.Hairclip.ModM.NlPairNum0

/-!
# REDUX R3, review R_LEAN23 F-4: the existential majorants from a finite list of cell bounds

`stepF t M n` is the step function with the value `M i` on the cell `[t i, t (i+1)]`, `i ≤ n` (at a common end the left
value). The fields `NumEIT.hd_A0/hd_B0/hd_EA1`, `ChartNum.ramp_chi`, `NumNl0.sm0–2` ask for some majorant with bounded
integrals; the theorems below produce it from the finite data `(t i, M i)`: one bound per closed cell and one finite sum.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Redux

/-- The step function. -/
def stepF (t M : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => M 0
  | n + 1 => fun x => if x ≤ t (n + 1) then stepF t M n x else M (n + 1)

variable {t M : ℕ → ℝ}

theorem stepF_cell (ht : Monotone t) : ∀ (n : ℕ) {x : ℝ}, x ∈ Icc (t 0) (t (n + 1)) →
    ∃ i ≤ n, x ∈ Icc (t i) (t (i + 1)) ∧ stepF t M n x = M i
  | 0, x, hx => ⟨0, le_rfl, hx, rfl⟩
  | n + 1, x, hx => by
    by_cases h : x ≤ t (n + 1)
    · obtain ⟨i, hi, hxi, e⟩ := stepF_cell ht n ⟨hx.1, h⟩
      exact ⟨i, hi.trans (Nat.le_succ n), hxi, by simp [stepF, h, e]⟩
    · exact ⟨n + 1, le_rfl, ⟨(not_le.1 h).le, hx.2⟩, by simp [stepF, h]⟩

/-- Integrals of `w·φ(stepF)` are finite sums. -/
theorem stepF_integral (ht : Monotone t) (φ : ℝ → ℝ) {w : ℝ → ℝ} : ∀ n : ℕ,
    IntervalIntegrable w volume (t 0) (t (n + 1)) →
    IntervalIntegrable (fun x => w x * φ (stepF t M n x)) volume (t 0) (t (n + 1)) ∧
      ∫ x in (t 0)..(t (n + 1)), w x * φ (stepF t M n x)
        = ∑ i ∈ Finset.range (n + 1), φ (M i) * ∫ x in (t i)..(t (i + 1)), w x
  | 0, hw => by
    refine ⟨by simpa [stepF] using hw.mul_const (φ (M 0)), ?_⟩
    simp [stepF, intervalIntegral.integral_mul_const, mul_comm]
  | n + 1, hw => by
    have h01 : t 0 ≤ t (n + 1) := ht (Nat.zero_le _)
    have h12 : t (n + 1) ≤ t (n + 2) := ht (Nat.le_succ _)
    have w1 : IntervalIntegrable w volume (t 0) (t (n + 1)) := hw.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le (h01.trans h12)]; exact Icc_subset_Icc le_rfl h12)
    have w2 : IntervalIntegrable w volume (t (n + 1)) (t (n + 2)) := hw.mono_set (by
      rw [uIcc_of_le h12, uIcc_of_le (h01.trans h12)]; exact Icc_subset_Icc h01 le_rfl)
    obtain ⟨i1, e1⟩ := stepF_integral ht φ n w1
    have c1 : EqOn (fun x => w x * φ (stepF t M n x)) (fun x => w x * φ (stepF t M (n + 1) x)) (uIoc (t 0) (t (n + 1))) := by
      intro x hx
      rw [uIoc_of_le h01] at hx
      simp [stepF, hx.2]
    have c2 : EqOn (fun x => w x * φ (M (n + 1))) (fun x => w x * φ (stepF t M (n + 1) x))
        (uIoc (t (n + 1)) (t (n + 2))) := by
      intro x hx
      rw [uIoc_of_le h12] at hx
      simp [stepF, not_le.2 hx.1]
    have j1 : IntervalIntegrable (fun x => w x * φ (stepF t M (n + 1) x)) volume (t 0) (t (n + 1)) := i1.congr c1
    have j2 : IntervalIntegrable (fun x => w x * φ (stepF t M (n + 1) x)) volume (t (n + 1)) (t (n + 2)) :=
      (w2.mul_const (φ (M (n + 1)))).congr c2
    refine ⟨j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, Finset.sum_range_succ, ← e1]
    congr 1
    · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => (c1 hx).symm)
    · rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => (c2 hx).symm),
        intervalIntegral.integral_mul_const, mul_comm]

/-- **One majorant, one or two weighted `L²` bounds** (`hd_A0`, `hd_B0`, `hd_EA1`; `w = W`, `Φ = PhiH`). -/
theorem majorant_L2 {P : ℝ → ℝ → Prop} {w Φ : ℝ → ℝ} {a b A B : ℝ} {n : ℕ} (ht : Monotone t) (ha : t 0 = a)
    (hb : t (n + 1) = b) (hP : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), P x (M i))
    (hw : IntervalIntegrable w volume a b) (hΦ : IntervalIntegrable (fun x => w x * Φ x) volume a b)
    (hA : ∑ i ∈ Finset.range (n + 1), M i ^ 2 * ∫ x in (t i)..(t (i + 1)), w x ≤ A)
    (hB : ∑ i ∈ Finset.range (n + 1), M i ^ 2 * ∫ x in (t i)..(t (i + 1)), w x * Φ x ≤ B) :
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc a b, P x (f x)) ∧ IntervalIntegrable (fun x => w x * f x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => w x * f x ^ 2 * Φ x) volume a b ∧
      (∫ x in a..b, w x * f x ^ 2) ≤ A ∧ (∫ x in a..b, w x * f x ^ 2 * Φ x) ≤ B := by
  subst ha hb
  obtain ⟨i1, e1⟩ := stepF_integral (M := M) ht (· ^ 2) n hw
  obtain ⟨i2, e2⟩ := stepF_integral (M := M) ht (· ^ 2) n hΦ
  have e : (fun x => w x * stepF t M n x ^ 2 * Φ x) = fun x => w x * Φ x * stepF t M n x ^ 2 := by
    funext x; ring
  refine ⟨stepF t M n, fun x hx => ?_, i1, by rw [e]; exact i2, e1.le.trans hA, by rw [e]; exact e2.le.trans hB⟩
  obtain ⟨i, hi, hxi, h⟩ := stepF_cell (M := M) ht n hx
  rw [h]; exact hP i hi x hxi

/-- **`ChartNum.ramp_chi` from cells**: `M i ≤` the sup literal, `Σ M i² ∫_cell W ≤` the integral literal. -/
theorem ramp_chi_of_cells {S : CWFlow.Hairclip.Shrinker} {D : Step3.SlowData} {k : Fin 4} {n : ℕ} (ht : Monotone t)
    (ha : t 0 = 14 - Step3.SA.ws19) (hb : t (n + 1) = 28 + Step3.SA.ws19)
    (hM : ∀ i ≤ n, M i ≤ Step3.SA.chiRamp k)
    (hP : ∀ i ≤ n, ∀ σ ∈ Icc (t i) (t (i + 1)), ∀ α w0 w1 w2 : ℝ, |α| ≤ Step3.alpha1 → TipRay.RampBox w0 w1 w2 →
      |TipRay.chiAddV D k α (-S.sigmaTip) σ w2 (TipRay.chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ M i)
    (hw : IntervalIntegrable (fun σ => Step3.wW (σ + -S.sigmaTip)) volume (14 - Step3.SA.ws19) (28 + Step3.SA.ws19))
    (hX : ∑ i ∈ Finset.range (n + 1), M i ^ 2 * ∫ σ in (t i)..(t (i + 1)), Step3.wW (σ + -S.sigmaTip) ≤ Step3.SA.XRamp k) :
    ∃ M : ℝ → ℝ,
      IntervalIntegrable (fun σ => Step3.wW (σ + -S.sigmaTip) * M σ ^ 2) volume (14 - Step3.SA.ws19) (28 + Step3.SA.ws19) ∧
      (∫ σ in (14 - Step3.SA.ws19)..(28 + Step3.SA.ws19), Step3.wW (σ + -S.sigmaTip) * M σ ^ 2) ≤ Step3.SA.XRamp k ∧
      ∀ σ ∈ Icc (14 - Step3.SA.ws19) (28 + Step3.SA.ws19), M σ ≤ Step3.SA.chiRamp k ∧
        ∀ α w0 w1 w2 : ℝ, |α| ≤ Step3.alpha1 → TipRay.RampBox w0 w1 w2 →
          |TipRay.chiAddV D k α (-S.sigmaTip) σ w2 (TipRay.chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ M σ := by
  rw [← ha, ← hb] at hw ⊢
  obtain ⟨i1, e1⟩ := stepF_integral (M := M) ht (· ^ 2) n hw
  refine ⟨stepF t M n, i1, e1.le.trans hX, fun σ hσ => ?_⟩
  obtain ⟨i, hi, hxi, h⟩ := stepF_cell (M := M) ht n hσ
  rw [h]; exact ⟨hM i hi, hP i hi σ hxi⟩

/-- **`NumNl0.sm0–2` (`RemL1`) from cells**: nonnegative cell bounds of the three remainder families, `Σ Mⱼ,ᵢ|cellᵢ| ≤ Mⱼ`. -/
theorem remL1_of_cells {S : CWFlow.Hairclip.Shrinker} {D : Step3.SlowData} {Ψ : ℝ → ℝ} {α C1 C2 C3 : ℝ} {M1 M2 M3 : ℕ → ℝ} {n : ℕ}
    (ht : Monotone t) (ha : t 0 = S.xChi0) (hb : t (n + 1) = S.xChi1)
    (h1 : ∀ i, 0 ≤ M1 i) (h2 : ∀ i, 0 ≤ M2 i) (h3 : ∀ i, 0 ≤ M3 i)
    (hP : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), ModM.RemBox S D Ψ α x (M1 i) (M2 i) (M3 i))
    (s1 : ∑ i ∈ Finset.range (n + 1), M1 i * (t (i + 1) - t i) ≤ C1)
    (s2 : ∑ i ∈ Finset.range (n + 1), M2 i * (t (i + 1) - t i) ≤ C2)
    (s3 : ∑ i ∈ Finset.range (n + 1), M3 i * (t (i + 1) - t i) ≤ C3) : ModM.RemL1 S D Ψ α C1 C2 C3 := by
  have key : ∀ {M : ℕ → ℝ} {C : ℝ}, (∀ i, 0 ≤ M i) → ∑ i ∈ Finset.range (n + 1), M i * (t (i + 1) - t i) ≤ C →
      ModM.L1le (stepF t M n) (t 0) (t (n + 1)) C := by
    intro M C hM hC
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (t 0) (t (n + 1)) := intervalIntegrable_const
    obtain ⟨i1, e1⟩ := stepF_integral (M := M) ht id n hc
    obtain ⟨-, e2⟩ := stepF_integral (M := M) ht (fun y => |y|) n hc
    refine ⟨by simpa using i1, ?_⟩
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_of_nonneg (hM _)] at e2
    exact e2.le.trans hC
  unfold ModM.RemL1
  rw [← ha, ← hb]
  refine ⟨stepF t M1 n, stepF t M2 n, stepF t M3 n, key h1 s1, key h2 s2, key h3 s3, fun x hx => ?_⟩
  -- one common index for the three step functions
  have common : ∀ m : ℕ, ∀ x ∈ Icc (t 0) (t (m + 1)), ∃ i ≤ m, x ∈ Icc (t i) (t (i + 1)) ∧ stepF t M1 m x = M1 i ∧
      stepF t M2 m x = M2 i ∧ stepF t M3 m x = M3 i := by
    intro m
    induction m with
    | zero => intro x hx; exact ⟨0, le_rfl, hx, rfl, rfl, rfl⟩
    | succ m ih =>
      intro x hx
      by_cases h : x ≤ t (m + 1)
      · obtain ⟨i, hi, hxi, a, b, c⟩ := ih x ⟨hx.1, h⟩
        exact ⟨i, hi.trans (Nat.le_succ m), hxi, by simp [stepF, h, a], by simp [stepF, h, b], by simp [stepF, h, c]⟩
      · exact ⟨m + 1, le_rfl, ⟨(not_le.1 h).le, hx.2⟩, by simp [stepF, h], by simp [stepF, h], by simp [stepF, h]⟩
  obtain ⟨i, hi, hxi, a, b, c⟩ := common n x hx
  rw [a, b, c]; exact hP i hi x hxi

/-- info: 'CWFlow.Hairclip.Redux.remL1_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remL1_of_cells
/-- info: 'CWFlow.Hairclip.Redux.ramp_chi_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_chi_of_cells

end CWFlow.Hairclip.Redux
