import CWFlow.Hairclip.Prelude

/-!
# P1X: functions on `[0, π]` with the parity end conditions, `L²` norms, interpolation with constant 1

`TAKEOVER/P1X/DESIGN.md` §2.  A smooth function is given with all its derivatives `z j`.  An odd `2π`-periodic function satisfies
`z (2i) = 0` at `0` and at `π`; so every integration by parts on `[0, π]` has no end term, and no cutoff or weight is needed.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

/-- `z 0, z 1, …` are a function and its derivatives. -/
def SJ (z : ℕ → ℝ → ℝ) : Prop := ∀ j x, HasDerivAt (z j) (z (j + 1) x) x

/-- End conditions of an odd `2π`-periodic function. -/
def PEnd (z : ℕ → ℝ → ℝ) : Prop := ∀ i, z (2 * i) 0 = 0 ∧ z (2 * i) π = 0

theorem SJ.cont {z : ℕ → ℝ → ℝ} (h : SJ z) (j : ℕ) : Continuous (z j) :=
  continuous_iff_continuousAt.2 fun x => (h j x).continuousAt

theorem SJ.shift {z : ℕ → ℝ → ℝ} (h : SJ z) (m : ℕ) : SJ fun j => z (j + m) := fun j x => by
  have := h (j + m) x; rwa [show j + m + 1 = j + 1 + m by omega] at this

/-- `∫₀^π`. -/
def I0 (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..π, f x
/-- The `L²(0, π)` norm. -/
def nm (f : ℝ → ℝ) : ℝ := √(I0 fun x => f x ^ 2)

theorem I0_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : I0 (fun x => f x + g x) = I0 f + I0 g :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
theorem I0_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : I0 (fun x => f x - g x) = I0 f - I0 g :=
  integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
theorem I0_mul (c : ℝ) (f : ℝ → ℝ) : I0 (fun x => c * f x) = c * I0 f := integral_const_mul c f
theorem I0_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Icc 0 π, f x ≤ g x) : I0 f ≤ I0 g :=
  integral_mono_on pi_pos.le (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h
theorem I0_nonneg {f : ℝ → ℝ} (h : ∀ x ∈ Icc 0 π, 0 ≤ f x) : 0 ≤ I0 f := integral_nonneg pi_pos.le h
theorem I0_const (c : ℝ) : I0 (fun _ => c) = π * c := by simp [I0]
theorem I0_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : I0 f = I0 g := congrArg I0 (funext h)

theorem nm_nonneg (f : ℝ → ℝ) : 0 ≤ nm f := sqrt_nonneg _
theorem nm_sq (f : ℝ → ℝ) : nm f ^ 2 = I0 fun x => f x ^ 2 := sq_sqrt (I0_nonneg fun _ _ => sq_nonneg _)

/-- Cauchy–Schwarz. -/
theorem cs {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : |I0 fun x => f x * g x| ≤ nm f * nm g := by
  have key : ∀ t : ℝ, 0 ≤ nm f ^ 2 * t ^ 2 + 2 * (I0 fun x => f x * g x) * t + nm g ^ 2 := by
    intro t
    have h : I0 (fun x => (t * f x + g x) ^ 2) = nm f ^ 2 * t ^ 2 + 2 * (I0 fun x => f x * g x) * t + nm g ^ 2 := by
      rw [nm_sq, nm_sq, I0_congr (g := fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) fun x => by ring,
        I0_add (by fun_prop) (by fun_prop), I0_add (by fun_prop) (by fun_prop), I0_mul, I0_mul]
      ring
    rw [← h]; exact I0_nonneg fun x _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nm_nonneg _) (nm_nonneg _))
  set p := nm f with hp
  set q := nm g
  set r := I0 fun x => f x * g x
  by_cases h0 : p = 0
  · have hr : r = 0 := by
      by_contra hr
      have h1 := key (-(q ^ 2 + 1) / (2 * r))
      have h2 : 2 * r * (-(q ^ 2 + 1) / (2 * r)) = -(q ^ 2 + 1) := by field_simp
      rw [h0, h2] at h1
      linarith
    rw [hr, h0]; simp
  · have hp2 : 0 < p ^ 2 := by positivity
    have h1 := key (-r / p ^ 2)
    have h2 : p ^ 2 * (-r / p ^ 2) ^ 2 + 2 * r * (-r / p ^ 2) + q ^ 2 = q ^ 2 - r ^ 2 / p ^ 2 := by field_simp; ring
    rw [h2, sub_nonneg, div_le_iff₀ hp2] at h1
    nlinarith

theorem cs' {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : (I0 fun x => f x * g x) ≤ nm f * nm g :=
  (le_abs_self _).trans (cs hf hg)

theorem nm_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : (I0 fun x => f x ^ 2) ≤ c ^ 2) : nm f ≤ c := by
  rw [nm]; exact (sqrt_le_sqrt h).trans_eq (sqrt_sq hc)

/-- Triangle inequality. -/
theorem nm_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : nm (fun x => f x + g x) ≤ nm f + nm g := by
  refine nm_le (add_nonneg (nm_nonneg _) (nm_nonneg _)) ?_
  rw [I0_congr (g := fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2) fun x => by ring, I0_add (by fun_prop) (by fun_prop),
    I0_add (by fun_prop) (by fun_prop), I0_mul, ← nm_sq, ← nm_sq]
  nlinarith [cs' hf hg]

/-- A bounded factor. -/
theorem nm_mul_le {f g h : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g) (hc : 0 ≤ c) (hh : ∀ x ∈ Icc 0 π, |h x| ≤ c)
    (e : ∀ x, f x = h x * g x) : nm f ≤ c * nm g := by
  refine nm_le (mul_nonneg hc (nm_nonneg _)) ?_
  rw [mul_pow, nm_sq, ← I0_mul]
  refine I0_mono (by fun_prop) (by fun_prop) fun x hx => ?_
  have := hh x hx
  rw [e x, mul_pow]
  exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2) (sq_nonneg _)

theorem nm_neg (f : ℝ → ℝ) : nm (fun x => -f x) = nm f := by simp [nm]

theorem nm_smul (c : ℝ) (f : ℝ → ℝ) : nm (fun x => c * f x) = |c| * nm f := by
  unfold nm
  rw [I0_congr (g := fun x => c ^ 2 * f x ^ 2) fun x => by ring, I0_mul, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]

/-- `∫₀^π |f| ≤ √π ‖f‖`. -/
theorem I0_abs_le {f : ℝ → ℝ} (hf : Continuous f) : (I0 fun x => |f x|) ≤ √π * nm f := by
  have h := cs' (f := fun _ => (1 : ℝ)) (g := fun x => |f x|) continuous_const hf.abs
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  · simp only [nm, one_pow, I0_const, mul_one]
  · simp only [nm, sq_abs]

variable {z : ℕ → ℝ → ℝ}

/-- One of two consecutive derivatives vanishes at each end. -/
theorem PEnd.mul0 (hp : PEnd z) (i j : ℕ) (h : (i + j) % 2 = 1) : z i 0 * z j 0 = 0 ∧ z i π * z j π = 0 := by
  rcases Nat.even_or_odd' i with ⟨a, ha | ha⟩
  · rw [ha, (hp a).1, (hp a).2]; simp
  · obtain ⟨b, hb⟩ : ∃ b, j = 2 * b := ⟨j / 2, by omega⟩
    rw [hb, (hp b).1, (hp b).2]; simp

/-- Integration by parts without end terms: `∫ z_i z_{j+1} = -∫ z_{i+1} z_j` for `i + j` odd. -/
theorem ibp {u : ℕ → ℝ → ℝ} (hz : SJ z) (hu : SJ u) (i j : ℕ) (h0 : z i 0 * u j 0 = 0) (h1 : z i π * u j π = 0) :
    (I0 fun x => z i x * u (j + 1) x) = -I0 fun x => z (i + 1) x * u j x := by
  have c := hz.cont; have cu := hu.cont
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => z i x * u j x)
    (f' := fun x => z (i + 1) x * u j x + z i x * u (j + 1) x) (fun x _ => (hz i x).mul (hu j x))
    (Continuous.intervalIntegrable (((c _).mul (cu _)).add ((c _).mul (cu _))) _ _)
  rw [h0, h1, sub_zero] at h
  have h2 := I0_add (f := fun x => z (i + 1) x * u j x) (g := fun x => z i x * u (j + 1) x) ((c _).mul (cu _)) ((c _).mul (cu _))
  unfold I0 at *
  linarith

/-- Log-convexity of the norms, constant 1. -/
theorem logconv (hz : SJ z) (hp : PEnd z) (j : ℕ) : nm (z (j + 1)) ^ 2 ≤ nm (z j) * nm (z (j + 2)) := by
  have hm := hp.mul0 j (j + 1) (by omega)
  have h := ibp hz hz j (j + 1) hm.1 hm.2
  rw [nm_sq, I0_congr (g := fun x => z (j + 1) x * z (j + 1) x) fun x => by ring]
  have h2 := cs (hz.cont j) (hz.cont (j + 2))
  rw [show j + 1 + 1 = j + 2 from rfl] at h
  rw [h, abs_neg] at h2
  exact (le_abs_self _).trans h2

/-- A discrete log-convex sequence is below the larger of its end values. -/
theorem convex_max {u : ℕ → ℝ} {n : ℕ} {B : ℝ} (h0 : ∀ j, 0 ≤ u j) (h : ∀ j, j + 2 ≤ n → u (j + 1) ^ 2 ≤ u j * u (j + 2))
    (ha : u 0 ≤ B) (hb : u n ≤ B) : ∀ j ≤ n, u j ≤ B := by
  by_contra hc
  push Not at hc
  classical
  obtain ⟨j0, hj0, hB⟩ := hc
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) u ⟨0, by simp⟩
  have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  have hmB : B < u m := hB.trans_le (hmax j0 (by simpa [Nat.lt_succ_iff] using hj0))
  -- the first index with the maximal value
  have hex : ∃ i, i ≤ n ∧ u i = u m := ⟨m, hm', rfl⟩
  obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
  set i := Nat.find hex with hi
  rcases Nat.eq_zero_or_pos i with h1 | h1
  · rw [h1] at hi2; linarith
  · obtain ⟨p, hp⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have hne : i ≠ n := fun h => by rw [h] at hi2; linarith
    have h2 := h p (by omega)
    have h3 : u p < u m := lt_of_le_of_ne (hmax p (by simp; omega)) fun h => Nat.find_min hex (m := p) (by omega) ⟨by omega, h⟩
    have h4 : u (p + 2) ≤ u m := hmax _ (by simp; omega)
    rw [← hp, hi2] at h2
    have hpos : 0 < u m := (h0 0).trans_lt (ha.trans_lt hmB)
    nlinarith [h0 p, h0 (p + 2)]

/-- Interpolation: `‖z_j‖ ≤ L^j B` if `‖z_0‖ ≤ B` and `‖z_n‖ ≤ L^n B`. -/
theorem interp (hz : SJ z) (hp : PEnd z) {n : ℕ} {L B : ℝ} (hL : 0 < L) (ha : nm (z 0) ≤ B) (hb : nm (z n) ≤ L ^ n * B) :
    ∀ j ≤ n, nm (z j) ≤ L ^ j * B := by
  have h := convex_max (u := fun j => nm (z j) / L ^ j) (n := n) (B := B) (fun j => div_nonneg (nm_nonneg _) (by positivity))
    (fun j _ => by
      have := logconv hz hp j
      rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, show (j + 1) * 2 = j + (j + 2) by ring]
      exact div_le_div_of_nonneg_right this (by positivity)) (by simpa using ha)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
  intro j hj
  have := h j hj
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-- Every derivative has a zero in `[0, π]`. -/
theorem has_zero (hz : SJ z) (hp : PEnd z) (j : ℕ) : ∃ c ∈ Icc 0 π, z j c = 0 := by
  rcases Nat.even_or_odd' j with ⟨a, ha | ha⟩
  · exact ⟨0, ⟨le_rfl, pi_pos.le⟩, by rw [ha]; exact (hp a).1⟩
  · obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_zero pi_pos ((hz.cont (2 * a)).continuousOn) (by rw [(hp a).1, (hp a).2])
      (fun x _ => hz (2 * a) x)
    exact ⟨c, Ioo_subset_Icc_self hc, by rw [ha]; exact h⟩

/-- Sup bound: `z_j(x)² ≤ 2 ‖z_j‖ ‖z_{j+1}‖`. -/
theorem sup_sq (hz : SJ z) (hp : PEnd z) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 π) : z j x ^ 2 ≤ 2 * nm (z j) * nm (z (j + 1)) := by
  obtain ⟨c, hc, h0⟩ := has_zero hz hp j
  have ci : Continuous fun y => 2 * z j y * z (j + 1) y := (continuous_const.mul (hz.cont _)).mul (hz.cont _)
  have h := integral_eq_sub_of_hasDerivAt (a := c) (b := x) (f := fun y => z j y ^ 2) (f' := fun y => 2 * z j y * z (j + 1) y)
    (fun y _ => ((hz j y).pow 2).congr_deriv (by norm_num)) (ci.intervalIntegrable _ _)
  rw [h0, zero_pow two_ne_zero, sub_zero] at h
  have h1 : |∫ y in c..x, 2 * z j y * z (j + 1) y| ≤ I0 fun y => |2 * z j y * z (j + 1) y| := by
    have hh : ‖∫ y in c..x, 2 * z j y * z (j + 1) y‖ ≤ ∫ y in uIoc c x, ‖2 * z j y * z (j + 1) y‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    simp only [Real.norm_eq_abs] at hh
    refine hh.trans ?_
    unfold I0
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_mono_set (ci.abs.integrableOn_Ioc) (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
    refine (HasSubset.Subset.eventuallyLE ?_)
    rw [uIoc]
    exact Ioc_subset_Ioc (le_min hc.1 hx.1) (max_le hc.2 hx.2)
  have h2 : (I0 fun y => |2 * z j y * z (j + 1) y|) = 2 * I0 fun y => |z j y| * |z (j + 1) y| := by
    rw [← I0_mul]; exact I0_congr fun y => by rw [abs_mul, abs_mul, abs_two]; ring
  have h3 := cs' (hz.cont j).abs (hz.cont (j + 1)).abs
  have e : ∀ f : ℝ → ℝ, nm (fun y => |f y|) = nm f := fun f => by simp [nm, sq_abs]
  rw [e, e] at h3
  rw [← h]
  exact (le_abs_self _).trans (h1.trans (by rw [h2]; linarith))

/-- info: 'CWFlow.Hairclip.P1X.sup_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_sq
/-- info: 'CWFlow.Hairclip.P1X.interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp

end CWFlow.Hairclip.P1X
