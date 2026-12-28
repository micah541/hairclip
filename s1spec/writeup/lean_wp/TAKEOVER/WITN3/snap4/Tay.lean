import CWFlow.Hairclip.P2W3.Tip

/-!
# P2W4 1: Taylor polynomials with an enclosure of the 8th coefficient; the tangent difference

`Tay f a b m p ρ B jt`: what a program with truncated power series knows about `f` on the cell `[a, b]` with expansion point `m`: up to `jt` (crossing of a joint of the base) `f` is a
function `g 0` with derivatives `g 1 .. g 8` on the cell, the coefficients `g i m / i!` lie in balls `p i ± ρ i`, and `|g 8 s / 8!| ≤ B` on the whole cell.
Proved: the supremum bound (`TaySup.bound`) and the integral bound (`TayInt.bound`) that the programs compute from these numbers.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W4

/-- Data of a truncated series on a cell. -/
def Tay (f : ℝ → ℝ) (a b m : ℝ) (p ρ : ℕ → ℝ) (B jt : ℝ) : Prop := ∃ g : ℕ → ℝ → ℝ,
  (∀ i < 8, ∀ s ∈ Icc a b, HasDerivWithinAt (g i) (g (i + 1) s) (Icc a b) s) ∧ (∀ s ∈ Icc a b, |f s - g 0 s| ≤ jt) ∧
  (∀ i < 8, |g i m / (i.factorial : ℝ) - p i| ≤ ρ i) ∧ ∀ s ∈ Icc a b, |g 8 s / (Nat.factorial 8 : ℝ)| ≤ B

/-- `|f| ≤ C` on the cell, from a series. -/
def TaySup (f : ℝ → ℝ) (a b m C : ℝ) : Prop := ∃ (p ρ : ℕ → ℝ) (B jt r : ℝ), Tay f a b m p ρ B jt ∧ b - m ≤ r ∧ m - a ≤ r ∧
  jt + ∑ i ∈ Finset.range 8, (|p i| + ρ i) * r ^ i + B * r ^ 8 ≤ C

/-- `∫ (s - m)^i` over the cell. -/
def Ei (a b m : ℝ) (i : ℕ) : ℝ := ((b - m) ^ (i + 1) - (a - m) ^ (i + 1)) / (i + 1)

/-- `|∫ f - I| ≤ r` on the cell, from a series. -/
def TayInt (f : ℝ → ℝ) (a b m I r : ℝ) : Prop := ∃ (p ρ : ℕ → ℝ) (B jt : ℝ), Tay f a b m p ρ B jt ∧
  |∑ i ∈ Finset.range 8, p i * Ei a b m i - I| + ∑ i ∈ Finset.range 8, ρ i * |Ei a b m i| + jt * (b - a) + B * Ei a b m 8 ≤ r

/-- Taylor's theorem with the remainder in the `n`-th coefficient, from a family of derivatives on the cell. -/
theorem taylor_jets {a b m : ℝ} (hm : m ∈ Icc a b) : ∀ (n : ℕ) (g : ℕ → ℝ → ℝ), (∀ i < n, ∀ s ∈ Icc a b, HasDerivWithinAt (g i) (g (i + 1) s) (Icc a b) s) →
    ∀ {B : ℝ}, (∀ s ∈ Icc a b, |g n s| ≤ B) → ∀ s ∈ Icc a b, |g 0 s - ∑ i ∈ Finset.range n, g i m / (i.factorial : ℝ) * (s - m) ^ i| ≤ B * |s - m| ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero => intro g _ B hB s hs; simpa using hB s hs
  | succ n ih =>
    intro g hg B hB s hs
    have h1 := ih (fun i => g (i + 1)) (fun i hi => hg (i + 1) (by omega)) hB
    set F : ℝ → ℝ := fun s => g 0 s - ∑ i ∈ Finset.range (n + 1), g i m / (i.factorial : ℝ) * (s - m) ^ i with hF
    have Fd : ∀ s ∈ Icc a b, HasDerivWithinAt F (g 1 s - ∑ i ∈ Finset.range n, g (i + 1) m / (i.factorial : ℝ) * (s - m) ^ i) (Icc a b) s := fun s hs => by
      have e : ∀ i ∈ Finset.range (n + 1), HasDerivWithinAt (fun s : ℝ => g i m / (i.factorial : ℝ) * (s - m) ^ i) (g i m / (i.factorial : ℝ) * ((i : ℝ) * (s - m) ^ (i - 1))) (Icc a b) s :=
        fun i _ => by simpa using ((((hasDerivAt_id s).sub_const m).pow i).const_mul (g i m / (i.factorial : ℝ))).hasDerivWithinAt
      refine ((hg 0 (by omega) s hs).sub (HasDerivWithinAt.fun_sum e)).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (i.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast; field_simp
    have F0 : F m = 0 := by simp [hF, Finset.sum_range_succ']
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hB s hs)
    have n0 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have fin : ∀ d : ℝ, |s - m| = d → |F s| ≤ B * d ^ (n + 1) / ((n.factorial : ℝ) * (n + 1)) → |F s| ≤ B * |s - m| ^ (n + 1) / ((n + 1).factorial : ℝ) := fun d hd h => by
      rw [hd, Nat.factorial_succ]; push_cast; rwa [mul_comm ((n : ℝ) + 1)]
    -- comparison with `B |x - m|^{n+1}/(n+1)!` on either side
    rcases le_total m s with hc | hc
    · refine fin (s - m) (abs_of_nonneg (by linarith)) ?_
      have sub : Icc m s ⊆ Icc a b := Icc_subset_Icc hm.1 hs.2
      have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := F) (f' := fun x => g 1 x - ∑ i ∈ Finset.range n, g (i + 1) m / (i.factorial : ℝ) * (x - m) ^ i)
        (B := fun x => B * (x - m) ^ (n + 1) / ((n.factorial : ℝ) * (n + 1))) (B' := fun x => B * (x - m) ^ n / (n.factorial : ℝ)) (a := m) (b := s)
        (fun x hx => ((Fd x (sub hx)).continuousWithinAt).mono sub)
        (fun x hx => ((Fd x (sub (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hx.2.trans_le hs.2⟩) (Icc_subset_Icc (hm.1.trans hx.1) le_rfl))))
        (by simp [F0]) (by fun_prop)
        (fun x _ => by
          have := ((((hasDerivAt_id x).sub_const m).pow (n + 1)).const_mul (B / ((n.factorial : ℝ) * (n + 1)))).hasDerivWithinAt (s := Ici x)
          refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_) ?_).congr_deriv ?_
          · simp only [id, Pi.pow_apply]; ring
          · simp only [id, Pi.pow_apply]; ring
          · simp only [id, Nat.add_sub_cancel]; push_cast; field_simp)
        (fun x hx => by
          have := h1 x (sub (Ico_subset_Icc_self hx))
          rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - m)] at this
          simpa [Real.norm_eq_abs] using this) (right_mem_Icc.2 hc)
      simpa [Real.norm_eq_abs] using this
    · refine fin (m - s) (by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)) ?_
      have sub : Icc s m ⊆ Icc a b := Icc_subset_Icc hs.1 hm.2
      have mp : MapsTo (fun y : ℝ => -y) (Icc (-m) (-s)) (Icc s m) := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun y => F (-y)) (f' := fun y => -(g 1 (-y) - ∑ i ∈ Finset.range n, g (i + 1) m / (i.factorial : ℝ) * (-y - m) ^ i))
        (B := fun y => B * (y + m) ^ (n + 1) / ((n.factorial : ℝ) * (n + 1))) (B' := fun y => B * (y + m) ^ n / (n.factorial : ℝ)) (a := -m) (b := -s)
        (fun y hy => ContinuousWithinAt.comp (t := Icc s m) (((Fd _ (sub (mp hy))).continuousWithinAt).mono sub) continuous_neg.continuousWithinAt mp)
        (fun y hy => by
          have h2 := (Fd _ (sub (mp (Ico_subset_Icc_self hy)))).scomp y ((hasDerivAt_neg y).hasDerivWithinAt (s := Icc (-m) (-s))) (mp.mono_right sub)
          refine (h2.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hy.2⟩) (Icc_subset_Icc hy.1 le_rfl))).congr_deriv ?_
          simp)
        (by simp [F0]) (by fun_prop)
        (fun x _ => by
          have := ((((hasDerivAt_id x).add_const m).pow (n + 1)).const_mul (B / ((n.factorial : ℝ) * (n + 1)))).hasDerivWithinAt (s := Ici x)
          refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_) ?_).congr_deriv ?_
          · simp only [id, Pi.pow_apply]; ring
          · simp only [id, Pi.pow_apply]; ring
          · simp only [id, Nat.add_sub_cancel]; push_cast; field_simp)
        (fun y hy => by
          have := h1 (-y) (sub (mp (Ico_subset_Icc_self hy)))
          rw [abs_sub_comm (-y) m, sub_neg_eq_add, abs_of_nonneg (by linarith [hy.1] : (0 : ℝ) ≤ m + y), add_comm m y] at this
          simpa [Real.norm_eq_abs, abs_sub_comm] using this) (right_mem_Icc.2 (by linarith : -m ≤ -s))
      simpa [Real.norm_eq_abs, add_comm, sub_eq_add_neg] using this

variable {f : ℝ → ℝ} {a b m B jt : ℝ} {p ρ : ℕ → ℝ}

/-- The function against its polynomial of true coefficients. -/
theorem Tay.point (hm : m ∈ Icc a b) (h : Tay f a b m p ρ B jt) : ∃ c : ℕ → ℝ, (∀ i < 8, |c i - p i| ≤ ρ i) ∧
    ∀ s ∈ Icc a b, |f s - ∑ i ∈ Finset.range 8, c i * (s - m) ^ i| ≤ jt + B * (s - m) ^ 8 := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  refine ⟨fun i => g i m / (i.factorial : ℝ), h3, fun s hs => ?_⟩
  have f0 : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by positivity
  have t := taylor_jets hm 8 g h1 (B := B * (Nat.factorial 8 : ℝ)) (fun s hs => by
    have := h4 s hs; rwa [abs_div, abs_of_pos f0, div_le_iff₀ f0] at this) s hs
  have e : B * (Nat.factorial 8 : ℝ) * |s - m| ^ 8 / (Nat.factorial 8 : ℝ) = B * (s - m) ^ 8 := by
    rw [show |s - m| ^ 8 = (s - m) ^ 8 from Even.pow_abs (by decide) _]; field_simp
  rw [e] at t
  exact (abs_sub_le _ (g 0 s) _).trans (add_le_add (h2 s hs) t)

theorem TaySup.bound {C : ℝ} (hm : m ∈ Icc a b) (h : TaySup f a b m C) : ∀ s ∈ Icc a b, |f s| ≤ C := by
  obtain ⟨p, ρ, B, jt, r, h1, r1, r2, h2⟩ := h
  intro s hs
  have B0 : 0 ≤ B := by obtain ⟨g, -, -, -, h4⟩ := h1; exact (abs_nonneg _).trans (h4 s hs)
  obtain ⟨c, c1, c2⟩ := h1.point hm
  have hr : |s - m| ≤ r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hp : |∑ i ∈ Finset.range 8, c i * (s - m) ^ i| ≤ ∑ i ∈ Finset.range 8, (|p i| + ρ i) * r ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow]
    have := c1 i (Finset.mem_range.1 hi)
    have t := abs_sub_abs_le_abs_sub (c i) (p i)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg _) hr i) (by positivity) (by linarith [abs_nonneg (c i)])
  have h8 : (s - m) ^ 8 ≤ r ^ 8 := by rw [← Even.pow_abs (by decide : Even 8) (s - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hr 8
  have := c2 s hs
  have t := abs_sub_abs_le_abs_sub (f s) (∑ i ∈ Finset.range 8, c i * (s - m) ^ i)
  have := mul_le_mul_of_nonneg_left h8 B0
  linarith

theorem int_pow_sub (a b m : ℝ) (i : ℕ) : ∫ s in a..b, (s - m) ^ i = Ei a b m i := by
  rw [intervalIntegral.integral_comp_sub_right (fun s => s ^ i) m, integral_pow, Ei]

theorem TayInt.bound {I r : ℝ} (hm : m ∈ Icc a b) (hf : IntervalIntegrable f volume a b) (h : TayInt f a b m I r) : |(∫ s in a..b, f s) - I| ≤ r := by
  obtain ⟨p, ρ, B, jt, h1, h2⟩ := h
  have hab : a ≤ b := hm.1.trans hm.2
  obtain ⟨c, c1, c2⟩ := h1.point hm
  have ip : IntervalIntegrable (fun s => ∑ i ∈ Finset.range 8, c i * (s - m) ^ i) volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
  have e1 : ∫ s in a..b, ∑ i ∈ Finset.range 8, c i * (s - m) ^ i = ∑ i ∈ Finset.range 8, c i * Ei a b m i := by
    rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, int_pow_sub]
  have e2 : |(∫ s in a..b, f s) - ∑ i ∈ Finset.range 8, c i * Ei a b m i| ≤ jt * (b - a) + B * Ei a b m 8 := by
    rw [← e1, ← intervalIntegral.integral_sub hf ip]
    have := intervalIntegral.norm_integral_le_of_norm_le hab (g := fun s => jt + B * (s - m) ^ 8) (f := fun s => f s - ∑ i ∈ Finset.range 8, c i * (s - m) ^ i)
      (μ := volume) (Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact c2 s (Ioc_subset_Icc_self hs)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, int_pow_sub, smul_eq_mul, mul_comm]
  have e3 : |∑ i ∈ Finset.range 8, c i * Ei a b m i - ∑ i ∈ Finset.range 8, p i * Ei a b m i| ≤ ∑ i ∈ Finset.range 8, ρ i * |Ei a b m i| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (c1 i (Finset.mem_range.1 hi)) (abs_nonneg _)
  have t1 := abs_sub_le (∫ s in a..b, f s) (∑ i ∈ Finset.range 8, c i * Ei a b m i) I
  have t2 := abs_sub_le (∑ i ∈ Finset.range 8, c i * Ei a b m i) (∑ i ∈ Finset.range 8, p i * Ei a b m i) I
  linarith

/-! ### The tangent -/

/-- `|tan (d + p) - tan d| ≤ (1 + (t + 2D)²) · D · 1001/1000` for `|tan d| ≤ t ≤ 3/2`, `|p| ≤ D ≤ 1/1000`. -/
theorem tan_diff {d p t D : ℝ} (hc : 0 < cos d) (ht : |Real.tan d| ≤ t) (h1 : t ≤ 3 / 2) (hp : |p| ≤ D) (hD : D ≤ 1 / 1000) :
    0 < cos (d + p) ∧ |Real.tan (d + p) - Real.tan d| ≤ (1 + (t + 2 * D) ^ 2) * D * (1001 / 1000) := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans hp
  have t0 : 0 ≤ t := (abs_nonneg _).trans ht
  have p2 : p ^ 2 ≤ D ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have cp : 1 - D ^ 2 / 2 ≤ cos p := by linarith [Real.one_sub_sq_div_two_le_cos (x := p)]
  have sp : |sin p| ≤ D := (Real.abs_sin_le_abs).trans hp
  have hs : sin d = Real.tan d * cos d := by rw [Real.tan_eq_sin_div_cos]; field_simp
  have e1 : cos (d + p) = cos d * (cos p - Real.tan d * sin p) := by rw [Real.cos_add, hs]; ring
  have q : |Real.tan d * sin p| ≤ t * D := by rw [abs_mul]; exact mul_le_mul ht sp (abs_nonneg _) t0
  have qq : 1 - D ^ 2 / 2 - t * D ≤ cos p - Real.tan d * sin p := by linarith [(abs_le.1 q).2]
  have tD : t * D ≤ 3 / 2 * D := mul_le_mul_of_nonneg_right h1 D0
  have pos : 0 < 1 - D ^ 2 / 2 - t * D := by nlinarith
  have c1 : 0 < cos (d + p) := by rw [e1]; exact mul_pos hc (pos.trans_le qq)
  refine ⟨c1, ?_⟩
  have key : Real.tan (d + p) - Real.tan d = sin p * (1 + Real.tan d ^ 2) / (cos p - Real.tan d * sin p) := by
    have n1 : cos p - Real.tan d * sin p ≠ 0 := (pos.trans_le qq).ne'
    rw [Real.tan_eq_sin_div_cos (d + p), e1, Real.sin_add, hs]
    field_simp
    ring
  have tt : Real.tan d ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [key, abs_div, abs_mul, abs_of_pos (pos.trans_le qq), abs_of_nonneg (by positivity : 0 ≤ 1 + Real.tan d ^ 2), div_le_iff₀ (pos.trans_le qq)]
  have a1 : |sin p| * (1 + Real.tan d ^ 2) ≤ D * (1 + t ^ 2) := mul_le_mul sp (by linarith) (by positivity) D0
  have a2 : (1 + (t + 2 * D) ^ 2) * D * (1001 / 1000) * (1 - D ^ 2 / 2 - t * D) ≤ (1 + (t + 2 * D) ^ 2) * D * (1001 / 1000) * (cos p - Real.tan d * sin p) :=
    mul_le_mul_of_nonneg_left qq (by positivity)
  have a3 : 1 + t ^ 2 ≤ (1 + (t + 2 * D) ^ 2) * (1001 / 1000) * (1 - D ^ 2 / 2 - t * D) := by
    have b1 : (1 + t ^ 2) * (t * D) ≤ 13 / 4 * (t * D) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have b2 : (1 + t ^ 2) * (D ^ 2 / 2) ≤ 13 / 4 * (D ^ 2 / 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have b3 : 0 ≤ (4 * t * D + 4 * D ^ 2) * (D ^ 2 / 2 + t * D) := by positivity
    have b4 : (4 * t * D + 4 * D ^ 2) * (D ^ 2 / 2 + t * D) ≤ (4 * t * D + 4 * D ^ 2) * (1 / 100) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have b5 : 0 ≤ t * D := by positivity
    nlinarith [mul_nonneg b5 D0]
  calc |sin p| * (1 + Real.tan d ^ 2) ≤ D * (1 + t ^ 2) := a1
    _ ≤ D * ((1 + (t + 2 * D) ^ 2) * (1001 / 1000) * (1 - D ^ 2 / 2 - t * D)) := mul_le_mul_of_nonneg_left a3 D0
    _ = (1 + (t + 2 * D) ^ 2) * D * (1001 / 1000) * (1 - D ^ 2 / 2 - t * D) := by ring
    _ ≤ _ := a2

/-- info: 'CWFlow.Hairclip.P2W4.TaySup.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TaySup.bound
/-- info: 'CWFlow.Hairclip.P2W4.TayInt.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TayInt.bound
/-- info: 'CWFlow.Hairclip.P2W4.tan_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tan_diff

end CWFlow.Hairclip.P2W4
