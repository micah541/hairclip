import CWFlow.Hairclip.P2.Pair

/-!
# P2: reflection at the far tip and the position of the far tip (unit P2L1, KC9; `P2NEW/PROOF_v2.md` §4)

The flow and the base are given with derivatives on all of `ℝ` (`JetR`); both are reflection symmetric, `θ(2ℓ - x) = 2E - θ(x)`, with different
half lengths `ℓ`, `ℓ̃`.  So the difference `u = θ - θ̃` beyond `ℓ̃` is controlled by its values at the reflected point and by `|ℓ - ℓ̃|`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- A function with its derivatives up to order `n` on all of `ℝ`. -/
structure JetR (n : ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  der : ∀ j < n, ∀ x, HasDerivAt (f j) (f (j + 1) x) x
  top : Continuous (f n)

theorem JetR.jet {n : ℕ} {f : ℕ → ℝ → ℝ} (h : JetR n f) (X : ℝ) : Jet n X f := ⟨fun j hj x _ => h.der j hj x, h.top.continuousOn⟩

theorem JetR.cont {n : ℕ} {f : ℕ → ℝ → ℝ} (h : JetR n f) {j : ℕ} (hj : j ≤ n) : Continuous (f j) := by
  rcases hj.lt_or_eq with h1 | h1
  · exact continuous_iff_continuousAt.2 fun x => (h.der j h1 x).continuousAt
  · rw [h1]; exact h.top

theorem JetR.sub {n : ℕ} {f g : ℕ → ℝ → ℝ} (hf : JetR n f) (hg : JetR n g) : JetR n (fun j x => f j x - g j x) :=
  ⟨fun j hj x => (hf.der j hj x).sub (hg.der j hj x), hf.top.sub hg.top⟩

theorem JetR.mono {n m : ℕ} {f : ℕ → ℝ → ℝ} (h : JetR n f) (hm : m ≤ n) : JetR m f := ⟨fun j hj => h.der j (by omega), h.cont hm⟩

theorem JetR.shift {n : ℕ} {f : ℕ → ℝ → ℝ} (h : JetR (n + 1) f) : JetR n (fun j => f (j + 1)) := ⟨fun j hj => h.der (j + 1) (by omega), h.top⟩

section

variable {n : ℕ} {l lb E Eb : ℝ} {f g : ℕ → ℝ → ℝ}

/-- **KC9**, derivatives of the reflection identity. -/
theorem refl_der (h : JetR n f) (hr : ∀ x, f 0 (2 * l - x) = 2 * E - f 0 x) :
    ∀ m, m + 1 ≤ n → ∀ x, f (m + 1) (2 * l - x) = (-1) ^ m * f (m + 1) x := by
  have hc : ∀ j < n, ∀ x, HasDerivAt (fun y => f j (2 * l - y)) (-f (j + 1) (2 * l - x)) x := fun j hj x => by
    have := HasDerivAt.comp x (h.der j hj (2 * l - x)) ((hasDerivAt_id x).const_sub (2 * l))
    exact this.congr_deriv (by ring)
  intro m
  induction m with
  | zero =>
    intro hn x
    have h1 := hc 0 (by omega) x
    have h2 : HasDerivAt (fun y => f 0 (2 * l - y)) (-f 1 x) x := by
      have : (fun y => f 0 (2 * l - y)) = fun y => 2 * E - f 0 y := funext hr
      rw [this]; exact (h.der 0 (by omega) x).const_sub _
    have := h1.unique h2
    simp only [zero_add, pow_zero, one_mul] at *
    linarith
  | succ m ih =>
    intro hn x
    have h1 := hc (m + 1) (by omega) x
    have h2 : HasDerivAt (fun y => f (m + 1) (2 * l - y)) ((-1) ^ m * f (m + 1 + 1) x) x := by
      have : (fun y => f (m + 1) (2 * l - y)) = fun y => (-1) ^ m * f (m + 1) y := funext (ih (by omega))
      rw [this]; exact (h.der (m + 1) (by omega) x).const_mul _
    have := h1.unique h2
    rw [pow_succ]
    linarith

/-- The same on a closed interval `[2l - X, X]`, for the base. -/
theorem refl_der_on {X : ℝ} (hX : l < X) (hX2 : X ≤ 2 * l) (h : Jet n X g) (hr : ∀ x ∈ Icc (2 * l - X) X, g 0 (2 * l - x) = 2 * E - g 0 x) :
    ∀ m, m + 1 ≤ n → ∀ x ∈ Icc (2 * l - X) X, g (m + 1) (2 * l - x) = (-1) ^ m * g (m + 1) x := by
  have hU : UniqueDiffOn ℝ (Icc (2 * l - X) X) := uniqueDiffOn_Icc (by linarith)
  have hsub : ∀ x ∈ Icc (2 * l - X) X, x ∈ Icc 0 X := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hsub' : ∀ x ∈ Icc (2 * l - X) X, 2 * l - x ∈ Icc 0 X := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc : ∀ j < n, ∀ x ∈ Icc (2 * l - X) X, HasDerivAt (fun y => g j (2 * l - y)) (-g (j + 1) (2 * l - x)) x := fun j hj x hx => by
    have := HasDerivAt.comp x (h.der j hj (2 * l - x) (hsub' x hx)) ((hasDerivAt_id x).const_sub (2 * l))
    exact this.congr_deriv (by ring)
  intro m
  induction m with
  | zero =>
    intro hn x hx
    have h1 := (hc 0 (by omega) x hx).hasDerivWithinAt (s := Icc (2 * l - X) X)
    have h2 : HasDerivWithinAt (fun y => g 0 (2 * l - y)) (-g 1 x) (Icc (2 * l - X) X) x :=
      (((h.der 0 (by omega) x (hsub x hx)).const_sub _).hasDerivWithinAt).congr hr (hr x hx)
    have := (hU x hx).eq_deriv _ h1 h2
    simp only [zero_add, pow_zero, one_mul] at *
    linarith
  | succ m ih =>
    intro hn x hx
    have h1 := (hc (m + 1) (by omega) x hx).hasDerivWithinAt (s := Icc (2 * l - X) X)
    have h2 : HasDerivWithinAt (fun y => g (m + 1) (2 * l - y)) ((-1) ^ m * g (m + 1 + 1) x) (Icc (2 * l - X) X) x :=
      (((h.der (m + 1) (by omega) x (hsub x hx)).const_mul _).hasDerivWithinAt).congr (ih (by omega)) (ih (by omega) x hx)
    have := (hU x hx).eq_deriv _ h1 h2
    rw [pow_succ]
    linarith

/-- The increment of `f m` over a shift. -/
theorem shift_le (h : JetR n f) {m : ℕ} (hm : m < n) {y d K : ℝ} (hK : ∀ x, |x - y| ≤ |d| → |f (m + 1) x| ≤ K) :
    |f m (y + d) - f m y| ≤ K * |d| := by
  have := (convex_uIcc y (y + d)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f m) (f' := f (m + 1)) (C := K)
    (fun x _ => (h.der m hm x).hasDerivWithinAt) (fun x hx => hK x (by
      have := abs_sub_left_of_mem_uIcc hx
      simpa [abs_sub_comm] using this)) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- **Lemma 4.2**, `m ≥ 1`. -/
theorem zone_diff (hf : JetR n f) (rf : ∀ x, f 0 (2 * l - x) = 2 * E - f 0 x) {m : ℕ} (hm : m + 1 < n) (x : ℝ)
    (h2 : g (m + 1) (2 * lb - x) = (-1) ^ m * g (m + 1) x) {K : ℝ} (hK : ∀ y, |y - (2 * lb - x)| ≤ 2 * |l - lb| → |f (m + 2) y| ≤ K) :
    |f (m + 1) x - g (m + 1) x| ≤ |f (m + 1) (2 * lb - x) - g (m + 1) (2 * lb - x)| + 2 * K * |l - lb| := by
  have h1 := refl_der hf rf m (by omega) x
  have h3 := shift_le hf (m := m + 1) hm (y := 2 * lb - x) (d := 2 * (l - lb)) (K := K) (fun y hy => hK y (by rwa [abs_mul, abs_two] at hy))
  rw [show 2 * lb - x + 2 * (l - lb) = 2 * l - x by ring, abs_mul, abs_two] at h3
  have hs : |((-1 : ℝ)) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have e : |f (m + 1) x - g (m + 1) x| = |f (m + 1) (2 * l - x) - g (m + 1) (2 * lb - x)| := by
    rw [h1, h2, ← mul_sub, abs_mul, hs, one_mul]
  rw [e]
  have h4 := abs_add_le (f (m + 1) (2 * lb - x) - g (m + 1) (2 * lb - x)) (f (m + 1) (2 * l - x) - f (m + 1) (2 * lb - x))
  rw [show f (m + 1) (2 * lb - x) - g (m + 1) (2 * lb - x) + (f (m + 1) (2 * l - x) - f (m + 1) (2 * lb - x)) =
    f (m + 1) (2 * l - x) - g (m + 1) (2 * lb - x) by ring] at h4
  linarith

/-- **Lemma 4.2**, `m = 0`. -/
theorem zone_diff0 (hf : JetR n f) (rf : ∀ x, f 0 (2 * l - x) = 2 * E - f 0 x) (hn : 0 < n) (x : ℝ)
    (h2 : g 0 (2 * lb - x) = 2 * Eb - g 0 x) {K : ℝ} (hK : ∀ y, |y - (2 * lb - x)| ≤ 2 * |l - lb| → |f 1 y| ≤ K) :
    |f 0 x - g 0 x| ≤ |f 0 (2 * lb - x) - g 0 (2 * lb - x)| + 2 * K * |l - lb| + 2 * |E - Eb| := by
  have h3 := shift_le hf (m := 0) hn (y := 2 * lb - x) (d := 2 * (l - lb)) (K := K) (fun y hy => hK y (by rwa [abs_mul, abs_two] at hy))
  rw [show 2 * lb - x + 2 * (l - lb) = 2 * l - x by ring, abs_mul, abs_two] at h3
  have h1 := rf x
  have e : f 0 x - g 0 x = 2 * (E - Eb) + -((f 0 (2 * lb - x) - g 0 (2 * lb - x)) + (f 0 (2 * l - x) - f 0 (2 * lb - x))) := by
    rw [h1, h2]; ring
  rw [e]
  have h4 := abs_add_le (f 0 (2 * lb - x) - g 0 (2 * lb - x)) (f 0 (2 * l - x) - f 0 (2 * lb - x))
  have h5 := abs_add_le (2 * (E - Eb)) (-((f 0 (2 * lb - x) - g 0 (2 * lb - x)) + (f 0 (2 * l - x) - f 0 (2 * lb - x))))
  rw [abs_neg, abs_mul, abs_two] at h5
  linarith

/-- **Lemma 4.1**, the position of the far tip: `κ |ℓ - ℓ̃| ≤ |E - Ẽ| + |u(ℓ̃)|` if `|θ′| ≥ κ` between `ℓ̃` and `ℓ`. -/
theorem tip_pos (hf : JetR n f) (rf : ∀ x, f 0 (2 * l - x) = 2 * E - f 0 x) (h2 : g 0 lb = Eb)
    (hn : 0 < n) {κ : ℝ} (hκ : ∀ y, |y - lb| ≤ |l - lb| → κ ≤ |f 1 y|) : κ * |l - lb| ≤ |E - Eb| + |f 0 lb - g 0 lb| := by
  have h1 : f 0 l = E := by have := rf l; rw [show 2 * l - l = l by ring] at this; linarith
  have key : κ * |l - lb| ≤ |f 0 l - f 0 lb| := by
    rcases lt_trichotomy lb l with h | h | h
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) h (hf.cont (Nat.zero_le n)).continuousOn fun x _ => hf.der 0 hn x
      have hp : 0 < l - lb := sub_pos.2 h
      rw [eq_div_iff hp.ne'] at e
      rw [← e, abs_mul]
      refine mul_le_mul_of_nonneg_right (hκ ξ ?_) (abs_nonneg _)
      rw [abs_of_pos hp, abs_of_pos (sub_pos.2 hξ.1)]; linarith [hξ.2]
    · simp [h]
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) h (hf.cont (Nat.zero_le n)).continuousOn fun x _ => hf.der 0 hn x
      have hp : 0 < lb - l := sub_pos.2 h
      rw [eq_div_iff hp.ne'] at e
      rw [abs_sub_comm (f 0 l), ← e, abs_mul, abs_sub_comm l lb]
      refine mul_le_mul_of_nonneg_right (hκ ξ ?_) (abs_nonneg _)
      rw [abs_sub_comm l lb, abs_of_pos hp, abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
  have e : f 0 l - f 0 lb = (E - Eb) + -(f 0 lb - g 0 lb) := by rw [h1, h2]; ring
  rw [e] at key
  refine key.trans ((abs_add_le _ _).trans ?_)
  rw [abs_neg]

end

/-- **Lemma 4.3**, the value at `l`: `w(l) u(l)² ≤ (2/l) ∫ w u² + 2 ‖u‖_w ‖u′‖_w`, norms over `[0, l]`. -/
theorem end_value {l : ℝ} (hl : 0 < l) {w u u' : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 l)) (w0 : ∀ x ∈ Icc 0 l, 0 ≤ w x)
    (wl : ∀ x ∈ Icc (l / 2) l, w l ≤ w x) (hu : ∀ x ∈ Icc 0 l, HasDerivAt u (u' x) x) (hu' : ContinuousOn u' (Icc 0 l)) :
    w l * u l ^ 2 ≤ 2 / l * wl2 w 0 l u ^ 2 + 2 * (wl2 w 0 l u * wl2 w 0 l u') := by
  have uc : ContinuousOn u (Icc 0 l) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun x => w x * u x ^ 2) volume 0 l := ContinuousOn.intervalIntegrable_of_Icc hl.le (by fun_prop)
  have i2 : IntervalIntegrable (fun x => w x * u' x ^ 2) volume 0 l := ContinuousOn.intervalIntegrable_of_Icc hl.le (by fun_prop)
  have i3 : IntervalIntegrable (fun x => w x * |u x * u' x|) volume 0 l := ContinuousOn.intervalIntegrable_of_Icc hl.le (by fun_prop)
  have cs := integral_W_abs_mul_le_of_ii hl.le w0 i1 i2 i3
  set C := wl2 w 0 l u * wl2 w 0 l u'
  have h2 : 0 ≤ l / 2 := by linarith
  have h3 : l / 2 ≤ l := by linarith
  have hwl : 0 ≤ w l := w0 l ⟨hl.le, le_rfl⟩
  have key : ∀ x ∈ Icc (l / 2) l, w l * u l ^ 2 ≤ w x * u x ^ 2 + 2 * C := fun x hx => by
    have hx0 : 0 ≤ x := h2.trans hx.1
    have hs : Icc x l ⊆ Icc 0 l := Icc_subset_Icc_left hx0
    have j : IntervalIntegrable (fun y => 2 * (u y * u' y)) volume x l :=
      ContinuousOn.intervalIntegrable_of_Icc hx.2 ((by fun_prop : ContinuousOn (fun y => 2 * (u y * u' y)) (Icc 0 l)).mono hs)
    have ftc := integral_eq_sub_of_hasDerivAt (a := x) (b := l) (f := fun y => u y ^ 2) (f' := fun y => 2 * (u y * u' y))
      (fun y hy => by
        rw [uIcc_of_le hx.2] at hy
        exact ((hu y (hs hy)).pow 2).congr_deriv (by push_cast; ring)) j
    have b1 : w l * ∫ y in x..l, 2 * (u y * u' y) ≤ ∫ y in x..l, 2 * (w y * |u y * u' y|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.2 (j.const_mul _) ((ii_mono hx0 hx.2 le_rfl i3).const_mul 2) fun y hy => ?_
      have a1 := mul_le_mul_of_nonneg_left (le_abs_self (u y * u' y)) hwl
      have a2 := mul_le_mul_of_nonneg_right (wl y ⟨hx.1.trans hy.1, hy.2⟩) (abs_nonneg (u y * u' y))
      linarith
    have b2 : (∫ y in x..l, 2 * (w y * |u y * u' y|)) ≤ 2 * C := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ cs) zero_le_two
      refine intervalIntegral.integral_mono_interval hx0 hx.2 le_rfl ?_ i3
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
      exact mul_nonneg (w0 y (Ioc_subset_Icc_self hy)) (abs_nonneg _)
    rw [ftc] at b1
    have a3 := mul_le_mul_of_nonneg_right (wl x hx) (sq_nonneg (u x))
    linarith
  have m := intervalIntegral.integral_mono_on h3 (f := fun _ => w l * u l ^ 2) (g := fun x => w x * u x ^ 2 + 2 * C) intervalIntegrable_const
    ((ii_mono h2 h3 le_rfl i1).add intervalIntegrable_const) key
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (ii_mono h2 h3 le_rfl i1) intervalIntegrable_const,
    intervalIntegral.integral_const] at m
  simp only [smul_eq_mul] at m
  have b3 : (∫ x in l / 2..l, w x * u x ^ 2) ≤ wl2 w 0 l u ^ 2 := by
    rw [wl2_sq hl.le w0]
    refine intervalIntegral.integral_mono_interval h2 h3 le_rfl ?_ i1
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
    exact mul_nonneg (w0 y (Ioc_subset_Icc_self hy)) (sq_nonneg _)
  have h5 : l * (w l * u l ^ 2) ≤ 2 * wl2 w 0 l u ^ 2 + l * (2 * C) := by linarith
  have e : 2 / l * wl2 w 0 l u ^ 2 + 2 * C = (2 * wl2 w 0 l u ^ 2 + l * (2 * C)) / l := by field_simp
  rw [e, le_div_iff₀ hl]
  linarith

/-- info: 'CWFlow.Hairclip.P2.zone_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone_diff
/-- info: 'CWFlow.Hairclip.P2.tip_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_pos
/-- info: 'CWFlow.Hairclip.P2.end_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms end_value

end CWFlow.Hairclip.P2
