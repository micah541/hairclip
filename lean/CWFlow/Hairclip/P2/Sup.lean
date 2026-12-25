import CWFlow.Hairclip.P2.Time4

/-!
# P2: from the two energies to pointwise bounds of `u′, u″, u‴` (unit P2L1, KC9 / PROOF §7)

Chain `n_a² = ∫ w σᵃ ζ^{e_a} (u⁽ᵃ⁾)²`, `e = 2, 4, 6, 7, 8`: `n₀ = N₀`, `n₄ = N₄`.  (Integer exponents instead of `2 + 3a/2` of the text; the sequence
is concave, so the interpolation is still true because `ζ ≤ 1`.)  Pointwise: `w σ^{a+1/2} ζ^{e} |u⁽ᵃ⁾|² ≤ κ n_a² + 2 n_a n_{a+1}`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- A strict supersolution of the chain bounds the chain. -/
theorem chain_le {n0 n1 n2 n3 n4 A0 A1 A2 A3 A4 s1 s2 s3 : ℝ} (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3) (h4 : 0 ≤ n4)
    (a0 : 0 < A0) (a1 : 0 < A1) (a2 : 0 < A2) (a3 : 0 < A3) (a4 : 0 < A4) (t1 : 0 ≤ s1) (t2 : 0 ≤ s2) (t3 : 0 ≤ s3)
    (e1 : n1 ^ 2 ≤ n0 * n2 + s1 * n0 * n1) (e2 : n2 ^ 2 ≤ n1 * n3 + s2 * n1 * n2) (e3 : n3 ^ 2 ≤ n2 * n4 + s3 * n2 * n3)
    (S1 : A0 * A2 + s1 * A0 * A1 < A1 ^ 2) (S2 : A1 * A3 + s2 * A1 * A2 < A2 ^ 2) (S3 : A2 * A4 + s3 * A2 * A3 < A3 ^ 2)
    (i0 : n0 ≤ A0) (i4 : n4 ≤ A4) : n1 ≤ A1 ∧ n2 ≤ A2 ∧ n3 ≤ A3 := by
  set q := max (n1 / A1) (max (n2 / A2) (n3 / A3)) with hq
  have q1 : n1 ≤ q * A1 := (div_le_iff₀ a1).1 (le_max_left _ _)
  have q2 : n2 ≤ q * A2 := (div_le_iff₀ a2).1 ((le_max_left _ _).trans (le_max_right _ _))
  have q3 : n3 ≤ q * A3 := (div_le_iff₀ a3).1 ((le_max_right _ _).trans (le_max_right _ _))
  -- one step: `n = q A` is impossible for `q > 1`
  have step : 1 < q → ∀ {n m p A M P s : ℝ}, 0 ≤ m → 0 ≤ p → 0 < A → 0 < M → 0 < P → 0 ≤ s → n = q * A → m ≤ q * M → p ≤ q * P →
      n ^ 2 ≤ m * p + s * m * n → M * P + s * M * A < A ^ 2 → False := by
    intro hq1 n m p A M P s hm hp hA hM hP hs en hm' hp' h1 h2
    have q0 : 0 < q := by linarith
    have c1 : m * p ≤ (q * M) * (q * P) := mul_le_mul hm' hp' hp (by positivity)
    have c2 : s * m * (q * A) ≤ s * (q * M) * (q * A) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hs) (by positivity)
    have c3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < q ^ 2)
    rw [en] at h1
    linarith
  have key : q ≤ 1 := by
    by_contra hc
    have hc' : 1 < q := not_le.1 hc
    have w0 : n0 ≤ q * A0 := i0.trans (le_mul_of_one_le_left a0.le hc'.le)
    have w4 : n4 ≤ q * A4 := i4.trans (le_mul_of_one_le_left a4.le hc'.le)
    rcases max_choice (n1 / A1) (max (n2 / A2) (n3 / A3)) with e | e
    · exact step hc' h0 h2 a1 a0 a2 t1 (by rw [hq, e]; field_simp) w0 q2 e1 S1
    · rcases max_choice (n2 / A2) (n3 / A3) with f | f
      · exact step hc' h1 h3 a2 a1 a3 t2 (by rw [hq, e, f]; field_simp) q1 q3 e2 S2
      · exact step hc' h2 h4 a3 a2 a4 t3 (by rw [hq, e, f]; field_simp) q2 w4 e3 S3
  exact ⟨q1.trans (mul_le_of_le_one_left a1.le key), q2.trans (mul_le_of_le_one_left a2.le key), q3.trans (mul_le_of_le_one_left a3.le key)⟩

section
variable {X : ℝ}

/-- General interpolation: weights `P0, P, P2` with `P ≤ √(P0 P2)`, `|P′| ≤ s √(P0 P)`. -/
theorem interpG {s : ℝ} (hX : 0 ≤ X) {P0 P P2 P1 f0 f1 f2 : ℝ → ℝ} (c0 : ContinuousOn P0 (Icc 0 X)) (c2 : ContinuousOn P2 (Icc 0 X))
    (n0 : ∀ x ∈ Icc 0 X, 0 ≤ P0 x) (n : ∀ x ∈ Icc 0 X, 0 ≤ P x) (n2 : ∀ x ∈ Icc 0 X, 0 ≤ P2 x)
    (dP : ∀ x ∈ Icc 0 X, HasDerivAt P (P1 x) x) (cP1 : ContinuousOn P1 (Icc 0 X)) (h2 : ∀ x ∈ Icc 0 X, P x ^ 2 ≤ P0 x * P2 x)
    (h1 : ∀ x ∈ Icc 0 X, P1 x ^ 2 ≤ s ^ 2 * (P0 x * P x)) (s0 : 0 ≤ s) (d0 : ∀ x ∈ Icc 0 X, HasDerivAt f0 (f1 x) x)
    (d1 : ∀ x ∈ Icc 0 X, HasDerivAt f1 (f2 x) x) (cf : ContinuousOn f2 (Icc 0 X)) (hb : f0 0 * f1 0 = 0) (PX : P X = 0) :
    wl2 P 0 X f1 ^ 2 ≤ wl2 P0 0 X f0 * wl2 P2 0 X f2 + s * wl2 P0 0 X f0 * wl2 P 0 X f1 := by
  have cP : ContinuousOn P (Icc 0 X) := fun x hx => (dP x hx).continuousAt.continuousWithinAt
  have a0 : ContinuousOn f0 (Icc 0 X) := fun x hx => (d0 x hx).continuousAt.continuousWithinAt
  have a1 : ContinuousOn f1 (Icc 0 X) := fun x hx => (d1 x hx).continuousAt.continuousWithinAt
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc hX
  have key := flux_int hX (F := fun x => P x * (f0 x * f1 x)) (f := fun x => P1 x * (f0 x * f1 x) + P x * f1 x ^ 2 + P x * (f0 x * f2 x)) (by fun_prop)
    (fun x hx => (((dP x (Ioo_subset_Icc_self hx)).mul ((d0 x (Ioo_subset_Icc_self hx)).mul (d1 x (Ioo_subset_Icc_self hx)))).hasDerivWithinAt).congr_deriv
      (by simp only [Pi.mul_apply]; ring)) (by exact (by fun_prop : ContinuousOn _ _).integrableOn_Icc) (by simp only [PX, zero_mul, hb, mul_zero])
  -- Cauchy–Schwarz with two weights
  have cs : ∀ {Q R S g h : ℝ → ℝ}, ContinuousOn Q (Icc 0 X) → ContinuousOn R (Icc 0 X) → ContinuousOn S (Icc 0 X) → ContinuousOn g (Icc 0 X) →
      ContinuousOn h (Icc 0 X) → (∀ x ∈ Icc 0 X, 0 ≤ Q x) → (∀ x ∈ Icc 0 X, 0 ≤ R x) → (∀ x ∈ Icc 0 X, S x ^ 2 ≤ Q x * R x) →
      |∫ x in (0 : ℝ)..X, S x * (g x * h x)| ≤ wl2 Q 0 X g * wl2 R 0 X h := by
    intro Q R S g h hQ hR hS hg hh nQ nR hs
    have c := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => √(Q x) * g x) (g := fun x => √(R x) * h x) hX (fun _ _ => zero_le_one)
      (ii (by have := hQ.sqrt; fun_prop)) (ii (by have := hR.sqrt; fun_prop)) (ii (by have := hQ.sqrt; have := hR.sqrt; fun_prop))
    have e : ∀ {Q g : ℝ → ℝ}, (∀ x ∈ Icc 0 X, 0 ≤ Q x) → wl2 (fun _ => (1 : ℝ)) 0 X (fun x => √(Q x) * g x) = wl2 Q 0 X g := fun {Q g} nQ => by
      unfold wl2; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX] at hx
      show 1 * (√(Q x) * g x) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (nQ x hx), one_mul]
    rw [e nQ, e nR] at c
    refine (abs_integral_le_integral_abs hX).trans (le_trans ?_ c)
    refine intervalIntegral.integral_mono_on hX (ii (by fun_prop)) (ii (by have := hQ.sqrt; have := hR.sqrt; fun_prop)) fun x hx => ?_
    show |S x * (g x * h x)| ≤ 1 * |√(Q x) * g x * (√(R x) * h x)|
    have h3 : |S x| ≤ √(Q x) * √(R x) := by rw [← Real.sqrt_mul (nQ x hx)]; exact Real.abs_le_sqrt (hs x hx)
    rw [one_mul, show √(Q x) * g x * (√(R x) * h x) = (√(Q x) * √(R x)) * (g x * h x) by ring, abs_mul (S x), abs_mul (√(Q x) * √(R x)),
      abs_of_nonneg (by positivity : 0 ≤ √(Q x) * √(R x))]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have b1 := cs c0 c2 cP a0 cf n0 n2 h2
  have b2 : |∫ x in (0 : ℝ)..X, P1 x * (f0 x * f1 x)| ≤ s * (wl2 P0 0 X f0 * wl2 P 0 X f1) := by
    rcases s0.eq_or_lt with h | h
    · have z : ∀ x ∈ uIcc 0 X, P1 x * (f0 x * f1 x) = (fun _ => (0 : ℝ)) x := fun x hx => by
        rw [uIcc_of_le hX] at hx
        have := h1 x hx
        rw [← h] at this
        have : P1 x = 0 := by nlinarith [sq_nonneg (P1 x)]
        simp [this]
      rw [intervalIntegral.integral_congr z, ← h]; simp
    · have c := cs (S := fun x => P1 x / s) (g := f0) (h := f1) c0 cP (cP1.div_const s) a0 a1 n0 n fun x hx => by
        rw [div_pow, div_le_iff₀ (by positivity)]; linarith [h1 x hx]
      have e : (∫ x in (0 : ℝ)..X, P1 x * (f0 x * f1 x)) = s * ∫ x in (0 : ℝ)..X, P1 x / s * (f0 x * f1 x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by field_simp
      rw [e, abs_mul, abs_of_pos h]
      exact mul_le_mul_of_nonneg_left c s0
  rw [intervalIntegral.integral_add ((ii (by fun_prop)).add (ii (by fun_prop))) (ii (by fun_prop)), intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    ← wl2_sq hX n] at key
  have := (abs_le.1 b1).1
  have := (abs_le.1 b2).1
  linarith

/-- Pointwise bound from the right end, where the weight vanishes. -/
theorem supG {κ : ℝ} (hX : 0 ≤ X) {P0 P2 Q Q1 f0 f1 : ℝ → ℝ} (c0 : ContinuousOn P0 (Icc 0 X)) (c2 : ContinuousOn P2 (Icc 0 X))
    (n0 : ∀ x ∈ Icc 0 X, 0 ≤ P0 x) (n2 : ∀ x ∈ Icc 0 X, 0 ≤ P2 x) (nQ : ∀ x ∈ Icc 0 X, 0 ≤ Q x) (dQ : ∀ x ∈ Icc 0 X, HasDerivAt Q (Q1 x) x)
    (cQ1 : ContinuousOn Q1 (Icc 0 X)) (h1 : ∀ x ∈ Icc 0 X, -Q1 x ≤ κ * P0 x) (h2 : ∀ x ∈ Icc 0 X, Q x ^ 2 ≤ P0 x * P2 x)
    (d0 : ∀ x ∈ Icc 0 X, HasDerivAt f0 (f1 x) x) (cf : ContinuousOn f1 (Icc 0 X)) (QX : Q X = 0) (κ0 : 0 ≤ κ) {x : ℝ} (hx : x ∈ Icc 0 X) :
    Q x * f0 x ^ 2 ≤ κ * wl2 P0 0 X f0 ^ 2 + 2 * (wl2 P0 0 X f0 * wl2 P2 0 X f1) := by
  have cQ : ContinuousOn Q (Icc 0 X) := fun x hx => (dQ x hx).continuousAt.continuousWithinAt
  have a0 : ContinuousOn f0 (Icc 0 X) := fun x hx => (d0 x hx).continuousAt.continuousWithinAt
  have hs : Icc x X ⊆ Icc 0 X := Icc_subset_Icc_left hx.1
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc hX
  have ij : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume x X := fun h => (h.mono hs).intervalIntegrable_of_Icc hx.2
  have ftc := integral_eq_sub_of_hasDerivAt (a := x) (b := X) (f := fun y => Q y * f0 y ^ 2) (f' := fun y => Q1 y * f0 y ^ 2 + 2 * (Q y * (f0 y * f1 y)))
    (fun y hy => by
      rw [uIcc_of_le hx.2] at hy
      exact ((dQ y (hs hy)).mul ((d0 y (hs hy)).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)) (ij (by fun_prop))
  simp only [QX, zero_mul, zero_sub] at ftc
  have c := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => √(P0 x) * f0 x) (g := fun x => √(P2 x) * f1 x) hX (fun _ _ => zero_le_one)
      (ii (by have := c0.sqrt; fun_prop)) (ii (by have := c2.sqrt; fun_prop)) (ii (by have := c0.sqrt; have := c2.sqrt; fun_prop))
  have e : ∀ {Q g : ℝ → ℝ}, (∀ x ∈ Icc 0 X, 0 ≤ Q x) → wl2 (fun _ => (1 : ℝ)) 0 X (fun x => √(Q x) * g x) = wl2 Q 0 X g := fun {Q g} nQ => by
      unfold wl2; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX] at hx
      show 1 * (√(Q x) * g x) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (nQ x hx), one_mul]
  rw [e n0, e n2] at c
  set G : ℝ → ℝ := fun y => κ * (P0 y * f0 y ^ 2) + 2 * (1 * |√(P0 y) * f0 y * (√(P2 y) * f1 y)|) with hG
  have cG : ContinuousOn G (Icc 0 X) := by have := c0.sqrt; have := c2.sqrt; rw [hG]; fun_prop
  have m1 : (∫ y in x..X, -(Q1 y * f0 y ^ 2 + 2 * (Q y * (f0 y * f1 y)))) ≤ ∫ y in x..X, G y := by
    refine intervalIntegral.integral_mono_on hx.2 (ij (by fun_prop)) (ij cG) fun y hy => ?_
    have hy' := hs hy
    have a := mul_le_mul_of_nonneg_right (h1 y hy') (sq_nonneg (f0 y))
    have b : -(Q y * (f0 y * f1 y)) ≤ |√(P0 y) * f0 y * (√(P2 y) * f1 y)| := by
      have h3 : |Q y| ≤ √(P0 y) * √(P2 y) := by rw [← Real.sqrt_mul (n0 y hy')]; exact Real.abs_le_sqrt (h2 y hy')
      refine (neg_le_abs _).trans ?_
      rw [show √(P0 y) * f0 y * (√(P2 y) * f1 y) = (√(P0 y) * √(P2 y)) * (f0 y * f1 y) by ring, abs_mul, abs_mul (√(P0 y) * √(P2 y)),
        abs_of_nonneg (by positivity : 0 ≤ √(P0 y) * √(P2 y))]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    simp only [hG]
    linarith
  have m2 : (∫ y in x..X, G y) ≤ ∫ y in (0 : ℝ)..X, G y := by
    refine intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl ?_ (ii cG)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
    have := n0 y (Ioc_subset_Icc_self hy)
    show 0 ≤ G y
    simp only [hG]; positivity
  have m3 : (∫ y in (0 : ℝ)..X, G y) = κ * wl2 P0 0 X f0 ^ 2 + 2 * ∫ y in (0 : ℝ)..X, 1 * |√(P0 y) * f0 y * (√(P2 y) * f1 y)| := by
    rw [hG, intervalIntegral.integral_add (ii (by fun_prop)) (ii (by have := c0.sqrt; have := c2.sqrt; fun_prop)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← wl2_sq hX n0]
  rw [intervalIntegral.integral_neg, ftc, neg_neg] at m1
  linarith

end

/-! ### The weights of the chain -/

/-- `p_a = w σᵃ ζᵉ` and `Q_a = w σᵃ √σ ζᵉ`. -/
def pn (r : ℝ → ℝ) (l : ℝ) (a e : ℕ) (x : ℝ) : ℝ := wA r x * (sg x ^ a * cz l x ^ e)
def pn1 (r ph : ℝ → ℝ) (l : ℝ) (a e : ℕ) (x : ℝ) : ℝ :=
  wA r x * (sg x ^ a * cz l x ^ e) * ((ph x * sg x + (a + 1) * (x / 32)) * cz l x + (e + 1) * sg x * cz1 l x)
def Qn (r : ℝ → ℝ) (l : ℝ) (a e : ℕ) (x : ℝ) : ℝ := wA r x * (sg x ^ a * cz l x ^ e) * √(sg x)
def Qn1 (r ph : ℝ → ℝ) (l : ℝ) (a e : ℕ) (x : ℝ) : ℝ :=
  wA r x * (sg x ^ a * cz l x ^ e) * (((ph x * sg x + (a + 1 + 1 / 2) * (x / 32)) * cz l x + (e + 1) * sg x * cz1 l x) * √(sg x))

/-- Bounds of the logarithmic derivatives used in the chain and the pointwise bounds (weight and cut-off only). -/
structure WtN (s1 s2 s3 κ1 κ2 κ3 : ℝ) (ph : ℝ → ℝ) (l : ℝ) : Prop where
  s1 : ∀ x ∈ Icc 0 (19 / 10 * l), ((ph x * sg x + 1 * (x / 32)) * cz l x + 4 * sg x * cz1 l x) ^ 2 ≤ s1 ^ 2 * sg x
  s2 : ∀ x ∈ Icc 0 (19 / 10 * l), ((ph x * sg x + 2 * (x / 32)) * cz l x + 6 * sg x * cz1 l x) ^ 2 ≤ s2 ^ 2 * sg x
  s3 : ∀ x ∈ Icc 0 (19 / 10 * l), ((ph x * sg x + 3 * (x / 32)) * cz l x + 7 * sg x * cz1 l x) ^ 2 ≤ s3 ^ 2 * (sg x * cz l x)
  κ1 : ∀ x ∈ Icc 0 (19 / 10 * l), -((ph x * sg x + 3 / 2 * (x / 32)) * cz l x + 5 * sg x * cz1 l x) ≤ κ1 * √(sg x)
  κ2 : ∀ x ∈ Icc 0 (19 / 10 * l), -((ph x * sg x + 5 / 2 * (x / 32)) * cz l x + 7 * sg x * cz1 l x) ≤ κ2 * √(sg x)
  κ3 : ∀ x ∈ Icc 0 (19 / 10 * l), -((ph x * sg x + 7 / 2 * (x / 32)) * cz l x + 8 * sg x * cz1 l x) ≤ κ3 * √(sg x)

section
variable {r ph ph1 : ℝ → ℝ} {l X : ℝ}

theorem pn_der (hw : LogWgt X r ph ph1) (a e : ℕ) {x : ℝ} (hx : x ∈ Icc 0 X) : HasDerivAt (pn r l (a + 1) (e + 1)) (pn1 r ph l a e x) x := by
  refine ((hw.wgt.der1 x hx).mul (((sg_der x).pow (a + 1)).mul ((cz_der l x).pow (e + 1)))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, pn1, wA, wA1, Nat.add_sub_cancel]; push_cast; ring

theorem Qn_der (hw : LogWgt X r ph ph1) (a e : ℕ) {x : ℝ} (hx : x ∈ Icc 0 X) : HasDerivAt (Qn r l (a + 1) (e + 1)) (Qn1 r ph l a e x) x := by
  have s0 : 0 < √(sg x) := Real.sqrt_pos.2 (sg_pos x)
  refine ((pn_der (l := l) hw a e hx).mul ((sg_der x).sqrt (sg_pos x).ne')).congr_deriv ?_
  have e1 : x / 32 / (2 * √(sg x)) * sg x = 1 / 2 * (x / 32) * √(sg x) := by
    field_simp; rw [sq_sg]
  have e2 : pn r l (a + 1) (e + 1) x * (x / 32 / (2 * √(sg x))) = wA r x * (sg x ^ a * cz l x ^ (e + 1)) * (x / 32 / (2 * √(sg x)) * sg x) := by
    unfold pn; ring
  rw [e2, e1]
  unfold pn1 Qn1; ring

/-- The norms between levels 0 and 4 (weight `w σ^a ζ^e`, `ζ = 1` on `[0, 1.02 ℓ]`). -/
def Mid (r : ℝ → ℝ) (l : ℝ) (u : ℕ → ℝ → ℝ) (A1 A2 A3 : ℝ) : Prop :=
  wl2 (pn r l 1 4) 0 (19 / 10 * l) (u 1) ≤ A1 ∧ wl2 (pn r l 2 6) 0 (19 / 10 * l) (u 2) ≤ A2 ∧ wl2 (pn r l 3 7) 0 (19 / 10 * l) (u 3) ≤ A3

/-- **The pointwise bounds.** `n₀ ≤ A₀`, `N₄ ≤ A₄` and the strict supersolution `A` give `w σ^{a+1/2} ζ^{e}(u⁽ᵃ⁾)² ≤ κ_a A_a² + 2A_aA_{a+1}`,
`(a, e) = (1, 5), (2, 7), (3, 8)`. -/
theorem sup_bounds (hW : WgtOK r ph ph1) (hl : 0 < l) {s1 s2 s3 κ1 κ2 κ3 : ℝ} (h : WtN s1 s2 s3 κ1 κ2 κ3 ph l) (t1 : 0 ≤ s1) (t2 : 0 ≤ s2)
    (t3 : 0 ≤ s3) (k1 : 0 ≤ κ1) (k2 : 0 ≤ κ2) (k3 : 0 ≤ κ3) {u : ℕ → ℝ → ℝ} (hu : Jet 4 (19 / 10 * l) u) (u00 : u 0 0 = 0) (u20 : u 2 0 = 0)
    {A0 A1 A2 A3 A4 : ℝ} (a0 : 0 < A0) (a1 : 0 < A1) (a2 : 0 < A2) (a3 : 0 < A3) (a4 : 0 < A4)
    (S1 : A0 * A2 + s1 * A0 * A1 < A1 ^ 2) (S2 : A1 * A3 + s2 * A1 * A2 < A2 ^ 2) (S3 : A2 * A4 + s3 * A2 * A3 < A3 ^ 2)
    (i0 : EN r 0 l u ≤ A0 ^ 2) (i4 : E4 r l u ≤ A4 ^ 2) {x : ℝ} (hx : x ∈ Icc 0 (19 / 10 * l)) :
    Qn r l 1 5 x * u 1 x ^ 2 ≤ κ1 * A1 ^ 2 + 2 * (A1 * A2) ∧ Qn r l 2 7 x * u 2 x ^ 2 ≤ κ2 * A2 ^ 2 + 2 * (A2 * A3) ∧
      Qn r l 3 8 x * u 3 x ^ 2 ≤ κ3 * A3 ^ 2 + 2 * (A3 * A4) ∧ Mid r l u A1 A2 A3 := by
  set X := 19 / 10 * l with hXd
  have X0 : 0 ≤ X := by rw [hXd]; positivity
  have hw := hW.log X
  have wc := hw.wgt.cont
  have pc := hw.cont
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have z1c : Continuous (cz1 l) := continuous_iff_continuousAt.2 fun x => (cz1_der l x).continuousAt
  have sc := sg_cont
  have zX : cz l X = 0 := cz_zero hl le_rfl
  have W : ∀ x, 0 ≤ wA r x := fun x => sq_nonneg _
  have S : ∀ x, 0 ≤ sg x := fun x => (sg_pos x).le
  have Z := cz_nonneg l
  have Z1 := cz_le_one l
  have cp : ∀ a e, ContinuousOn (pn r l a e) (Icc 0 X) := fun a e => by unfold pn; fun_prop
  have cp1 : ∀ a e, ContinuousOn (pn1 r ph l a e) (Icc 0 X) := fun a e => by unfold pn1; fun_prop
  have cq1 : ∀ a e, ContinuousOn (Qn1 r ph l a e) (Icc 0 X) := fun a e => by unfold Qn1; fun_prop
  have np : ∀ a e, ∀ x ∈ Icc 0 X, 0 ≤ pn r l a e x := fun a e x _ => mul_nonneg (W x) (mul_nonneg (pow_nonneg (S x) _) (pow_nonneg (Z x) _))
  have nq : ∀ a e, ∀ x ∈ Icc 0 X, 0 ≤ Qn r l a e x := fun a e x hx => mul_nonneg (np a e x hx) (Real.sqrt_nonneg _)
  have dd : ∀ j < 4, ∀ x ∈ Icc 0 X, HasDerivAt (u j) (u (j + 1) x) x := hu.der
  have cu : ∀ j ≤ 4, ContinuousOn (u j) (Icc 0 X) := fun j hj => hu.cont hj
  have zp : ∀ x, ∀ {m n : ℕ}, n ≤ m → cz l x ^ m ≤ cz l x ^ n := fun x m n h => pow_le_pow_of_le_one (Z x) (Z1 x) h
  -- products of weights
  have cc : ∀ x, ∀ a e e0 e2 : ℕ, e0 + e2 ≤ 2 * (e + 1) → pn r l (a + 1) (e + 1) x ^ 2 ≤ pn r l a e0 x * pn r l (a + 2) e2 x := fun x a e e0 e2 he => by
    have := mul_le_mul_of_nonneg_left (zp x he) (by have := W x; have := S x; positivity : 0 ≤ wA r x ^ 2 * sg x ^ (2 * a + 2))
    have e1 : pn r l (a + 1) (e + 1) x ^ 2 = wA r x ^ 2 * sg x ^ (2 * a + 2) * cz l x ^ (2 * (e + 1)) := by unfold pn; ring
    have e2' : pn r l a e0 x * pn r l (a + 2) e2 x = wA r x ^ 2 * sg x ^ (2 * a + 2) * cz l x ^ (e0 + e2) := by unfold pn; ring
    rw [e1, e2']; exact this
  have I1 := interpG (P0 := pn r l 0 2) (P := pn r l 1 4) (P2 := pn r l 2 6) (P1 := pn1 r ph l 0 3) (s := s1) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (np _ _)
    (fun x hx => pn_der hw 0 3 hx) (cp1 _ _) (fun x _ => cc x 0 3 2 6 (by norm_num)) (fun x hx => by
      have a := mul_le_mul_of_nonneg_left (h.s1 x hx) (sq_nonneg (wA r x * cz l x ^ 3))
      have e1 : pn1 r ph l 0 3 x ^ 2 = (wA r x * cz l x ^ 3) ^ 2 * ((ph x * sg x + 1 * (x / 32)) * cz l x + 4 * sg x * cz1 l x) ^ 2 := by
        unfold pn1; push_cast; ring
      rw [e1]; refine a.trans (le_of_eq ?_); unfold pn; ring) t1 (dd 0 (by norm_num)) (dd 1 (by norm_num)) (cu 2 (by norm_num)) (by rw [u00, zero_mul]) (by simp [pn, zX])
  have I2 := interpG (P0 := pn r l 1 4) (P := pn r l 2 6) (P2 := pn r l 3 7) (P1 := pn1 r ph l 1 5) (s := s2) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (np _ _)
    (fun x hx => pn_der hw 1 5 hx) (cp1 _ _) (fun x _ => cc x 1 5 4 7 (by norm_num)) (fun x hx => by
      have a := mul_le_mul_of_nonneg_left (h.s2 x hx) (sq_nonneg (wA r x * sg x * cz l x ^ 5))
      have e1 : pn1 r ph l 1 5 x ^ 2 = (wA r x * sg x * cz l x ^ 5) ^ 2 * ((ph x * sg x + 2 * (x / 32)) * cz l x + 6 * sg x * cz1 l x) ^ 2 := by
        unfold pn1; push_cast; ring
      rw [e1]; refine a.trans (le_of_eq ?_); unfold pn; ring) t2 (dd 1 (by norm_num)) (dd 2 (by norm_num)) (cu 3 (by norm_num)) (by rw [u20, mul_zero]) (by simp [pn, zX])
  have I3 := interpG (P0 := pn r l 2 6) (P := pn r l 3 7) (P2 := pn r l 4 8) (P1 := pn1 r ph l 2 6) (s := s3) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (np _ _)
    (fun x hx => pn_der hw 2 6 hx) (cp1 _ _) (fun x _ => cc x 2 6 6 8 (by norm_num)) (fun x hx => by
      have a := mul_le_mul_of_nonneg_left (h.s3 x hx) (sq_nonneg (wA r x * sg x ^ 2 * cz l x ^ 6))
      have e1 : pn1 r ph l 2 6 x ^ 2 = (wA r x * sg x ^ 2 * cz l x ^ 6) ^ 2 * ((ph x * sg x + 3 * (x / 32)) * cz l x + 7 * sg x * cz1 l x) ^ 2 := by
        unfold pn1; push_cast; ring
      rw [e1]; refine a.trans (le_of_eq ?_); unfold pn; ring) t3 (dd 2 (by norm_num)) (dd 3 (by norm_num)) (cu 4 le_rfl) (by rw [u20, zero_mul]) (by simp [pn, zX])
  -- the ends of the chain
  have E0 : wl2 (pn r l 0 2) 0 X (u 0) ≤ A0 := by
    refine wl2_le_of_sq_le a0.le (le_trans (le_of_eq ?_) i0)
    unfold EN
    rw [wl2_sq X0 (fun x _ => W x)]
    exact intervalIntegral.integral_congr fun x _ => by simp only [pn, vOf, zjet]; ring
  have E4' : wl2 (pn r l 4 8) 0 X (u 4) ≤ A4 := wl2_le_of_sq_le a4.le i4
  obtain ⟨c1, c2, c3⟩ := chain_le (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) a0 a1 a2 a3 a4 t1 t2 t3
    I1 I2 I3 S1 S2 S3 E0 E4'
  have q2 : ∀ x, ∀ a e e0 e2 : ℕ, e0 + e2 ≤ 2 * e → Qn r l a e x ^ 2 ≤ pn r l a e0 x * pn r l (a + 1) e2 x := fun x a e e0 e2 he => by
    have := mul_le_mul_of_nonneg_left (zp x he) (by have := W x; have := S x; positivity : 0 ≤ wA r x ^ 2 * sg x ^ (2 * a + 1))
    have e1 : Qn r l a e x ^ 2 = wA r x ^ 2 * sg x ^ (2 * a + 1) * cz l x ^ (2 * e) := by unfold Qn; rw [mul_pow, sq_sg]; ring
    have e2' : pn r l a e0 x * pn r l (a + 1) e2 x = wA r x ^ 2 * sg x ^ (2 * a + 1) * cz l x ^ (e0 + e2) := by unfold pn; ring
    rw [e1, e2']; exact this
  have qk : ∀ x, ∀ a e : ℕ, ∀ {κ T : ℝ}, -T ≤ κ * √(sg x) → 
      -(wA r x * (sg x ^ a * cz l x ^ e) * (T * √(sg x))) ≤ κ * pn r l (a + 1) e x := fun x a e κ T h => by
    have p : 0 ≤ wA r x * (sg x ^ a * cz l x ^ e) * √(sg x) := by have := W x; have := S x; have := Z x; positivity
    have aa := mul_le_mul_of_nonneg_left h p
    have e1 : wA r x * (sg x ^ a * cz l x ^ e) * √(sg x) * (κ * √(sg x)) = κ * pn r l (a + 1) e x := by
      have := sq_sg x
      calc _ = κ * (wA r x * (sg x ^ a * cz l x ^ e) * √(sg x) ^ 2) := by ring
        _ = _ := by rw [this]; unfold pn; ring
    rw [e1] at aa
    linarith
  have fin : ∀ {κ n m A B : ℝ}, 0 ≤ κ → 0 ≤ n → 0 ≤ m → 0 ≤ A → n ≤ A → m ≤ B → κ * n ^ 2 + 2 * (n * m) ≤ κ * A ^ 2 + 2 * (A * B) :=
    fun hκ hn hm hA h1 h2 => add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h1 2) hκ)
      (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hm hA) (by norm_num))
  refine ⟨?_, ?_, ?_, c1, c2, c3⟩
  · refine (supG (P0 := pn r l 1 4) (P2 := pn r l 2 6) (Q := Qn r l 1 5) (Q1 := Qn1 r ph l 0 4) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (nq _ _)
      (fun x hx => Qn_der hw 0 4 hx) (cq1 _ _) (fun x hx => ?_) (fun x _ => q2 x 1 5 4 6 (by norm_num)) (dd 1 (by norm_num)) (cu 2 (by norm_num))
      (by simp [Qn, zX]) k1 hx).trans (fin k1 (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) a1.le c1 c2)
    exact qk x 0 4 (T := (ph x * sg x + (((0 : ℕ) : ℝ) + 1 + 1 / 2) * (x / 32)) * cz l x + (((4 : ℕ) : ℝ) + 1) * sg x * cz1 l x)
      (by have := h.κ1 x hx; push_cast; linarith)
  · refine (supG (P0 := pn r l 2 6) (P2 := pn r l 3 7) (Q := Qn r l 2 7) (Q1 := Qn1 r ph l 1 6) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (nq _ _)
      (fun x hx => Qn_der hw 1 6 hx) (cq1 _ _) (fun x hx => ?_) (fun x _ => q2 x 2 7 6 7 (by norm_num)) (dd 2 (by norm_num)) (cu 3 (by norm_num))
      (by simp [Qn, zX]) k2 hx).trans (fin k2 (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) a2.le c2 c3)
    exact qk x 1 6 (T := (ph x * sg x + (((1 : ℕ) : ℝ) + 1 + 1 / 2) * (x / 32)) * cz l x + (((6 : ℕ) : ℝ) + 1) * sg x * cz1 l x)
      (by have := h.κ2 x hx; push_cast; linarith)
  · refine (supG (P0 := pn r l 3 7) (P2 := pn r l 4 8) (Q := Qn r l 3 8) (Q1 := Qn1 r ph l 2 7) X0 (cp _ _) (cp _ _) (np _ _) (np _ _) (nq _ _)
      (fun x hx => Qn_der hw 2 7 hx) (cq1 _ _) (fun x hx => ?_) (fun x _ => q2 x 3 8 7 8 (by norm_num)) (dd 3 (by norm_num)) (cu 4 le_rfl)
      (by simp [Qn, zX]) k3 hx).trans (fin k3 (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) a3.le c3 E4')
    exact qk x 2 7 (T := (ph x * sg x + (((2 : ℕ) : ℝ) + 1 + 1 / 2) * (x / 32)) * cz l x + (((7 : ℕ) : ℝ) + 1) * sg x * cz1 l x)
      (by have := h.κ3 x hx; push_cast; linarith)

end

/-- info: 'CWFlow.Hairclip.P2.sup_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_bounds

end CWFlow.Hairclip.P2
