import CWFlow.Hairclip.P2.Pair
import CWFlow.Hairclip.P2.Ratio

/-!
# P2, level 4: the energy identity and its bound by weighted norms (unit P2L1, KC7)

`v = u⁗`, `ω = w t⁸` with `t = √σ ζ`; `V = u_τ`, `V″ = -v″ + A u‴ + 2A₁u″ + A₂u′ + R` with `A = ∫₀ˣθ″² - c x`, `A₁ = A′`, `A₂ = A″`.
`v″` exists as a right derivative only and is bounded and measurable (`BM`).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- Bounded and measurable on `[0, X]`. -/
structure BM (X : ℝ) (f : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict (Icc 0 X))
  bdd : ∃ M, ∀ x ∈ Icc 0 X, |f x| ≤ M

namespace BM
variable {X : ℝ} {f g : ℝ → ℝ}
theorem of_cont (h : ContinuousOn f (Icc 0 X)) : BM X f := by
  refine ⟨h.aestronglyMeasurable measurableSet_Icc, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
theorem mul (hf : BM X f) (hg : BM X g) : BM X (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, M * N, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM x hx) (hN x hx) (abs_nonneg _) ((abs_nonneg _).trans (hM x hx))
theorem add (hf : BM X f) (hg : BM X g) : BM X (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, M + N, fun x hx => (abs_add_le _ _).trans (add_le_add (hM x hx) (hN x hx))⟩
theorem neg (hf : BM X f) : BM X (fun x => -f x) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨hf.meas.neg, M, fun x hx => by rw [abs_neg]; exact hM x hx⟩
theorem sub (hf : BM X f) (hg : BM X g) : BM X (fun x => f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg
theorem const (c : ℝ) : BM X fun _ => c := of_cont continuousOn_const
theorem abs (hf : BM X f) : BM X (fun x => |f x|) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨by simpa [Real.norm_eq_abs] using hf.meas.norm, M, fun x hx => by rw [abs_abs]; exact hM x hx⟩
theorem sq (hf : BM X f) : BM X (fun x => f x ^ 2) := by simpa [pow_two] using hf.mul hf
theorem int (hf : BM X f) : IntegrableOn f (Icc 0 X) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact Integrable.of_bound hf.meas M
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx))
theorem ii (hf : BM X f) (hX : 0 ≤ X) : IntervalIntegrable f volume 0 X := ii_of hX hf.int
end BM

section
variable {X : ℝ} {w f g h : ℝ → ℝ}

theorem cs4 (hX : 0 ≤ X) (wc : ContinuousOn w (Icc 0 X)) (wn : ∀ x ∈ Icc 0 X, 0 ≤ w x) (hf : BM X f) (hg : BM X g) :
    ∫ x in (0 : ℝ)..X, w x * |f x * g x| ≤ wl2 w 0 X f * wl2 w 0 X g :=
  have wb := BM.of_cont wc
  integral_W_abs_mul_le_of_ii hX wn ((wb.mul hf.sq).ii hX) ((wb.mul hg.sq).ii hX) ((wb.mul (hf.mul hg).abs).ii hX)

/-- Minkowski with a constant: `|f| ≤ a |g| + |h|`. -/
theorem mink (hX : 0 ≤ X) (wc : ContinuousOn w (Icc 0 X)) (wn : ∀ x ∈ Icc 0 X, 0 ≤ w x) (hf : BM X f) (hg : BM X g) (hh : BM X h) {a : ℝ}
    (a0 : 0 ≤ a) (H : ∀ x ∈ Icc 0 X, |f x| ≤ a * |g x| + |h x|) : wl2 w 0 X f ≤ a * wl2 w 0 X g + wl2 w 0 X h := by
  have wb := BM.of_cont wc
  have n1 := wl2_nonneg w 0 X g
  have n2 := wl2_nonneg w 0 X h
  refine wl2_le_of_sq_le (by positivity) ?_
  have c := cs4 hX wc wn hg hh
  have i1 := (wb.mul hg.sq).ii hX
  have i2 := (wb.mul (hg.mul hh).abs).ii hX
  have i3 := (wb.mul hh.sq).ii hX
  have m := intervalIntegral.integral_mono_on hX ((wb.mul hf.sq).ii hX) (((i1.const_mul (a ^ 2)).add (i2.const_mul (2 * a))).add i3) fun x hx => by
    show w x * f x ^ 2 ≤ a ^ 2 * (w x * g x ^ 2) + 2 * a * (w x * |g x * h x|) + w x * h x ^ 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (H x hx) 2
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (wn x hx)
    refine h2.trans (le_of_eq ?_)
    rw [abs_mul, ← sq_abs (g x), ← sq_abs (h x)]; ring
  rw [intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) i3, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← wl2_sq hX wn g, ← wl2_sq hX wn h] at m
  have c' := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2 * a)
  linarith
end

/-- The integrand of the level-4 identity. -/
def I4 (ω ω1 ω2 A A1 A2 R v2 : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  -ω x * v2 x ^ 2 + ω2 x * u 5 x ^ 2 - ω2 x * u 4 x * v2 x
    + (ω2 x * u 4 x + 2 * ω1 x * u 5 x + ω x * v2 x) * (A2 x * u 1 x + R x) - 2 * (ω1 x * u 4 x + ω x * u 5 x) * (A2 x * u 2 x)
    + 3 * ω x * A2 x * u 4 x * u 3 x + (7 / 2 * ω x * A1 x - 1 / 2 * ω1 x * A x) * u 4 x ^ 2

/-- **Level 4, the identity.** -/
theorem id4 {X : ℝ} (hX : 0 ≤ X) {ω ω1 ω2 A A1 A2 R v2 : ℝ → ℝ} {u V : ℕ → ℝ → ℝ} (hu : Jet 5 X u) (hV : Jet 4 X V)
    (hv2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt (u 5) (v2 x) (Ioi x) x) (bv : BM X v2) (bR : BM X R)
    (dω : ∀ x ∈ Icc 0 X, HasDerivAt ω (ω1 x) x) (cω1 : ContinuousOn ω1 (Icc 0 X)) (dω1 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt ω1 (ω2 x) (Ioi x) x)
    (bω2 : BM X ω2)
    (cA : ContinuousOn A (Icc 0 X)) (cA1 : ContinuousOn A1 (Icc 0 X)) (cA2 : ContinuousOn A2 (Icc 0 X))
    (dA : ∀ x ∈ Ioo 0 X, HasDerivAt A (A1 x) x) (dA1 : ∀ x ∈ Ioo 0 X, HasDerivAt A1 (A2 x) x)
    (hE : ∀ x ∈ Ioo 0 X, V 2 x = -v2 x + A x * u 3 x + 2 * A1 x * u 2 x + A2 x * u 1 x + R x)
    (u20 : u 2 0 = 0) (u40 : u 4 0 = 0) (V20 : V 2 0 = 0) (ω10 : ω1 0 = 0) (A0 : A 0 = 0) (ωX : ω X = 0) (ω1X : ω1 X = 0) :
    IntervalIntegrable (I4 ω ω1 ω2 A A1 A2 R v2 u) volume 0 X ∧
      ∫ x in (0 : ℝ)..X, ω x * u 4 x * V 4 x = ∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 R v2 u x := by
  have cω : ContinuousOn ω (Icc 0 X) := fun x hx => (dω x hx).continuousAt.continuousWithinAt
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) (by norm_num)
  have u3 := hu.cont (j := 3) (by norm_num)
  have u4 := hu.cont (j := 4) (by norm_num)
  have u5 := hu.cont (j := 5) le_rfl
  have V2 := hV.cont (j := 2) (by norm_num)
  have V3 := hV.cont (j := 3) (by norm_num)
  have V4 := hV.cont (j := 4) le_rfl
  have c : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → BM X f := fun h => BM.of_cont h
  have b1 : BM X (fun x => -ω x * v2 x ^ 2) := (c cω.neg).mul bv.sq
  have b2 : BM X (fun x => ω2 x * u 5 x ^ 2) := bω2.mul (c (u5.pow 2))
  have b3 : BM X (fun x => ω2 x * u 4 x * v2 x) := (bω2.mul (c u4)).mul bv
  have b4 : BM X (fun x => (ω2 x * u 4 x + 2 * ω1 x * u 5 x + ω x * v2 x) * (A2 x * u 1 x + R x)) :=
    (((bω2.mul (c u4)).add (c (by fun_prop : ContinuousOn (fun x => 2 * ω1 x * u 5 x) (Icc 0 X)))).add ((c cω).mul bv)).mul ((c (cA2.mul u1)).add bR)
  have b5 : BM X (fun x => 2 * (ω1 x * u 4 x + ω x * u 5 x) * (A2 x * u 2 x)) := c (by fun_prop)
  have b6 : BM X (fun x => 3 * ω x * A2 x * u 4 x * u 3 x) := c (by fun_prop)
  have b7 : BM X (fun x => (7 / 2 * ω x * A1 x - 1 / 2 * ω1 x * A x) * u 4 x ^ 2) := c (by fun_prop)
  have bI : BM X (I4 ω ω1 ω2 A A1 A2 R v2 u) := ((((((b1.add b2).sub b3).add b4).sub b5).add b6).add b7)
  have bL : BM X (fun x => ω x * u 4 x * V 4 x) := c (by fun_prop)
  refine ⟨bI.ii hX, ?_⟩
  have key := flux_int hX
    (F := fun x => ω x * u 4 x * V 3 x - (ω1 x * u 4 x + ω x * u 5 x) * V 2 x - ω1 x * u 5 x ^ 2
      + (ω1 x * u 4 x + ω x * u 5 x) * (A x * u 3 x + 2 * (A1 x * u 2 x)) - ω x * u 4 x * (3 * (A1 x * u 3 x) + A x * u 4 x)
      + 1 / 2 * (ω x * A x * u 4 x ^ 2))
    (f := fun x => ω x * u 4 x * V 4 x - I4 ω ω1 ω2 A A1 A2 R v2 u x) (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have w0 := (dω x hx').hasDerivWithinAt (s := Ioi x)
      have w1 := dω1 x hx
      have a0 := (dA x hx).hasDerivWithinAt (s := Ioi x)
      have a1 := (dA1 x hx).hasDerivWithinAt (s := Ioi x)
      have d2 := (hu.der 2 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have d3 := (hu.der 3 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have d4 := (hu.der 4 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have d5 := hv2 x hx
      have e2 := (hV.der 2 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have e3 := (hV.der 3 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have p := (w1.mul d4).add (w0.mul d5)
      refine ((((((w0.mul d4).mul e3).sub (p.mul e2)).sub (w1.mul (d5.pow 2))).add (p.mul ((a0.mul d3).add ((a1.mul d2).const_mul 2)))).sub
        ((w0.mul d4).mul (((a1.mul d3).const_mul 3).add (a0.mul d4)))).add (((w0.mul a0).mul (d4.pow 2)).const_mul (1 / 2)) |>.congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.reduceAdd, I4]
      push_cast
      linear_combination (-(ω2 x * u 4 x + ω1 x * u 5 x + (ω1 x * u 5 x + ω x * v2 x))) * hE x hx)
    (bL.sub bI).int (by simp [u20, u40, V20, ω10, A0, ωX, ω1X])
  rw [intervalIntegral.integral_sub (bL.ii hX) (bI.ii hX)] at key
  linarith

/-- Weights of level 4: `ω = w t⁸` and the bounds of its derivatives. -/
structure W4 (X : ℝ) (w t ω ω1 ω2 : ℝ → ℝ) (p1 p2 : ℝ) : Prop where
  wc : ContinuousOn w (Icc 0 X)
  wn : ∀ x ∈ Icc 0 X, 0 ≤ w x
  tc : ContinuousOn t (Icc 0 X)
  tn : ∀ x ∈ Icc 0 X, 0 ≤ t x
  eω : ∀ x ∈ Icc 0 X, ω x = w x * t x ^ 8
  b1 : ∀ x ∈ Icc 0 X, |ω1 x| ≤ p1 * (w x * t x ^ 7)
  b2 : ∀ x ∈ Icc 0 X, |ω2 x| ≤ p2 * (w x * t x ^ 6)
  p1n : 0 ≤ p1
  p2n : 0 ≤ p2

/-- The norms `M_a = ‖t^{a-2} u⁽ᵃ⁾‖_w`, `a = 2, …, 5`. -/
def Ma (X : ℝ) (w t : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (m : ℕ) : ℝ := wl2 w 0 X (fun x => t x ^ m * u (m + 2) x)

/-- **Level 4, the bound by norms**, for the integrand of `id4` and the moving cut-off `ωτ`. -/
theorem bound4 {X p1 p2 a2 m4 n4 h : ℝ} (hX : 0 ≤ X) {w t ω ω1 ω2 ωτ A A1 A2 R v2 : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hW : W4 X w t ω ω1 ω2 p1 p2)
    (hu : Jet 5 X u) (bv : BM X v2) (bR : BM X R) (cA2 : ContinuousOn A2 (Icc 0 X)) (cτ : ContinuousOn ωτ (Icc 0 X))
    (hI : IntervalIntegrable (I4 ω ω1 ω2 A A1 A2 R v2 u) volume 0 X) (a20 : 0 ≤ a2) (ha2 : ∀ x ∈ Icc 0 X, t x ^ 5 * |A2 x| ≤ a2)
    (hd : ∀ x ∈ Icc 0 X, 7 / 2 * ω x * A1 x - 1 / 2 * ω1 x * A x + 1 / 2 * ωτ x ≤ w x * (-m4 * t x ^ 8 + n4 * t x ^ 4))
    (hh : wl2 w 0 X (fun x => t x ^ 4 * (A2 x * u 1 x + R x)) ≤ h) :
    (∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 R v2 u x) + 1 / 2 * (∫ x in (0 : ℝ)..X, ωτ x * u 4 x ^ 2) ≤
      -wl2 w 0 X (fun x => t x ^ 4 * v2 x) ^ 2 + p2 * Ma X w t u 3 ^ 2 + p2 * (Ma X w t u 2 * wl2 w 0 X (fun x => t x ^ 4 * v2 x))
        + (wl2 w 0 X (fun x => t x ^ 4 * v2 x) + 2 * p1 * Ma X w t u 3 + p2 * Ma X w t u 2) * h
        + 2 * a2 * (Ma X w t u 3 * Ma X w t u 0 + p1 * (Ma X w t u 2 * Ma X w t u 0)) + 3 * a2 * (Ma X w t u 2 * Ma X w t u 1)
        - m4 * wl2 w 0 X (fun x => t x ^ 4 * u 4 x) ^ 2 + n4 * Ma X w t u 2 ^ 2 := by
  obtain ⟨wc, wn, tc, tn, eω, hb1, hb2, p1n, p2n⟩ := hW
  have wb := BM.of_cont wc
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) (by norm_num)
  have u3 := hu.cont (j := 3) (by norm_num)
  have u4 := hu.cont (j := 4) (by norm_num)
  have u5 := hu.cont (j := 5) le_rfl
  set f2 : ℝ → ℝ := fun x => t x ^ 0 * u 2 x with hf2
  set f3 : ℝ → ℝ := fun x => t x ^ 1 * u 3 x with hf3
  set f4 : ℝ → ℝ := fun x => t x ^ 2 * u 4 x with hf4
  set f5 : ℝ → ℝ := fun x => t x ^ 3 * u 5 x with hf5
  set f6 : ℝ → ℝ := fun x => t x ^ 4 * v2 x with hf6
  set n : ℝ → ℝ := fun x => t x ^ 4 * u 4 x with hn
  set H : ℝ → ℝ := fun x => t x ^ 4 * (A2 x * u 1 x + R x) with hH
  have B2 : BM X f2 := BM.of_cont (by fun_prop)
  have B3 : BM X f3 := BM.of_cont (by fun_prop)
  have B4 : BM X f4 := BM.of_cont (by fun_prop)
  have B5 : BM X f5 := BM.of_cont (by fun_prop)
  have B6 : BM X f6 := (BM.of_cont (by fun_prop : ContinuousOn (fun x => t x ^ 4) (Icc 0 X))).mul bv
  have Bn : BM X n := BM.of_cont (by fun_prop)
  have BH : BM X H := (BM.of_cont (by fun_prop : ContinuousOn (fun x => t x ^ 4) (Icc 0 X))).mul
    ((BM.of_cont (cA2.mul u1)).add bR)
  set E : ℝ → ℝ := fun x => |f6 x| + (2 * p1 * |f5 x| + p2 * |f4 x|) with hE
  have BE : BM X E := B6.abs.add (((BM.const _).mul B5.abs).add ((BM.const _).mul B4.abs))
  have hEn : wl2 w 0 X E ≤ wl2 w 0 X f6 + 2 * p1 * wl2 w 0 X f5 + p2 * wl2 w 0 X f4 := by
    have c1 := mink hX wc wn (f := fun x => 2 * p1 * |f5 x| + p2 * |f4 x|) (g := f5) (h := fun x => p2 * |f4 x|)
      (((BM.const _).mul B5.abs).add ((BM.const _).mul B4.abs)) B5 ((BM.const _).mul B4.abs) (a := 2 * p1) (by positivity) fun x _ => by
        rw [abs_of_nonneg (by positivity : 0 ≤ p2 * |f4 x|), abs_of_nonneg (by positivity)]
    have c2 := mink hX wc wn (f := fun x => p2 * |f4 x|) (g := f4) (h := fun _ => 0) ((BM.const _).mul B4.abs) B4 (BM.const _) p2n fun x _ => by
        rw [abs_of_nonneg (by positivity : 0 ≤ p2 * |f4 x|)]; simp
    have c3 := mink hX wc wn (f := E) (g := f6) (h := fun x => 2 * p1 * |f5 x| + p2 * |f4 x|) BE B6
      (((BM.const _).mul B5.abs).add ((BM.const _).mul B4.abs)) zero_le_one fun x _ => by
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * p1 * |f5 x| + p2 * |f4 x|), abs_of_nonneg (by positivity : 0 ≤ E x), one_mul]
    have c4 : wl2 w 0 X (fun _ => (0 : ℝ)) = 0 := by simp [wl2]
    linarith
  have j1 := (wb.mul B6.sq).ii hX
  have j2 := (wb.mul B5.sq).ii hX
  have j3 := (wb.mul (B4.mul B6).abs).ii hX
  have j4 := (wb.mul (BE.mul BH).abs).ii hX
  have j5 := (wb.mul (B5.mul B2).abs).ii hX
  have j6 := (wb.mul (B4.mul B2).abs).ii hX
  have j7 := (wb.mul (B4.mul B3).abs).ii hX
  have j8 := (wb.mul Bn.sq).ii hX
  have j9 := (wb.mul B4.sq).ii hX
  have jτ : IntervalIntegrable (fun x => ωτ x * u 4 x ^ 2) volume 0 X := (cτ.mul (u4.pow 2)).intervalIntegrable_of_Icc hX
  have m := intervalIntegral.integral_mono_on hX (hI.add (jτ.const_mul (1 / 2)))
    ((((((((j1.const_mul (-1)).add (j2.const_mul p2)).add (j3.const_mul p2)).add j4).add (j5.const_mul (2 * a2))).add
      (j6.const_mul (2 * a2 * p1))).add (j7.const_mul (3 * a2))).add ((j8.const_mul (-m4)).add (j9.const_mul n4))) fun x hx => by
    show I4 ω ω1 ω2 A A1 A2 R v2 u x + 1 / 2 * (ωτ x * u 4 x ^ 2) ≤
      (-1 * (w x * f6 x ^ 2) + p2 * (w x * f5 x ^ 2) + p2 * (w x * |f4 x * f6 x|) + w x * |E x * H x| + 2 * a2 * (w x * |f5 x * f2 x|)
        + 2 * a2 * p1 * (w x * |f4 x * f2 x|) + 3 * a2 * (w x * |f4 x * f3 x|)) + (-m4 * (w x * n x ^ 2) + n4 * (w x * f4 x ^ 2))
    have W := wn x hx
    have T := tn x hx
    have h1 := hb1 x hx
    have h2 := hb2 x hx
    have q1 : -ω x * v2 x ^ 2 = -1 * (w x * f6 x ^ 2) := by rw [eω x hx, hf6]; ring
    have q2 : ω2 x * u 5 x ^ 2 ≤ p2 * (w x * f5 x ^ 2) := by
      refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) (sq_nonneg (u 5 x))).trans (le_of_eq ?_)
      rw [hf5]; ring
    have q3 : -(ω2 x * u 4 x * v2 x) ≤ p2 * (w x * |f4 x * f6 x|) := by
      refine (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans (le_of_eq ?_)
      rw [show f4 x * f6 x = t x ^ 6 * (u 4 x * v2 x) by rw [hf4, hf6]; ring, abs_mul (t x ^ 6), abs_of_nonneg (by positivity : 0 ≤ t x ^ 6)]; ring
    have q4 : (ω2 x * u 4 x + 2 * ω1 x * u 5 x + ω x * v2 x) * (A2 x * u 1 x + R x) ≤ w x * |E x * H x| := by
      refine (le_abs_self _).trans ?_
      have e1 : |ω2 x * u 4 x + 2 * ω1 x * u 5 x + ω x * v2 x| ≤ w x * t x ^ 4 * E x := by
        have s1 := abs_add_le (ω2 x * u 4 x + 2 * ω1 x * u 5 x) (ω x * v2 x)
        have s2 := abs_add_le (ω2 x * u 4 x) (2 * ω1 x * u 5 x)
        have s3 : |ω2 x * u 4 x| ≤ p2 * (w x * t x ^ 6) * |u 4 x| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have s4 : |2 * ω1 x * u 5 x| ≤ 2 * (p1 * (w x * t x ^ 7)) * |u 5 x| := by
          rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have s5 : |ω x * v2 x| = w x * t x ^ 8 * |v2 x| := by rw [abs_mul, eω x hx, abs_of_nonneg (by positivity)]
        have s6 : w x * t x ^ 4 * E x = w x * t x ^ 8 * |v2 x| + 2 * (p1 * (w x * t x ^ 7)) * |u 5 x| + p2 * (w x * t x ^ 6) * |u 4 x| := by
          simp only [hE, hf6, hf5, hf4, abs_mul, abs_of_nonneg (pow_nonneg T _)]; ring
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ E x)]
      refine (mul_le_mul_of_nonneg_right e1 (abs_nonneg _)).trans (le_of_eq ?_)
      simp only [hH, abs_mul, abs_of_nonneg (pow_nonneg T _)]; ring
    have hA := ha2 x hx
    have q5 : -(2 * (ω1 x * u 4 x + ω x * u 5 x) * (A2 x * u 2 x)) ≤ 2 * a2 * (w x * |f5 x * f2 x|) + 2 * a2 * p1 * (w x * |f4 x * f2 x|) := by
      refine (neg_le_abs _).trans ?_
      have e1 : |ω1 x * u 4 x + ω x * u 5 x| ≤ p1 * (w x * t x ^ 7) * |u 4 x| + w x * t x ^ 8 * |u 5 x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul (ω x), eω x hx, abs_of_nonneg (by positivity : 0 ≤ w x * t x ^ 8)]
        linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (u 4 x))]
      rw [abs_mul, abs_mul 2, abs_two, abs_mul (A2 x)]
      have e2 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ 2 * (|A2 x| * |u 2 x|))
      have e3 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 2 * (w x * (p1 * t x ^ 2 * |u 4 x| + t x ^ 3 * |u 5 x|) * |u 2 x|))
      simp only [hf5, hf4, hf2, abs_mul, abs_of_nonneg (pow_nonneg T _)]
      linarith
    have q6 : 3 * ω x * A2 x * u 4 x * u 3 x ≤ 3 * a2 * (w x * |f4 x * f3 x|) := by
      refine (le_abs_self _).trans ?_
      have e3 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 3 * (w x * (t x ^ 2 * |u 4 x|) * (t x ^ 1 * |u 3 x|)))
      rw [eω x hx]
      simp only [hf4, hf3, abs_mul, abs_of_nonneg (pow_nonneg T _), abs_of_nonneg W, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have q7 := mul_le_mul_of_nonneg_right (hd x hx) (sq_nonneg (u 4 x))
    have q8 : w x * (-m4 * t x ^ 8 + n4 * t x ^ 4) * u 4 x ^ 2 = -m4 * (w x * n x ^ 2) + n4 * (w x * f4 x ^ 2) := by rw [hn, hf4]; ring
    unfold I4
    linarith
  have k1 := j1.const_mul (-1)
  have k2 := j2.const_mul p2
  have k3 := j3.const_mul p2
  have k5 := j5.const_mul (2 * a2)
  have k6 := j6.const_mul (2 * a2 * p1)
  have k7 := j7.const_mul (3 * a2)
  have k8 := j8.const_mul (-m4)
  have k9 := j9.const_mul n4
  rw [intervalIntegral.integral_add hI (jτ.const_mul _), intervalIntegral.integral_add (((((((k1.add k2).add k3).add j4).add k5).add k6).add k7)) (k8.add k9),
    intervalIntegral.integral_add ((((((k1.add k2).add k3).add j4).add k5).add k6)) k7, intervalIntegral.integral_add (((((k1.add k2).add k3).add j4).add k5)) k6,
    intervalIntegral.integral_add ((((k1.add k2).add k3).add j4)) k5, intervalIntegral.integral_add ((k1.add k2).add k3) j4,
    intervalIntegral.integral_add (k1.add k2) k3, intervalIntegral.integral_add k1 k2, intervalIntegral.integral_add k8 k9] at m
  simp only [intervalIntegral.integral_const_mul] at m
  have c3 := mul_le_mul_of_nonneg_left (cs4 hX wc wn B4 B6) p2n
  have c4 := (cs4 hX wc wn BE BH).trans (mul_le_mul hEn hh (wl2_nonneg _ _ _ _) (by
    have := wl2_nonneg w 0 X f6; have := wl2_nonneg w 0 X f5; have := wl2_nonneg w 0 X f4; positivity))
  have c5 := mul_le_mul_of_nonneg_left (cs4 hX wc wn B5 B2) (by positivity : 0 ≤ 2 * a2)
  have c6 := mul_le_mul_of_nonneg_left (cs4 hX wc wn B4 B2) (by positivity : 0 ≤ 2 * a2 * p1)
  have c7 := mul_le_mul_of_nonneg_left (cs4 hX wc wn B4 B3) (by positivity : 0 ≤ 3 * a2)
  have s1 := wl2_sq hX wn f6
  have s2 := wl2_sq hX wn f5
  have s3 := wl2_sq hX wn n
  have s4 := wl2_sq hX wn f4
  have e2 : Ma X w t u 0 = wl2 w 0 X f2 := rfl
  have e3 : Ma X w t u 1 = wl2 w 0 X f3 := rfl
  have e4 : Ma X w t u 2 = wl2 w 0 X f4 := rfl
  have e5 : Ma X w t u 3 = wl2 w 0 X f5 := rfl
  rw [e2, e3, e4, e5]
  rw [← s1, ← s2, ← s3, ← s4] at m
  linarith

/-- info: 'CWFlow.Hairclip.P2.bound4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound4

end CWFlow.Hairclip.P2
