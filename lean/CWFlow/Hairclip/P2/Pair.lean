import CWFlow.Hairclip.P2.Coer
import CWFlow.Hairclip.Toolkit.WL2

/-!
# P2: residual and nonlinear pairings at level 0, bounded by norms (unit P2L1)

`PROOF.md` §5.  `W = w ζ²` is the weight with the cut-off, `wb = w` the weight without it, `W ≤ wb`; the derivative of the weight is
controlled by `W1² ≤ q² wb W` (true for `W = w ζ²`: `W1 = √w ζ · √w (φ ζ + 2 ζ')`).  `A = ‖u‖_W`, `E = ‖u′‖_{wb}` (no cut-off in `E`, `D`: on
the cut-off zone they are controlled by reflection, which is not part of this file).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- Cauchy–Schwarz with two weights: `|∫ h f g| ≤ q ‖f‖_{W₁} ‖g‖_{W₂}` if `h² ≤ q² W₁ W₂`. -/
theorem cs2 {X q : ℝ} {h f g V1 V2 : ℝ → ℝ} (hX : 0 ≤ X) (hq : 0 ≤ q) (h1 : ∀ x ∈ Icc 0 X, 0 ≤ V1 x) (h2 : ∀ x ∈ Icc 0 X, 0 ≤ V2 x)
    (hh : ∀ x ∈ Icc 0 X, h x ^ 2 ≤ q ^ 2 * (V1 x * V2 x)) (c1 : ContinuousOn V1 (Icc 0 X)) (c2 : ContinuousOn V2 (Icc 0 X))
    (cf : ContinuousOn f (Icc 0 X)) (cg : ContinuousOn g (Icc 0 X)) (ch : ContinuousOn h (Icc 0 X)) :
    |∫ x in (0 : ℝ)..X, h x * f x * g x| ≤ q * (wl2 V1 0 X f * wl2 V2 0 X g) := by
  have s1 : ContinuousOn (fun x => √(V1 x)) (Icc 0 X) := c1.sqrt
  have s2 : ContinuousOn (fun x => √(V2 x)) (Icc 0 X) := c2.sqrt
  have key := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => √(V1 x) * f x) (g := fun x => √(V2 x) * g x) hX
    (fun _ _ => zero_le_one) (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)) (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
  have e : ∀ {V k : ℝ → ℝ}, (∀ x ∈ Icc 0 X, 0 ≤ V x) → wl2 (fun _ => (1 : ℝ)) 0 X (fun x => √(V x) * k x) = wl2 V 0 X k := fun hV => by
    unfold wl2
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX] at hx
    simp only [one_mul, mul_pow, Real.sq_sqrt (hV x hx)]
  rw [e h1, e h2] at key
  refine (abs_integral_le_integral_abs hX).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key hq)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hX (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)) fun x hx => ?_
  have hb : |h x| ≤ q * (√(V1 x) * √(V2 x)) := by
    rw [← Real.sqrt_mul (h1 x hx)]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (h1 x hx) (h2 x hx))]
    exact hh x hx
  rw [one_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg (f x))) (abs_nonneg (g x))
  linarith

section

variable {X q : ℝ} {W W1 W2 wb : ℝ → ℝ} {k u : ℕ → ℝ → ℝ}

/-- The weights: `0 ≤ W ≤ wb`, `W1² ≤ q² wb W`. -/
structure WPair (X q : ℝ) (W W1 wb : ℝ → ℝ) : Prop where
  q0 : 0 ≤ q
  W0 : ∀ x ∈ Icc 0 X, 0 ≤ W x
  le : ∀ x ∈ Icc 0 X, W x ≤ wb x
  der : ∀ x ∈ Icc 0 X, W1 x ^ 2 ≤ q ^ 2 * (wb x * W x)
  cont : ContinuousOn wb (Icc 0 X)

theorem WPair.wb0 (h : WPair X q W W1 wb) : ∀ x ∈ Icc 0 X, 0 ≤ wb x := fun x hx => (h.W0 x hx).trans (h.le x hx)

/-- `|∫ s (W u)′| ≤ ‖s‖_{wb} (q ‖u‖_W + ‖u′‖_{wb})`. -/
theorem pair_primitive (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hP : WPair X q W W1 wb) (hu : Jet 1 X u) {s : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 X)) :
    |∫ x in (0 : ℝ)..X, s x * (W1 x * u 0 x + W x * u 1 x)| ≤ wl2 wb 0 X s * (q * wl2 W 0 X (u 0) + wl2 wb 0 X (u 1)) := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have a := cs2 hX hP.q0 hP.wb0 hP.W0 hP.der hP.cont w0 hs u0 w1
  have b := cs2 (h := W) (f := s) (g := u 1) hX zero_le_one hP.wb0 hP.wb0 (fun x hx => by
    have h1 := hP.W0 x hx
    have h2 := hP.le x hx
    nlinarith) hP.cont hP.cont hs u1 w0
  have e : (∫ x in (0 : ℝ)..X, s x * (W1 x * u 0 x + W x * u 1 x)) =
      (∫ x in (0 : ℝ)..X, W1 x * s x * u 0 x) + ∫ x in (0 : ℝ)..X, W x * s x * u 1 x := by
    rw [← intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans_eq ?_)
  ring

/-- **Nonlinear pairing at level 0.** `|u′| ≤ m`, `|k| ≤ km`, `|R + S| ≤ rm` on `[0, X]`; `Y` bounds the term `∫ W S u k`. -/
theorem nonlin_bound (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hP : WPair X q W W1 wb) (hk : Jet 3 X k) (hu : Jet 2 X u) {m km rm Y : ℝ}
    (h1 : ∀ x ∈ Icc 0 X, |u 1 x| ≤ m) (h2 : ∀ x ∈ Icc 0 X, |k 0 x| ≤ km) (h3 : ∀ x ∈ Icc 0 X, |Rf k u x + Sf u x| ≤ rm)
    (h4 : |∫ x in (0 : ℝ)..X, W x * Sf u x * u 0 x * k 0 x| ≤ Y) :
    |∫ x in (0 : ℝ)..X, NLint W W1 k u x| ≤
      (km * m + m ^ 2 / 3) * wl2 wb 0 X (u 1) * (q * wl2 W 0 X (u 0) + wl2 wb 0 X (u 1))
        + rm * (wl2 W 0 X (u 0) * wl2 wb 0 X (u 1)) + Y := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have rc := Rf_cont hX hk hu
  have sc := Sf_cont hX (hu.cont (j := 2) le_rfl)
  have h0 : (0 : ℝ) ∈ Icc 0 X := left_mem_Icc.2 hX
  have m0 : 0 ≤ m := (abs_nonneg _).trans (h1 0 h0)
  have km0 : 0 ≤ km := (abs_nonneg _).trans (h2 0 h0)
  have rm0 : 0 ≤ rm := (abs_nonneg _).trans (h3 0 h0)
  have hwb := hP.cont
  have e0 := wl2_nonneg wb 0 X (u 1)
  have a0 := wl2_nonneg W 0 X (u 0)
  -- the cubic part
  have p1 := pair_primitive hX hW hP ⟨fun j hj => hu.der j (by omega), u1⟩ (s := fun x => k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3) (by fun_prop)
  have n1 : wl2 wb 0 X (fun x => k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3) ≤ (km * m + m ^ 2 / 3) * wl2 wb 0 X (u 1) := by
    refine wl2_le_mul_of_abs_le hX hP.wb0 (by positivity) (fun x hx => ?_)
      (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)) (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
    have e : k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3 = (k 0 x * u 1 x + u 1 x ^ 2 / 3) * u 1 x := by ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul (h2 x hx) (h1 x hx) (abs_nonneg _) km0
    · rw [abs_of_nonneg (by positivity)]
      have := sq_le_sq' (abs_le.1 (h1 x hx)).1 (abs_le.1 (h1 x hx)).2
      linarith
  have p2 := cs2 (h := fun x => W x * (Rf k u x + Sf u x)) (f := u 0) (g := u 1) hX rm0 hP.W0 hP.wb0 (fun x hx => by
    have h5 := sq_le_sq' (abs_le.1 (h3 x hx)).1 (abs_le.1 (h3 x hx)).2
    have h6 := hP.W0 x hx
    have h7 : W x ^ 2 ≤ W x * wb x := by rw [sq]; exact mul_le_mul_of_nonneg_left (hP.le x hx) h6
    rw [mul_pow, mul_comm]
    exact mul_le_mul h5 h7 (sq_nonneg _) (sq_nonneg _)) w0 hwb u0 u1 (by fun_prop)
  have i1 : IntervalIntegrable (fun x => (k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3) * (W1 x * u 0 x + W x * u 1 x)) volume 0 X :=
    ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have i2 : IntervalIntegrable (fun x => W x * (Rf k u x + Sf u x) * u 0 x * u 1 x) volume 0 X :=
    ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have i3 : IntervalIntegrable (fun x => W x * Sf u x * u 0 x * k 0 x) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have e : (∫ x in (0 : ℝ)..X, NLint W W1 k u x) =
      (∫ x in (0 : ℝ)..X, (k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3) * (W1 x * u 0 x + W x * u 1 x))
        + (∫ x in (0 : ℝ)..X, W x * (Rf k u x + Sf u x) * u 0 x * u 1 x) + ∫ x in (0 : ℝ)..X, W x * Sf u x * u 0 x * k 0 x := by
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
    exact intervalIntegral.integral_congr fun x _ => by unfold NLint; ring
  rw [e]
  have p1' := p1.trans (mul_le_mul_of_nonneg_right n1 (add_nonneg (mul_nonneg hP.q0 a0) e0))
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1' p2)) h4)

/-- `|R(x)| ≤ 2 ‖k′/√wb‖ ‖u″‖_{wb}`. -/
theorem R_bound (hX : 0 ≤ X) (hk : Jet 3 X k) (hu : Jet 2 X u) (h0 : u 0 0 = 0) (hk0 : k 1 0 = 0) (hw : ∀ x ∈ Icc 0 X, 0 < wb x)
    (hwc : ContinuousOn wb (Icc 0 X)) {x : ℝ} (hx : x ∈ Icc 0 X) :
    |Rf k u x| ≤ 2 * (wl2 (fun y => (wb y)⁻¹) 0 X (k 1) * wl2 wb 0 X (u 2)) := by
  have hs : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have ci : ContinuousOn (fun y => (wb y)⁻¹) (Icc 0 X) := hwc.inv₀ fun y hy => (hw y hy).ne'
  have k1 := hk.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  have a := cs2 (h := fun _ => (1 : ℝ)) (V1 := fun y => (wb y)⁻¹) (V2 := wb) (f := k 1) (g := u 2) hx.1 zero_le_one
    (fun y hy => (inv_pos.2 (hw y (hs hy))).le) (fun y hy => (hw y (hs hy)).le)
    (fun y hy => by rw [inv_mul_cancel₀ (hw y (hs hy)).ne']; norm_num) (ci.mono hs) (hwc.mono hs) (k1.mono hs) (u2.mono hs) continuousOn_const
  have m1 := wl2_mono_interval (W := fun y => (wb y)⁻¹) (f := k 1) le_rfl hx.1 hx.2 (fun y hy => (inv_pos.2 (hw y hy)).le)
    (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
  have m2 := wl2_mono_interval (W := wb) (f := u 2) le_rfl hx.1 hx.2 (fun y hy => (hw y hy).le)
    (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
  rw [Rf_eq hk hu h0 hk0 hx, abs_mul, abs_two]
  simp only [one_mul] at a
  exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul m1 m2 (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _))) zero_le_two

/-- `0 ≤ S(x) ≤ σ ‖u″‖²_{Wm}` if `1 ≤ σ Wm` (growing weight `Wm`, level 2). -/
theorem S_bound (hX : 0 ≤ X) (hu : ContinuousOn (u 2) (Icc 0 X)) {Wm : ℝ → ℝ} {σ : ℝ} (hWm : ContinuousOn Wm (Icc 0 X))
    (h0 : ∀ x ∈ Icc 0 X, 0 ≤ Wm x) (h1 : ∀ x ∈ Icc 0 X, 1 ≤ σ * Wm x) {x : ℝ} (hx : x ∈ Icc 0 X) :
    |Sf u x| ≤ σ * wl2 Wm 0 X (u 2) ^ 2 := by
  have hs0 : 0 ≤ Sf u x := intervalIntegral.integral_nonneg hx.1 fun y _ => sq_nonneg _
  rw [abs_of_nonneg hs0, wl2_sq hX h0, ← intervalIntegral.integral_const_mul]
  have i1 : IntervalIntegrable (fun y => u 2 y ^ 2) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  refine (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Filter.Eventually.of_forall fun y => sq_nonneg _) i1).trans ?_
  refine intervalIntegral.integral_mono_on hX i1 (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)) fun y hy => ?_
  have := mul_le_mul_of_nonneg_right (h1 y hy) (sq_nonneg (u 2 y))
  linarith

/-- The defect of the feedback functional: `|g_w(z u) - g_{w z²}(u)| ≤ ‖x k (1 - z)‖_w ‖u‖_{w z²}`. -/
theorem feedback_defect {w z z1 z2 : ℝ → ℝ} (hX : 0 ≤ X) (hw : ∀ x ∈ Icc 0 X, 0 ≤ w x) (cw : ContinuousOn w (Icc 0 X))
    (cz : ContinuousOn z (Icc 0 X)) (hk : ContinuousOn (k 0) (Icc 0 X)) (hu : ContinuousOn (u 0) (Icc 0 X)) :
    |gf w k (zjet z z1 z2 u) X - gf (fun x => w x * z x ^ 2) k u X| ≤
      wl2 w 0 X (fun x => x * k 0 x * (1 - z x)) * wl2 (fun x => w x * z x ^ 2) 0 X (u 0) := by
  have a := cs2 (h := fun x => w x * z x) (V1 := w) (V2 := fun x => w x * z x ^ 2) (f := fun x => x * k 0 x * (1 - z x)) (g := u 0) hX
    zero_le_one hw (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)) (fun x _ => by apply le_of_eq; ring) cw (by fun_prop) (by fun_prop) hu
    (by fun_prop)
  rw [one_mul] at a
  refine (le_of_eq ?_).trans a
  congr 1
  unfold gf zjet
  rw [← intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop))]
  exact intervalIntegral.integral_congr fun x _ => by ring

end

/-- info: 'CWFlow.Hairclip.P2.nonlin_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonlin_bound
/-- info: 'CWFlow.Hairclip.P2.feedback_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms feedback_defect

end CWFlow.Hairclip.P2
