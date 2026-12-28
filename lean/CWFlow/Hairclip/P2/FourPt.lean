import CWFlow.Hairclip.P2.Four
import CWFlow.Hairclip.P2.Slab0

/-!
# P2, level 4: the second derivative of the error equation, the source term, the weights, the ratio chain (unit P2L1, KC7)
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-! ### Second derivative of the right side -/

/-- `A = ∫₀ˣ f″² - c x`. -/
def Af (f : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ := (∫ y in (0 : ℝ)..x, f 2 y ^ 2) - c * x
def angRHS1 (f : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ :=
  -f 5 x + Af f c x * f 2 x + (f 2 x ^ 2 - c) * f 1 x - (f 1 x ^ 2 * f 3 x + 2 * f 1 x * f 2 x ^ 2)
/-- The second `x`-derivative of `angRHS`. -/
def angRHS2 (f : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ :=
  -f 6 x + Af f c x * f 3 x + 2 * (f 2 x ^ 2 - c) * f 2 x + 2 * f 2 x * f 3 x * f 1 x
    - (f 1 x ^ 2 * f 4 x + 6 * f 1 x * f 2 x * f 3 x + 2 * f 2 x ^ 3)

theorem Af_der {f : ℕ → ℝ → ℝ} (h : JetR 6 f) (c x : ℝ) : HasDerivAt (Af f c) (f 2 x ^ 2 - c) x := by
  have h2 := (h.cont (j := 2) (by norm_num)).pow 2
  have := (integral_hasDerivAt_right (a := 0) (h2.intervalIntegrable 0 x) h2.stronglyMeasurable.stronglyMeasurableAtFilter h2.continuousAt).sub
    ((hasDerivAt_id x).const_mul c)
  exact this.congr_deriv (by simp)

theorem ang_der1 {f : ℕ → ℝ → ℝ} (h : JetR 6 f) (c x : ℝ) : HasDerivAt (angRHS f c) (angRHS1 f c x) x := by
  have a := Af_der h c x
  have d1 := h.der 1 (by norm_num) x
  have d2 := h.der 2 (by norm_num) x
  have d4 := h.der 4 (by norm_num) x
  have e : angRHS f c = fun x => -f 4 x + Af f c x * f 1 x - f 1 x ^ 2 * f 2 x := by funext y; unfold angRHS Af; ring
  rw [e]
  refine ((d4.neg.add (a.mul d1)).sub ((d1.pow 2).mul d2)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.reduceAdd, angRHS1]; push_cast; ring

theorem ang_der2 {f : ℕ → ℝ → ℝ} (h : JetR 6 f) (c x : ℝ) : HasDerivAt (angRHS1 f c) (angRHS2 f c x) x := by
  have a := Af_der h c x
  have d1 := h.der 1 (by norm_num) x
  have d2 := h.der 2 (by norm_num) x
  have d3 := h.der 3 (by norm_num) x
  have d5 := h.der 5 (by norm_num) x
  refine (((d5.neg.add (a.mul d2)).add (((d2.pow 2).sub_const c).mul d1)).sub
    (((d1.pow 2).mul d3).add ((d1.const_mul 2).mul (d2.pow 2)))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.reduceAdd, angRHS2]; push_cast; ring

theorem flow_two {θ θT : ℕ → ℝ → ℝ} {c : ℝ} (h : JetR 6 θ) (hT : JetR 4 θT) (e : ∀ x, θT 0 x = angRHS θ c x) (x : ℝ) :
    θT 2 x = angRHS2 θ c x := by
  have e0 : θT 0 = angRHS θ c := funext e
  have e1 : θT 1 = angRHS1 θ c := funext fun y => (hT.der 0 (by norm_num) y).unique (e0 ▸ ang_der1 h c y)
  exact (hT.der 1 (by norm_num) x).unique (e1 ▸ ang_der2 h c x)

/-! ### The source term -/

/-- The second derivative of the residual, `ρ″ = ∂_τ θ̃″ - (right side)″`; `th 6` is the right derivative of `th 5`. -/
def rho2Of (th thT : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ := thT 2 x - angRHS2 th c x
/-- `∫₀ˣ (θ″² - k′²)`. -/
def Jf (θ th : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := (∫ y in (0 : ℝ)..x, θ 2 y ^ 2) - ∫ y in (0 : ℝ)..x, th 2 y ^ 2
/-- Coefficients of `u⁗, u‴, u″, u′` (`k_j = th (j+1)`). -/
def c3 (θ th : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := 2 * th 1 x * θ 2 x - 6 * θ 1 x * θ 2 x
def c2 (θ th : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (θ 2 x + th 2 x) * th 2 x + 2 * th 1 x * th 3 x - 6 * θ 1 x * th 3 x - 2 * (θ 2 x ^ 2 + θ 2 x * th 2 x + th 2 x ^ 2)
def c1' (θ th : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := -(θ 1 x + th 1 x) * th 4 x - 6 * th 2 x * th 3 x
def Rsrc (θ th thT : ℕ → ℝ → ℝ) (cb x : ℝ) : ℝ :=
  -θ 1 x ^ 2 * uOf θ th 4 x + c3 θ th x * uOf θ th 3 x + c2 θ th x * uOf θ th 2 x + c1' θ th x * uOf θ th 1 x
    + th 3 x * Jf θ th x - rho2Of th thT cb x

/-- `V″ = -v″ + A u‴ + 2 A₁ u″ + A₂ u′ + R - G (x th₃ + 2 th₂)` (`G = c_f - c̃`). -/
theorem second_eq {θ θT th thT : ℕ → ℝ → ℝ} {cf cb G x : ℝ} (e : θT 2 x = angRHS2 θ cf x) (hG : cf = cb + G) :
    θT 2 x - thT 2 x = -(θ 6 x - th 6 x) + Af θ cf x * uOf θ th 3 x + 2 * (θ 2 x ^ 2 - cf) * uOf θ th 2 x
      + 2 * θ 2 x * θ 3 x * uOf θ th 1 x + (Rsrc θ th thT cb x - G * (x * th 3 x + 2 * th 2 x)) := by
  have hA : Af θ cf x = Af th cb x + Jf θ th x - G * x := by unfold Af Jf; rw [hG]; ring
  rw [e]
  unfold Rsrc rho2Of angRHS2 uOf c3 c2 c1'
  rw [hA, hG]
  ring

/-- Pointwise sizes at level 4, with `t = √σ ζ`. -/
structure Sz4 (X : ℝ) (t : ℝ → ℝ) (θ th : ℕ → ℝ → ℝ) (g1 g2 g3 g4 a2 : ℝ) : Prop where
  g4 : ∀ x ∈ Icc 0 X, t x ^ 2 * θ 1 x ^ 2 ≤ g4
  g3 : ∀ x ∈ Icc 0 X, t x ^ 3 * |c3 θ th x| ≤ g3
  g2 : ∀ x ∈ Icc 0 X, t x ^ 4 * |c2 θ th x| ≤ g2
  g1 : ∀ x ∈ Icc 0 X, t x ^ 4 * |2 * θ 2 x * θ 3 x + c1' θ th x| ≤ g1
  a2 : ∀ x ∈ Icc 0 X, t x ^ 5 * |2 * θ 2 x * θ 3 x| ≤ a2

/-- `|J| ≤ qJ ‖u″‖_w`. -/
theorem Jf_le {X qJ : ℝ} {w : ℝ → ℝ} {θ th : ℕ → ℝ → ℝ} (wc : ContinuousOn w (Icc 0 X)) (wp : ∀ x ∈ Icc 0 X, 0 < w x)
    (h2 : ContinuousOn (θ 2) (Icc 0 X)) (b2 : ContinuousOn (th 2) (Icc 0 X)) (hq : wl2 w 0 X (fun x => (θ 2 x + th 2 x) / w x) ≤ qJ)
    {x : ℝ} (hx : x ∈ Icc 0 X) : |Jf θ th x| ≤ qJ * wl2 w 0 X (uOf θ th 2) := by
  have X0 := hx.1.trans hx.2
  have hs : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have u2 : ContinuousOn (uOf θ th 2) (Icc 0 X) := h2.sub b2
  have q2 : ContinuousOn (fun x => (θ 2 x + th 2 x) / w x) (Icc 0 X) := (h2.add b2).div wc fun x hx => (wp x hx).ne'
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 x := fun h => (h.mono hs).intervalIntegrable_of_Icc hx.1
  have cs := cs4 X0 wc (fun x hx => (wp x hx).le) (BM.of_cont q2) (BM.of_cont u2)
  have cm : ContinuousOn (fun y => w y * |(θ 2 y + th 2 y) / w y * uOf θ th 2 y|) (Icc 0 X) := wc.mul (q2.mul u2).abs
  have e : Jf θ th x = ∫ y in (0 : ℝ)..x, (θ 2 y ^ 2 - th 2 y ^ 2) := (intervalIntegral.integral_sub (ii (h2.pow 2)) (ii (b2.pow 2))).symm
  rw [e]
  refine (abs_integral_le_integral_abs hx.1).trans (le_trans ?_ (cs.trans (mul_le_mul_of_nonneg_right hq (wl2_nonneg _ _ _ _))))
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 ?_ (cm.intervalIntegrable_of_Icc X0))
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    have h := wp y (hs hy)
    have e2 : θ 2 y ^ 2 - th 2 y ^ 2 = w y * ((θ 2 y + th 2 y) / w y * uOf θ th 2 y) := by unfold uOf; field_simp; ring
    show |θ 2 y ^ 2 - th 2 y ^ 2| = _
    rw [e2, abs_mul, abs_of_pos h]
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => mul_nonneg (wp y (Ioc_subset_Icc_self hy)).le (abs_nonneg _))

/-- **The source term in norm.** -/
theorem src_bound {X g1 g2 g3 g4 a2 qJ kk2 R2 cb : ℝ} {w t : ℝ → ℝ} {θ th thT : ℕ → ℝ → ℝ} (hX : 0 ≤ X) (wc : ContinuousOn w (Icc 0 X))
    (wp : ∀ x ∈ Icc 0 X, 0 < w x) (tc : ContinuousOn t (Icc 0 X)) (tn : ∀ x ∈ Icc 0 X, 0 ≤ t x) (hθ : JetR 6 θ) (hb : Jet 5 X th)
    (bρ : BM X (rho2Of th thT cb)) (hS : Sz4 X t θ th g1 g2 g3 g4 a2) (s4 : 0 ≤ g4) (s3 : 0 ≤ g3) (s2 : 0 ≤ g2) (s1 : 0 ≤ g1) (qJ0 : 0 ≤ qJ)
    (hq : wl2 w 0 X (fun x => (θ 2 x + th 2 x) / w x) ≤ qJ) (hk2 : wl2 w 0 X (fun x => t x ^ 4 * th 3 x) ≤ kk2)
    (hr : wl2 w 0 X (fun x => t x ^ 4 * rho2Of th thT cb x) ≤ R2) :
    BM X (Rsrc θ th thT cb) ∧
    wl2 w 0 X (fun x => t x ^ 4 * (2 * θ 2 x * θ 3 x * uOf θ th 1 x + Rsrc θ th thT cb x)) ≤
      g4 * Ma X w t (uOf θ th) 2 + g3 * Ma X w t (uOf θ th) 1 + (g2 + kk2 * qJ) * wl2 w 0 X (uOf θ th 2) + g1 * wl2 w 0 X (uOf θ th 1) + R2 := by
  have wn : ∀ x ∈ Icc 0 X, 0 ≤ w x := fun x hx => (wp x hx).le
  have θc : ∀ j ≤ 6, ContinuousOn (θ j) (Icc 0 X) := fun j hj => (hθ.cont hj).continuousOn
  have t1 := θc 1 (by norm_num)
  have t2 := θc 2 (by norm_num)
  have t3 := θc 3 (by norm_num)
  have b1 := hb.cont (j := 1) (by norm_num)
  have b2 := hb.cont (j := 2) (by norm_num)
  have b3 := hb.cont (j := 3) (by norm_num)
  have b4 := hb.cont (j := 4) (by norm_num)
  have uc : ∀ j ≤ 5, ContinuousOn (uOf θ th j) (Icc 0 X) := fun j hj => (θc j (by omega)).sub (hb.cont hj)
  have u1 := uc 1 (by norm_num)
  have u2 := uc 2 (by norm_num)
  have u3 := uc 3 (by norm_num)
  have u4 := uc 4 (by norm_num)
  have cJ : ContinuousOn (Jf θ th) (Icc 0 X) := (prim_cont hX (t2.pow 2)).sub (prim_cont hX (b2.pow 2))
  have cc3 : ContinuousOn (c3 θ th) (Icc 0 X) := by unfold c3; fun_prop
  have cc2 : ContinuousOn (c2 θ th) (Icc 0 X) := by unfold c2; fun_prop
  have cc1 : ContinuousOn (c1' θ th) (Icc 0 X) := by unfold c1'; fun_prop
  have bc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → BM X f := fun h => BM.of_cont h
  have t4c : BM X (fun x => t x ^ 4) := bc (by fun_prop)
  have bR : BM X (Rsrc θ th thT cb) := (bc (by fun_prop : ContinuousOn (fun x => -θ 1 x ^ 2 * uOf θ th 4 x + c3 θ th x * uOf θ th 3 x
    + c2 θ th x * uOf θ th 2 x + c1' θ th x * uOf θ th 1 x + th 3 x * Jf θ th x) (Icc 0 X))).sub bρ
  refine ⟨bR, ?_⟩
  set M := wl2 w 0 X (uOf θ th 2) with hM
  have M0 : 0 ≤ M := wl2_nonneg _ _ _ _
  set f0 : ℝ → ℝ := fun x => t x ^ 4 * rho2Of th thT cb x with hf0
  set f2 : ℝ → ℝ := fun x => t x ^ 4 * th 3 x with hf2
  set f3 : ℝ → ℝ := uOf θ th 1 with hf3
  set f4 : ℝ → ℝ := uOf θ th 2 with hf4
  set f5 : ℝ → ℝ := fun x => t x ^ 1 * uOf θ th 3 x with hf5
  set f6 : ℝ → ℝ := fun x => t x ^ 2 * uOf θ th 4 x with hf6
  have B0 : BM X f0 := t4c.mul bρ
  have B2 : BM X f2 := bc (by fun_prop)
  have B3 : BM X f3 := bc u1
  have B4 : BM X f4 := bc u2
  have B5 : BM X f5 := bc (by fun_prop)
  have B6 : BM X f6 := bc (by fun_prop)
  have qM : 0 ≤ qJ * M := mul_nonneg qJ0 M0
  have E2 : BM X (fun x => qJ * M * |f2 x| + |f0 x|) := ((BM.const _).mul B2.abs).add B0.abs
  have E3 : BM X (fun x => g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|)) := ((BM.const _).mul B3.abs).add E2
  have E4 : BM X (fun x => g2 * |f4 x| + (g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|))) := ((BM.const _).mul B4.abs).add E3
  have E5 : BM X (fun x => g3 * |f5 x| + (g2 * |f4 x| + (g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|)))) := ((BM.const _).mul B5.abs).add E4
  have s2' := mink hX wc wn E2 B2 B0 qM fun x _ => by rw [abs_of_nonneg (by positivity)]
  have s3' := mink hX wc wn E3 B3 E2 s1 fun x _ => by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ qJ * M * |f2 x| + |f0 x|)]
  have s4' := mink hX wc wn E4 B4 E3 s2 fun x _ => by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|))]
  have s5' := mink hX wc wn E5 B5 E4 s3 fun x _ => by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ g2 * |f4 x| + (g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|)))]
  have s6' := mink hX wc wn (f := fun x => t x ^ 4 * (2 * θ 2 x * θ 3 x * uOf θ th 1 x + Rsrc θ th thT cb x)) (g := f6)
    (t4c.mul ((bc (((continuousOn_const.mul t2).mul t3).mul (uc 1 (by norm_num)))).add bR)) B6 E5 s4 fun x hx => by
    rw [abs_of_nonneg (by positivity : 0 ≤ g3 * |f5 x| + (g2 * |f4 x| + (g1 * |f3 x| + (qJ * M * |f2 x| + |f0 x|))))]
    have T := tn x hx
    have T4 : 0 ≤ t x ^ 4 := by positivity
    have z6 := mul_le_mul_of_nonneg_right (hS.g4 x hx) (by positivity : 0 ≤ t x ^ 2 * |uOf θ th 4 x|)
    have z5 := mul_le_mul_of_nonneg_right (hS.g3 x hx) (by positivity : 0 ≤ t x * |uOf θ th 3 x|)
    have z4 := mul_le_mul_of_nonneg_right (hS.g2 x hx) (abs_nonneg (uOf θ th 2 x))
    have z3 := mul_le_mul_of_nonneg_right (hS.g1 x hx) (abs_nonneg (uOf θ th 1 x))
    have z2 := mul_le_mul_of_nonneg_left (Jf_le wc wp t2 b2 hq hx) (by positivity : 0 ≤ t x ^ 4 * |th 3 x|)
    have e : 2 * θ 2 x * θ 3 x * uOf θ th 1 x + Rsrc θ th thT cb x = -(θ 1 x ^ 2) * uOf θ th 4 x + c3 θ th x * uOf θ th 3 x
        + c2 θ th x * uOf θ th 2 x + (2 * θ 2 x * θ 3 x + c1' θ th x) * uOf θ th 1 x + th 3 x * Jf θ th x
        + -rho2Of th thT cb x := by unfold Rsrc; ring
    have tri : |2 * θ 2 x * θ 3 x * uOf θ th 1 x + Rsrc θ th thT cb x| ≤ θ 1 x ^ 2 * |uOf θ th 4 x| + |c3 θ th x| * |uOf θ th 3 x|
        + |c2 θ th x| * |uOf θ th 2 x| + |2 * θ 2 x * θ 3 x + c1' θ th x| * |uOf θ th 1 x| + |th 3 x| * |Jf θ th x|
        + |rho2Of th thT cb x| := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)) ?_)
      · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (θ 1 x))]
      · rw [abs_mul]
      · rw [abs_mul]
      · rw [abs_mul]
      · rw [abs_mul]
      · rw [abs_neg]
    have m := mul_le_mul_of_nonneg_left tri T4
    rw [abs_mul, abs_of_nonneg T4]
    simp only [hf0, hf2, hf3, hf4, hf5, hf6, abs_mul, abs_of_nonneg (pow_nonneg T _), pow_one, abs_of_nonneg T] at *
    linarith
  have c2 := mul_le_mul_of_nonneg_left hk2 qM
  have e6 : Ma X w t (uOf θ th) 2 = wl2 w 0 X f6 := rfl
  have e5 : Ma X w t (uOf θ th) 1 = wl2 w 0 X f5 := rfl
  rw [e6, e5]
  linarith

/-- Two integrations by parts on the feedback transport term `-G (x th₃ + 2 th₂)`. -/
theorem gx_bound {X p1 p2 gx G : ℝ} (hX : 0 ≤ X) {w t ω ω1 ω2 A A1 A2 R v2 : ℝ → ℝ} {u th : ℕ → ℝ → ℝ}
    (hW : W4 X w t ω ω1 ω2 p1 p2) (hu : Jet 5 X u) (hb : Jet 5 X th)
    (hv2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt (u 5) (v2 x) (Ioi x) x) (bv : BM X v2)
    (dω : ∀ x ∈ Icc 0 X, HasDerivAt ω (ω1 x) x) (cω1 : ContinuousOn ω1 (Icc 0 X))
    (dω1 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt ω1 (ω2 x) (Ioi x) x) (bω2 : BM X ω2)
    (u40 : u 4 0 = 0) (q2 : th 2 0 = 0) (ωX : ω X = 0) (ω1X : ω1 X = 0)
    (hI : IntervalIntegrable (I4 ω ω1 ω2 A A1 A2 (fun x => R x - G * (x * th 3 x + 2 * th 2 x)) v2 u) volume 0 X)
    (hgx : wl2 w 0 X (fun x => t x ^ 4 * (x * th 5 x + 4 * th 4 x)) ≤ gx) :
    IntervalIntegrable (I4 ω ω1 ω2 A A1 A2 R v2 u) volume 0 X ∧
      ∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 (fun x => R x - G * (x * th 3 x + 2 * th 2 x)) v2 u x ≤
        (∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 R v2 u x) + |G| * gx * wl2 w 0 X (fun x => t x ^ 4 * u 4 x) := by
  have cω : ContinuousOn ω (Icc 0 X) := fun x hx => (dω x hx).continuousAt.continuousWithinAt
  have wc := hW.wc
  have wn := hW.wn
  have tc := hW.tc
  have u4 := hu.cont (j := 4) (by norm_num)
  have u5 := hu.cont (j := 5) le_rfl
  have b2 := hb.cont (j := 2) (by norm_num)
  have b3 := hb.cont (j := 3) (by norm_num)
  have b4 := hb.cont (j := 4) (by norm_num)
  have b5 := hb.cont (j := 5) le_rfl
  set f : ℝ → ℝ := fun x => x * th 3 x + 2 * th 2 x
  set f1 : ℝ → ℝ := fun x => x * th 4 x + 3 * th 3 x
  set f2 : ℝ → ℝ := fun x => x * th 5 x + 4 * th 4 x
  set L : ℝ → ℝ := fun x => (ω2 x * u 4 x + 2 * ω1 x * u 5 x + ω x * v2 x) * f x
  set K : ℝ → ℝ := fun x => ω x * u 4 x * f2 x
  have bc : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 X) → BM X g := fun h => BM.of_cont h
  have cf : ContinuousOn f (Icc 0 X) := by unfold f; fun_prop
  have cf1 : ContinuousOn f1 (Icc 0 X) := by unfold f1; fun_prop
  have cf2 : ContinuousOn f2 (Icc 0 X) := by unfold f2; fun_prop
  have bL : BM X L :=
    (((bω2.mul (bc u4)).add (bc (by fun_prop : ContinuousOn (fun x => 2 * ω1 x * u 5 x) (Icc 0 X)))).add ((bc cω).mul bv)).mul (bc cf)
  have bK : BM X K := bc (by unfold K; fun_prop)
  have eI : I4 ω ω1 ω2 A A1 A2 R v2 u = fun x => I4 ω ω1 ω2 A A1 A2 (fun x => R x - G * f x) v2 u x + G * L x := by
    funext x; unfold I4 L f; ring
  have hI0 : IntervalIntegrable (I4 ω ω1 ω2 A A1 A2 R v2 u) volume 0 X := eI ▸ hI.add ((bL.ii hX).const_mul G)
  have eInt : (∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 (fun x => R x - G * f x) v2 u x) =
      (∫ x in (0 : ℝ)..X, I4 ω ω1 ω2 A A1 A2 R v2 u x) - G * ∫ x in (0 : ℝ)..X, L x := by
    have := intervalIntegral.integral_add hI ((bL.ii hX).const_mul G)
    rw [← eI, intervalIntegral.integral_const_mul] at this
    linarith
  have df : ∀ x ∈ Icc 0 X, HasDerivAt f (f1 x) x := fun x hx =>
    (((hasDerivAt_id x).mul (hb.der 3 (by norm_num) x hx)).add ((hb.der 2 (by norm_num) x hx).const_mul 2)).congr_deriv (by simp only [f1, id]; ring)
  have df1 : ∀ x ∈ Icc 0 X, HasDerivAt f1 (f2 x) x := fun x hx =>
    (((hasDerivAt_id x).mul (hb.der 4 (by norm_num) x hx)).add ((hb.der 3 (by norm_num) x hx).const_mul 3)).congr_deriv (by simp only [f2, id]; ring)
  have fl := flux_int hX (F := fun x => (ω1 x * u 4 x + ω x * u 5 x) * f x - ω x * u 4 x * f1 x) (f := fun x => L x - K x) (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have w0 := (dω x hx').hasDerivWithinAt (s := Ioi x)
      have w1 := dω1 x hx
      have d4 := (hu.der 4 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have d5 := hv2 x hx
      have g0 := (df x hx').hasDerivWithinAt (s := Ioi x)
      have g1 := (df1 x hx').hasDerivWithinAt (s := Ioi x)
      exact ((((w1.mul d4).add (w0.mul d5)).mul g0).sub ((w0.mul d4).mul g1)).congr_deriv (by simp only [Pi.mul_apply, Pi.add_apply, L, K]; ring))
    (bL.sub bK).int (by simp [f, u40, q2, ωX, ω1X])
  rw [intervalIntegral.integral_sub (bL.ii hX) (bK.ii hX)] at fl
  have eLK : (∫ x in (0 : ℝ)..X, L x) = ∫ x in (0 : ℝ)..X, K x := sub_eq_zero.1 fl
  have bU4 : BM X (fun x => t x ^ 4 * u 4 x) := bc (by fun_prop)
  have bF2 : BM X (fun x => t x ^ 4 * f2 x) := bc (by fun_prop)
  have cs := cs4 hX wc wn bU4 bF2
  have hK : |∫ x in (0 : ℝ)..X, K x| ≤ gx * wl2 w 0 X (fun x => t x ^ 4 * u 4 x) := by
    refine (abs_integral_le_integral_abs hX).trans ((le_trans (le_of_eq ?_) cs).trans ?_)
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX] at hx
      show |ω x * u 4 x * f2 x| = w x * |(t x ^ 4 * u 4 x) * (t x ^ 4 * f2 x)|
      rw [hW.eω x hx, show w x * t x ^ 8 * u 4 x * f2 x = w x * ((t x ^ 4 * u 4 x) * (t x ^ 4 * f2 x)) by ring, abs_mul, abs_of_nonneg (wn x hx)]
    · rw [mul_comm gx]; exact mul_le_mul_of_nonneg_left hgx (wl2_nonneg _ _ _ _)
  have hGK : -(G * ∫ x in (0 : ℝ)..X, L x) ≤ |G| * gx * wl2 w 0 X (fun x => t x ^ 4 * u 4 x) := by
    rw [eLK, mul_assoc]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hK (abs_nonneg G)
  exact ⟨hI0, by linarith [eInt, hGK]⟩

/-! ### The ratio chain -/

/-- `M_a² ≤ M_{a-1} M_{a+1} + s M_{a-1} M_a` with the weight `P = w t^{2m}`. -/
theorem interp4 {X s : ℝ} (hX : 0 ≤ X) {w t P P1 f0 f1 f2 : ℝ → ℝ} {m : ℕ} (wc : ContinuousOn w (Icc 0 X)) (wn : ∀ x ∈ Icc 0 X, 0 ≤ w x)
    (tc : ContinuousOn t (Icc 0 X)) (tn : ∀ x ∈ Icc 0 X, 0 ≤ t x) (eP : ∀ x ∈ Icc 0 X, P x = w x * t x ^ (2 * (m + 1)))
    (dP : ∀ x ∈ Icc 0 X, HasDerivAt P (P1 x) x) (cP1 : ContinuousOn P1 (Icc 0 X)) (hP : ∀ x ∈ Icc 0 X, |P1 x| ≤ s * (w x * t x ^ (2 * m + 1)))
    (s0 : 0 ≤ s) (c0 : ContinuousOn f0 (Icc 0 X)) (c1 : ContinuousOn f1 (Icc 0 X)) (b2 : BM X f2)
    (d0 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt f0 (f1 x) (Ioi x) x) (d1 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt f1 (f2 x) (Ioi x) x)
    (h0 : f0 0 * f1 0 = 0) (PX : P X = 0) :
    wl2 w 0 X (fun x => t x ^ (m + 1) * f1 x) ^ 2 ≤ wl2 w 0 X (fun x => t x ^ m * f0 x) * wl2 w 0 X (fun x => t x ^ (m + 2) * f2 x)
      + s * wl2 w 0 X (fun x => t x ^ m * f0 x) * wl2 w 0 X (fun x => t x ^ (m + 1) * f1 x) := by
  have wb := BM.of_cont wc
  have cP : ContinuousOn P (Icc 0 X) := fun x hx => (dP x hx).continuousAt.continuousWithinAt
  have tp : ∀ n : ℕ, BM X (fun x => t x ^ n) := fun n => BM.of_cont (tc.pow n)
  have B0 := (tp m).mul (BM.of_cont c0)
  have B1 := (tp (m + 1)).mul (BM.of_cont c1)
  have B2 := (tp (m + 2)).mul b2
  have bf : BM X (fun x => P1 x * f0 x * f1 x + P x * f1 x ^ 2 + P x * f0 x * f2 x) :=
    (BM.of_cont (by fun_prop : ContinuousOn (fun x => P1 x * f0 x * f1 x + P x * f1 x ^ 2) (Icc 0 X))).add ((BM.of_cont (cP.mul c0)).mul b2)
  have key := flux_int hX (F := fun x => P x * f0 x * f1 x) (f := fun x => P1 x * f0 x * f1 x + P x * f1 x ^ 2 + P x * f0 x * f2 x) (by fun_prop)
    (fun x hx => ((((dP x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).mul (d0 x hx)).mul (d1 x hx)).congr_deriv (by simp only [Pi.mul_apply]; ring))
    bf.int (by simp only [PX, zero_mul, mul_assoc, h0, mul_zero])
  have i1 := (wb.mul B1.sq).ii hX
  have i2 := (wb.mul (B0.mul B2).abs).ii hX
  have i3 := (wb.mul (B0.mul B1).abs).ii hX
  have mm := intervalIntegral.integral_mono_on hX i1 (((bf.ii hX).add i2).add (i3.const_mul s)) fun x hx => by
    show w x * (t x ^ (m + 1) * f1 x) ^ 2 ≤ (P1 x * f0 x * f1 x + P x * f1 x ^ 2 + P x * f0 x * f2 x) + w x * |t x ^ m * f0 x * (t x ^ (m + 2) * f2 x)|
      + s * (w x * |t x ^ m * f0 x * (t x ^ (m + 1) * f1 x)|)
    have W := wn x hx
    have T := tn x hx
    have e1 : w x * (t x ^ (m + 1) * f1 x) ^ 2 = P x * f1 x ^ 2 := by rw [eP x hx]; ring
    have e2 : -(P x * f0 x * f2 x) ≤ w x * |t x ^ m * f0 x * (t x ^ (m + 2) * f2 x)| := by
      have : P x * f0 x * f2 x = w x * (t x ^ m * f0 x * (t x ^ (m + 2) * f2 x)) := by rw [eP x hx]; ring
      rw [this, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) W
    have e3 : -(P1 x * f0 x * f1 x) ≤ s * (w x * |t x ^ m * f0 x * (t x ^ (m + 1) * f1 x)|) := by
      refine (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      refine (mul_le_mul_of_nonneg_right (hP x hx) (abs_nonneg _)).trans (le_of_eq ?_)
      simp only [abs_mul, abs_of_nonneg (pow_nonneg T _)]; ring
    linarith
  rw [intervalIntegral.integral_add ((bf.ii hX).add i2) (i3.const_mul s), intervalIntegral.integral_add (bf.ii hX) i2, key,
    intervalIntegral.integral_const_mul, ← wl2_sq hX wn] at mm
  have c1' := cs4 hX wc wn B0 B2
  have c2' := mul_le_mul_of_nonneg_left (cs4 hX wc wn B0 B1) s0
  linarith

/-- info: 'CWFlow.Hairclip.P2.src_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_bound
/-- info: 'CWFlow.Hairclip.P2.interp4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp4

end CWFlow.Hairclip.P2
