import CWFlow.Hairclip.P2T.Assemble
import CWFlow.Hairclip.Toolkit.WL2
import CWFlow.Hairclip.Cert4Split.Statements

/-!
# P2T 10: from weighted norms of the angle error to `Near` (T1 and the pointwise bounds of `P2NEW/PROOF_v3.md` §7), and `Cert4P2`

`EnergyOut`: the statement the energy argument has to deliver (weighted `L²` norms of `u^{(a)}`, `a ≤ 4`, at the final time, or the second
alternative of `Cert4P2`). `cert4P2_of_energy`: `EnergyOut` + certificates ⇒ `Cert4P2`.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Interval

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Curve CWFlow.Hairclip Step3 MeasureTheory K6 Toolkit U1P

/-- `(∫ |f|)² ≤ ∫ W⁻¹ · ∫ W f²`. -/
theorem cs_weight {p q : ℝ} (hpq : p ≤ q) {W f : ℝ → ℝ} (hW : ContinuousOn W (Icc p q)) (hW0 : ∀ x ∈ Icc p q, 0 < W x)
    (hf : ContinuousOn f (Icc p q)) : (∫ x in p..q, |f x|) ^ 2 ≤ (∫ x in p..q, (W x)⁻¹) * ∫ x in p..q, W x * f x ^ 2 := by
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq
  have i0 : IntervalIntegrable (fun x => (W x)⁻¹) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact hW.inv₀ fun x hx => (hW0 x hx).ne')
  have i1 : IntervalIntegrable (fun x => |f x|) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact hf.abs)
  have i2 : IntervalIntegrable (fun x => W x * f x ^ 2) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact hW.mul (hf.pow 2))
  have key : ∀ s : ℝ, 0 ≤ (∫ x in p..q, (W x)⁻¹) * (s * s) + (-2 * ∫ x in p..q, |f x|) * s + ∫ x in p..q, W x * f x ^ 2 := fun s => by
    have h1 : 0 ≤ ∫ x in p..q, ((s * s) * (W x)⁻¹ + (-2 * s) * |f x| + W x * f x ^ 2) := by
      refine intervalIntegral.integral_nonneg hpq fun x hx => ?_
      have hw := hW0 x hx
      have : (s * s) * (W x)⁻¹ + (-2 * s) * |f x| + W x * f x ^ 2 = (W x)⁻¹ * (s - W x * |f x|) ^ 2 := by
        rw [← sq_abs (f x)]; field_simp; ring
      rw [this]; positivity
    rw [intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _)) i2, intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **Cell Sobolev**: `f(x)² ≤ A²/h + 2AB` on a cell of length `h` with `∫f² ≤ A²`, `∫f′² ≤ B²`. -/
theorem cell_sob {p q A B : ℝ} (hpq : p < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f f' : ℝ → ℝ} (hf : ∀ x ∈ Icc p q, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc p q)) (h0 : ∫ x in p..q, f x ^ 2 ≤ A ^ 2) (h1 : ∫ x in p..q, f' x ^ 2 ≤ B ^ 2) {x : ℝ} (hx : x ∈ Icc p q) :
    f x ^ 2 ≤ A ^ 2 / (q - p) + 2 * A * B := by
  have hfc : ContinuousOn f (Icc p q) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq.le
  have hh : 0 < q - p := sub_pos.2 hpq
  -- a point where f² is at most its mean
  obtain ⟨z, hz, hzm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le) (hfc.pow 2)
  have i0 : IntervalIntegrable (fun x => f x ^ 2) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact hfc.pow 2)
  have e1 : (q - p) * f z ^ 2 ≤ A ^ 2 := by
    refine le_trans ?_ h0
    have := intervalIntegral.integral_mono_on hpq.le (intervalIntegrable_const (c := f z ^ 2)) i0 fun x hx => hzm hx
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have ip : IntervalIntegrable (fun x => |f x * f' x|) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact (hfc.mul hf').abs)
  have e2 : |f x ^ 2 - f z ^ 2| ≤ 2 * ∫ x in p..q, |f x * f' x| := by
    have hsub : uIcc z x ⊆ Icc p q := by rw [← hu] at hz hx ⊢; exact uIcc_subset_uIcc hz hx
    have h2 : ∫ y in z..x, 2 * (f y * f' y) = f x ^ 2 - f z ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => ((hf y (hsub hy)).pow 2).congr_deriv (by push_cast; ring))
        (ContinuousOn.intervalIntegrable ((continuousOn_const.mul (hfc.mul hf')).mono hsub))
    have hI : Ι z x ⊆ Ι p q := by
      rw [uIoc, uIoc_of_le hpq.le]; exact Ioc_subset_Ioc (le_min hz.1 hx.1) (max_le hz.2 hx.2)
    have h3 : abs (∫ y in z..x, f y * f' y) ≤ abs (∫ y in z..x, abs (f y * f' y)) := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_abs_integral_norm (f := fun y => f y * f' y) (a := z) (b := x) (μ := volume)
    rw [← h2, intervalIntegral.integral_const_mul, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) two_pos.le
    refine (intervalIntegral.abs_integral_mono_interval hI (Eventually.of_forall fun y => abs_nonneg _) ip).trans_eq ?_
    exact abs_of_nonneg (intervalIntegral.integral_nonneg hpq.le fun y _ => abs_nonneg _)
  have e3 : (∫ x in p..q, |f x * f' x|) ≤ A * B := by
    have i1 : IntervalIntegrable (fun x => f' x ^ 2) volume p q := ContinuousOn.intervalIntegrable (by rw [hu]; exact hf'.pow 2)
    have key : ∀ s : ℝ, 0 ≤ (∫ x in p..q, f x ^ 2) * (s * s) + (-2 * ∫ x in p..q, |f x * f' x|) * s + ∫ x in p..q, f' x ^ 2 := fun s => by
      have h1 : 0 ≤ ∫ x in p..q, ((s * s) * f x ^ 2 + (-2 * s) * |f x * f' x| + f' x ^ 2) := by
        refine intervalIntegral.integral_nonneg hpq.le fun x _ => ?_
        have : (s * s) * f x ^ 2 + (-2 * s) * |f x * f' x| + f' x ^ 2 = (s * |f x| - |f' x|) ^ 2 := by
          rw [abs_mul, ← sq_abs (f x), ← sq_abs (f' x)]; ring
        rw [this]; positivity
      rw [intervalIntegral.integral_add ((i0.const_mul _).add (ip.const_mul _)) i1, intervalIntegral.integral_add (i0.const_mul _) (ip.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      linarith
    have hd := discrim_le_zero key
    unfold discrim at hd
    have n0 : 0 ≤ ∫ x in p..q, f x ^ 2 := intervalIntegral.integral_nonneg hpq.le fun x _ => sq_nonneg _
    have n1 : 0 ≤ ∫ x in p..q, f' x ^ 2 := intervalIntegral.integral_nonneg hpq.le fun x _ => sq_nonneg _
    refine abs_le_of_sq_le_sq' (?_ : _ ≤ (A * B) ^ 2) (mul_nonneg hA hB) |>.2
    rw [mul_pow]
    have := mul_le_mul h0 h1 n1 (sq_nonneg A)
    nlinarith
  have e4 : f z ^ 2 ≤ A ^ 2 / (q - p) := by rw [le_div_iff₀ hh]; linarith
  linarith [(abs_le.1 e2).2]

/-- **Certificate of the pointwise bounds** (`P2NEW/PROOF_v3.md` §7, T1 of §9b): base jets, weights `W a`, norms `n a` ⇒ `U`, `dg`, windows. -/
structure NormCert (b : Base) (W : ℕ → ℝ → ℝ) (n : ℕ → ℝ) (cK cC cF : CylData) : Prop where
  XB_nn : 0 ≤ b.XB
  ft_der : ∀ j < 4, ∀ x ∈ Icc 0 b.XB, HasDerivAt (b.ft j) (b.ft (j + 1) x) x
  ft_cont : ContinuousOn (b.ft 4) (Icc 0 b.XB)
  gt_zero : b.gt 0 = 0
  gt_der : ∀ x ∈ Icc 0 b.XB, HasDerivAt b.gt (Complex.exp ((b.ft 0 x : ℂ) * Complex.I)) x
  W_cont : ∀ a ≤ 4, ContinuousOn (W a) (Icc 0 b.XB)
  W_pos : ∀ a ≤ 4, ∀ x ∈ Icc 0 b.XB, 0 < W a x
  n_nn : ∀ a ≤ 4, 0 ≤ n a
  pos : ∀ x ∈ Icc 0 b.XB, 0 ≤ b.dg x ∧ (∫ s in (0 : ℝ)..x, (W 0 s)⁻¹) * n 0 ^ 2 ≤ b.dg x ^ 2
  jet : ∀ j ≤ 3, ∀ x ∈ Icc 0 b.XB, ∃ p q m m' : ℝ, p < q ∧ x ∈ Icc p q ∧ Icc p q ⊆ Icc 0 b.XB ∧ 0 < m ∧ 0 < m' ∧
    (∀ y ∈ Icc p q, m ^ 2 ≤ W j y ∧ m' ^ 2 ≤ W (j + 1) y) ∧ 0 ≤ b.U j x ∧
    (n j / m) ^ 2 / (q - p) + 2 * (n j / m) * (n (j + 1) / m') ≤ b.U j x ^ 2
  L2 : ∀ c ∈ [cK, cC, cF], 0 ≤ c.G ∧ ∀ xc ∈ Icc c.a c.b, Icc (xc - c.G) (xc + c.G) ⊆ Icc 0 b.XB ∧ ∃ m s : ℝ, 0 < m ∧ 0 ≤ s ∧
    (∀ y ∈ Icc (xc - c.G) (xc + c.G), m ^ 2 ≤ W 4 y) ∧ ∫ x in (xc - c.G)..(xc + c.G), b.ft 4 x ^ 2 ≤ s ^ 2 ∧ (s + n 4 / m) ^ 2 ≤ c.e3

/-- `∫ f² ≤ (n/m)²` on a sub-interval where `W ≥ m²`. -/
theorem drop_weight {X p q m N : ℝ} {W f : ℝ → ℝ} (hX : 0 ≤ X) (hpq : p ≤ q) (hsub : Icc p q ⊆ Icc 0 X) (hm : 0 < m) (hWm : ∀ y ∈ Icc p q, m ^ 2 ≤ W y)
    (hW : ContinuousOn W (Icc 0 X)) (hW0 : ∀ x ∈ Icc 0 X, 0 < W x) (hf : ContinuousOn f (Icc 0 X))
    (h : ∫ x in (0 : ℝ)..X, W x * f x ^ 2 ≤ N ^ 2) : ∫ x in p..q, f x ^ 2 ≤ (N / m) ^ 2 := by
  have hc : ContinuousOn (fun x => W x * f x ^ 2) (Icc 0 X) := hW.mul (hf.pow 2)
  have hp := hsub ⟨le_rfl, hpq⟩
  have hq := hsub ⟨hpq, le_rfl⟩
  have i1 : IntervalIntegrable (fun x => W x * f x ^ 2) volume p q := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hpq]; exact hc.mono hsub)
  have i2 : IntervalIntegrable (fun x => m ^ 2 * f x ^ 2) volume p q :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hpq]; exact continuousOn_const.mul ((hf.pow 2).mono hsub))
  have h1 : ∫ x in p..q, m ^ 2 * f x ^ 2 ≤ ∫ x in p..q, W x * f x ^ 2 :=
    intervalIntegral.integral_mono_on hpq i2 i1 fun x hx => mul_le_mul_of_nonneg_right (hWm x hx) (sq_nonneg _)
  have h2 : ∫ x in p..q, W x * f x ^ 2 ≤ ∫ x in (0 : ℝ)..X, W x * f x ^ 2 := by
    refine intervalIntegral.integral_mono_interval hp.1 hpq hq.2 ?_ (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hX]; exact hc))
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    exact mul_nonneg (hW0 x (Ioc_subset_Icc_self hx)).le (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- **T1 and the pointwise bounds**: weighted norms of the angle error ⇒ `Near`. -/
theorem near_of_norms {b : Base} {W : ℕ → ℝ → ℝ} {n : ℕ → ℝ} {cK cC cF : CylData} (N : NormCert b W n cK cC cF) {X1 : ℝ}
    {c : ℝ → ℂ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c 1 P φ) (h0 : c (P 0) = 0) {l : ℝ} (hl : X1 ≤ l ∧ l ≤ cF.b)
    (hE : ∀ a ≤ 4, ∫ x in (0 : ℝ)..b.XB, W a x * (φ a x - b.ft a x) ^ 2 ≤ n a ^ 2) : Near b X1 (W 3) (n 3) cK cC cF φ (fun x => c (P x)) l := by
  have hφ : ∀ j, Continuous (φ j) := fun j => continuous_iff_continuousAt.2 fun x => (A.jet j x).continuousAt
  have hft : ∀ j ≤ 4, ContinuousOn (b.ft j) (Icc 0 b.XB) := fun j hj => by
    rcases Nat.lt_or_ge j 4 with h | h
    · exact fun x hx => (N.ft_der j h x hx).continuousAt.continuousWithinAt
    · rw [show j = 4 by omega]; exact N.ft_cont
  have hu : ∀ j ≤ 4, ContinuousOn (fun x => φ j x - b.ft j x) (Icc 0 b.XB) := fun j hj => (hφ j).continuousOn.sub (hft j hj)
  refine ⟨fun x hx => ⟨hx.1, hx.2, fun j hj => ?_, ?_⟩, hl, fun cd hcd xc hxc _ => ?_, N.n_nn 3 (by norm_num),
    fun x hx => (N.W_pos 3 (by norm_num) x hx).le, (N.W_cont 3 (by norm_num)).mul ((hu 3 (by norm_num)).pow 2), hE 3 (by norm_num)⟩
  · obtain ⟨p, q, m, m', hpq, hxp, hsub, hm, hm', hW, hU, hb⟩ := N.jet j hj x hx
    have h1 := drop_weight N.XB_nn hpq.le hsub hm (fun y hy => (hW y hy).1) (N.W_cont j (by omega)) (N.W_pos j (by omega)) (hu j (by omega)) (hE j (by omega))
    have h2 := drop_weight N.XB_nn hpq.le hsub hm' (fun y hy => (hW y hy).2) (N.W_cont (j + 1) (by omega)) (N.W_pos (j + 1) (by omega))
      (hu (j + 1) (by omega)) (hE (j + 1) (by omega))
    have h3 := cell_sob hpq (div_nonneg (N.n_nn j (by omega)) hm.le) (div_nonneg (N.n_nn (j + 1) (by omega)) hm'.le)
      (fun y hy => (A.jet j y).sub (N.ft_der j (by omega) y (hsub hy))) ((hu (j + 1) (by omega)).mono hsub) h1 h2 hxp
    exact abs_le_of_sq_le_sq (h3.trans hb) hU
  · have hx' : Icc 0 x ⊆ Icc 0 b.XB := Icc_subset_Icc_right hx.2
    have hW0 := (N.W_cont 0 (by norm_num)).mono hx'
    have cg : ContinuousOn (fun s => φ 0 s - b.ft 0 s) (Icc 0 x) := (hu 0 (by norm_num)).mono hx'
    have h1 := cs_weight hx.1 hW0 (fun s hs => N.W_pos 0 (by norm_num) s (hx' hs)) cg
    have h2 : ∫ s in (0 : ℝ)..x, W 0 s * (φ 0 s - b.ft 0 s) ^ 2 ≤ n 0 ^ 2 := by
      refine le_trans ?_ (hE 0 (by norm_num))
      refine intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 ?_
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le N.XB_nn]; exact (N.W_cont 0 (by norm_num)).mul ((hu 0 (by norm_num)).pow 2)))
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
        mul_nonneg (N.W_pos 0 (by norm_num) s (Ioc_subset_Icc_self hs)).le (sq_nonneg _))
    have hd : ∀ s ∈ Icc 0 x, HasDerivAt (fun s => c (P s) - b.gt s) (Complex.exp ((φ 0 s : ℂ) * Complex.I) - Complex.exp ((b.ft 0 s : ℂ) * Complex.I)) s :=
      fun s hs => ((A.tan s).congr_deriv (by push_cast; ring)).sub (N.gt_der s (hx' hs))
    have cE : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 x) → ContinuousOn (fun s => Complex.exp ((f s : ℂ) * Complex.I)) (Icc 0 x) := fun hf =>
      Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hf).mul continuousOn_const)
    have h3 : ∫ s in (0 : ℝ)..x, (Complex.exp ((φ 0 s : ℂ) * Complex.I) - Complex.exp ((b.ft 0 s : ℂ) * Complex.I)) = c (P x) - b.gt x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le hx.1] at hs))
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.1]; exact (cE (hφ 0).continuousOn).sub (cE ((hft 0 (by norm_num)).mono hx')))), h0, N.gt_zero]
      ring
    rw [← h3]
    have h4 : ‖∫ s in (0 : ℝ)..x, (Complex.exp ((φ 0 s : ℂ) * Complex.I) - Complex.exp ((b.ft 0 s : ℂ) * Complex.I))‖ ≤ ∫ s in (0 : ℝ)..x, |φ 0 s - b.ft 0 s| := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall fun s _ => ?_)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.1]; exact cg.abs))
      have e : Complex.exp ((φ 0 s : ℂ) * Complex.I) - Complex.exp ((b.ft 0 s : ℂ) * Complex.I)
          = Complex.exp ((b.ft 0 s : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((φ 0 s - b.ft 0 s : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine h4.trans (abs_le_of_sq_le_sq' ?_ (N.pos x hx).1).2
    have i0 : 0 ≤ ∫ s in (0 : ℝ)..x, (W 0 s)⁻¹ :=
      intervalIntegral.integral_nonneg hx.1 fun s hs => inv_nonneg.2 (N.W_pos 0 (by norm_num) s (hx' hs)).le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 i0).trans (N.pos x hx).2)
  · obtain ⟨hG, h1⟩ := N.L2 cd hcd
    obtain ⟨hsub, m, s, hm, hs, hW, h2, h3⟩ := h1 xc hxc
    have hpq : xc - cd.G ≤ xc + cd.G := by linarith
    have h4 := drop_weight N.XB_nn hpq hsub hm hW (N.W_cont 4 le_rfl) (N.W_pos 4 le_rfl) (hu 4 le_rfl) (hE 4 le_rfl)
    refine le_trans ?_ h3
    have hn := div_nonneg (N.n_nn 4 le_rfl) hm.le
    have c1 := (hft 4 le_rfl).mono hsub
    have c2 := (hu 4 le_rfl).mono hsub
    have iI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (xc - cd.G) (xc + cd.G)) → IntervalIntegrable f volume (xc - cd.G) (xc + cd.G) := fun hf =>
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hpq]; exact hf)
    have j1 := iI (c1.pow 2)
    have j2 := iI (c2.pow 2)
    have w0 : ∀ x ∈ Icc (xc - cd.G) (xc + cd.G), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) x := fun _ _ => zero_le_one
    have t := wl2_add_le (W := fun _ => 1) (f := b.ft 4) (g := fun x => φ 4 x - b.ft 4 x) hpq w0 (j1.congr fun x _ => by simp) (j2.congr fun x _ => by simp)
      ((iI (c1.mul c2)).congr fun x _ => by simp)
    have t1 : wl2 (fun _ => 1) (xc - cd.G) (xc + cd.G) (b.ft 4) ≤ s := wl2_le_of_sq_le hs (by simpa only [one_mul] using h2)
    have t2 : wl2 (fun _ => 1) (xc - cd.G) (xc + cd.G) (fun x => φ 4 x - b.ft 4 x) ≤ n 4 / m := wl2_le_of_sq_le hn (by simpa only [one_mul] using h4)
    have t3 := pow_le_pow_left₀ (wl2_nonneg _ _ _ _) (t.trans (add_le_add t1 t2)) 2
    rw [wl2_sq hpq w0] at t3
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun x _ => ?_) t3
    simp only [one_mul]; ring

/-! ### `Cert4P2` -/

/-- **What the energy argument has to deliver** (P2NEW §§1–8, not proved here): for every smooth symmetric flow through `P1End`, either at some time
the angle error in the scale `l` satisfies the weighted `L²` bounds on `[0, XB]`, with `l ≤ lmax` and the far axis point in `[X1, Xm]`; or the
second alternative of `Cert4P2`. -/
def EnergyOut (b : Base) (W : ℕ → ℝ → ℝ) (n : ℕ → ℝ) (lmax X1 Xm : ℝ) : Prop :=
  ∀ (T : ℝ) (γ : ℝ × ℝ → ℂ), IsCDF (Ioo 0 T) γ → U1.SymAbout (Ioo 0 T) γ 0 → ∀ ts ∈ Ioo 0 T, Cert4Split.P1End (fun θ => γ (ts, θ)) →
    (∃ t ∈ Ioo 0 T, ∃ l, 0 < l ∧ l ≤ lmax ∧ (X1 ≤ -P2.aLen γ π (t, 0) / l ∧ -P2.aLen γ π (t, 0) / l ≤ Xm) ∧
      ∀ a ≤ 4, ∫ x in (0 : ℝ)..b.XB, W a x * (armJ γ t l a x - b.ft a x) ^ 2 ≤ n a ^ 2) ∨
    (T ≤ ts + (Cert4Split.dtP2_q : ℝ) ∧ ∃ C : ℝ, ∀ t ∈ Ico ts T, bendingEnergy (fun θ => γ (t, θ)) ≤ C)

/-- **The certificates of the hand-off** (C6): everything about explicit functions. -/
structure HandOffCert (S : Shrinker) (D : SlowData) (b : Base) (W : ℕ → ℝ → ℝ) (n : ℕ → ℝ) (lmax X1 Xm : ℝ) : Prop where
  ex : ∃ (q₀ : Fin 3 → ℝ) (R : ℝ) (Am : Matrix (Fin 3) (Fin 3) ℝ) (r δ η d0 d1 e wc we : ℝ → ℝ) (M MR : ℕ → ℝ → ℝ) (β X0 XL : ℝ) (cK cC cF : CylData),
    TipCert S D b q₀ R Am r δ η d0 d1 e wc we M ∧ RayCert S b q₀ R r δ β X0 XL X1 MR (W 3) (n 3) ∧ CylCert S b q₀ R X0 X1 cK cC cF ∧
    NormCert b W n cK cC cF ∧ Xm ≤ cF.b ∧ lmax * (q₀ 1 + R) ≤ 6.75e-5

/-- **Premise P2 from the energy argument and the certificates.** -/
theorem cert4P2_of_energy {S : Shrinker} {D : SlowData6} {b : Base} {W : ℕ → ℝ → ℝ} {n : ℕ → ℝ} {lmax X1 Xm : ℝ}
    (C : HandOffCert S D.toSlowData b W n lmax X1 Xm) (H : EnergyOut b W n lmax X1 Xm) : Cert4Split.Cert4P2 S D := by
  intro T γ h h0 ts hts hE
  obtain ⟨q₀, R, Am, r, δ, η, d0, d1, e, wc, we, M, MR, β, X0, XL, cK, cC, cF, CT, CR, CY, CN, hXm, hlam⟩ := C.ex
  rcases H T γ h h0 ts hts hE with ⟨t, ht, l, hl, hlm, ⟨f1, f2⟩, hn⟩ | h2
  swap
  · exact Or.inr h2
  left
  have hs := P2.symAbout_pi h h0
  have hT := tan_const h hs isPreconnected_Ioo hts ht (p1End_tan hE)
  have A : Arc (fun θ => (γ (t, θ) - γ (t, π)) / (l : ℂ)) 1 (armP γ t l) (armJ γ t l) := by
    have := (flowArc h hs ht hl hT).frame hl (γ (t, π)); rwa [div_self hl.ne'] at this
  have hN := near_of_norms CN A (by rw [armP_zero h ht l, sub_self, zero_div]) ⟨f1, f2.trans hXm⟩ hn
  obtain ⟨q, hq, P₁, u, θ, h', ϑ, e1, e2, hf, hH⟩ := handOff_of_near D.f3_cont CT CR CY h hs ht hl hT hN
  refine ⟨P₁, u, θ, h', ϑ, 0, by rw [e1]; exact ht.1, by rw [e1]; exact (ENNReal.ofReal_lt_ofReal_iff (hts.1.trans hts.2)).2 ht.2, ?_, hf, hH⟩
  have h1 := (dist_le_pi_dist q q₀ 1).trans (Metric.mem_closedBall.1 hq)
  rw [Real.dist_eq] at h1
  have h2 := CT.L_pos q hq
  rw [e2]
  calc l * q 1 ≤ lmax * (q₀ 1 + R) := mul_le_mul hlm (by linarith [(abs_le.1 h1).2]) h2.le (hl.le.trans hlm)
    _ ≤ _ := hlam

/-- info: 'CWFlow.Hairclip.P2T.near_of_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms near_of_norms
/-- info: 'CWFlow.Hairclip.P2T.cert4P2_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert4P2_of_energy

end CWFlow.Hairclip.P2T
