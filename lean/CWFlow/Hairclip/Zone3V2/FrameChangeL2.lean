import CWFlow.Hairclip.Zone3V2.FrameChangeCore

/-!
# Z0 / (A1): frame change, the pointwise bounds and the `L²` piece bound (Mathlib only)

Unit Z0P. Continues `FrameChangeCore.lean`: slope composition, the curvature identity, the pointwise bound
`|G‴| ≤ (1+s_c²)² (λ²|g‴(X)| + 3(s_c+s_m)k_c²)`, the change of variables `dx ≤ (√(1+s_m²)/λ) dX`, and the
Minkowski step, giving `‖G‴‖_{L²[p,q]} ≤ (1+s_c²)² ((1+s_m²)^{1/4} λ^{3/2} n + 3(s_c+s_m)k_c² √(q−p))`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.FC

/-! ### Slope composition -/

/-- `cos β − s_m sin β > 0`, `sin β ≥ 0`, and `tan(arctan s_m + β) = (s_m cos β + sin β)/(cos β − s_m sin β)`. -/
theorem angle_facts {β sm : ℝ} (hβ : 0 ≤ β) (hsm : 0 ≤ sm) (hlt : Real.arctan sm + β < π / 2) :
    0 < Real.cos β - sm * Real.sin β ∧ 0 ≤ Real.sin β ∧
    Real.tan (Real.arctan sm + β) = (sm * Real.cos β + Real.sin β) / (Real.cos β - sm * Real.sin β) := by
  have ha : 0 ≤ Real.arctan sm := Real.arctan_nonneg.mpr hsm
  have hcos : 0 < Real.cos (Real.arctan sm + β) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hr : 0 < √(1 + sm ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ec : Real.cos (Real.arctan sm + β) = (Real.cos β - sm * Real.sin β) / √(1 + sm ^ 2) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]; field_simp
  have es : Real.sin (Real.arctan sm + β) = (sm * Real.cos β + Real.sin β) / √(1 + sm ^ 2) := by
    rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]; field_simp
  have hpos : 0 < Real.cos β - sm * Real.sin β := by
    rw [ec] at hcos; exact (div_pos_iff_of_pos_right hr).mp hcos
  refine ⟨hpos, Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos]), ?_⟩
  rw [Real.tan_eq_sin_div_cos, ec, es]
  field_simp

/-- **Slope composition**: `D = c + s u > 0` and `|c u − s|/D ≤ tan(arctan s_m + β)`. -/
theorem slope_bound {c s u β sm : ℝ} (hβ : 0 ≤ β) (hsm : 0 ≤ sm) (hlt : Real.arctan sm + β < π / 2)
    (hc : Real.cos β ≤ c) (hs : |s| ≤ Real.sin β) (hu : |u| ≤ sm) :
    0 < c + s * u ∧ |c * u - s| / (c + s * u) ≤ Real.tan (Real.arctan sm + β) := by
  obtain ⟨hpos, hsb, ht⟩ := angle_facts hβ hsm hlt
  have hcb : sm * Real.sin β ≤ Real.cos β := by linarith
  have hsu : -(|s| * sm) ≤ s * u := by
    have h1 : |s * u| ≤ |s| * sm := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg s)
    linarith [neg_abs_le (s * u)]
  have hDlow : c - |s| * sm ≤ c + s * u := by linarith
  have hss : |s| * sm ≤ Real.sin β * sm := mul_le_mul_of_nonneg_right hs hsm
  have hcsb : Real.cos β - Real.sin β * sm ≤ c - |s| * sm := by linarith
  have hD : 0 < c + s * u := by nlinarith
  refine ⟨hD, ?_⟩
  have hc0 : 0 ≤ c := by nlinarith [mul_nonneg hsm hsb]
  have hnum : |c * u - s| ≤ c * sm + |s| := by
    calc |c * u - s| ≤ |c * u| + |s| := abs_sub _ _
      _ = c * |u| + |s| := by rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ c * sm + |s| := by nlinarith
  have k1 : Real.cos β * Real.sin β ≤ c * Real.sin β := mul_le_mul_of_nonneg_right hc hsb
  have k2 : |s| * Real.cos β ≤ Real.sin β * Real.cos β :=
    mul_le_mul_of_nonneg_right hs (by nlinarith [mul_nonneg hsm hsb])
  have hmid : (c * sm + |s|) * (Real.cos β - sm * Real.sin β) ≤
      (sm * Real.cos β + Real.sin β) * (c - |s| * sm) := by
    have e : (sm * Real.cos β + Real.sin β) * (c - |s| * sm) - (c * sm + |s|) * (Real.cos β - sm * Real.sin β)
        = (1 + sm ^ 2) * (c * Real.sin β - |s| * Real.cos β) := by ring
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + sm ^ 2) (by linarith : 0 ≤ c * Real.sin β - |s| * Real.cos β)]
  have hnn : 0 ≤ sm * Real.cos β + Real.sin β := by nlinarith [mul_nonneg hsm hsb]
  rw [ht, div_le_div_iff₀ hD hpos]
  calc |c * u - s| * (Real.cos β - sm * Real.sin β) ≤ (c * sm + |s|) * (Real.cos β - sm * Real.sin β) :=
        mul_le_mul_of_nonneg_right hnum hpos.le
    _ ≤ (sm * Real.cos β + Real.sin β) * (c - |s| * sm) := hmid
    _ ≤ (sm * Real.cos β + Real.sin β) * (c + s * u) := mul_le_mul_of_nonneg_left hDlow hnn

/-! ### Curvature identity and the pointwise third-derivative bound -/

theorem rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_one_add' hx (by norm_num)]

/-- `(1 + G′²) D² = 1 + u²`. -/
theorem q_id {c s u D g1 : ℝ} (hDd : D = c + s * u) (hcs : c ^ 2 + s ^ 2 = 1) (h1 : g1 * D = c * u - s) :
    (1 + g1 ^ 2) * D ^ 2 = 1 + u ^ 2 := by
  linear_combination (g1 * D + c * u - s) * h1 + (D + c + s * u) * hDd + (1 + u ^ 2) * hcs

/-- **Curvature identity** `G″/(1+G′²)^{3/2} = λ g″/(1+u²)^{3/2}`. -/
theorem curv_id {c s u D g1 g2 v lam : ℝ} (hD : 0 < D) (hDd : D = c + s * u) (hcs : c ^ 2 + s ^ 2 = 1)
    (h1 : g1 * D = c * u - s) (h2 : g2 * D ^ 3 = lam * v) :
    g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) = lam * (v / (1 + u ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hQ : 0 < 1 + g1 ^ 2 := by positivity
  have hQP := q_id hDd hcs h1
  have hsq : √(1 + g1 ^ 2) * D = √(1 + u ^ 2) := by
    rw [← hQP, Real.sqrt_mul hQ.le, Real.sqrt_sq hD.le]
  have hsQ : 0 < √(1 + g1 ^ 2) := Real.sqrt_pos.mpr hQ
  rw [rpow32 hQ.le, rpow32 (by positivity)]
  have e : (1 + u ^ 2) * √(1 + u ^ 2) = (1 + g1 ^ 2) * √(1 + g1 ^ 2) * D ^ 3 := by
    rw [← hsq, ← hQP]; ring
  rw [e, mul_div_assoc', ← h2]
  field_simp

/-- **Pointwise third-derivative bound.** -/
theorem g3_bound {c s u D g1 g2 g3 t v lam sc sm kc : ℝ} (hD : 0 < D) (hDd : D = c + s * u)
    (hcs : c ^ 2 + s ^ 2 = 1) (h1 : g1 * D = c * u - s) (h2 : g2 * D ^ 3 = lam * v)
    (h3 : g3 * D ^ 5 = lam ^ 2 * (t * D - 3 * s * v ^ 2)) (hsc : |g1| ≤ sc) (hsm : |u| ≤ sm)
    (hk : g2 ^ 2 ≤ kc ^ 2 * (1 + g1 ^ 2) ^ 3) :
    |g3| ≤ (1 + sc ^ 2) ^ 2 * (lam ^ 2 * |t| + 3 * (sc + sm) * kc ^ 2) := by
  set Q := 1 + g1 ^ 2 with hQdef
  set P := 1 + u ^ 2 with hPdef
  have hQ1 : 1 ≤ Q := by simp only [hQdef]; nlinarith [sq_nonneg g1]
  have hP1 : 1 ≤ P := by simp only [hPdef]; nlinarith [sq_nonneg u]
  have hQP : Q * D ^ 2 = P := q_id hDd hcs h1
  have hgu : (g1 - u) * D = -s * P := by simp only [hPdef]; linear_combination h1 - u * hDd
  have hsc0 : 0 ≤ sc := (abs_nonneg _).trans hsc
  have hsm0 : 0 ≤ sm := (abs_nonneg _).trans hsm
  have hQsc : Q ≤ 1 + sc ^ 2 := by
    have : g1 ^ 2 ≤ sc ^ 2 := by rw [← sq_abs g1]; exact pow_le_pow_left₀ (abs_nonneg _) hsc 2
    linarith
  have hD5 : 0 < D ^ 5 := by positivity
  -- |g3| D⁵ ≤ λ²|t| D + 3 λ² |s| v²
  have hA : |g3| * D ^ 5 ≤ lam ^ 2 * |t| * D + 3 * (|s| * (lam ^ 2 * v ^ 2)) := by
    have e : |g3| * D ^ 5 = lam ^ 2 * |t * D - 3 * s * v ^ 2| := by
      rw [← abs_of_pos hD5, ← abs_mul, h3, abs_mul, abs_of_nonneg (sq_nonneg lam)]
    rw [e]
    have : |t * D - 3 * s * v ^ 2| ≤ |t| * D + 3 * |s| * v ^ 2 := by
      calc |t * D - 3 * s * v ^ 2| ≤ |t * D| + |3 * s * v ^ 2| := abs_sub _ _
        _ = |t| * D + 3 * |s| * v ^ 2 := by
          rw [abs_mul, abs_of_pos hD, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg (sq_nonneg v)]
    nlinarith [sq_nonneg lam]
  -- first term: D ≤ Q² D⁵ since Q²D⁴ = P² ≥ 1
  have hT1 : lam ^ 2 * |t| * D ≤ lam ^ 2 * |t| * Q ^ 2 * D ^ 5 := by
    have hP2 : 1 ≤ Q ^ 2 * D ^ 4 := by
      have : Q ^ 2 * D ^ 4 = P ^ 2 := by rw [← hQP]; ring
      rw [this]; nlinarith
    have h0 : 0 ≤ lam ^ 2 * |t| * D := by positivity
    nlinarith
  -- second term: |s| λ² v² = |s| g2² D⁶ and |s| D g2² Q = |g1 − u| g2²
  have hT2 : |s| * (lam ^ 2 * v ^ 2) ≤ (sc + sm) * kc ^ 2 * Q ^ 2 * D ^ 5 := by
    have e1 : lam ^ 2 * v ^ 2 = g2 ^ 2 * D ^ 6 := by
      have : (lam * v) ^ 2 = (g2 * D ^ 3) ^ 2 := by rw [h2]
      linear_combination this
    have e2 : |s| * P = |g1 - u| * D := by
      have := congrArg abs hgu
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hD, abs_of_pos (by linarith : 0 < P)] at this
      linarith
    have e3 : |s| * D * g2 ^ 2 * Q = |g1 - u| * g2 ^ 2 := by
      have : |s| * D * g2 ^ 2 * Q * D = |g1 - u| * g2 ^ 2 * D := by
        calc |s| * D * g2 ^ 2 * Q * D = |s| * (Q * D ^ 2) * g2 ^ 2 := by ring
          _ = |s| * P * g2 ^ 2 := by rw [hQP]
          _ = |g1 - u| * g2 ^ 2 * D := by rw [e2]; ring
      exact mul_right_cancel₀ hD.ne' this
    have hgu' : |g1 - u| ≤ sc + sm := (abs_sub _ _).trans (add_le_add hsc hsm)
    have e4 : |g1 - u| * g2 ^ 2 ≤ (sc + sm) * (kc ^ 2 * Q ^ 3) :=
      mul_le_mul hgu' hk (sq_nonneg _) (by linarith)
    have hQ0 : 0 < Q := by linarith
    have e5 : |s| * D * g2 ^ 2 ≤ (sc + sm) * kc ^ 2 * Q ^ 2 := by
      have : |s| * D * g2 ^ 2 * Q ≤ (sc + sm) * kc ^ 2 * Q ^ 2 * Q := by
        rw [e3]; linarith [show (sc + sm) * (kc ^ 2 * Q ^ 3) = (sc + sm) * kc ^ 2 * Q ^ 2 * Q by ring]
      exact le_of_mul_le_mul_right this hQ0
    rw [e1]
    have hD5' : 0 ≤ D ^ 5 := hD5.le
    calc |s| * (g2 ^ 2 * D ^ 6) = (|s| * D * g2 ^ 2) * D ^ 5 := by ring
      _ ≤ ((sc + sm) * kc ^ 2 * Q ^ 2) * D ^ 5 := mul_le_mul_of_nonneg_right e5 hD5'
      _ = (sc + sm) * kc ^ 2 * Q ^ 2 * D ^ 5 := by ring
  have hmain : |g3| * D ^ 5 ≤ (Q ^ 2 * (lam ^ 2 * |t| + 3 * (sc + sm) * kc ^ 2)) * D ^ 5 := by
    nlinarith
  have hg3 : |g3| ≤ Q ^ 2 * (lam ^ 2 * |t| + 3 * (sc + sm) * kc ^ 2) := le_of_mul_le_mul_right hmain hD5
  have hQ2 : Q ^ 2 ≤ (1 + sc ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hQsc 2
  have hnn : 0 ≤ lam ^ 2 * |t| + 3 * (sc + sm) * kc ^ 2 := by positivity
  exact hg3.trans (mul_le_mul_of_nonneg_right hQ2 hnn)

/-! ### Integral steps -/

/-- Cauchy–Schwarz against `1` and Minkowski with a constant: from `|F| ≤ a + K₀` on `[p, q]` and
`∫ a² ≤ N²`, `‖F‖_{L²} ≤ N + K₀ √(q − p)`. -/
theorem l2_add_const {p q : ℝ} (hpq : p ≤ q) {F a : ℝ → ℝ} {K0 N : ℝ}
    (hF : ContinuousOn F (Icc p q)) (ha : ContinuousOn a (Icc p q))
    (hK0 : 0 ≤ K0) (hN : 0 ≤ N) (hpt : ∀ x ∈ Icc p q, |F x| ≤ a x + K0)
    (hA : ∫ x in p..q, a x ^ 2 ≤ N ^ 2) :
    √(∫ x in p..q, F x ^ 2) ≤ N + K0 * √(q - p) := by
  have hii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc p q) → IntervalIntegrable f volume p q := fun hf =>
    hf.intervalIntegrable_of_Icc hpq
  have ia : IntervalIntegrable a volume p q := hii ha
  have ia2 : IntervalIntegrable (fun x => a x ^ 2) volume p q := hii (ha.pow 2)
  set A := ∫ x in p..q, a x ^ 2
  set I := ∫ x in p..q, a x
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + (q - p) := by
    intro t
    have h1 : 0 ≤ ∫ x in p..q, (t * a x - 1) ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun x _ => sq_nonneg _
    have e : ∀ x, (t * a x - 1) ^ 2 = (t * t) * a x ^ 2 - (2 * t) * a x + 1 := fun x => by ring
    simp_rw [e] at h1
    rw [intervalIntegral.integral_add ((ia2.const_mul _).sub (ia.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (ia2.const_mul _) (ia.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h1
    simp only [smul_eq_mul, mul_one] at h1
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * (q - p) := by linarith
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hpq fun x _ => sq_nonneg _
  have hsA : √A ≤ N := by
    calc √A ≤ √(N ^ 2) := Real.sqrt_le_sqrt hA
      _ = N := Real.sqrt_sq hN
  have hI : I ≤ N * √(q - p) := by
    calc I ≤ |I| := le_abs_self I
      _ ≤ √(A * (q - p)) := Real.abs_le_sqrt hI2
      _ = √A * √(q - p) := Real.sqrt_mul hA0 _
      _ ≤ N * √(q - p) := mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _)
  have hsq : √(q - p) ^ 2 = q - p := Real.sq_sqrt (by linarith)
  have hFint : ∫ x in p..q, F x ^ 2 ≤ ∫ x in p..q, (a x + K0) ^ 2 := by
    refine intervalIntegral.integral_mono_on hpq (hii (hF.pow 2)) (hii ((ha.add continuousOn_const).pow 2))
      fun x hx => ?_
    rw [← sq_abs (F x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
  have e2 : ∫ x in p..q, (a x + K0) ^ 2 = A + 2 * K0 * I + K0 ^ 2 * (q - p) := by
    have e : ∀ x, (a x + K0) ^ 2 = a x ^ 2 + (2 * K0) * a x + K0 ^ 2 := fun x => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (ia2.add (ia.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add ia2 (ia.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hbound : ∫ x in p..q, F x ^ 2 ≤ (N + K0 * √(q - p)) ^ 2 := by
    rw [e2] at hFint
    nlinarith [mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * K0)]
  calc √(∫ x in p..q, F x ^ 2) ≤ √((N + K0 * √(q - p)) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = N + K0 * √(q - p) := Real.sqrt_sq (by positivity)

/-- **Change of variables** `x ↦ X(x)` with `1 ≤ M X′`: `∫_p^q T(X)² ≤ M ∫_{−1}^{1} T² ≤ M n²`. -/
theorem cov_bound {p q : ℝ} (hpq : p < q) {X X' T : ℝ → ℝ} {M n : ℝ} (hXc : ContinuousOn X (Icc p q))
    (hXd : ∀ x ∈ Icc p q, HasDerivWithinAt X (X' x) (Icc p q) x) (hX'c : ContinuousOn X' (Icc p q))
    (hmap : MapsTo X (Icc p q) (Icc (-1) 1)) (hmono : X p ≤ X q) (hT : ContinuousOn T (Icc (-1) 1))
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ Icc p q, 1 ≤ M * X' x) (hn : ∫ y in (-1 : ℝ)..1, T y ^ 2 ≤ n ^ 2) :
    ∫ x in p..q, T (X x) ^ 2 ≤ M * n ^ 2 := by
  have hTX : ContinuousOn (fun x => T (X x)) (Icc p q) := hT.comp hXc hmap
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq.le
  have hcv : (∫ x in p..q, ((fun y => T y ^ 2) ∘ X) x * X' x) = ∫ y in X p..X q, T y ^ 2 := by
    refine intervalIntegral.integral_comp_mul_deriv'' (by rwa [hu]) ?_ (by rwa [hu]) ?_
    · intro x hx
      rw [min_eq_left hpq.le, max_eq_right hpq.le] at hx
      have h1 := hXd x (Ioo_subset_Icc_self hx)
      exact (h1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
    · rw [hu]; exact (hT.pow 2).mono (mapsTo_iff_image_subset.mp hmap)
  have h1 : ∫ x in p..q, T (X x) ^ 2 ≤ ∫ x in p..q, M * (((fun y => T y ^ 2) ∘ X) x * X' x) := by
    refine intervalIntegral.integral_mono_on hpq.le ((hTX.pow 2).intervalIntegrable_of_Icc hpq.le)
      (((hTX.pow 2).mul hX'c).const_mul M |>.intervalIntegrable_of_Icc hpq.le) fun x hx => ?_
    simp only [Function.comp]
    have := hM x hx
    nlinarith [sq_nonneg (T (X x))]
  rw [intervalIntegral.integral_const_mul, hcv] at h1
  have h2 : ∫ y in X p..X q, T y ^ 2 ≤ ∫ y in (-1 : ℝ)..1, T y ^ 2 :=
    intervalIntegral.integral_mono_interval (hmap ⟨le_rfl, hpq.le⟩).1 hmono (hmap ⟨hpq.le, le_rfl⟩).2
      (Filter.Eventually.of_forall fun y => sq_nonneg (T y))
      ((hT.pow 2).intervalIntegrable_of_Icc (by norm_num))
  calc ∫ x in p..q, T (X x) ^ 2 ≤ M * ∫ y in X p..X q, T y ^ 2 := h1
    _ ≤ M * ∫ y in (-1 : ℝ)..1, T y ^ 2 := mul_le_mul_of_nonneg_left h2 hM0
    _ ≤ M * n ^ 2 := mul_le_mul_of_nonneg_left hn hM0

end CWFlow.Hairclip.Zone3V2.FC
