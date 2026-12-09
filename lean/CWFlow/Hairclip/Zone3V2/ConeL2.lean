import CWFlow.Hairclip.Zone3V2.ConeCase

/-!
# Zone III v2, unit Z5a (cone regime), part 9: tools for the assembly

Unit Z5AP. `exists_memberCyl` (the member cylinder exists), `chart_xi_bound` (the axial coordinate of a `t₁`
chart point in a member frame), `l2_split` (four adjacent segments), `strip_lo`, `strip_hi` (the strip segment
of the `L²` sum from `UFineStrip`'s indicator integral).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem exists_memberCyl (hγ : IsCDF I γ) {t₁ : ℝ} (ht : t₁ ∈ I) (θc L X : ℝ) (hL : 0 < L) (hX : 0 < X) :
    ∃ M : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc L X M := by
  have hd : deriv (fun θ => γ (t₁, θ)) θc ≠ 0 := hγ.reg t₁ ht θc
  refine ⟨⟨γ (t₁, θc), deriv (fun θ => γ (t₁, θ)) θc / (‖deriv (fun θ => γ (t₁, θ)) θc‖ : ℂ), L, X, ?_, hL, hX⟩,
    rfl, rfl, rfl, rfl⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 hd)]

/-- The axial coordinate of a `t₁` chart point in the frame of a member with centre `ϑ₁(y_K)`. -/
theorem chart_xi_bound (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1)
    {yK y Lrel X A : ℝ} (hyK : yK ∈ Icc yG0 700) (hy : y ∈ Icc yG0 700) (hA : 0 ≤ A)
    {K : Cyl} (hK : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yK) (Lrel * B.lam1) X K)
    (hq0 : 0 < (K.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(K.e * conj ((s : ℂ) * S.rayDir)).im| ≤ A * (K.e * conj ((s : ℂ) * S.rayDir)).re) :
    |K.xi (γ (B.t1, B.ϑ₁ y))| ≤ B.lam1 * (|y - yK| * (1 + A / 2)) := by
  have hl := pd_lam1 hP
  have hray := pd_ray hP
  set q := K.e * conj ((s : ℂ) * S.rayDir) with hqdef
  have hqn : ‖q‖ = 1 := by rw [hqdef, norm_mul, Complex.norm_conj, K.norm_e, norm_sD hs, one_mul]
  obtain ⟨-, hre1, him⟩ := unit_bounds hqn hA hq0 hq
  have hhd : DifferentiableOn ℝ (fun y => B.h (B.τ₁, y)) (Icc yG0 700) :=
    hray.h_contDiffOn.differentiableOn one_ne_zero
  have hmv : ‖B.h (B.τ₁, y) - B.h (B.τ₁, yK)‖ ≤ 1 / 2 * ‖y - yK‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_derivWithin_le hhd
      (fun z hz => by rw [Real.norm_eq_abs]; exact pd_slope hP z hz) hyK hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hz : γ (B.t1, B.ϑ₁ y) - K.z0 =
      (B.lam1 : ℂ) * (S.rayDir * (((y - yK : ℝ) : ℂ) +
        ((B.h (B.τ₁, y) - B.h (B.τ₁, yK) : ℝ) : ℂ) * Complex.I)) := by
    rw [hK.1]
    show γ (B.t1, B.ϑ₁ y) - γ (B.t1, B.ϑ₁ yK) = _
    rw [chart_pt hP hy, chart_pt hP hyK]
    unfold Shrinker.rayPt; push_cast; ring
  have hxi : K.xi (γ (B.t1, B.ϑ₁ y)) =
      B.lam1 * ((y - yK) * (S.rayDir * conj K.e).re -
        (B.h (B.τ₁, y) - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im) := by
    unfold Cyl.xi
    rw [hz]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> simp
  have hDe : S.rayDir * conj K.e = (s : ℂ) * conj q := by
    rw [hqdef, map_mul, Complex.conj_conj]
    linear_combination (-(S.rayDir * conj K.e)) * hs2
  have hDre : (S.rayDir * conj K.e).re = s * q.re := by rw [hDe]; simp [Complex.mul_re]
  have hDim : (S.rayDir * conj K.e).im = -(s * q.im) := by rw [hDe]; simp [Complex.mul_im]
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hre : |(S.rayDir * conj K.e).re| ≤ 1 := by
    rw [hDre, abs_mul, habs, one_mul, abs_of_pos hq0]; exact hre1
  have him' : |(S.rayDir * conj K.e).im| ≤ A := by
    rw [hDim, abs_neg, abs_mul, habs, one_mul]; exact him
  rw [hxi, abs_mul, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  have hb1 : |(y - yK) * (S.rayDir * conj K.e).re| ≤ |y - yK| := by
    rw [abs_mul]; nlinarith [abs_nonneg (y - yK)]
  have hb2 : |(B.h (B.τ₁, y) - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im| ≤ 1 / 2 * |y - yK| * A := by
    rw [abs_mul]; exact mul_le_mul hmv him' (abs_nonneg _) (by positivity)
  calc _ ≤ |(y - yK) * (S.rayDir * conj K.e).re| +
        |(B.h (B.τ₁, y) - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im| := abs_sub _ _
    _ ≤ |y - yK| + 1 / 2 * |y - yK| * A := add_le_add hb1 hb2
    _ = _ := by ring

/-! ### The `L²` sum over four adjacent segments -/

theorem l2_split {f : ℝ → ℝ} {X : ℝ} (hf : ContinuousOn f (Icc (-X) X)) {z1 z2 z3 : ℝ}
    (h1 : -X ≤ z1) (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h3 : z3 ≤ X) {A1 A2 A3 A4 : ℝ}
    (b1 : ∫ x in (-X)..z1, f x ≤ A1) (b2 : ∫ x in z1..z2, f x ≤ A2) (b3 : ∫ x in z2..z3, f x ≤ A3)
    (b4 : ∫ x in z3..X, f x ≤ A4) : ∫ x in (-X)..X, f x ≤ A1 + A2 + A3 + A4 := by
  have ii : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → IntervalIntegrable f volume a b := fun a b ha hab hb =>
    (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h1 (h12.trans (h23.trans h3)))
    (ii _ _ h1 (h12.trans (h23.trans h3)) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ h1 h12 (h23.trans h3))
      (ii _ _ (h1.trans h12) (h23.trans h3) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ (h1.trans h12) h23 h3)
      (ii _ _ (h1.trans (h12.trans h23)) h3 le_rfl)]
  linarith

/-- The strip segment `[−X, z]`: the indicator integral of `UFineStrip` is the integral over `[−X, z]`. -/
theorem strip_lo {f : ℝ → ℝ} {X z : ℝ} (hf : ContinuousOn f (Icc (-X) X)) (hz1 : -X ≤ z) (hz2 : z ≤ X) :
    ∫ x in (-X)..X, (Ico (-X) z).indicator f x = ∫ x in (-X)..z, f x := by
  have hX : -X ≤ X := hz1.trans hz2
  rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hz1,
    setIntegral_indicator measurableSet_Ico]
  have e : Ioc (-X) X ∩ Ico (-X) z = Ioo (-X) z := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h1.le, h2⟩
  rw [e, integral_Ioc_eq_integral_Ioo]

/-- The strip segment `[z, X]`. -/
theorem strip_hi {f : ℝ → ℝ} {X z : ℝ} (hf : ContinuousOn f (Icc (-X) X)) (hz1 : -X ≤ z) (hz2 : z ≤ X) :
    ∫ x in (-X)..X, (Ioc z X).indicator f x = ∫ x in z..X, f x := by
  have hX : -X ≤ X := hz1.trans hz2
  rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hz2,
    setIntegral_indicator measurableSet_Ioc]
  have e : Ioc (-X) X ∩ Ioc z X = Ioc z X := by
    ext x; simp only [mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨-, h3, h4⟩; exact ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, h2⟩
  rw [e]

end CWFlow.Hairclip.Zone3V2.Cone
