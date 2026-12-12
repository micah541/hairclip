import CWFlow.Hairclip.SAD1.PW2S33Gen

/-!
# Lemma U, unit M5 (6/n): the generic global identities of Step 1 (`PUBaseGen`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file. Pure analysis on one interval `[a, b]` with a weight `φ ≥ 0`
vanishing at both ends (`L4_general_weight.md` §2, identities I1, I2, I5; `LU:296–311`):

* `cs_w`: `∫ φ |f||g| ≤ ‖f‖_φ ‖g‖_φ` (Cauchy–Schwarz);
* `l4_bnd`: `X ≤ 3M‖z₃‖_φ + ‖k₁z₂‖ + ‖k₂z₂‖`, `X = (∫φz₂⁴)^{1/2}`, from `|φ′||z₁| ≤ √φ (k₁ + k₂)` and `|z₁| ≤ M`
  (the base part `k₁ = κ̃M₁^z√φ`, the two cutoff feet in `k₂`; the `|z₁|`-bound may differ on the two ramps, which is why the
  hypothesis bounds the product `|φ′||z₁|` and not `|φ′|` alone);
* `s33_bnd`: `∫φ|z₂|z₃² ≤ ½X(κ̃‖z₃‖_φ + ‖z₄‖_φ) + (1/6)∫|F′||z₂|³`, `F` = the cutoff part of `φ′` (`|φ′ − F| ≤ κ̃φ`);
  an instance of `SAD1.PW2.C2.s33_gen` with `w = 1`;
* `interp_id` / `interp_bnd`: `∫φf₁² = −∫φff₂ + ½∫φ″f²` (flux `φff₁ − ½φ′f²`), hence
  `‖f₁‖²_φ ≤ ‖f‖_φ‖f₂‖_φ + ½∫φ″f²`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BG

open CWFlow.Hairclip.Step3.SA.D1

/-- **Weighted Cauchy–Schwarz.** -/
theorem cs_w {a b : ℝ} {φ f g : ℝ → ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b)) (hφ0 : ∀ s, 0 ≤ φ s)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, φ s * (|f s| * |g s|)) ≤ √(∫ s in a..b, φ s * f s ^ 2) * √(∫ s in a..b, φ s * g s ^ 2) := by
  have sq : ∀ s, √(φ s) * √(φ s) = φ s := fun s => Real.mul_self_sqrt (hφ0 s)
  have sqp : ∀ s, √(φ s) ^ 2 = φ s := fun s => Real.sq_sqrt (hφ0 s)
  have cr : ContinuousOn (fun s => √(φ s)) (Icc a b) := Real.continuous_sqrt.comp_continuousOn hφ
  have e1 : (fun s => |(√(φ s) * f s) * (√(φ s) * g s)|) = fun s => φ s * (|f s| * |g s|) := by
    funext s
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(φ s) * |f s| * (√(φ s) * |g s|) = (√(φ s) * √(φ s)) * (|f s| * |g s|) := by ring
      _ = _ := by rw [sq s]
  have e2 : (fun s => (√(φ s) * f s) ^ 2) = fun s => φ s * f s ^ 2 := by funext s; rw [mul_pow, sqp]
  have e3 : (fun s => (√(φ s) * g s) ^ 2) = fun s => φ s * g s ^ 2 := by funext s; rw [mul_pow, sqp]
  have := PW1.cs_ii (f := fun s => √(φ s) * f s) (g := fun s => √(φ s) * g s) hab
    (by rw [e2]; exact (hφ.mul (hf.pow 2)).intervalIntegrable_of_Icc hab)
    (by rw [e3]; exact (hφ.mul (hg.pow 2)).intervalIntegrable_of_Icc hab)
    (by rw [e1]; exact (hφ.mul (hf.abs.mul hg.abs)).intervalIntegrable_of_Icc hab)
  rw [e1, e2, e3] at this; exact this

/-- `√(∫ c² f) = c √(∫ f)` for `c ≥ 0`. -/
theorem sqrt_int_const_sq {a b c : ℝ} (hc : 0 ≤ c) (F : ℝ → ℝ) :
    √(∫ s in a..b, c ^ 2 * F s) = c * √(∫ s in a..b, F s) := by
  rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **The `L⁴` bound** (I1), with the product hypothesis `|φ′||z₁| ≤ √φ (k₁ + k₂)`. -/
theorem l4_bnd {a b M : ℝ} {φ φd z1 z2 z3 k1 k2 : ℝ → ℝ} (hab : a ≤ b)
    (hφd : ∀ s ∈ Ioo a b, HasDerivAt φ (φd s) s) (hφc : ContinuousOn φ (Icc a b))
    (hφdc : ContinuousOn φd (Icc a b)) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ a = 0) (hφb : φ b = 0)
    (hz1c : ContinuousOn z1 (Icc a b)) (hz2c : ContinuousOn z2 (Icc a b)) (hz3c : ContinuousOn z3 (Icc a b))
    (hz1d : ∀ s ∈ Ioo a b, HasDerivAt z1 (z2 s) s) (hz2d : ∀ s ∈ Ioo a b, HasDerivAt z2 (z3 s) s)
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ Ioo a b, |z1 s| ≤ M)
    (hk : ∀ s ∈ Ioo a b, |φd s| * |z1 s| ≤ √(φ s) * (k1 s + k2 s))
    (hk1c : ContinuousOn k1 (Icc a b)) (hk2c : ContinuousOn k2 (Icc a b))
    (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s) :
    √(∫ s in a..b, φ s * z2 s ^ 4)
      ≤ 3 * M * √(∫ s in a..b, φ s * z3 s ^ 2)
        + √(∫ s in a..b, k1 s ^ 2 * z2 s ^ 2) + √(∫ s in a..b, k2 s ^ 2 * z2 s ^ 2) := by
  have sq : ∀ s, √(φ s) * √(φ s) = φ s := fun s => Real.mul_self_sqrt (hφ0 s)
  have sqp : ∀ s, √(φ s) ^ 2 = φ s := fun s => Real.sq_sqrt (hφ0 s)
  have cr : ContinuousOn (fun s => √(φ s)) (Icc a b) := Real.continuous_sqrt.comp_continuousOn hφc
  have cF' : ContinuousOn (fun s => φd s * z1 s * z2 s ^ 3 + φ s * z2 s ^ 4 + 3 * φ s * z1 s * z2 s ^ 2 * z3 s)
      (Icc a b) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun s => φ s * z1 s * z2 s ^ 3) (by fun_prop) (fun s hs => by
      have := ((hφd s hs).mul (hz1d s hs)).mul ((hz2d s hs).pow 3)
      simp only [show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat] at this
      exact this.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply]; ring)) (cF'.intervalIntegrable_of_Icc hab)
  simp only [hφa, hφb, zero_mul, sub_zero] at hFTC
  have c4 : ContinuousOn (fun s => φ s * z2 s ^ 4) (Icc a b) := by fun_prop
  have cA : ContinuousOn (fun s => -(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s)) (Icc a b) := by
    fun_prop
  have hid : (∫ s in a..b, φ s * z2 s ^ 4)
      = ∫ s in a..b, (-(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s)) := by
    have e : (fun s => -(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s))
        = fun s => φ s * z2 s ^ 4 - (φd s * z1 s * z2 s ^ 3 + φ s * z2 s ^ 4 + 3 * φ s * z1 s * z2 s ^ 2 * z3 s) := by
      funext s; ring
    rw [e, intervalIntegral.integral_sub (c4.intervalIntegrable_of_Icc hab) (cF'.intervalIntegrable_of_Icc hab), hFTC]
    ring
  have ca2 : ContinuousOn (fun s => |z2 s|) (Icc a b) := hz2c.abs
  have ca3 : ContinuousOn (fun s => |z3 s|) (Icc a b) := hz3c.abs
  have i2 : IntervalIntegrable (fun s => φ s * z2 s ^ 2 * |z3 s|) volume a b :=
    ((hφc.mul (hz2c.pow 2)).mul ca3).intervalIntegrable_of_Icc hab
  have i4 : IntervalIntegrable (fun s => √(φ s) * k1 s * |z2 s| ^ 3) volume a b :=
    ((cr.mul hk1c).mul (ca2.pow 3)).intervalIntegrable_of_Icc hab
  have i6 : IntervalIntegrable (fun s => √(φ s) * k2 s * |z2 s| ^ 3) volume a b :=
    ((cr.mul hk2c).mul (ca2.pow 3)).intervalIntegrable_of_Icc hab
  have iR : IntervalIntegrable (fun s => (√(φ s) * k1 s * |z2 s| ^ 3 + √(φ s) * k2 s * |z2 s| ^ 3)
      + 3 * M * (φ s * z2 s ^ 2 * |z3 s|)) volume a b := (i4.add i6).add (i2.const_mul (3 * M))
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab (cA.intervalIntegrable_of_Icc hab) iR
    (fun s hs => by
      have hp := Real.sqrt_nonneg (φ s); have hm' := hM s hs; have hk' := hk s hs
      have h1 : -(φd s * z1 s * z2 s ^ 3) ≤ (|φd s| * |z1 s|) * |z2 s| ^ 3 := by
        have := neg_abs_le (φd s * z1 s * z2 s ^ 3); rw [abs_mul, abs_mul, abs_pow] at this; linarith
      have h2 : (|φd s| * |z1 s|) * |z2 s| ^ 3 ≤ √(φ s) * (k1 s + k2 s) * |z2 s| ^ 3 :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      have h3 : -(φ s * z1 s * z2 s ^ 2 * z3 s) ≤ M * (φ s * z2 s ^ 2 * |z3 s|) := by
        have := neg_abs_le (φ s * z1 s * z2 s ^ 2 * z3 s)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hφ0 s), abs_of_nonneg (sq_nonneg (z2 s))] at this
        have : φ s * |z1 s| * z2 s ^ 2 * |z3 s| ≤ φ s * M * z2 s ^ 2 * |z3 s| := by
          have := mul_le_mul_of_nonneg_left hm' (hφ0 s)
          have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (z2 s)) (abs_nonneg (z3 s)))
          linarith
        linarith
      nlinarith)
  rw [← hid, intervalIntegral.integral_add (i4.add i6) (i2.const_mul (3 * M)),
    intervalIntegral.integral_add i4 i6, intervalIntegral.integral_const_mul] at hmono
  set X2 := ∫ s in a..b, φ s * z2 s ^ 4 with hX2
  have iX : IntervalIntegrable (fun s => (√(φ s) * z2 s ^ 2) ^ 2) volume a b := by
    have e : (fun s => (√(φ s) * z2 s ^ 2) ^ 2) = fun s => φ s * z2 s ^ 4 := by funext s; rw [mul_pow, sqp]; ring
    rw [e]; exact c4.intervalIntegrable_of_Icc hab
  have eX : (∫ s in a..b, (√(φ s) * z2 s ^ 2) ^ 2) = X2 := by
    congr 1; funext s; rw [mul_pow, sqp]; ring
  have CS : ∀ {g : ℝ → ℝ} {G GG : ℝ → ℝ}, (∀ s, |(√(φ s) * z2 s ^ 2) * g s| = G s) → (∀ s, g s ^ 2 = GG s) →
      IntervalIntegrable G volume a b → IntervalIntegrable GG volume a b →
      (∫ s in a..b, G s) ≤ √X2 * √(∫ s in a..b, GG s) := by
    intro g G GG hG hGG iG iGG
    have e1 : (fun s => |(√(φ s) * z2 s ^ 2) * g s|) = G := funext hG
    have e2 : (fun s => g s ^ 2) = GG := funext hGG
    have := PW1.cs_ii (f := fun s => √(φ s) * z2 s ^ 2) (g := g) hab iX (by rw [e2]; exact iGG) (by rw [e1]; exact iG)
    rw [e1, e2, eX] at this; exact this
  have cs1 := CS (g := fun s => √(φ s) * |z3 s|) (G := fun s => φ s * z2 s ^ 2 * |z3 s|)
    (GG := fun s => φ s * z3 s ^ 2)
    (fun s => by
      rw [abs_of_nonneg (by positivity)]
      calc √(φ s) * z2 s ^ 2 * (√(φ s) * |z3 s|) = (√(φ s) * √(φ s)) * z2 s ^ 2 * |z3 s| := by ring
        _ = _ := by rw [sq s])
    (fun s => by rw [mul_pow, sqp, sq_abs]) i2 ((hφc.mul (hz3c.pow 2)).intervalIntegrable_of_Icc hab)
  have cs2 := CS (g := fun s => k1 s * |z2 s|) (G := fun s => √(φ s) * k1 s * |z2 s| ^ 3)
    (GG := fun s => k1 s ^ 2 * z2 s ^ 2)
    (fun s => by
      have := hk1 s; rw [abs_of_nonneg (by positivity), ← sq_abs (z2 s)]; ring)
    (fun s => by rw [mul_pow, sq_abs]) i4 (((hk1c.pow 2).mul (hz2c.pow 2)).intervalIntegrable_of_Icc hab)
  have cs3 := CS (g := fun s => k2 s * |z2 s|) (G := fun s => √(φ s) * k2 s * |z2 s| ^ 3)
    (GG := fun s => k2 s ^ 2 * z2 s ^ 2)
    (fun s => by
      have := hk2 s; rw [abs_of_nonneg (by positivity), ← sq_abs (z2 s)]; ring)
    (fun s => by rw [mul_pow, sq_abs]) i6 (((hk2c.pow 2).mul (hz2c.pow 2)).intervalIntegrable_of_Icc hab)
  set Q := √(∫ s in a..b, φ s * z3 s ^ 2)
  set R1 := √(∫ s in a..b, k1 s ^ 2 * z2 s ^ 2)
  set R2 := √(∫ s in a..b, k2 s ^ 2 * z2 s ^ 2)
  have hX0 : 0 ≤ X2 := intervalIntegral.integral_nonneg hab fun s _ => mul_nonneg (hφ0 s) (by positivity)
  have hsX := Real.sq_sqrt hX0
  have hQ := Real.sqrt_nonneg (∫ s in a..b, φ s * z3 s ^ 2)
  have hR1 := Real.sqrt_nonneg (∫ s in a..b, k1 s ^ 2 * z2 s ^ 2)
  have hR2 := Real.sqrt_nonneg (∫ s in a..b, k2 s ^ 2 * z2 s ^ 2)
  have hXX : √X2 * √X2 ≤ √X2 * (3 * M * Q + R1 + R2) := by nlinarith
  rcases (Real.sqrt_nonneg X2).lt_or_eq with hp | hz
  · exact le_of_mul_le_mul_left hXX hp
  · rw [← hz]; positivity

/-- **The `{2,3,3}` bound** (I2 + I4): `∫ψ|z₂|z₃² ≤ ½X(κ‖z₃‖ + ‖z₄‖) + (1/6)∫|F′||z₂|³`. -/
theorem s33_bnd {a b κ : ℝ} {ψ ψd F Fd z2 z3 z4 : ℝ → ℝ} (hab : a ≤ b)
    (cψ : Continuous ψ) (cψd : Continuous ψd) (hψd : ∀ s, HasDerivAt ψ (ψd s) s) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hψa : ψ a = 0) (hψb : ψ b = 0)
    (cF : Continuous F) (cFd : Continuous Fd) (hFd : ∀ s, HasDerivAt F (Fd s) s) (hFa : F a = 0) (hFb : F b = 0)
    (hκ : 0 ≤ κ) (hA : ∀ s ∈ Ioo a b, |ψd s - F s| ≤ κ * ψ s)
    (hz2c : ContinuousOn z2 (Icc a b)) (hz3c : ContinuousOn z3 (Icc a b)) (hz4c : ContinuousOn z4 (Icc a b))
    (hz2d : ∀ s ∈ Ioo a b, HasDerivAt z2 (z3 s) s) (hz3d : ∀ s ∈ Ioo a b, HasDerivAt z3 (z4 s) s) :
    (∫ s in a..b, ψ s * (|z2 s| * z3 s ^ 2))
      ≤ 1 / 2 * √(∫ s in a..b, ψ s * z2 s ^ 4)
          * (κ * √(∫ s in a..b, ψ s * z3 s ^ 2) + √(∫ s in a..b, ψ s * z4 s ^ 2))
        + 1 / 6 * ∫ s in a..b, |Fd s| * |z2 s| ^ 3 := by
  have h := PW2.C2.s33_gen (E := ∅) (w := fun _ => (1 : ℝ)) (wd := fun _ => 0) (Cw := 0)
    (kc := fun s => √(ψ s)) (kb := fun _ => κ) (K := κ) hab Set.countable_empty
    cψ cψd hψd hψ0 hψa hψb continuous_const (fun _ => zero_le_one) (fun s _ => hasDerivAt_const s 1)
    measurable_const (fun _ => by simp) cF cFd hFd hFa hFb (Real.continuous_sqrt.comp cψ)
    (fun _ => Real.sqrt_nonneg _) measurable_const (fun _ => by rw [abs_of_nonneg hκ]) (fun _ => hκ)
    (fun s hs => by
      have := hA s hs
      have e : √(ψ s) * (√(ψ s) * κ) = κ * ψ s := by
        rw [← mul_assoc, Real.mul_self_sqrt (hψ0 s)]; ring
      rw [e]; simpa using this)
    hz2c hz3c hz4c hz2d hz3d
  have e1 : (fun s => ψ s * (fun _ => (1 : ℝ)) s * (|z2 s| * z3 s ^ 2)) = fun s => ψ s * (|z2 s| * z3 s ^ 2) := by
    funext s; ring
  have e2 : (∫ s in a..b, ((fun s => √(ψ s)) s * (fun _ => κ) s) ^ 2 * z3 s ^ 2)
      = ∫ s in a..b, κ ^ 2 * (ψ s * z3 s ^ 2) := by
    congr 1; funext s; simp only; rw [mul_pow, Real.sq_sqrt (hψ0 s)]; ring
  have e3 : (fun s => ψ s * (fun _ => (1 : ℝ)) s ^ 2 * z4 s ^ 2) = fun s => ψ s * z4 s ^ 2 := by
    funext s; ring
  simp only [e1, e3] at h
  rw [e2, sqrt_int_const_sq hκ] at h
  exact h

/-- **The interpolation identity** (I5): `∫φf₁² = −∫φff₂ + ½∫φ″f²` if `φ = φ′ = 0` at `a`, `b`. -/
theorem interp_id {a b : ℝ} {φ φ1 φ2 f f1 f2 : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ s, HasDerivAt φ (φ1 s) s) (hφ1 : ∀ s, HasDerivAt φ1 (φ2 s) s) (cφ2 : Continuous φ2)
    (hφa : φ a = 0) (hφb : φ b = 0) (hφ1a : φ1 a = 0) (hφ1b : φ1 b = 0)
    (hfc : ContinuousOn f (Icc a b)) (hf1c : ContinuousOn f1 (Icc a b)) (hf2c : ContinuousOn f2 (Icc a b))
    (df : ∀ s ∈ Ioo a b, HasDerivAt f (f1 s) s) (df1 : ∀ s ∈ Ioo a b, HasDerivAt f1 (f2 s) s) :
    (∫ s in a..b, φ s * f1 s ^ 2) = -(∫ s in a..b, φ s * f s * f2 s) + 1 / 2 * ∫ s in a..b, φ2 s * f s ^ 2 := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  have cφ1 : Continuous φ1 := continuous_iff_continuousAt.2 fun s => (hφ1 s).continuousAt
  have cD : ContinuousOn (fun s => φ s * f1 s ^ 2 + φ s * f s * f2 s - 1 / 2 * (φ2 s * f s ^ 2)) (Icc a b) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun s => φ s * f s * f1 s - 1 / 2 * (φ1 s * f s ^ 2)) (by fun_prop) (fun s hs => by
      have h := (((hφ s).mul (df s hs)).mul (df1 s hs)).sub
        (((hφ1 s).mul ((df s hs).pow 2)).const_mul (1 / 2))
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply]; push_cast; ring) (cD.intervalIntegrable_of_Icc hab)
  simp only [hφa, hφb, hφ1a, hφ1b, zero_mul, mul_zero, sub_self] at hFTC
  have i1 : IntervalIntegrable (fun s => φ s * f1 s ^ 2) volume a b :=
    (cφ.continuousOn.mul (hf1c.pow 2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun s => φ s * f s * f2 s) volume a b :=
    ((cφ.continuousOn.mul hfc).mul hf2c).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun s => φ2 s * f s ^ 2) volume a b :=
    (cφ2.continuousOn.mul (hfc.pow 2)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub (i1.add i2) (i3.const_mul _), intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul] at hFTC
  linarith

/-- **The interpolation bound**: `‖f₁‖²_φ ≤ ‖f‖_φ‖f₂‖_φ + ½∫φ″f²` (`φ ≥ 0`). -/
theorem interp_bnd {a b : ℝ} {φ φ1 φ2 f f1 f2 : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ s, HasDerivAt φ (φ1 s) s) (hφ1 : ∀ s, HasDerivAt φ1 (φ2 s) s) (cφ2 : Continuous φ2) (hφ0 : ∀ s, 0 ≤ φ s)
    (hφa : φ a = 0) (hφb : φ b = 0) (hφ1a : φ1 a = 0) (hφ1b : φ1 b = 0)
    (hfc : ContinuousOn f (Icc a b)) (hf1c : ContinuousOn f1 (Icc a b)) (hf2c : ContinuousOn f2 (Icc a b))
    (df : ∀ s ∈ Ioo a b, HasDerivAt f (f1 s) s) (df1 : ∀ s ∈ Ioo a b, HasDerivAt f1 (f2 s) s) :
    (∫ s in a..b, φ s * f1 s ^ 2)
      ≤ √(∫ s in a..b, φ s * f s ^ 2) * √(∫ s in a..b, φ s * f2 s ^ 2) + 1 / 2 * ∫ s in a..b, φ2 s * f s ^ 2 := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  rw [interp_id hab hφ hφ1 cφ2 hφa hφb hφ1a hφ1b hfc hf1c hf2c df df1]
  have hcs := cs_w hab cφ.continuousOn hφ0 hfc hf2c
  have hle : -(∫ s in a..b, φ s * f s * f2 s) ≤ ∫ s in a..b, φ s * (|f s| * |f2 s|) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hab (((cφ.continuousOn.mul hfc).mul hf2c).intervalIntegrable_of_Icc hab).neg
      ((cφ.continuousOn.mul (hfc.abs.mul hf2c.abs)).intervalIntegrable_of_Icc hab) fun s _ => by
        have := neg_abs_le (φ s * f s * f2 s)
        rw [abs_mul, abs_mul, abs_of_nonneg (hφ0 s)] at this
        linarith
  linarith

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BG.cs_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cs_w
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BG.l4_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4_bnd
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BG.s33_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s33_bnd
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BG.interp_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_bnd

end CWFlow.Hairclip.Step3.LemmaU.PU.BG
