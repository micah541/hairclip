import CWFlow.Hairclip.Toolkit2.SupFree

/-!
# Lemma U, M6a (CubicSpec, 1/2): generic tools for Lemma S in space–time

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_CUBIC/`. `LU:n` = `lemmaU_v44.tex` line `n`.

* `int_sqrt_mul_sqrt_le`: Cauchy–Schwarz in time, `∫√f√g ≤ √(∫f)√(∫g)` for continuous `f, g ≥ 0`. Used twice for
  the cubic class: `∫√A√(√A√B₁) ≤ √J_F √(√J_F √J_G) = (J_F³J_G)^{1/4}`; this replaces Hölder `(4/3, 4)` of `LU:245`.
* `cubic_pt`, `quartic_pt`: Lemma S (`LU:235–245`) at one time, in the form used by Step 4 (`LU:329`): with
  `A = ∫_I Ξu²`, `B₁ = 2∫_I Ξu′² + (L²/2)A` (`≥ ‖G′‖²`) and the hypothesis `A ≤ P Ξ(x)` for every `x ∈ I`
  (the text's `‖G‖² ≤ P inf Ξ`),
  `∫_I Ξ|u|³ ≤ √P (A/√ℓ + √2 √A √(√A √B₁))`, `∫_I Ξu⁴ ≤ P (A/ℓ + 2√(A B₁))`.
  They are `Toolkit2.cubic_le_text` / `quartic_le` with `m = min_I Ξ`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.Cubic

open CWFlow.Hairclip CWFlow.Hairclip.Toolkit CWFlow.Hairclip.Toolkit2 CWFlow.Hairclip.K6

/-- **Cauchy–Schwarz in time**: `∫_a^b √f √g ≤ √(∫_a^b f) √(∫_a^b g)` for `f, g` continuous and `≥ 0` on `[a, b]`. -/
theorem int_sqrt_mul_sqrt_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    (∫ x in a..b, √(f x) * √(g x)) ≤ √(∫ x in a..b, f x) * √(∫ x in a..b, g x) := by
  have hsf : ContinuousOn (fun x => √(f x)) (Icc a b) := hf.sqrt
  have hsg : ContinuousOn (fun x => √(g x)) (Icc a b) := hg.sqrt
  have i1 : IntervalIntegrable (fun x => (1 : ℝ) * √(f x) ^ 2) volume a b :=
    ((continuousOn_const.mul (hsf.pow 2))).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => (1 : ℝ) * √(g x) ^ 2) volume a b :=
    ((continuousOn_const.mul (hsg.pow 2))).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun x => (1 : ℝ) * |√(f x) * √(g x)|) volume a b :=
    ((continuousOn_const.mul ((hsf.mul hsg).abs))).intervalIntegrable_of_Icc hab
  have h := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => √(f x))
    (g := fun x => √(g x)) hab (fun _ _ => zero_le_one) i1 i2 i3
  have eL : (∫ x in a..b, (1 : ℝ) * |√(f x) * √(g x)|) = ∫ x in a..b, √(f x) * √(g x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [one_mul]
    exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ef : (∫ x in a..b, (1 : ℝ) * √(f x) ^ 2) = ∫ x in a..b, f x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [one_mul]
    exact Real.sq_sqrt (hf0 x hx)
  have eg : (∫ x in a..b, (1 : ℝ) * √(g x) ^ 2) = ∫ x in a..b, g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [one_mul]
    exact Real.sq_sqrt (hg0 x hx)
  rw [eL] at h
  unfold wl2 at h
  rw [ef, eg] at h
  exact h

/-- The weighted energy `A = ∫_I Ξu²` is `≥ 0` when `Ξ ≥ 0` on `I`. -/
theorem A_nonneg {Ξ u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hΞ : ∀ x ∈ Icc a b, 0 ≤ Ξ x) :
    0 ≤ ∫ s in a..b, Ξ s * u s ^ 2 :=
  intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg (hΞ x hx) (sq_nonneg _)

/-- Common data of `cubic_pt` / `quartic_pt`: the minimum `m` of `Ξ`, the `G`-energies. -/
theorem lemmaS_data {Ξ u u1 : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hΞ : ∀ x ∈ Icc a b, 0 < Ξ x) (hΞd : ContDiff ℝ 1 Ξ) (hL : ∀ x ∈ Icc a b, |deriv Ξ x| ≤ L * Ξ x)
    (hu : ContinuousOn u (Icc a b)) (hu1 : ContinuousOn u1 (Icc a b))
    (du : ∀ x ∈ Ioo a b, HasDerivAt u (u1 x) x) :
    ∃ m x0 : ℝ, x0 ∈ Icc a b ∧ m = Ξ x0 ∧ 0 < m ∧ (∀ x ∈ Icc a b, m ≤ Ξ x) ∧
      ∃ G1 : ℝ → ℝ, ContinuousOn G1 (Icc a b) ∧
        (∀ z ∈ Ioo a b, HasDerivAt (fun z => √(Ξ z) * u z) (G1 z) z) ∧
        (∫ z in a..b, (√(Ξ z) * u z) ^ 2) ≤ ∫ s in a..b, Ξ s * u s ^ 2 ∧
        (∫ z in a..b, G1 z ^ 2) ≤ 2 * (∫ s in a..b, Ξ s * u1 s ^ 2) + L ^ 2 / 2 * ∫ s in a..b, Ξ s * u s ^ 2 := by
  have hΞc : ContinuousOn Ξ (Icc a b) := hΞd.continuous.continuousOn
  have hΞ1c : Continuous (deriv Ξ) := hΞd.continuous_deriv le_rfl
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hΞc
  refine ⟨Ξ x0, x0, hx0, rfl, hΞ x0 hx0, fun x hx => hmin hx, ?_⟩
  set G1 : ℝ → ℝ := fun z => √(Ξ z) * (u1 z + deriv Ξ z / (2 * Ξ z) * u z) with hG1def
  have hG1c : ContinuousOn G1 (Icc a b) := by
    refine hΞc.sqrt.mul (hu1.add ((hΞ1c.continuousOn.div (continuousOn_const.mul hΞc) ?_).mul hu))
    intro x hx; exact mul_ne_zero two_ne_zero (hΞ x hx).ne'
  refine ⟨G1, hG1c, ?_, ?_, ?_⟩
  · intro z hz
    exact hasDerivAt_sqrt_mul (Ξ1 := deriv Ξ) (hΞ z (Ioo_subset_Icc_self hz))
      ((hΞd.differentiable one_ne_zero) z).hasDerivAt (du z hz)
  · refine le_of_eq (intervalIntegral.integral_congr fun x hx => ?_)
    rw [uIcc_of_le hab.le] at hx
    show (√(Ξ x) * u x) ^ 2 = Ξ x * u x ^ 2
    rw [mul_pow, Real.sq_sqrt (hΞ x hx).le]
  · have i1 : IntervalIntegrable (fun s => Ξ s * u1 s ^ 2) volume a b :=
      (hΞc.mul (hu1.pow 2)).intervalIntegrable_of_Icc hab.le
    have i2 : IntervalIntegrable (fun s => Ξ s * u s ^ 2) volume a b :=
      (hΞc.mul (hu.pow 2)).intervalIntegrable_of_Icc hab.le
    have hmono : (∫ z in a..b, G1 z ^ 2)
        ≤ ∫ z in a..b, (2 * (Ξ z * u1 z ^ 2) + L ^ 2 / 2 * (Ξ z * u z ^ 2)) :=
      intervalIntegral.integral_mono_on hab.le ((hG1c.pow 2).intervalIntegrable_of_Icc hab.le)
        ((i1.const_mul 2).add (i2.const_mul _)) fun z hz => sq_G1_le (hΞ z hz) (hL z hz)
    rw [intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono

/-- **Lemma S, cubic form at one time** (`LU:243`, with `‖G‖² ≤ P inf Ξ`). -/
theorem cubic_pt {Ξ u u1 : ℝ → ℝ} {a b L P : ℝ} (hab : a < b)
    (hΞ : ∀ x ∈ Icc a b, 0 < Ξ x) (hΞd : ContDiff ℝ 1 Ξ) (hL : ∀ x ∈ Icc a b, |deriv Ξ x| ≤ L * Ξ x)
    (hu : ContinuousOn u (Icc a b)) (hu1 : ContinuousOn u1 (Icc a b))
    (du : ∀ x ∈ Ioo a b, HasDerivAt u (u1 x) x)
    (hP : ∀ x ∈ Icc a b, (∫ s in a..b, Ξ s * u s ^ 2) ≤ P * Ξ x) (hP0 : 0 ≤ P) :
    (∫ s in a..b, Ξ s * |u s| ^ 3)
      ≤ √P * ((∫ s in a..b, Ξ s * u s ^ 2) / √(b - a)
        + √2 * (√(∫ s in a..b, Ξ s * u s ^ 2)
          * √(√(∫ s in a..b, Ξ s * u s ^ 2)
            * √(2 * (∫ s in a..b, Ξ s * u1 s ^ 2) + L ^ 2 / 2 * ∫ s in a..b, Ξ s * u s ^ 2)))) := by
  obtain ⟨m, x0, hx0, rfl, hm, hΞm, G1, hG1c, dG, hB0, hB1⟩ := lemmaS_data hab hΞ hΞd hL hu hu1 du
  have hΞc : ContinuousOn Ξ (Icc a b) := hΞd.continuous.continuousOn
  set A := ∫ s in a..b, Ξ s * u s ^ 2
  set B1 := 2 * (∫ s in a..b, Ξ s * u1 s ^ 2) + L ^ 2 / 2 * A
  have hA0 : 0 ≤ A := A_nonneg hab.le fun x hx => (hΞ x hx).le
  have h := cubic_le_text hab hm hΞm hΞc hu hG1c dG hB0 hB1
  set Q := √(√A * √B1)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hl : 0 < √(b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hsA : √A ^ 2 = A := Real.sq_sqrt hA0
  have hsm : 0 < √(Ξ x0) := Real.sqrt_pos.mpr hm
  -- `A/√m ≤ √P √A`
  have hkey : A / √(Ξ x0) ≤ √P * √A := by
    have h1 : (A / √(Ξ x0)) ^ 2 ≤ P * A := by
      rw [div_pow, Real.sq_sqrt hm.le, div_le_iff₀ hm]
      have := mul_le_mul_of_nonneg_left (hP x0 hx0) hA0
      nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (div_nonneg hA0 hsm.le), Real.sqrt_mul hP0] at h2
  have e : (√A ^ 3 / √(b - a) + √2 * (√A ^ 2 * Q)) / √(Ξ x0)
      = A / √(Ξ x0) * (√A / √(b - a) + √2 * Q) := by
    rw [show √A ^ 3 = √A ^ 2 * √A by ring, hsA]; field_simp
  rw [e] at h
  have hR0 : 0 ≤ √A / √(b - a) + √2 * Q := by positivity
  calc (∫ s in a..b, Ξ s * |u s| ^ 3) ≤ A / √(Ξ x0) * (√A / √(b - a) + √2 * Q) := h
    _ ≤ √P * √A * (√A / √(b - a) + √2 * Q) := mul_le_mul_of_nonneg_right hkey hR0
    _ = √P * (A / √(b - a) + √2 * (√A * Q)) := by
        rw [show A / √(b - a) = √A * √A / √(b - a) by rw [Real.mul_self_sqrt hA0]]; ring

/-- **Lemma S, quartic form at one time** (`LU:243`, with `‖G‖² ≤ P inf Ξ`). -/
theorem quartic_pt {Ξ u u1 : ℝ → ℝ} {a b L P : ℝ} (hab : a < b)
    (hΞ : ∀ x ∈ Icc a b, 0 < Ξ x) (hΞd : ContDiff ℝ 1 Ξ) (hL : ∀ x ∈ Icc a b, |deriv Ξ x| ≤ L * Ξ x)
    (hu : ContinuousOn u (Icc a b)) (hu1 : ContinuousOn u1 (Icc a b))
    (du : ∀ x ∈ Ioo a b, HasDerivAt u (u1 x) x)
    (hP : ∀ x ∈ Icc a b, (∫ s in a..b, Ξ s * u s ^ 2) ≤ P * Ξ x) :
    (∫ s in a..b, Ξ s * u s ^ 4)
      ≤ P * ((∫ s in a..b, Ξ s * u s ^ 2) / (b - a)
        + 2 * √((∫ s in a..b, Ξ s * u s ^ 2)
          * (2 * (∫ s in a..b, Ξ s * u1 s ^ 2) + L ^ 2 / 2 * ∫ s in a..b, Ξ s * u s ^ 2))) := by
  obtain ⟨m, x0, hx0, rfl, hm, hΞm, G1, hG1c, dG, hB0, hB1⟩ := lemmaS_data hab hΞ hΞd hL hu hu1 du
  have hΞc : ContinuousOn Ξ (Icc a b) := hΞd.continuous.continuousOn
  set A := ∫ s in a..b, Ξ s * u s ^ 2
  set B1 := 2 * (∫ s in a..b, Ξ s * u1 s ^ 2) + L ^ 2 / 2 * A
  have hA0 : 0 ≤ A := A_nonneg hab.le fun x hx => (hΞ x hx).le
  have h := quartic_le hab hm hΞm hΞc hu hG1c dG hB0 hB1
  have hX : 0 ≤ A / (b - a) + 2 * √(A * B1) := by
    have := sub_pos.mpr hab; positivity
  have hAm : A / Ξ x0 ≤ P := by rw [div_le_iff₀ hm]; exact hP x0 hx0
  calc (∫ s in a..b, Ξ s * u s ^ 4) ≤ A * (A / (b - a) + 2 * √(A * B1)) / Ξ x0 := h
    _ = A / Ξ x0 * (A / (b - a) + 2 * √(A * B1)) := by ring
    _ ≤ P * (A / (b - a) + 2 * √(A * B1)) := mul_le_mul_of_nonneg_right hAm hX

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.int_sqrt_mul_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_sqrt_mul_sqrt_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.cubic_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubic_pt
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.quartic_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quartic_pt

end CWFlow.Hairclip.Step3.LemmaU.PU.Cubic
