import CWFlow.Hairclip.LemmaU.PUCubicCore

/-!
# Lemma U, M6a (CubicSpec, 2/3): the time integration of Lemma S (`LU:245`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_CUBIC/`. Abstract time functions: `A(t) = ∫_I Ξz₂²`, `C(t) = ∫_I Ξz₃²`,
`B₁ = 2C + (L²/2)A`; `∫A ≤ J_F`, `∫C ≤ 𝒳₃`, `2𝒳₃ + (L²/2)J_F ≤ J_G`.

* `time_s33`: from `d ≤ √P(A/√ℓ + √2 √A √(√A √B₁))` pointwise, `∫d ≤ √P(J_F/√ℓ + √2 (J_F³J_G)^{1/4})`
  (Cauchy–Schwarz twice; `(·)^{1/4} = √√·`).
* `time_t223`: from `d ≤ √(P(A/ℓ + 2√(AB₁))) √C` pointwise, `∫d ≤ √(P(J_F/ℓ + 2√(J_FJ_G))) √𝒳₃`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.Cubic

/-- `√J √(√J √G) = √√(J³G)` for `J, G ≥ 0`. -/
theorem sqrt_quarter_eq {J G : ℝ} (hJ : 0 ≤ J) (hG : 0 ≤ G) :
    √J * √(√J * √G) = √(√(J ^ 3 * G)) := by
  have e1 : √(J ^ 3 * G) = J * (√J * √G) := by
    rw [show J ^ 3 * G = J ^ 2 * (J * G) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hJ,
      Real.sqrt_mul hJ]
  rw [e1, Real.sqrt_mul hJ]

/-- Common integral facts: `∫√A√B₁ ≤ √J_F √J_G`, `∫A ≤ J_F`, positivity. -/
theorem time_AB {A C : ℝ → ℝ} {a τ JF X3 JG L : ℝ} (hτ : a ≤ τ)
    (hAc : ContinuousOn A (Icc a τ)) (hCc : ContinuousOn C (Icc a τ))
    (hA0 : ∀ t ∈ Icc a τ, 0 ≤ A t) (hC0 : ∀ t ∈ Icc a τ, 0 ≤ C t)
    (hAJ : (∫ t in a..τ, A t) ≤ JF) (hCX : (∫ t in a..τ, C t) ≤ X3) (hJG : 2 * X3 + L ^ 2 / 2 * JF ≤ JG) :
    0 ≤ JF ∧ 0 ≤ JG ∧
      (∫ t in a..τ, √(A t) * √(2 * C t + L ^ 2 / 2 * A t)) ≤ √JF * √JG := by
  have iA : IntervalIntegrable A volume a τ := hAc.intervalIntegrable_of_Icc hτ
  have iC : IntervalIntegrable C volume a τ := hCc.intervalIntegrable_of_Icc hτ
  have hIA : 0 ≤ ∫ t in a..τ, A t := intervalIntegral.integral_nonneg hτ hA0
  have hIC : 0 ≤ ∫ t in a..τ, C t := intervalIntegral.integral_nonneg hτ hC0
  have hJF : 0 ≤ JF := hIA.trans hAJ
  have hX3 : 0 ≤ X3 := hIC.trans hCX
  have hJG0 : 0 ≤ JG := le_trans (by positivity) hJG
  refine ⟨hJF, hJG0, ?_⟩
  have hBc : ContinuousOn (fun t => 2 * C t + L ^ 2 / 2 * A t) (Icc a τ) :=
    (continuousOn_const.mul hCc).add (continuousOn_const.mul hAc)
  have hB0 : ∀ t ∈ Icc a τ, 0 ≤ 2 * C t + L ^ 2 / 2 * A t := fun t ht => by
    have := hA0 t ht; have := hC0 t ht; positivity
  have h := int_sqrt_mul_sqrt_le hτ hAc hBc hA0 hB0
  have eB : (∫ t in a..τ, (2 * C t + L ^ 2 / 2 * A t)) = 2 * (∫ t in a..τ, C t) + L ^ 2 / 2 * ∫ t in a..τ, A t := by
    rw [intervalIntegral.integral_add (iC.const_mul 2) (iA.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hIB : (∫ t in a..τ, (2 * C t + L ^ 2 / 2 * A t)) ≤ JG := by
    rw [eB]
    have : L ^ 2 / 2 * (∫ t in a..τ, A t) ≤ L ^ 2 / 2 * JF := mul_le_mul_of_nonneg_left hAJ (by positivity)
    linarith
  calc (∫ t in a..τ, √(A t) * √(2 * C t + L ^ 2 / 2 * A t))
      ≤ √(∫ t in a..τ, A t) * √(∫ t in a..τ, (2 * C t + L ^ 2 / 2 * A t)) := h
    _ ≤ √JF * √JG := mul_le_mul (Real.sqrt_le_sqrt hAJ) (Real.sqrt_le_sqrt hIB) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)

/-- **Time integration, `(2,2,2)` class** (`LU:245`, cubic form). -/
theorem time_s33 {A C d : ℝ → ℝ} {a τ P JF X3 JG L ℓ : ℝ} (hτ : a ≤ τ)
    (hAc : ContinuousOn A (Icc a τ)) (hCc : ContinuousOn C (Icc a τ)) (hdc : ContinuousOn d (Icc a τ))
    (hA0 : ∀ t ∈ Icc a τ, 0 ≤ A t) (hC0 : ∀ t ∈ Icc a τ, 0 ≤ C t) (hP0 : 0 ≤ P) (hℓ : 0 < ℓ)
    (hAJ : (∫ t in a..τ, A t) ≤ JF) (hCX : (∫ t in a..τ, C t) ≤ X3) (hJG : 2 * X3 + L ^ 2 / 2 * JF ≤ JG)
    (hpt : ∀ t ∈ Icc a τ,
      d t ≤ √P * (A t / √ℓ + √2 * (√(A t) * √(√(A t) * √(2 * C t + L ^ 2 / 2 * A t))))) :
    (∫ t in a..τ, d t) ≤ √P * (JF / √ℓ + √2 * √(√(JF ^ 3 * JG))) := by
  obtain ⟨hJF, hJG0, hAB⟩ := time_AB hτ hAc hCc hA0 hC0 hAJ hCX hJG
  set B1 : ℝ → ℝ := fun t => 2 * C t + L ^ 2 / 2 * A t with hB1def
  have hBc : ContinuousOn B1 (Icc a τ) := (continuousOn_const.mul hCc).add (continuousOn_const.mul hAc)
  set g : ℝ → ℝ := fun t => √(A t) * √(B1 t) with hgdef
  have hgc : ContinuousOn g (Icc a τ) := hAc.sqrt.mul hBc.sqrt
  have hg0 : ∀ t ∈ Icc a τ, 0 ≤ g t := fun t _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have iA : IntervalIntegrable A volume a τ := hAc.intervalIntegrable_of_Icc hτ
  have iH : IntervalIntegrable (fun t => √(A t) * √(g t)) volume a τ :=
    (hAc.sqrt.mul hgc.sqrt).intervalIntegrable_of_Icc hτ
  have hF : ContinuousOn (fun t => √P * (A t / √ℓ + √2 * (√(A t) * √(g t)))) (Icc a τ) :=
    continuousOn_const.mul ((hAc.div_const _).add (continuousOn_const.mul (hAc.sqrt.mul hgc.sqrt)))
  have h1 : (∫ t in a..τ, d t) ≤ ∫ t in a..τ, √P * (A t / √ℓ + √2 * (√(A t) * √(g t))) :=
    intervalIntegral.integral_mono_on hτ (hdc.intervalIntegrable_of_Icc hτ) (hF.intervalIntegrable_of_Icc hτ) hpt
  have e : (∫ t in a..τ, √P * (A t / √ℓ + √2 * (√(A t) * √(g t))))
      = √P * ((∫ t in a..τ, A t) / √ℓ + √2 * ∫ t in a..τ, √(A t) * √(g t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iA.div_const _) (iH.const_mul _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hIH : (∫ t in a..τ, √(A t) * √(g t)) ≤ √JF * √(√JF * √JG) := by
    calc (∫ t in a..τ, √(A t) * √(g t)) ≤ √(∫ t in a..τ, A t) * √(∫ t in a..τ, g t) :=
          int_sqrt_mul_sqrt_le hτ hAc hgc hA0 hg0
      _ ≤ √JF * √(√JF * √JG) :=
          mul_le_mul (Real.sqrt_le_sqrt hAJ) (Real.sqrt_le_sqrt hAB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsl : 0 < √ℓ := Real.sqrt_pos.mpr hℓ
  rw [e] at h1
  rw [← sqrt_quarter_eq hJF hJG0]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h2 : (∫ t in a..τ, A t) / √ℓ ≤ JF / √ℓ := div_le_div_of_nonneg_right hAJ hsl.le
  have h3 : √2 * (∫ t in a..τ, √(A t) * √(g t)) ≤ √2 * (√JF * √(√JF * √JG)) :=
    mul_le_mul_of_nonneg_left hIH (Real.sqrt_nonneg _)
  linarith

/-- **Time integration, `(2,2,3)` class** (`LU:245`, quartic form, and Cauchy–Schwarz with `∫C`). -/
theorem time_t223 {A C d : ℝ → ℝ} {a τ P JF X3 JG L ℓ : ℝ} (hτ : a ≤ τ)
    (hAc : ContinuousOn A (Icc a τ)) (hCc : ContinuousOn C (Icc a τ)) (hdc : ContinuousOn d (Icc a τ))
    (hA0 : ∀ t ∈ Icc a τ, 0 ≤ A t) (hC0 : ∀ t ∈ Icc a τ, 0 ≤ C t) (hP0 : 0 ≤ P) (hℓ : 0 < ℓ)
    (hAJ : (∫ t in a..τ, A t) ≤ JF) (hCX : (∫ t in a..τ, C t) ≤ X3) (hJG : 2 * X3 + L ^ 2 / 2 * JF ≤ JG)
    (hpt : ∀ t ∈ Icc a τ,
      d t ≤ √(P * (A t / ℓ + 2 * √(A t * (2 * C t + L ^ 2 / 2 * A t)))) * √(C t)) :
    (∫ t in a..τ, d t) ≤ √(P * (JF / ℓ + 2 * √(JF * JG))) * √X3 := by
  obtain ⟨hJF, hJG0, hAB⟩ := time_AB hτ hAc hCc hA0 hC0 hAJ hCX hJG
  set B1 : ℝ → ℝ := fun t => 2 * C t + L ^ 2 / 2 * A t with hB1def
  have hBc : ContinuousOn B1 (Icc a τ) := (continuousOn_const.mul hCc).add (continuousOn_const.mul hAc)
  have iA : IntervalIntegrable A volume a τ := hAc.intervalIntegrable_of_Icc hτ
  have hsc : ContinuousOn (fun t => √(A t * B1 t)) (Icc a τ) := (hAc.mul hBc).sqrt
  have iS : IntervalIntegrable (fun t => √(A t * B1 t)) volume a τ := hsc.intervalIntegrable_of_Icc hτ
  set F : ℝ → ℝ := fun t => P * (A t / ℓ + 2 * √(A t * B1 t)) with hFdef
  have hFc : ContinuousOn F (Icc a τ) := continuousOn_const.mul ((hAc.div_const _).add (continuousOn_const.mul hsc))
  have hF0 : ∀ t ∈ Icc a τ, 0 ≤ F t := fun t ht => by
    have := hA0 t ht; have : 0 ≤ √(A t * B1 t) := Real.sqrt_nonneg _
    show 0 ≤ P * (A t / ℓ + 2 * √(A t * B1 t)); positivity
  have h1 : (∫ t in a..τ, d t) ≤ ∫ t in a..τ, √(F t) * √(C t) :=
    intervalIntegral.integral_mono_on hτ (hdc.intervalIntegrable_of_Icc hτ)
      ((hFc.sqrt.mul hCc.sqrt).intervalIntegrable_of_Icc hτ) hpt
  have h2 := int_sqrt_mul_sqrt_le hτ hFc hCc hF0 hC0
  have eS : (∫ t in a..τ, √(A t * B1 t)) = ∫ t in a..τ, √(A t) * √(B1 t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hτ] at ht
    exact Real.sqrt_mul (hA0 t ht) _
  have eF : (∫ t in a..τ, F t) = P * ((∫ t in a..τ, A t) / ℓ + 2 * ∫ t in a..τ, √(A t * B1 t)) := by
    show (∫ t in a..τ, P * (A t / ℓ + 2 * √(A t * B1 t))) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iA.div_const _) (iS.const_mul _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hIF : (∫ t in a..τ, F t) ≤ P * (JF / ℓ + 2 * √(JF * JG)) := by
    rw [eF, eS, Real.sqrt_mul hJF]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    have := div_le_div_of_nonneg_right hAJ hℓ.le
    linarith
  calc (∫ t in a..τ, d t) ≤ √(∫ t in a..τ, F t) * √(∫ t in a..τ, C t) := h1.trans h2
    _ ≤ √(P * (JF / ℓ + 2 * √(JF * JG))) * √X3 :=
        mul_le_mul (Real.sqrt_le_sqrt hIF) (Real.sqrt_le_sqrt hCX) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.time_s33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_s33
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.time_t223' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_t223

end CWFlow.Hairclip.Step3.LemmaU.PU.Cubic
