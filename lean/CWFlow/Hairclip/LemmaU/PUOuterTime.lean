import CWFlow.Hairclip.LemmaU.PUOuterDefs
import CWFlow.Hairclip.LemmaU.ForcingNorm

/-!
# Lemma U, unit M7 (2/3): Step 8 time integral, `OuterSpec` at `Sd.o = oPU`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M7/`. `LU:n` = `lemmaU_v44.tex` line `n`.

For `τ ∈ [τρ, σ]` and `j < 3`: `∫_{τρ}^τ oPU j ≤ DeltaOTrue j N² b_z z₁ ≤ outer_j` with `N² = rampN2`, the pad values
`b_z = 0.014306`, `z₁ = 0.508289` (`OuterPad`, by `norm_num`), via (`LU:337–357`):

* (eedge) `∫ ε_e ≤ q·253⁻⁴ = cqO` and `∫ λ/λ₁ ≤ 1/c⁻` (`ForcingNorm.int_lam_pow_le`, `λ(τρ) ≤ λ₁`);
* `Z_k ≤ N_k²` (`k ≤ 2`, `rampNorms_input`) and `∫ ε_e Z₃ ≤ (253λ₁)⁻⁴ ∫_{τ₁}^σ λ⁴ Z₃ ≤ cqO N₃²`;
* Jensen / Cauchy–Schwarz in time with weight `ε_e`: `∫ε_e sob ≤ cqO·sobO`, `∫ε_e √Z₂ sob √Z₃ ≤ cqO √N₂² sobO √N₃²`;
* `2b̄ sup|χ′|/253 · 1/c⁻ = cRO·chipO` (Lemma T(iv), `LU:131–135`).

The time-regularity inputs are `Zcont` (continuity of `Zo k` on `[τρ, σ]`, the same kind of fact `UReg` asks for the
other densities) and `Z3int` (integrability of `λ⁴Z₃` on `[τ₁, σ]`, needed to compare with `rampNorms_input`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

section time

variable {B : BSData} {σ τρ : ℝ}

theorem outLo_le_supTop {t : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) : outLo B t ≤ supTop B t := by
  unfold outLo supTop
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hl.le)

theorem Zo_nonneg {t : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (k : ℕ) : 0 ≤ Zo B k t :=
  intervalIntegral.integral_nonneg (outLo_le_supTop h1 hl) fun _ _ => sq_nonneg _

theorem epsE_nonneg (t : ℝ) : 0 ≤ epsE B t := by unfold epsE; positivity

theorem sobT_nonneg (t : ℝ) : 0 ≤ sobT B t := Real.sqrt_nonneg _

/-- Weighted Cauchy–Schwarz for nonnegative continuous functions. -/
theorem int_cs {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hWc : ContinuousOn W (Icc a b)) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    ∫ x in a..b, W x * f x * g x ≤ √(∫ x in a..b, W x * f x ^ 2) * √(∫ x in a..b, W x * g x ^ 2) := by
  have h := Toolkit.integral_W_abs_mul_le_of_ii hab hW ((hWc.mul (hfc.pow 2)).intervalIntegrable_of_Icc hab)
    ((hWc.mul (hgc.pow 2)).intervalIntegrable_of_Icc hab)
    ((hWc.mul (continuous_abs.comp_continuousOn (hfc.mul hgc))).intervalIntegrable_of_Icc hab)
  have e : ∫ x in a..b, W x * f x * g x = ∫ x in a..b, W x * |f x * g x| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [abs_of_nonneg (mul_nonneg (hf0 x hx) (hg0 x hx)), mul_assoc]
  rw [e]; exact h

/-- **(eedge)** `∫_{τρ}^{τ} ε_e ≤ q·253⁻⁴`. -/
theorem int_epsE_le (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) (h1 : 0 < B.lam1)
    {τρ τ : ℝ} (h0 : B.τ₁ ≤ τρ) (h : τρ ≤ τ) (hτ : τ ≤ σ) : ∫ t in τρ..τ, epsE B t ≤ cqO := by
  have hρ : (0 : ℝ) < 253 * B.lam1 := by positivity
  have hI := int_lam_pow_le hF hpos hab h0 h hτ hρ (k := 4) (by norm_num)
  have hl0 := hpos τρ ⟨h0, h.trans hτ⟩
  have hle := lam_le_lam1 hF hpos hab ⟨h0, h.trans hτ⟩
  have hx : (B.lam τρ / (253 * B.lam1)) ^ 4 ≤ (1 / 253) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hρ]; nlinarith
  have hc : (0 : ℝ) < (4 : ℕ) * cm := by have := cm_pos; push_cast; linarith
  have e : (1 / 253 : ℝ) ^ 4 / ((4 : ℕ) * cm) = cqO := by
    unfold cqO cm; push_cast; norm_num [SA.abar]
  calc ∫ t in τρ..τ, epsE B t = ∫ t in τρ..τ, (B.lam t / (253 * B.lam1)) ^ 4 := rfl
    _ ≤ (B.lam τρ / (253 * B.lam1)) ^ 4 / ((4 : ℕ) * cm) := hI
    _ ≤ (1 / 253) ^ 4 / ((4 : ℕ) * cm) := div_le_div_of_nonneg_right hx hc.le
    _ = cqO := e

/-- `∫_{τρ}^{τ} λ/λ₁ ≤ 1/c⁻`. -/
theorem int_lamRatio_le (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) (h1 : 0 < B.lam1)
    {τρ τ : ℝ} (h0 : B.τ₁ ≤ τρ) (h : τρ ≤ τ) (hτ : τ ≤ σ) : ∫ t in τρ..τ, B.lam t / B.lam1 ≤ 1 / cm := by
  have hI := int_lam_pow_le hF hpos hab h0 h hτ h1 (k := 1) (by norm_num)
  have hle := lam_le_lam1 hF hpos hab ⟨h0, h.trans hτ⟩
  have hx : B.lam τρ / B.lam1 ≤ 1 := (div_le_one h1).2 hle
  simp only [pow_one, Nat.cast_one, one_mul] at hI
  exact hI.trans (div_le_div_of_nonneg_right hx cm_pos.le)

/-- The time-regularity and data hypotheses of the Step 8 time integral. -/
structure OuterTimeHyp (B : BSData) (τρ σ : ℝ) : Prop where
  h1 : 0 < B.lam1
  frame : frame_input B σ
  pos : lamPos_input B σ
  ab : modAB_input B σ
  norms : rampNorms_input B σ
  t1_le : B.τ₁ ≤ τρ
  le : τρ ≤ σ
  Zcont : ∀ k < 4, ContinuousOn (Zo B k) (Icc τρ σ)
  Z3int : IntervalIntegrable (fun t => B.lam t ^ 4 * Zo B 3 t) volume B.τ₁ σ

theorem Zo_le_rampN2 (hN : rampNorms_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) {k : ℕ} (hk : k ≤ 2) :
    Zo B k t ≤ rampN2 k := hN.1 t ht k hk

theorem int_lam4_Z3_le (hN : rampNorms_input B σ) :
    ∫ t in B.τ₁..σ, B.lam t ^ 4 * Zo B 3 t ≤ B.lam1 ^ 4 * qU * rampN2 3 := hN.2

theorem rampN2_pad : OuterPad rampN2 bzP z1P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rampN2, bzP, z1P]

theorem kTO_div_cm : kTO / cm = cRO * chipO := by
  have h : (1 : ℝ) - 4 * SA.abar ≠ 0 := by norm_num [SA.abar]
  have h' : (1 / 4 : ℝ) - SA.abar ≠ 0 := by norm_num [SA.abar]
  unfold kTO cRO cm
  field_simp
  ring

theorem puLit_outer_eq {j : ℕ} (hj : j < 3) :
    puLit.outer j = match j with | 0 => QHair.outer_0 | 1 => QHair.outer_1 | _ => QHair.outer_2 := by
  interval_cases j <;> rfl

/-- **Step 8, time integral, at one `τ`**: `∫_{τρ}^τ oPU j ≤ DeltaOTrue j rampN2 b_z z₁`. -/
theorem int_oPU_le (H : OuterTimeHyp B τρ σ) (hQ : QLink QHair) (hO : QLinkOuter QoHair) {τ : ℝ}
    (hτ : τ ∈ Icc τρ σ) {j : ℕ} (hj : j < 3) :
    ∫ t in τρ..τ, oPU B j t ≤ DeltaOTrue j rampN2 bzP z1P := by
  obtain ⟨h1, hF, hpos, hab, hN, h0, -, hZc, hZ3⟩ := H
  have hτρτ := hτ.1
  have hτσ := hτ.2
  have sub : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτσ
  have sub1 : Icc τρ τ ⊆ Icc B.τ₁ σ := Icc_subset_Icc h0 hτσ
  have hlpos : ∀ t ∈ Icc τρ τ, 0 < B.lam t := fun t ht => hpos t (sub1 ht)
  -- continuity
  have cL : ContinuousOn B.lam (Icc τρ τ) := (lam_continuousOn hF).mono sub1
  have cE : ContinuousOn (epsE B) (Icc τρ τ) := (cL.div_const _).pow 4
  have cZ : ∀ k < 4, ContinuousOn (Zo B k) (Icc τρ τ) := fun k hk => (hZc k hk).mono sub
  have cR2 : ContinuousOn (fun t => √(Zo B 2 t)) (Icc τρ τ) :=
    Real.continuous_sqrt.comp_continuousOn (cZ 2 (by norm_num))
  have cR3 : ContinuousOn (fun t => √(Zo B 3 t)) (Icc τρ τ) :=
    Real.continuous_sqrt.comp_continuousOn (cZ 3 (by norm_num))
  have cS : ContinuousOn (sobT B) (Icc τρ τ) := by
    have h : ContinuousOn (fun t => Zo B 2 t / ell1 + 2 * √(Zo B 2 t) * √(Zo B 3 t)) (Icc τρ τ) :=
      ((cZ 2 (by norm_num)).div_const _).add ((continuousOn_const.mul cR2).mul cR3)
    exact Real.continuous_sqrt.comp_continuousOn h
  -- nonnegativity
  have nE : ∀ t ∈ Icc τρ τ, 0 ≤ epsE B t := fun t _ => epsE_nonneg t
  have nZ : ∀ k, ∀ t ∈ Icc τρ τ, 0 ≤ Zo B k t := fun k t ht => Zo_nonneg h1 (hlpos t ht) k
  have nS : ∀ t ∈ Icc τρ τ, 0 ≤ sobT B t := fun t _ => sobT_nonneg t
  -- data
  have dZ : ∀ k ≤ 2, ∀ t ∈ Icc τρ τ, Zo B k t ≤ rampN2 k := fun k hk t ht => Zo_le_rampN2 hN (sub1 ht) hk
  have IE := int_epsE_le hF hpos hab h1 h0 hτρτ hτσ
  have IL := int_lamRatio_le hF hpos hab h1 h0 hτρτ hτσ
  have iE : IntervalIntegrable (epsE B) volume τρ τ := cE.intervalIntegrable_of_Icc hτρτ
  have IEnn : 0 ≤ ∫ t in τρ..τ, epsE B t := intervalIntegral.integral_nonneg hτρτ nE
  -- moments
  have iM : ∀ k < 4, IntervalIntegrable (fun t => epsE B t * Zo B k t) volume τρ τ :=
    fun k hk => (cE.mul (cZ k hk)).intervalIntegrable_of_Icc hτρτ
  have IMk : ∀ k ≤ 2, ∫ t in τρ..τ, epsE B t * Zo B k t ≤ cqO * rampN2 k := by
    intro k hk
    have hNk : 0 ≤ rampN2 k := by interval_cases k <;> norm_num [rampN2]
    calc ∫ t in τρ..τ, epsE B t * Zo B k t ≤ ∫ t in τρ..τ, epsE B t * rampN2 k :=
          intervalIntegral.integral_mono_on hτρτ (iM k (by omega)) (iE.mul_const _) fun t ht =>
            mul_le_mul_of_nonneg_left (dZ k hk t ht) (nE t ht)
      _ = (∫ t in τρ..τ, epsE B t) * rampN2 k := intervalIntegral.integral_mul_const _ _
      _ ≤ cqO * rampN2 k := mul_le_mul_of_nonneg_right IE hNk
  have IM3 : ∫ t in τρ..τ, epsE B t * Zo B 3 t ≤ cqO * rampN2 3 := by
    have hc : (0 : ℝ) < (253 * B.lam1) ^ 4 := by positivity
    have e : ∀ t, epsE B t * Zo B 3 t = (B.lam t ^ 4 * Zo B 3 t) / (253 * B.lam1) ^ 4 := by
      intro t; unfold epsE; rw [div_pow]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_div]
    have hsub : ∫ t in τρ..τ, B.lam t ^ 4 * Zo B 3 t ≤ ∫ t in B.τ₁..σ, B.lam t ^ 4 * Zo B 3 t := by
      have nn : ∀ t ∈ Icc B.τ₁ σ, 0 ≤ B.lam t ^ 4 * Zo B 3 t :=
        fun t ht => mul_nonneg (by positivity) (Zo_nonneg h1 (hpos t ht) 3)
      have mI : ∀ c d, B.τ₁ ≤ c → c ≤ d → d ≤ σ →
          IntervalIntegrable (fun t => B.lam t ^ 4 * Zo B 3 t) volume c d := fun c d hc hcd hd =>
        hZ3.mono_set (by
          rw [uIcc_of_le (hc.trans (hcd.trans hd)), uIcc_of_le hcd]; exact Icc_subset_Icc hc hd)
      have e1 := intervalIntegral.integral_add_adjacent_intervals (mI _ _ le_rfl h0 (hτρτ.trans hτσ))
        (mI _ _ h0 (hτρτ.trans hτσ) le_rfl)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (mI _ _ h0 hτρτ hτσ)
        (mI _ _ (h0.trans hτρτ) hτσ le_rfl)
      have a1 : 0 ≤ ∫ t in B.τ₁..τρ, B.lam t ^ 4 * Zo B 3 t :=
        intervalIntegral.integral_nonneg h0 fun t ht => nn t ⟨ht.1, ht.2.trans (hτρτ.trans hτσ)⟩
      have a2 : 0 ≤ ∫ t in τ..σ, B.lam t ^ 4 * Zo B 3 t :=
        intervalIntegral.integral_nonneg hτσ fun t ht => nn t ⟨h0.trans (hτρτ.trans ht.1), ht.2⟩
      linarith
    calc (∫ t in τρ..τ, B.lam t ^ 4 * Zo B 3 t) / (253 * B.lam1) ^ 4
        ≤ (B.lam1 ^ 4 * qU * rampN2 3) / (253 * B.lam1) ^ 4 :=
          div_le_div_of_nonneg_right (hsub.trans (int_lam4_Z3_le hN)) hc.le
      _ = cqO * rampN2 3 := by
          unfold cqO qU; field_simp
  -- sqrt moments
  have IR3 : ∫ t in τρ..τ, epsE B t * 1 * √(Zo B 3 t) ≤ cqO * √(rampN2 3) := by
    have h := int_cs hτρτ nE (fun _ _ => zero_le_one) (fun t _ => Real.sqrt_nonneg _) cE continuousOn_const cR3
    have e2 : ∫ t in τρ..τ, epsE B t * √(Zo B 3 t) ^ 2 = ∫ t in τρ..τ, epsE B t * Zo B 3 t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hτρτ] at ht; rw [Real.sq_sqrt (nZ 3 t ht)]
    have e1 : ∫ t in τρ..τ, epsE B t * (1 : ℝ) ^ 2 = ∫ t in τρ..τ, epsE B t := by simp
    rw [e1, e2] at h
    refine h.trans ?_
    calc √(∫ t in τρ..τ, epsE B t) * √(∫ t in τρ..τ, epsE B t * Zo B 3 t)
        ≤ √cqO * √(cqO * rampN2 3) :=
          mul_le_mul (Real.sqrt_le_sqrt IE) (Real.sqrt_le_sqrt IM3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = cqO * √(rampN2 3) := by
          rw [Real.sqrt_mul (by unfold cqO; norm_num [SA.abar]), ← mul_assoc, Real.mul_self_sqrt (by
            unfold cqO; norm_num [SA.abar])]
  have hN2 : (0 : ℝ) ≤ rampN2 2 := by norm_num [rampN2]
  have hN3 : (0 : ℝ) ≤ rampN2 3 := by norm_num [rampN2]
  have hcq : (0 : ℝ) ≤ cqO := by unfold cqO; norm_num [SA.abar]
  have hl1 : 0 < ell1 := ell1_pos
  have hsob : 0 ≤ sobO rampN2 := Real.sqrt_nonneg _
  have IS2 : ∫ t in τρ..τ, epsE B t * sobT B t ^ 2 ≤ cqO * sobO rampN2 ^ 2 := by
    have e : ∀ t ∈ uIcc τρ τ, epsE B t * sobT B t ^ 2
        = (1 / ell1) * (epsE B t * Zo B 2 t) + 2 * (epsE B t * √(Zo B 2 t) * √(Zo B 3 t)) := by
      intro t ht
      rw [uIcc_of_le hτρτ] at ht
      unfold sobT
      rw [Real.sq_sqrt (by have := nZ 2 t ht; positivity)]
      ring
    rw [intervalIntegral.integral_congr e]
    have i2 : IntervalIntegrable (fun t => epsE B t * √(Zo B 2 t) * √(Zo B 3 t)) volume τρ τ :=
      ((cE.mul cR2).mul cR3).intervalIntegrable_of_Icc hτρτ
    rw [intervalIntegral.integral_add ((iM 2 (by norm_num)).const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have b2 : ∫ t in τρ..τ, epsE B t * √(Zo B 2 t) * √(Zo B 3 t) ≤ √(rampN2 2) * (cqO * √(rampN2 3)) := by
      calc ∫ t in τρ..τ, epsE B t * √(Zo B 2 t) * √(Zo B 3 t)
          ≤ ∫ t in τρ..τ, √(rampN2 2) * (epsE B t * 1 * √(Zo B 3 t)) :=
            intervalIntegral.integral_mono_on hτρτ i2
              ((((cE.mul continuousOn_const).mul cR3).intervalIntegrable_of_Icc hτρτ).const_mul _)
              fun t ht => by
                have := Real.sqrt_le_sqrt (dZ 2 (by norm_num) t ht)
                have hE := nE t ht
                have h3 := Real.sqrt_nonneg (Zo B 3 t)
                nlinarith [mul_nonneg hE h3]
        _ = √(rampN2 2) * ∫ t in τρ..τ, epsE B t * 1 * √(Zo B 3 t) := intervalIntegral.integral_const_mul _ _
        _ ≤ √(rampN2 2) * (cqO * √(rampN2 3)) := mul_le_mul_of_nonneg_left IR3 (Real.sqrt_nonneg _)
    have b1 := IMk 2 (by norm_num)
    unfold sobO
    rw [Real.sq_sqrt (by positivity)]
    have h1' : 1 / ell1 * ∫ t in τρ..τ, epsE B t * Zo B 2 t ≤ cqO * (rampN2 2 / ell1) := by
      calc 1 / ell1 * ∫ t in τρ..τ, epsE B t * Zo B 2 t ≤ 1 / ell1 * (cqO * rampN2 2) :=
            mul_le_mul_of_nonneg_left b1 (by positivity)
        _ = cqO * (rampN2 2 / ell1) := by ring
    have e : cqO * (rampN2 2 / ell1 + 2 * √(rampN2 2) * √(rampN2 3))
        = cqO * (rampN2 2 / ell1) + 2 * (√(rampN2 2) * (cqO * √(rampN2 3))) := by ring
    rw [e]
    exact add_le_add h1' (mul_le_mul_of_nonneg_left b2 (by norm_num))
  have ISob : ∫ t in τρ..τ, epsE B t * 1 * sobT B t ≤ cqO * sobO rampN2 := by
    have h := int_cs hτρτ nE (fun _ _ => zero_le_one) nS cE continuousOn_const cS
    have e1 : ∫ t in τρ..τ, epsE B t * (1 : ℝ) ^ 2 = ∫ t in τρ..τ, epsE B t := by simp
    rw [e1] at h
    refine h.trans ?_
    calc √(∫ t in τρ..τ, epsE B t) * √(∫ t in τρ..τ, epsE B t * sobT B t ^ 2)
        ≤ √cqO * √(cqO * sobO rampN2 ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt IE) (Real.sqrt_le_sqrt IS2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = cqO * sobO rampN2 := by
          rw [Real.sqrt_mul hcq, Real.sqrt_sq hsob, ← mul_assoc, Real.mul_self_sqrt hcq]
  have iC2 : IntervalIntegrable (fun t => epsE B t * (Zo B 2 t * sobT B t)) volume τρ τ :=
    (cE.mul ((cZ 2 (by norm_num)).mul cS)).intervalIntegrable_of_Icc hτρτ
  have iC3 : IntervalIntegrable (fun t => epsE B t * (√(Zo B 2 t) * sobT B t * √(Zo B 3 t))) volume τρ τ :=
    (cE.mul ((cR2.mul cS).mul cR3)).intervalIntegrable_of_Icc hτρτ
  have IC2 : ∫ t in τρ..τ, epsE B t * (Zo B 2 t * sobT B t) ≤ cqO * C222O rampN2 := by
    calc ∫ t in τρ..τ, epsE B t * (Zo B 2 t * sobT B t)
        ≤ ∫ t in τρ..τ, rampN2 2 * (epsE B t * 1 * sobT B t) :=
          intervalIntegral.integral_mono_on hτρτ iC2
            ((((cE.mul continuousOn_const).mul cS).intervalIntegrable_of_Icc hτρτ).const_mul _)
            fun t ht => by
              have := dZ 2 (by norm_num) t ht
              nlinarith [mul_nonneg (nE t ht) (nS t ht)]
      _ = rampN2 2 * ∫ t in τρ..τ, epsE B t * 1 * sobT B t := intervalIntegral.integral_const_mul _ _
      _ ≤ rampN2 2 * (cqO * sobO rampN2) := mul_le_mul_of_nonneg_left ISob hN2
      _ = cqO * C222O rampN2 := by unfold C222O; ring
  have IC3 : ∫ t in τρ..τ, epsE B t * (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) ≤ cqO * C223O rampN2 := by
    have i1 : IntervalIntegrable (fun t => epsE B t * sobT B t * √(Zo B 3 t)) volume τρ τ :=
      ((cE.mul cS).mul cR3).intervalIntegrable_of_Icc hτρτ
    have h := int_cs hτρτ nE nS (fun t _ => Real.sqrt_nonneg _) cE cS cR3
    have e2 : ∫ t in τρ..τ, epsE B t * √(Zo B 3 t) ^ 2 = ∫ t in τρ..τ, epsE B t * Zo B 3 t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hτρτ] at ht; rw [Real.sq_sqrt (nZ 3 t ht)]
    rw [e2] at h
    have h' : ∫ t in τρ..τ, epsE B t * sobT B t * √(Zo B 3 t) ≤ cqO * sobO rampN2 * √(rampN2 3) := by
      refine h.trans ?_
      calc √(∫ t in τρ..τ, epsE B t * sobT B t ^ 2) * √(∫ t in τρ..τ, epsE B t * Zo B 3 t)
          ≤ √(cqO * sobO rampN2 ^ 2) * √(cqO * rampN2 3) :=
            mul_le_mul (Real.sqrt_le_sqrt IS2) (Real.sqrt_le_sqrt IM3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = cqO * sobO rampN2 * √(rampN2 3) := by
            rw [Real.sqrt_mul hcq, Real.sqrt_mul hcq, Real.sqrt_sq hsob]
            have := Real.mul_self_sqrt hcq
            calc √cqO * sobO rampN2 * (√cqO * √(rampN2 3)) = (√cqO * √cqO) * sobO rampN2 * √(rampN2 3) := by ring
              _ = _ := by rw [this]
    calc ∫ t in τρ..τ, epsE B t * (√(Zo B 2 t) * sobT B t * √(Zo B 3 t))
        ≤ ∫ t in τρ..τ, √(rampN2 2) * (epsE B t * sobT B t * √(Zo B 3 t)) :=
          intervalIntegral.integral_mono_on hτρτ iC3 (i1.const_mul _) fun t ht => by
            have := Real.sqrt_le_sqrt (dZ 2 (by norm_num) t ht)
            have hp : 0 ≤ epsE B t * sobT B t * √(Zo B 3 t) :=
              mul_nonneg (mul_nonneg (nE t ht) (nS t ht)) (Real.sqrt_nonneg _)
            nlinarith
      _ = √(rampN2 2) * ∫ t in τρ..τ, epsE B t * sobT B t * √(Zo B 3 t) := intervalIntegral.integral_const_mul _ _
      _ ≤ √(rampN2 2) * (cqO * sobO rampN2 * √(rampN2 3)) := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)
      _ = cqO * C223O rampN2 := by unfold C223O; ring
  -- the oT part
  have iLZ : IntervalIntegrable (fun t => B.lam t / B.lam1 * Zo B j t) volume τρ τ :=
    ((cL.div_const _).mul (cZ j (by omega))).intervalIntegrable_of_Icc hτρτ
  have IT : ∫ t in τρ..τ, B.lam t / B.lam1 * Zo B j t ≤ rampN2 j / cm := by
    have hNj : 0 ≤ rampN2 j := by interval_cases j <;> norm_num [rampN2]
    calc ∫ t in τρ..τ, B.lam t / B.lam1 * Zo B j t ≤ ∫ t in τρ..τ, B.lam t / B.lam1 * rampN2 j :=
          intervalIntegral.integral_mono_on hτρτ iLZ ((cL.div_const _).intervalIntegrable_of_Icc hτρτ |>.mul_const _)
            fun t ht => mul_le_mul_of_nonneg_left (dZ j (by omega) t ht) (div_nonneg (hlpos t ht).le h1.le)
      _ = (∫ t in τρ..τ, B.lam t / B.lam1) * rampN2 j := intervalIntegral.integral_mul_const _ _
      _ ≤ 1 / cm * rampN2 j := mul_le_mul_of_nonneg_right IL hNj
      _ = rampN2 j / cm := by ring
  -- assemble
  have cf := cfO_nonneg hQ hO j
  have hD : 0 ≤ DPO := by unfold DPO; exact (mul_pos (DU_pos _) (phiU_pos _)).le
  have hkT : 0 ≤ kTO := by unfold kTO chipO; have := ell1_pos; norm_num [SA.abar]; positivity
  have eo : ∀ t, oPU B j t = DPO * DPO * (cfO j 0 * (epsE B t * Zo B 0 t) + cfO j 1 * (epsE B t * Zo B 1 t)
      + cfO j 2 * (epsE B t * Zo B 2 t) + cfO j 3 * (epsE B t * Zo B 3 t)
      + cfO j 4 * (epsE B t * (Zo B 2 t * sobT B t))
      + cfO j 5 * (epsE B t * (√(Zo B 2 t) * sobT B t * √(Zo B 3 t))))
      + kTO * DPO * (B.lam t / B.lam1 * Zo B j t) := by
    intro t; unfold oPU bracketM; ring
  simp_rw [eo]
  have i0 := (iM 0 (by norm_num)).const_mul (cfO j 0)
  have i1 := (iM 1 (by norm_num)).const_mul (cfO j 1)
  have i2 := (iM 2 (by norm_num)).const_mul (cfO j 2)
  have i3 := (iM 3 (by norm_num)).const_mul (cfO j 3)
  have i4 := iC2.const_mul (cfO j 4)
  have i5 := iC3.const_mul (cfO j 5)
  rw [intervalIntegral.integral_add ((((((i0.add i1).add i2).add i3).add i4).add i5).const_mul _)
      (iLZ.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
    intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3, intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1]
  simp only [intervalIntegral.integral_const_mul]
  have B0 := mul_le_mul_of_nonneg_left (IMk 0 (by norm_num)) (cf 0)
  have B1 := mul_le_mul_of_nonneg_left (IMk 1 (by norm_num)) (cf 1)
  have B2 := mul_le_mul_of_nonneg_left (IMk 2 (by norm_num)) (cf 2)
  have B3 := mul_le_mul_of_nonneg_left IM3 (cf 3)
  have B4 := mul_le_mul_of_nonneg_left IC2 (cf 4)
  have B5 := mul_le_mul_of_nonneg_left IC3 (cf 5)
  have Bsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add B0 B1) B2) B3) B4) B5
  have BT := mul_le_mul_of_nonneg_left IT (mul_nonneg hkT hD)
  have hDD : 0 ≤ DPO * DPO := mul_nonneg hD hD
  have Bs := mul_le_mul_of_nonneg_left Bsum hDD
  have eD : DeltaOTrue j rampN2 bzP z1P = DPO * DPO * (cfO j 0 * (cqO * rampN2 0) + cfO j 1 * (cqO * rampN2 1)
      + cfO j 2 * (cqO * rampN2 2) + cfO j 3 * (cqO * rampN2 3) + cfO j 4 * (cqO * C222O rampN2)
      + cfO j 5 * (cqO * C223O rampN2)) + kTO * DPO * (rampN2 j / cm) := by
    unfold DeltaOTrue
    rw [bracketO_eq_M hj, show kTO * DPO * (rampN2 j / cm) = kTO / cm * DPO * rampN2 j by ring, kTO_div_cm]
    unfold bracketM; ring
  rw [eD]
  linarith

/-- **`OuterSpec` (M7, Step 8 time integral)** at `Sd.o = oPU` and `U.P.outer = puLit.outer`. -/
theorem outerSpec_oPU {U : UData} {Sd : USide} {τρ : ℝ} (H : OuterTimeHyp B τρ σ) (hQ : QLink QHair)
    (hO : QLinkOuter QoHair) (hSd : ∀ j t, Sd.o j t = oPU B j t) (hU : U.P.outer = puLit.outer) :
    OuterSpec U τρ σ Sd := by
  intro τ hτ j hj
  simp_rw [hSd]
  refine (int_oPU_le H hQ hO hτ hj).trans ?_
  rw [hU, puLit_outer_eq hj]
  have hL := qLinkDelta_QHair hQ hO
  interval_cases j
  · exact hL.outer_0 _ _ _ rampN2_pad
  · exact hL.outer_1 _ _ _ rampN2_pad
  · exact hL.outer_2 _ _ _ rampN2_pad

/-! ### `UReg.o_cont`, `UReg.o_nonneg` for `oPU` -/

theorem oPU_continuousOn (H : OuterTimeHyp B τρ σ) {j : ℕ} (hj : j < 4) : ContinuousOn (oPU B j) (Icc τρ σ) := by
  have sub1 : Icc τρ σ ⊆ Icc B.τ₁ σ := Icc_subset_Icc H.t1_le le_rfl
  have cL : ContinuousOn B.lam (Icc τρ σ) := (lam_continuousOn H.frame).mono sub1
  have cE : ContinuousOn (epsE B) (Icc τρ σ) := (cL.div_const _).pow 4
  have cZ := H.Zcont
  have cR2 : ContinuousOn (fun t => √(Zo B 2 t)) (Icc τρ σ) :=
    Real.continuous_sqrt.comp_continuousOn (cZ 2 (by norm_num))
  have cR3 : ContinuousOn (fun t => √(Zo B 3 t)) (Icc τρ σ) :=
    Real.continuous_sqrt.comp_continuousOn (cZ 3 (by norm_num))
  have cS : ContinuousOn (sobT B) (Icc τρ σ) := by
    have h : ContinuousOn (fun t => Zo B 2 t / ell1 + 2 * √(Zo B 2 t) * √(Zo B 3 t)) (Icc τρ σ) :=
      ((cZ 2 (by norm_num)).div_const _).add ((continuousOn_const.mul cR2).mul cR3)
    exact Real.continuous_sqrt.comp_continuousOn h
  have cb : ContinuousOn (fun t => bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t))) (Icc τρ σ) := by
    unfold bracketM
    exact (((((continuousOn_const.mul (cZ 0 (by norm_num))).add (continuousOn_const.mul (cZ 1 (by norm_num)))).add
      (continuousOn_const.mul (cZ 2 (by norm_num)))).add (continuousOn_const.mul (cZ 3 (by norm_num)))).add
      (continuousOn_const.mul ((cZ 2 (by norm_num)).mul cS))).add
      (continuousOn_const.mul ((cR2.mul cS).mul cR3))
  have e : oPU B j = fun t => epsE B t * DPO * bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) * DPO + kTO * (B.lam t / B.lam1) * DPO * Zo B j t := rfl
  rw [e]
  exact (((cE.mul continuousOn_const).mul cb).mul continuousOn_const).add
    (((continuousOn_const.mul (cL.div_const _)).mul continuousOn_const).mul (cZ j hj))

theorem oPU_nonneg (hQ : QLink QHair) (hO : QLinkOuter QoHair) (H : OuterTimeHyp B τρ σ) (j : ℕ) :
    ∀ t ∈ Icc τρ σ, 0 ≤ oPU B j t := by
  intro t ht
  have hl := H.pos t ⟨H.t1_le.trans ht.1, ht.2⟩
  have nZ := fun k => Zo_nonneg H.h1 hl k (B := B)
  have cf := cfO_nonneg hQ hO j
  have hD : 0 ≤ DPO := by unfold DPO; exact (mul_pos (DU_pos _) (phiU_pos _)).le
  have hkT : 0 ≤ kTO := by unfold kTO chipO; have := ell1_pos; norm_num [SA.abar]; positivity
  have hS := sobT_nonneg (B := B) t
  have hE := epsE_nonneg (B := B) t
  have hb : 0 ≤ bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t) (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) := by
    unfold bracketM
    have r2 := Real.sqrt_nonneg (Zo B 2 t); have r3 := Real.sqrt_nonneg (Zo B 3 t)
    have p0 := mul_nonneg (cf 0) (nZ 0); have p1 := mul_nonneg (cf 1) (nZ 1)
    have p2 := mul_nonneg (cf 2) (nZ 2); have p3 := mul_nonneg (cf 3) (nZ 3)
    have p4 := mul_nonneg (cf 4) (mul_nonneg (nZ 2) hS)
    have p5 := mul_nonneg (cf 5) (mul_nonneg (mul_nonneg r2 hS) r3)
    linarith
  have hr := div_nonneg hl.le H.h1.le
  have q1 := mul_nonneg (mul_nonneg (mul_nonneg hE hD) hb) hD
  have q2 := mul_nonneg (mul_nonneg (mul_nonneg hkT hr) hD) (nZ j)
  unfold oPU
  linarith

end time

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.int_oPU_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_oPU_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.outerSpec_oPU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerSpec_oPU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.oPU_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oPU_continuousOn
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.oPU_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oPU_nonneg

end CWFlow.Hairclip.Step3.LemmaU.PU
