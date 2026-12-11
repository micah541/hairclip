import CWFlow.Hairclip.LemmaU.PUSpec
import CWFlow.Hairclip.LemmaU.QOuterDelta
import CWFlow.Hairclip.Toolkit2.Comparison
import CWFlow.Hairclip.Glue.HairConsts

/-!
# Lemma U, unit PU-S (3/3): `propU_of_specs` (Step 10 by `cmp`, Step 7 couplings), and the target statements

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_PUS/`. `LU:n` = `lemmaU_v44.tex` line `n`.

* `propU_of_specs` (**proved**): `UPos`, `UReg`, `PointSpec` (levels 0–2), `ConvSpec`, `CubicSpec`, `CoupSpec`,
  `OuterSpec`, `ForcSpec`, `LaunchSpec` ⟹ `PropULevel U B ρ τρ τ j` for every `τ ∈ [τρ, σ]`, `j < 3`. Levels are
  proved in the order 0, 1, 2 (Step 7 uses the lower levels' retained terms: the damping `s_k∫dDamp_k ≤ B_k`,
  `k = 0, 1`, and the absorber `b_den∫dAbs₁ ≤ B₁`). Step 10 is `Toolkit2.cmp` (`LU:235`).
* `energyU_le_of_propULevel`: `PropULevel` + `centreB U j ≤ c` ⟹ `𝔈_j(τ) ≤ c` (the retained terms are `≥ 0`).
* `uCrudeHolds`, `uFineHolds` (**statements only**, `LU_PLAN` §1.1 T1/T2): `uCrude_statement NumUCanonO … B K`,
  `uFine_statement NumUCanonO … B K` for every `K` whose `Eh, Bh, C0, C1` are those of `hairK` (`HairKEq`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### Integral helpers -/

section helpers

variable {a b : ℝ}

theorem int_add_le {f g : ℝ → ℝ} {A B : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h1 : (∫ t in a..b, f t) ≤ A) (h2 : (∫ t in a..b, g t) ≤ B) :
    (∫ t in a..b, (f t + g t)) ≤ A + B := by
  rw [intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)]
  linarith

theorem int_cmul_le {f : ℝ → ℝ} {c A : ℝ} (hc : 0 ≤ c) (h : (∫ t in a..b, f t) ≤ A) :
    (∫ t in a..b, c * f t) ≤ c * A := by
  rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left h hc

theorem int_zero_le : (∫ _t in a..b, (0 : ℝ)) ≤ 0 := by simp

theorem cont_cmul {f : ℝ → ℝ} {s : Set ℝ} (c : ℝ) (hf : ContinuousOn f s) : ContinuousOn (fun t => c * f t) s :=
  continuousOn_const.mul hf

end helpers

/-! ### Sign facts of the closure quantities -/

theorem Ek_nonneg {U : UData} (hU : UPos U) (j : ℕ) : 0 ≤ U.Ek j := by
  unfold UData.Ek; have := hU.Eh j; have := hU.dU j; positivity

theorem J_nonneg {U : UData} (hU : UPos U) : 0 ≤ U.J := by
  unfold UData.J eps28; have := hU.SigE; positivity

/-! ### Continuity and nonnegativity of the grouped densities -/

section dens

variable {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide}

theorem colD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (colD U B ρ j) (Icc τρ σ) := by
  have r : ∀ k < 4, ContinuousOn (dRamp B ρ k) (Icc τρ σ) := hR.ramp_cont
  interval_cases j
  · exact (cont_cmul _ (r 0 (by norm_num))).add (cont_cmul _ (r 1 (by norm_num)))
  · exact (((cont_cmul _ (r 0 (by norm_num))).add (cont_cmul _ (r 1 (by norm_num)))).add
      (cont_cmul _ (r 2 (by norm_num)))).add (cont_cmul _ (r 3 (by norm_num)))
  · exact (((cont_cmul _ (r 0 (by norm_num))).add (cont_cmul _ (r 1 (by norm_num)))).add
      (cont_cmul _ (r 2 (by norm_num)))).add (cont_cmul _ (r 3 (by norm_num)))

theorem rsD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (rsD B ρ j) (Icc τρ σ) := by
  interval_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact hR.rs_cont

theorem footD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (footD U B ρ j) (Icc τρ σ) := by
  interval_cases j
  · exact continuousOn_const
  · exact cont_cmul _ (hR.ramp_cont 2 (by norm_num))
  · exact cont_cmul _ (hR.ramp_cont 2 (by norm_num))

theorem cubD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (cubD U B ρ j) (Icc τρ σ) := by
  interval_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (cont_cmul _ hR.s33_cont).add (cont_cmul _ hR.t223_cont)

theorem cpD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (cpD B ρ j) (Icc τρ σ) := by
  interval_cases j
  · exact continuousOn_const
  · exact cont_cmul _ (hR.coup_cont 0 (by norm_num))
  · exact (cont_cmul _ (hR.coup_cont 0 (by norm_num))).add (cont_cmul _ (hR.coup_cont 1 (by norm_num)))

theorem bcD_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (bcD B ρ j) (Icc τρ σ) := by
  interval_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact cont_cmul _ (hR.abs_cont 1 (by norm_num))

theorem sDens_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) :
    ContinuousOn (sDens U B ρ Sd j) (Icc τρ σ) :=
  (((((((cont_cmul cplusB (hR.infl_cont j hj)).add (colD_cont hR hj)).add (rsD_cont hR hj)).add
    (footD_cont hR hj)).add (cubD_cont hR hj)).add (cpD_cont hR hj)).add (bcD_cont hR hj)).add (hR.o_cont j hj)

theorem hDens_cont (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) : ContinuousOn (hDens B ρ j) (Icc τρ σ) :=
  (cont_cmul _ (hR.damp_cont j hj)).add (cont_cmul _ (hR.abs_cont j hj))

theorem sDens_nonneg (hU : UPos U) (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) {t : ℝ} (ht : t ∈ Icc τρ σ) :
    0 ≤ sDens U B ρ Sd j t := by
  have r : ∀ k < 4, 0 ≤ dRamp B ρ k t := fun k hk => hR.ramp_nonneg k hk t ht
  have hK := hU.K
  have hfw := hU.footw
  have hi := mul_nonneg cplusB_pos.le (hR.infl_nonneg j hj t ht)
  have ho := hR.o_nonneg j hj t ht
  have g := GhL_nonneg
  unfold sDens
  interval_cases j
  · show 0 ≤ cplusB * dInfl B ρ 0 t + (U.P.K 0 0 * dRamp B ρ 0 t + U.P.K 0 1 * dRamp B ρ 1 t) + 0 + 0 + 0 + 0
      + 0 + Sd.o 0 t
    nlinarith [mul_nonneg (hK 0 0) (r 0 (by norm_num)), mul_nonneg (hK 0 1) (r 1 (by norm_num))]
  · show 0 ≤ cplusB * dInfl B ρ 1 t + (U.P.K 1 0 * dRamp B ρ 0 t + U.P.K 1 1 * dRamp B ρ 1 t
        + U.P.K 1 2 * dRamp B ρ 2 t + U.P.K 1 3 * dRamp B ρ 3 t) + 0 + U.P.footw 1 * dRamp B ρ 2 t + 0
      + GhL 1 0 * dCoup B ρ 0 t + 0 + Sd.o 1 t
    nlinarith [mul_nonneg (hK 1 0) (r 0 (by norm_num)), mul_nonneg (hK 1 1) (r 1 (by norm_num)),
      mul_nonneg (hK 1 2) (r 2 (by norm_num)), mul_nonneg (hK 1 3) (r 3 (by norm_num)),
      mul_nonneg (hfw 1) (r 2 (by norm_num)), mul_nonneg (g 1 0) (hR.coup_nonneg 0 (by norm_num) t ht)]
  · show 0 ≤ cplusB * dInfl B ρ 2 t + (U.P.K 2 0 * dRamp B ρ 0 t + U.P.K 2 1 * dRamp B ρ 1 t
        + U.P.K 2 2 * dRamp B ρ 2 t + U.P.K 2 3 * dRamp B ρ 3 t) + dRs B ρ t + U.P.footw 2 * dRamp B ρ 2 t
      + (U.P.c33 * dS33 B ρ t + U.P.c223 * dT223 B ρ t)
      + (GhL 2 0 * dCoup B ρ 0 t + GhL 2 1 * dCoup B ρ 1 t) + SA.abar * dAbs B ρ 1 t + Sd.o 2 t
    nlinarith [mul_nonneg (hK 2 0) (r 0 (by norm_num)), mul_nonneg (hK 2 1) (r 1 (by norm_num)),
      mul_nonneg (hK 2 2) (r 2 (by norm_num)), mul_nonneg (hK 2 3) (r 3 (by norm_num)),
      mul_nonneg (hfw 2) (r 2 (by norm_num)), mul_nonneg (g 2 0) (hR.coup_nonneg 0 (by norm_num) t ht),
      mul_nonneg (g 2 1) (hR.coup_nonneg 1 (by norm_num) t ht), hR.rs_nonneg t ht,
      mul_nonneg hU.c33 (hR.s33_nonneg t ht), mul_nonneg hU.c223 (hR.t223_nonneg t ht),
      mul_nonneg abar_pos.le (hR.abs_nonneg 1 (by norm_num) t ht)]

theorem hDens_nonneg (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) {t : ℝ} (ht : t ∈ Icc τρ σ) :
    0 ≤ hDens B ρ j t :=
  add_nonneg (mul_nonneg (retS_nonneg j) (hR.damp_nonneg j hj t ht))
    (mul_nonneg (absCoef_pos j).le (hR.abs_nonneg j hj t ht))

end dens

/-! ### Step 10 at one level (`cmp`) -/

/-- Step 10 for one level on `[τρ, τ]`: from the master inequality, the launch bound, a bound `Sb` on `∫σ_j` and the
forcing bound, `𝔈_j(τ) + ∫h_j ≤ (√(𝓛_j + Sb) + Φ_j)²`. -/
theorem level_of_cmp {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (hU : UPos U)
    (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) (hP : PointSpec U B ρ τρ σ Sd j)
    (hL : LaunchSpec U B ρ τρ) (hF : ForcSpec U τρ σ Sd) {τ : ℝ} (hτ : τ ∈ Icc τρ σ) {Sb : ℝ}
    (hSb : (∫ t in τρ..τ, sDens U B ρ Sd j t) ≤ Sb) :
    EU B ρ j τ + (∫ t in τρ..τ, hDens B ρ j t) ≤ (√(U.c.launch j + Sb) + U.c.Phi j) ^ 2 := by
  have hsub : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  have hIoo : Ioo τρ τ ⊆ Ioo τρ σ := Ioo_subset_Ioo le_rfl hτ.2
  have key := Toolkit2.cmp (y := EU B ρ j) (y' := Sd.Ed j) (h := hDens B ρ j) (σ := sDens U B ρ Sd j)
    (φ := Sd.phi j) hτ.1 ((hR.E_cont j hj).mono hsub) (fun t ht => hR.E_deriv j hj t (hIoo ht))
    (fun t ht => hR.E_nonneg j hj t (hsub ht)) ((hDens_cont hR hj).mono hsub)
    ((sDens_cont hR hj).mono hsub) ((hR.phi_cont j hj).mono hsub)
    (fun t ht => hDens_nonneg hR hj (hsub ht)) (fun t ht => sDens_nonneg hU hR hj (hsub ht))
    (fun t ht => hR.phi_nonneg j hj t (hsub ht)) (fun t ht => hP t (hIoo ht))
  refine key.trans ?_
  have hphi0 : 0 ≤ ∫ t in τρ..τ, Sd.phi j t :=
    intervalIntegral.integral_nonneg hτ.1 fun t ht => hR.phi_nonneg j hj t (hsub ht)
  have hA : EU B ρ j τρ + (∫ t in τρ..τ, sDens U B ρ Sd j t) ≤ U.c.launch j + Sb := by
    linarith [hL j hj]
  have h1 : √(EU B ρ j τρ + ∫ t in τρ..τ, sDens U B ρ Sd j t) ≤ √(U.c.launch j + Sb) := Real.sqrt_le_sqrt hA
  have h2 : (∫ t in τρ..τ, Sd.phi j t) ≤ U.c.Phi j := hF τ hτ j hj
  have h0 : 0 ≤ √(EU B ρ j τρ + ∫ t in τρ..τ, sDens U B ρ Sd j t) + ∫ t in τρ..τ, Sd.phi j t :=
    add_nonneg (Real.sqrt_nonneg _) hphi0
  exact pow_le_pow_left₀ h0 (add_le_add h1 h2) 2

/-- The retained integral splits: `∫h_j = [j≤1]s_j∫dDamp_j + absCoef_j∫dAbs_j`. -/
theorem int_hDens {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3)
    {τ : ℝ} (hτ : τ ∈ Icc τρ σ) :
    (∫ t in τρ..τ, hDens B ρ j t)
      = retS j * (∫ t in τρ..τ, dDamp B ρ j t) + absCoef j * (∫ t in τρ..τ, dAbs B ρ j t) := by
  have hsub : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  unfold hDens
  rw [intervalIntegral.integral_add
      ((cont_cmul _ ((hR.damp_cont j hj).mono hsub)).intervalIntegrable_of_Icc hτ.1)
      ((cont_cmul _ ((hR.abs_cont j hj).mono hsub)).intervalIntegrable_of_Icc hτ.1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ### The time-integral of `σ_j`, piece by piece -/

section pieces

variable {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide}

/-- `∫σ_j ≤` the sum of the eight piece bounds. -/
theorem int_sDens_le (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) {τ : ℝ} (hτ : τ ∈ Icc τρ σ)
    {A1 A2 A3 A4 A5 A6 A7 A8 : ℝ}
    (h1 : (∫ t in τρ..τ, cplusB * dInfl B ρ j t) ≤ A1) (h2 : (∫ t in τρ..τ, colD U B ρ j t) ≤ A2)
    (h3 : (∫ t in τρ..τ, rsD B ρ j t) ≤ A3) (h4 : (∫ t in τρ..τ, footD U B ρ j t) ≤ A4)
    (h5 : (∫ t in τρ..τ, cubD U B ρ j t) ≤ A5) (h6 : (∫ t in τρ..τ, cpD B ρ j t) ≤ A6)
    (h7 : (∫ t in τρ..τ, bcD B ρ j t) ≤ A7) (h8 : (∫ t in τρ..τ, Sd.o j t) ≤ A8) :
    (∫ t in τρ..τ, sDens U B ρ Sd j t) ≤ A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 := by
  have hs : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  have ab := hτ.1
  have c1 := (cont_cmul cplusB (hR.infl_cont j hj)).mono hs
  have c2 := (colD_cont (U := U) hR hj).mono hs
  have c3 := (rsD_cont hR hj).mono hs
  have c4 := (footD_cont (U := U) hR hj).mono hs
  have c5 := (cubD_cont (U := U) hR hj).mono hs
  have c6 := (cpD_cont hR hj).mono hs
  have c7 := (bcD_cont hR hj).mono hs
  have c8 := (hR.o_cont j hj).mono hs
  unfold sDens
  exact int_add_le ab ((((((c1.add c2).add c3).add c4).add c5).add c6).add c7) c8
    (int_add_le ab (((((c1.add c2).add c3).add c4).add c5).add c6) c7
      (int_add_le ab ((((c1.add c2).add c3).add c4).add c5) c6
        (int_add_le ab (((c1.add c2).add c3).add c4) c5
          (int_add_le ab ((c1.add c2).add c3) c4
            (int_add_le ab (c1.add c2) c3 (int_add_le ab c1 c2 h1 h2) h3) h4) h5) h6) h7) h8

theorem int_infl_le (hU : UPos U) (hC : ConvSpec U B ρ τρ σ) {j : ℕ} (hj : j < 3) {τ : ℝ}
    (hτ : τ ∈ Icc τρ σ) : (∫ t in τρ..τ, cplusB * dInfl B ρ j t) ≤ U.inflowT j := by
  have := int_cmul_le cplusB_pos.le (hC.infl τ hτ j hj)
  unfold UData.inflowT; rw [mul_assoc]; exact this

/-- Generic: `∫ K·dRamp_k ≤ K·bound`. -/
theorem int_Kramp_le {K A : ℝ} (hK : 0 ≤ K) {k : ℕ} {τ : ℝ} (h : (∫ t in τρ..τ, dRamp B ρ k t) ≤ A) :
    (∫ t in τρ..τ, K * dRamp B ρ k t) ≤ K * A := int_cmul_le hK h

theorem int_colD_le (hU : UPos U) (hR : UReg B ρ τρ σ Sd) (hC : ConvSpec U B ρ τρ σ) {j : ℕ} (hj : j < 3)
    {τ : ℝ} (hτ : τ ∈ Icc τρ σ) : (∫ t in τρ..τ, colD U B ρ j t) ≤ U.rampET j + U.rampXT j := by
  have hs : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  have ab := hτ.1
  have r : ∀ k < 4, ∀ c : ℝ, ContinuousOn (fun t => c * dRamp B ρ k t) (Icc τρ τ) :=
    fun k hk c => (cont_cmul c (hR.ramp_cont k hk)).mono hs
  have E := hC.rampE τ hτ
  have hX2 : (∫ t in τρ..τ, dRamp B ρ 2 t) ≤ U.X2 :=
    le_min (E 2 (by norm_num)) (hC.ramp2X τ hτ)
  have hX3 := hC.ramp3X τ hτ
  have K := hU.K
  interval_cases j
  · show (∫ t in τρ..τ, (U.P.K 0 0 * dRamp B ρ 0 t + U.P.K 0 1 * dRamp B ρ 1 t))
      ≤ U.P.K 0 0 * U.J * U.Ek 0 + U.P.K 0 1 * U.X1
    rw [mul_assoc (U.P.K 0 0)]
    exact int_add_le ab (r 0 (by norm_num) _) (r 1 (by norm_num) _)
      (int_Kramp_le (K 0 0) (E 0 (by norm_num))) (int_Kramp_le (K 0 1) (E 1 (by norm_num)))
  · show (∫ t in τρ..τ, (U.P.K 1 0 * dRamp B ρ 0 t + U.P.K 1 1 * dRamp B ρ 1 t
        + U.P.K 1 2 * dRamp B ρ 2 t + U.P.K 1 3 * dRamp B ρ 3 t))
      ≤ (U.P.K 1 0 * U.J * U.Ek 0 + U.P.K 1 1 * U.J * U.Ek 1) + (U.P.K 1 2 * U.X2 + U.P.K 1 3 * U.X3)
    have := int_add_le ab (((r 0 (by norm_num) _).add (r 1 (by norm_num) _)).add (r 2 (by norm_num) _))
      (r 3 (by norm_num) _)
      (int_add_le ab ((r 0 (by norm_num) _).add (r 1 (by norm_num) _)) (r 2 (by norm_num) _)
        (int_add_le ab (r 0 (by norm_num) _) (r 1 (by norm_num) _)
          (int_Kramp_le (K 1 0) (E 0 (by norm_num))) (int_Kramp_le (K 1 1) (E 1 (by norm_num))))
        (int_Kramp_le (K 1 2) hX2))
      (int_Kramp_le (K 1 3) hX3)
    exact this.trans (le_of_eq (by ring))
  · show (∫ t in τρ..τ, (U.P.K 2 0 * dRamp B ρ 0 t + U.P.K 2 1 * dRamp B ρ 1 t
        + U.P.K 2 2 * dRamp B ρ 2 t + U.P.K 2 3 * dRamp B ρ 3 t))
      ≤ (U.P.K 2 0 * U.J * U.Ek 0 + U.P.K 2 1 * U.J * U.Ek 1 + U.P.K 2 2 * U.J * U.Ek 2) + U.P.K 2 3 * U.X3
    have := int_add_le ab (((r 0 (by norm_num) _).add (r 1 (by norm_num) _)).add (r 2 (by norm_num) _))
      (r 3 (by norm_num) _)
      (int_add_le ab ((r 0 (by norm_num) _).add (r 1 (by norm_num) _)) (r 2 (by norm_num) _)
        (int_add_le ab (r 0 (by norm_num) _) (r 1 (by norm_num) _)
          (int_Kramp_le (K 2 0) (E 0 (by norm_num))) (int_Kramp_le (K 2 1) (E 1 (by norm_num))))
        (int_Kramp_le (K 2 2) (E 2 (by norm_num))))
      (int_Kramp_le (K 2 3) hX3)
    exact this.trans (le_of_eq (by ring))

theorem int_rsD_le (hC : ConvSpec U B ρ τρ σ) {j : ℕ} (hj : j < 3) {τ : ℝ} (hτ : τ ∈ Icc τρ σ) :
    (∫ t in τρ..τ, rsD B ρ j t) ≤ U.rsT j := by
  interval_cases j
  · exact int_zero_le
  · exact int_zero_le
  · exact hC.rs τ hτ

theorem int_footD_le (hU : UPos U) (hC : ConvSpec U B ρ τρ σ) {j : ℕ} (hj : j < 3) {τ : ℝ}
    (hτ : τ ∈ Icc τρ σ) : (∫ t in τρ..τ, footD U B ρ j t) ≤ U.footT j := by
  interval_cases j
  · exact int_zero_le
  · exact int_cmul_le (hU.footw 1) (hC.rampE τ hτ 2 (by norm_num))
  · exact int_cmul_le (hU.footw 2) (hC.rampE τ hτ 2 (by norm_num))

theorem int_cubD_le (hU : UPos U) (hR : UReg B ρ τρ σ Sd) (hS : CubicSpec U B ρ τρ σ) {j : ℕ} (hj : j < 3)
    {τ : ℝ} (hτ : τ ∈ Icc τρ σ) : (∫ t in τρ..τ, cubD U B ρ j t) ≤ U.S33T j + U.T223T j := by
  have hs : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  interval_cases j
  · show (∫ _t in τρ..τ, (0 : ℝ)) ≤ 0 + 0; simp
  · show (∫ _t in τρ..τ, (0 : ℝ)) ≤ 0 + 0; simp
  · show (∫ t in τρ..τ, (U.P.c33 * dS33 B ρ t + U.P.c223 * dT223 B ρ t)) ≤ U.S33 + U.T223
    have := int_add_le hτ.1 ((cont_cmul _ hR.s33_cont).mono hs) ((cont_cmul _ hR.t223_cont).mono hs)
      (int_cmul_le hU.c33 (hS.s33 τ hτ)) (int_cmul_le hU.c223 (hS.t223 τ hτ))
    unfold UData.S33 UData.T223
    linarith [mul_assoc U.P.c33 (√U.P2) (U.JF / √(Real.log 2) + √2 * √(√(U.JF ^ 3 * U.JG))),
      mul_assoc U.P.c223 (√(U.P2 * (U.JF / Real.log 2 + 2 * √(U.JF * U.JG)))) (√U.X3)]

end pieces

/-! ### Step 7: the lower levels' retained terms -/

section step7

variable {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide}

theorem int_nonneg_of {f : ℝ → ℝ} {τ : ℝ} (hτ : τ ∈ Icc τρ σ) (h : ∀ t ∈ Icc τρ σ, 0 ≤ f t) :
    0 ≤ ∫ t in τρ..τ, f t :=
  intervalIntegral.integral_nonneg hτ.1 fun t ht => h t (Icc_subset_Icc le_rfl hτ.2 ht)

/-- From level `k ∈ {0, 1}`: `∫dDamp_k ≤ B_k/s_k` (`LU:335`). -/
theorem damp_le_of_level (hR : UReg B ρ τρ σ Sd) {k : ℕ} (hk : k < 2) {τ : ℝ} (hτ : τ ∈ Icc τρ σ)
    (hlev : PropULevel U B ρ τρ τ k) : (∫ t in τρ..τ, dDamp B ρ k t) ≤ centreB U k / surp k := by
  have hk3 : k < 3 := by omega
  have hE := hR.E_nonneg k hk3 τ hτ
  have hA := mul_nonneg (absCoef_pos k).le (int_nonneg_of hτ (hR.abs_nonneg k hk3))
  have hs : retS k = surp k ∧ 0 < surp k := by
    interval_cases k
    · exact ⟨rfl, surp_zero_pos⟩
    · exact ⟨rfl, surp_one_pos⟩
  unfold PropULevel at hlev
  rw [hs.1] at hlev
  rw [le_div_iff₀ hs.2]
  linarith

/-- From level 1: `∫dAbs₁ ≤ B₁/b_den` (Lemma T(iii)). -/
theorem abs1_le_of_level (hR : UReg B ρ τρ σ Sd) {τ : ℝ} (hτ : τ ∈ Icc τρ σ)
    (hlev : PropULevel U B ρ τρ τ 1) : (∫ t in τρ..τ, dAbs B ρ 1 t) ≤ centreB U 1 / bden := by
  have hE := hR.E_nonneg 1 (by norm_num) τ hτ
  have hD := mul_nonneg (retS_nonneg 1) (int_nonneg_of hτ (hR.damp_nonneg 1 (by norm_num)))
  unfold PropULevel at hlev
  rw [absCoef_one] at hlev
  rw [le_div_iff₀ bden_pos]
  linarith

/-- `∫dCoup_k ≤ J E^k_k + D28φ28·B_k/s_k` (`UX:111`), from `CoupSpec` and the damping bound. -/
theorem coup_le (hU : UPos U) (hR : UReg B ρ τρ σ Sd) (hCp : CoupSpec B ρ τρ σ) {k : ℕ} (hk : k < 2)
    {τ : ℝ} (hτ : τ ∈ Icc τρ σ) {Bk : ℝ} (hD : (∫ t in τρ..τ, dDamp B ρ k t) ≤ Bk / surp k) :
    (∫ t in τρ..τ, dCoup B ρ k t) ≤ U.J * U.Ek k + D28pL * Bk / surp k := by
  have hs : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
  have hk3 : k < 3 := by omega
  have h1 : (∫ t in τρ..τ, dCoup B ρ k t) ≤ ∫ t in τρ..τ, D28pL * dDamp B ρ k t :=
    intervalIntegral.integral_mono_on hτ.1 (((hR.coup_cont k hk).mono hs).intervalIntegrable_of_Icc hτ.1)
      ((cont_cmul _ ((hR.damp_cont k hk3).mono hs)).intervalIntegrable_of_Icc hτ.1)
      fun t ht => hCp k hk t (hs ht)
  have h2 := int_cmul_le D28pL_pos.le hD
  have h3 := mul_nonneg (J_nonneg hU) (Ek_nonneg hU k)
  rw [mul_div_assoc]
  linarith

end step7

/-! ### Step 10 + Step 7: `propU_of_specs` -/

/-- **Prop. U from the fork specs** (`LU:247–278`, Steps 7 and 10): for every `τ ∈ [τρ, σ]` and `j < 3`, the level-`j`
conclusion with retained terms holds with `𝔅_j = centreB U j`. -/
theorem propU_of_specs {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (hU : UPos U)
    (hR : UReg B ρ τρ σ Sd) (hP : ∀ j < 3, PointSpec U B ρ τρ σ Sd j) (hC : ConvSpec U B ρ τρ σ)
    (hS : CubicSpec U B ρ τρ σ) (hCp : CoupSpec B ρ τρ σ) (hO : OuterSpec U τρ σ Sd) (hF : ForcSpec U τρ σ Sd)
    (hL : LaunchSpec U B ρ τρ) : ∀ τ ∈ Icc τρ σ, ∀ j < 3, PropULevel U B ρ τρ τ j := by
  intro τ hτ
  -- one level, given the coupling and b-coupling bounds
  have lev : ∀ j (hj : j < 3) (Bp : ℕ → ℝ), centreB U j = U.Bj Bp j →
      (∫ t in τρ..τ, cpD B ρ j t) ≤ U.coupT Bp j → (∫ t in τρ..τ, bcD B ρ j t) ≤ U.bT Bp j →
      PropULevel U B ρ τρ τ j := by
    intro j hj Bp hB hcp hbc
    have hSb := int_sDens_le (Sd := Sd) hR hj hτ (int_infl_le hU hC hj hτ) (int_colD_le hU hR hC hj hτ)
      (int_rsD_le hC hj hτ) (int_footD_le hU hC hj hτ) (int_cubD_le hU hR hS hj hτ) hcp hbc (hO τ hτ j hj)
    have key := level_of_cmp hU hR hj (hP j hj) hL hF hτ hSb
    rw [int_hDens hR hj hτ] at key
    unfold PropULevel
    rw [hB]
    have htot : U.c.launch j + (U.inflowT j + (U.rampET j + U.rampXT j) + U.rsT j + U.footT j
        + (U.S33T j + U.T223T j) + U.coupT Bp j + U.bT Bp j + U.P.outer j) = U.tot Bp j := by
      unfold UData.tot; ring
    rw [htot] at key
    unfold UData.Bj
    linarith
  -- level 0
  have L0 : PropULevel U B ρ τρ τ 0 :=
    lev 0 (by norm_num) (fun _ => 0) rfl (by show (∫ _t in τρ..τ, (0 : ℝ)) ≤ 0; simp)
      (by show (∫ _t in τρ..τ, (0 : ℝ)) ≤ 0; simp)
  have D0 := damp_le_of_level hR (by norm_num) hτ L0
  have C0 := coup_le hU hR hCp (k := 0) (by norm_num) hτ D0
  -- level 1
  have L1 : PropULevel U B ρ τρ τ 1 := by
    refine lev 1 (by norm_num) (fun _ => U.B0) rfl ?_ (by show (∫ _t in τρ..τ, (0 : ℝ)) ≤ 0; simp)
    show (∫ t in τρ..τ, GhL 1 0 * dCoup B ρ 0 t) ≤ GhL 1 0 * (U.J * U.Ek 0 + D28pL * U.B0 / surp 0)
    exact int_cmul_le (GhL_nonneg 1 0) C0
  have D1 := damp_le_of_level hR (by norm_num) hτ L1
  have C1 := coup_le hU hR hCp (k := 1) (by norm_num) hτ D1
  have A1 := abs1_le_of_level hR hτ L1
  -- level 2
  have L2 : PropULevel U B ρ τρ τ 2 := by
    have hs : Icc τρ τ ⊆ Icc τρ σ := Icc_subset_Icc le_rfl hτ.2
    refine lev 2 (by norm_num) (fun k => match k with | 0 => U.B0 | _ => U.B1) rfl ?_ ?_
    · show (∫ t in τρ..τ, (GhL 2 0 * dCoup B ρ 0 t + GhL 2 1 * dCoup B ρ 1 t))
        ≤ GhL 2 0 * (U.J * U.Ek 0 + D28pL * U.B0 / surp 0) + GhL 2 1 * (U.J * U.Ek 1 + D28pL * U.B1 / surp 1)
      exact int_add_le hτ.1 ((cont_cmul _ (hR.coup_cont 0 (by norm_num))).mono hs)
        ((cont_cmul _ (hR.coup_cont 1 (by norm_num))).mono hs)
        (int_cmul_le (GhL_nonneg 2 0) C0) (int_cmul_le (GhL_nonneg 2 1) C1)
    · show (∫ t in τρ..τ, SA.abar * dAbs B ρ 1 t) ≤ SA.abar * U.B1 / bden
      rw [mul_div_assoc]
      exact int_cmul_le abar_pos.le A1
  intro j hj
  interval_cases j
  · exact L0
  · exact L1
  · exact L2

/-- `PropULevel` + `centreB U j ≤ c` ⟹ `𝔈_j(τ) ≤ c` (the retained terms are nonnegative). -/
theorem energyU_le_of_propULevel {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (hR : UReg B ρ τρ σ Sd)
    {j : ℕ} (hj : j < 3) {τ : ℝ} (hτ : τ ∈ Icc τρ σ) (hlev : PropULevel U B ρ τρ τ j) {c : ℝ}
    (hc : centreB U j ≤ c) : energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ c := by
  have hD := mul_nonneg (retS_nonneg j) (int_nonneg_of hτ (hR.damp_nonneg j hj))
  have hA := mul_nonneg (absCoef_pos j).le (int_nonneg_of hτ (hR.abs_nonneg j hj))
  unfold PropULevel EU at hlev
  linarith

/-! ### The target statements (`LU_PLAN` §1.1, F-1): stated, not proved here -/

/-- `K` carries the certified `Ê, B̂, C0, C1` of `hairK` (`LU_PLAN` F-1: `Bh` must be equal; it enters the late
launch `q^D·2B̂` and the conclusion). Holds by `rfl`-type lemmas for `Cells.bsConsts … hairK`. -/
def HairKEq (K : BSConsts) : Prop :=
  (∀ j, K.Eh j = Glue.hairK.Eh j) ∧ (∀ j, K.Bh j = Glue.hairK.Bh j) ∧ (∀ k, K.C0 k = Glue.hairK.C0 k) ∧
    ∀ k, K.C1 k = Glue.hairK.C1 k

/-- **T1 (U-crude), the theorem to prove** (unit M9): `uCrude_statement NumUCanonO` for every `K` with `HairKEq`. -/
def uCrudeHolds : Prop :=
  ∀ (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts), HairKEq K →
    uCrude_statement NumUHair.NumUCanonO S Ds γ θ₀ B K

/-- **T2 (U-fine), the theorem to prove** (unit M9). -/
def uFineHolds : Prop :=
  ∀ (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts), HairKEq K →
    uFine_statement NumUHair.NumUCanonO S Ds γ θ₀ B K

/-! ### Axiom checks and prints -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.propU_of_specs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propU_of_specs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.energyU_le_of_propULevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyU_le_of_propULevel
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.level_of_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_of_cmp

set_option pp.parens true in
#check @propU_of_specs
set_option pp.parens true in
#print uCrudeHolds
set_option pp.parens true in
#print uFineHolds
set_option pp.parens true in
#print HairKEq

end CWFlow.Hairclip.Step3.LemmaU.PU
