
/-- Continuity of the level-2 ramp basis `NumD1L2.BR`. -/
theorem BR_cont (m q : ℕ) : Continuous (NumD1L2.BR m q) := by
  unfold NumD1L2.BR
  split
  all_goals first
    | exact continuous_const
    | (unfold NumD1L2.BR_1_0; fun_prop) | (unfold NumD1L2.BR_1_1; fun_prop) | (unfold NumD1L2.BR_1_2; fun_prop)
    | (unfold NumD1L2.BR_2_0; fun_prop) | (unfold NumD1L2.BR_2_1; fun_prop) | (unfold NumD1L2.BR_2_2; fun_prop)
    | (unfold NumD1L2.BR_3_0; fun_prop) | (unfold NumD1L2.BR_3_1; fun_prop)

section Ramp

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem ramp_cont_aux {c : NumD1.Comps} {G Y : ℝ} :
    ContinuousOn (fun y => NumD1.prof NumD1L2.BR c (NumD1.tOfR y) * NumD1.epsOmY y
      + (G * (NumD1.epsOmY y * LemmaO.sPoly (NumD1.tOfR y) ^ 2) + Y * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2)))
      (Icc (14 : ℝ) 28) := by
  have ht := Asm0.tOfR_cont; have he := Asm0.epsOmY_cont
  have hp := (Asm0.prof_cont BR_cont c).comp_continuousOn ht
  have hs := ((by unfold LemmaO.sPoly; fun_prop : Continuous LemmaO.sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

/-- **The ramp `z₂²` budget**: base `YC₂` (incl. the unit densities), Lemma L weight and the class part `q₂` give the field
weight `Asm2.Fq22`. -/
theorem rate_ramp2 {YC2 : ℝ} (hnum : Ghat YC2 YaL (cp2 0) 0 0 ≤ 9.5088494864409e4) :
    YC2 * (∫ s in lo..l28, fT B τ' τ 2 s) + (∫ s in lo..l28, fK2 (cp2 0) B τ' τ s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2)
      ≤ ∫ s in lo..l28, Asm2.Fq22 (Real.exp s) * zJ B τ' τ 2 s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have c1 := cont_fT h hlt hτ 2 le_rfl hq
  have cK := cont_fK2 h hlt hτ (cp2 0) le_rfl hq
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz1 := (cz h hlt hτ 2).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2)
      (Icc lo l28) :=
    (PW0.continuous_K0.continuousOn.mul ((Asm0.prof_cont BR_cont _).comp ht).continuousOn).mul (cz1.pow 2)
  have cF : ContinuousOn (fun s => Asm2.Fq22 (Real.exp s) * zJ B τ' τ 2 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp (ramp_cont_aux h hlt hτ)).mul (cz1.pow 2)
  have c1' : ContinuousOn (fun s => YC2 * fT B τ' τ 2 s) (Icc lo l28) := continuousOn_const.mul c1
  have c1K : ContinuousOn (fun s => YC2 * fT B τ' τ 2 s + fK2 (cp2 0) B τ' τ s) (Icc lo l28) := c1'.add cK
  have cL : ContinuousOn (fun s => YC2 * fT B τ' τ 2 s + fK2 (cp2 0) B τ' τ s
      + K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2) (Icc lo l28) := c1K.add cq
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq),
    ← intervalIntegral.integral_add (c1K.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cq.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    (cF.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hc : (0 : ℝ) < cp2 0 := cp2_pos 0 (by norm_num)
  have hK := lemmaLK_le (cp2 0) s hc
  obtain ⟨y0, y1, y2⟩ := YL_low (hs.2.le.trans (lg (by norm_num) (by norm_num)))
  rw [y0, y1, y2] at hK
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_div] at hK
  obtain ⟨-, -, -, -, -, br, -⟩ := ramp_basis hs
  rw [br] at hK
  have hT := Th_nonneg s
  have hGr := mul_le_mul_of_nonneg_left hnum hT
  have e1 : YC2 * Th s + Th s * (YaL ^ 2 / (4 * cp2 0) + 25 * YaL / 2 + 5 * 0 + 0 / 2)
      = Th s * Ghat YC2 YaL (cp2 0) 0 0 := by unfold Ghat; ring
  simp only [mul_zero, zero_div, add_zero] at e1
  have eFq : Asm2.Fq22 (Real.exp s) = K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s)
      + (9.5088494864409e4 * Th s + YaL * (K0 s * |NumD1.rhoR (tin s)| / 2)) := by
    simp only [Asm2.Fq22, tOfR_exp, ← K0_eq, Th_ramp h hlt hτ hs, YaL]; ring
  have tot : YC2 * Th s + lemmaLK (cp2 0) Th Th1 Th2 YL YL1 YL2 s
      + K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) ≤ Asm2.Fq22 (Real.exp s) := by
    rw [eFq]; linarith
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ 2 s))
  simp only [fT, fK2]
  nlinarith

/-- **A ramp `z_k²` budget without Lemma L weight** (`k = 0, 1` at level 2): base `YC_k` and the class part `q_k` give the
field weight `prof q_k εω + G εωS²` (`Asm2.Fq20`, `Fq21`, `Y_C = 0`). -/
theorem rate_rampLow (k : ℕ) {c : NumD1.Comps} {G YC : ℝ} (hY0 : 0 ≤ YC) (hnum : YC ≤ G) :
    YC * (∫ s in lo..l28, fT B τ' τ k s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR c (tin s) * zJ B τ' τ k s ^ 2)
      ≤ ∫ s in lo..l28, (NumD1.prof NumD1L2.BR c (NumD1.tOfR (Real.exp s)) * NumD1.epsOmY (Real.exp s)
          + (G * (NumD1.epsOmY (Real.exp s) * LemmaO.sPoly (NumD1.tOfR (Real.exp s)) ^ 2)
            + 0 * (NumD1.epsOmY (Real.exp s) * |NumD1.rhoR (NumD1.tOfR (Real.exp s))| / 2))) * zJ B τ' τ k s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have c0 := cont_fT h hlt hτ k le_rfl hq
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz0 := (cz h hlt hτ k).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1L2.BR c (tin s) * zJ B τ' τ k s ^ 2) (Icc lo l28) :=
    (PW0.continuous_K0.continuousOn.mul ((Asm0.prof_cont BR_cont _).comp ht).continuousOn).mul (cz0.pow 2)
  have cF := (exp_cont_ramp (ramp_cont_aux h hlt hτ (c := c) (G := G) (Y := 0))).mul (cz0.pow 2)
  have c0' : ContinuousOn (fun s => YC * fT B τ' τ k s) (Icc lo l28) := continuousOn_const.mul c0
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cq.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq ((c0'.add cq).intervalIntegrable_of_Icc hpq)
    (cF.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hT := Th_nonneg s
  have eFq : NumD1.prof NumD1L2.BR c (NumD1.tOfR (Real.exp s)) * NumD1.epsOmY (Real.exp s)
        + (G * (NumD1.epsOmY (Real.exp s) * LemmaO.sPoly (NumD1.tOfR (Real.exp s)) ^ 2)
          + 0 * (NumD1.epsOmY (Real.exp s) * |NumD1.rhoR (NumD1.tOfR (Real.exp s))| / 2))
      = K0 s * NumD1.prof NumD1L2.BR c (tin s) + G * Th s := by
    simp only [tOfR_exp, ← K0_eq, Th_ramp h hlt hτ hs]; ring
  have tot : YC * Th s + K0 s * NumD1.prof NumD1L2.BR c (tin s)
      ≤ K0 s * NumD1.prof NumD1L2.BR c (tin s) + G * Th s := by
    have := mul_le_mul_of_nonneg_right hnum hT; linarith
  rw [eFq]
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ k s))
  simp only [fT]
  nlinarith

end Ramp

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.rate_mid2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_mid2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.rateLow_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rateLow_piece
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.rate_out2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_out2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.rate_ramp2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_ramp2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.rate_rampLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_rampLow

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
