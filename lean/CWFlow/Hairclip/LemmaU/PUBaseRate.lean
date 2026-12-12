import CWFlow.Hairclip.LemmaU.PUSpec
import CWFlow.Hairclip.LemmaU.PUFacts
import CWFlow.Hairclip.LemmaU.PUEnergyLeib

/-!
# Lemma U, unit M5 (1/n): Step 2, the rates — `BaseSpec` from the Step-1 core bound (`PUBaseRate`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file; nothing existing is edited. `LU:n` = `lemmaU_v44.tex`.

Step 1 (the base quadratic terms, `LU:293–315`) ends with the **core bound** (`BaseCore`), pointwise in `t`:
`qB_j ≤ Σ_{k≤j} G_k ∫_supp εΨ z_k² + rIn_j + rOut_j`, all of the dissipation used inside, with the `Ĝ` row `G`.
Step 2 (`LU:317`) turns it into `BaseSpec` (`PUSpec.lean`): with `εΨ z² = D·(εη²χ²Wφ z²)` (`dCoup_k = ∫ D f_k`,
`dDamp_k = ∫ f_k`, `f_k ≥ 0`),
* `j ≤ 1`: `G_j D − (1−4ā)g ≤ Ĝ_jj D(28)φ(28) − (1−4ā)g = −s_j` on `s ≥ ln 28` (`D ≤ D(28) ≤ D28pL`);
* `j = 2`: on the inner ramp `[ln 28, ln 56]` (`χ = 1` there since `λ ≤ λ₁`) the bracket is `≤ [Ĝ₂₂D − (1−4ā)g]₊`, which
  is `dRs`; beyond `ln 56`, `Ĝ₂₂D ≤ Ĝ₂₂(1 + g/56⁴) ≤ Ĝ₂₂(1 + g/56⁴)φ(28) ≤ (1−4ā)g` by (R2) (`R2_PU`);
* cross terms: `G_k ≤ Ĝ_jk` and `dCoup_k ≥ 0`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### The Step-1 core bound -/

/-- `Σ_{k≤j} G_k dCoup_k`. -/
def coreSum (G : ℕ → ℝ) (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), G k * dCoup B ρ k t

/-- **The Step-1 core bound** at level `j` with `Ĝ` row `G` (the used dissipation is absorbed inside). -/
def BaseCore (B : BSData) (ρ τρ σ : ℝ) (Tm : UTerms) (j : ℕ) (G : ℕ → ℝ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.qB j t ≤ coreSum G B ρ j t + Tm.rIn j t + Tm.rOut j t

/-! ### The damping weight -/

/-- `εη²χ²Wφ` (the `dDamp` weight). -/
def fW (B : BSData) (ρ t s : ℝ) : ℝ :=
  epsU s * etaU (Real.exp s) ^ 2 * chiU B.lam1 (B.lam t * Real.exp s) ^ 2 * WU (s - Real.log (ρ / B.lam t)) * phiU s

theorem fW_nonneg (B : BSData) (ρ t s : ℝ) : 0 ≤ fW B ρ t s := by
  unfold fW epsU phiU
  have := (WU_pos (s - Real.log (ρ / B.lam t))).le
  positivity

theorem continuous_fW (B : BSData) (ρ t : ℝ) (h1 : 0 < B.lam1) (hl : 0 < B.lam t) : Continuous (fW B ρ t) := by
  have hss : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  have hc : Continuous fun s : ℝ => chiU B.lam1 (B.lam t * Real.exp s) := by
    unfold chiU
    exact continuous_const.sub (hss.comp ((((continuous_const.mul Real.continuous_exp).div_const _).log
      fun s => (div_pos (mul_pos hl (Real.exp_pos s)) (mul_pos (by norm_num [rChi]) h1)).ne').div_const _))
  have hW : Continuous fun s : ℝ => WU (s - Real.log (ρ / B.lam t)) := by
    unfold WU
    exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
  have hp : Continuous phiU := by unfold phiU; fun_prop
  have he : Continuous epsU := by unfold epsU; fun_prop
  unfold fW
  exact (((he.mul (PUE.continuous_etaU_exp.pow 2)).mul (hc.pow 2)).mul hW).mul hp

theorem dDamp_eq (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) :
    dDamp B ρ k t = ∫ s in Real.log 28..supTop B t, fW B ρ t s * zU B k t s ^ 2 := rfl

theorem dCoup_eq (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) :
    dCoup B ρ k t = ∫ s in Real.log 28..supTop B t, DU s * (fW B ρ t s * zU B k t s ^ 2) := by
  unfold dCoup
  congr 1; funext s; unfold fW PsiU; ring

/-! ### Fixed facts -/

theorem exp_neg_four_log (c : ℝ) (hc : 0 < c) : Real.exp (-(4 * Real.log c)) = (c ^ 4)⁻¹ := by
  rw [Real.exp_neg, show (4 : ℝ) * Real.log c = ((4 : ℕ) : ℝ) * Real.log c by norm_num, Real.exp_nat_mul,
    Real.exp_log hc]

theorem DU_le_of_ge {c s : ℝ} (hc : 0 < c) (hs : Real.log c ≤ s) : DU s ≤ 1 + gU / c ^ 4 := by
  unfold DU
  have h : Real.exp (-(4 * s)) ≤ Real.exp (-(4 * Real.log c)) := Real.exp_le_exp.2 (by linarith)
  rw [exp_neg_four_log c hc] at h
  have hg : (0 : ℝ) ≤ gU := by norm_num [gU]
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left h hg]

theorem DU_le_D28 {s : ℝ} (hs : Real.log 28 ≤ s) : DU s ≤ D28pL :=
  (DU_le_of_ge (by norm_num) hs).trans (by norm_num [gU, D28pL])

theorem DU_pos (s : ℝ) : 0 < DU s := by unfold DU gU; positivity

theorem cRate_pos : 0 < (1 - 4 * SA.abar) * gU := by norm_num [SA.abar, gU]

/-! ### Per-time lemmas -/

section PerTime

variable {B : BSData} {ρ t : ℝ}

theorem log28_le_supTop (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) :
    Real.log 28 ≤ supTop B t := by
  unfold supTop
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hl]; nlinarith

theorem log56_le_supTop (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) :
    Real.log 56 ≤ supTop B t := by
  unfold supTop
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hl]; nlinarith

theorem ii_fWz (h1 : 0 < B.lam1) (hl : 0 < B.lam t) {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn (zU B k t) (Icc a b)) :
    IntervalIntegrable (fun s => fW B ρ t s * zU B k t s ^ 2) volume a b :=
  (((continuous_fW B ρ t h1 hl).continuousOn).mul (hz.pow 2)).intervalIntegrable_of_Icc hab

theorem ii_DfWz (h1 : 0 < B.lam1) (hl : 0 < B.lam t) {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn (zU B k t) (Icc a b)) :
    IntervalIntegrable (fun s => DU s * (fW B ρ t s * zU B k t s ^ 2)) volume a b := by
  have hD : Continuous DU := by unfold DU; fun_prop
  exact ((hD.continuousOn).mul (((continuous_fW B ρ t h1 hl).continuousOn).mul (hz.pow 2))).intervalIntegrable_of_Icc hab

theorem dCoup_nonneg (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) (k : ℕ) :
    0 ≤ dCoup B ρ k t := by
  rw [dCoup_eq]
  exact intervalIntegral.integral_nonneg (log28_le_supTop h1 hl hle) fun s _ =>
    mul_nonneg (DU_pos s).le (mul_nonneg (fW_nonneg B ρ t s) (sq_nonneg _))

theorem ii_lin (h1 : 0 < B.lam1) (hl : 0 < B.lam t) {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn (zU B k t) (Icc a b)) (G c : ℝ) :
    IntervalIntegrable (fun s => (G * DU s - c) * (fW B ρ t s * zU B k t s ^ 2)) volume a b := by
  have hD : Continuous DU := by unfold DU; fun_prop
  exact (((continuous_const.mul hD).sub continuous_const).continuousOn.mul
    (((continuous_fW B ρ t h1 hl).continuousOn).mul (hz.pow 2))).intervalIntegrable_of_Icc hab

/-- `G dCoup_k − c dDamp_k = ∫ (G D − c) f_k`. -/
theorem rate_diff (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) {k : ℕ} (G c : ℝ)
    (hz : ContinuousOn (zU B k t) (Icc (Real.log 28) (supTop B t))) :
    G * dCoup B ρ k t - c * dDamp B ρ k t
      = ∫ s in Real.log 28..supTop B t, (G * DU s - c) * (fW B ρ t s * zU B k t s ^ 2) := by
  have hab := log28_le_supTop h1 hl hle
  rw [dCoup_eq, dDamp_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((ii_DfWz h1 hl hab hz).const_mul G) ((ii_fWz h1 hl hab hz).const_mul c)]
  congr 1; funext s; ring

/-- Levels `j ≤ 1`: `G dCoup_j − (1−4ā)g dDamp_j ≤ −s_j dDamp_j` for `G ≤ Ĝ_jj` (`LU:317`, (R<2)). -/
theorem rate_low (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) {j : ℕ} (hj : j ≤ 1) {G : ℝ}
    (hG : G ≤ GhL j j) (hz : ContinuousOn (zU B j t) (Icc (Real.log 28) (supTop B t))) :
    G * dCoup B ρ j t - (1 - 4 * SA.abar) * gU * dDamp B ρ j t ≤ -(retS j * dDamp B ρ j t) := by
  have hab := log28_le_supTop h1 hl hle
  rw [rate_diff h1 hl hle G _ hz, dDamp_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  have hR : retS j = (1 - 4 * SA.abar) * gU - GhL j j * D28pL := by
    interval_cases j <;> rfl
  have hGn : 0 ≤ GhL j j := GhL_nonneg j j
  refine intervalIntegral.integral_mono_on hab (ii_lin h1 hl hab hz G _) ((ii_fWz h1 hl hab hz).const_mul _).neg
    fun s hs => ?_
  have hD := DU_le_D28 hs.1
  have hf : 0 ≤ fW B ρ t s * zU B j t s ^ 2 := mul_nonneg (fW_nonneg B ρ t s) (sq_nonneg _)
  have hb : G * DU s - (1 - 4 * SA.abar) * gU ≤ -retS j := by
    rw [hR]; nlinarith [mul_le_mul_of_nonneg_right hG (DU_pos s).le, mul_le_mul_of_nonneg_left hD hGn]
  have := mul_le_mul_of_nonneg_right hb hf
  simp only [neg_mul] at this ⊢
  exact this

theorem ii_rs {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn (zU B 2 t) (Icc a b)) :
    IntervalIntegrable (fun s => epsU s * max 0 (GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU) * etaU (Real.exp s) ^ 2
      * WU (s - Real.log (ρ / B.lam t)) * phiU s * zU B 2 t s ^ 2) volume a b := by
  have hD : Continuous DU := by unfold DU; fun_prop
  have hW : Continuous fun s : ℝ => WU (s - Real.log (ρ / B.lam t)) := by
    unfold WU
    exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
  have hp : Continuous phiU := by unfold phiU; fun_prop
  have he : Continuous epsU := by unfold epsU; fun_prop
  have hm : Continuous fun s => max 0 (GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU) :=
    continuous_const.max ((continuous_const.mul hD).sub continuous_const)
  exact (((((he.mul hm).mul (PUE.continuous_etaU_exp.pow 2)).mul hW).mul hp).continuousOn.mul
    (hz.pow 2)).intervalIntegrable_of_Icc hab

/-- Level `2`: `G dCoup₂ − (1−4ā)g dDamp₂ ≤ dRs` for `G ≤ Ĝ₂₂` (`LU:317`, (R2)). -/
theorem rate_two (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) {G : ℝ}
    (hG : G ≤ GhL 2 2) (hz : ContinuousOn (zU B 2 t) (Icc (Real.log 28) (supTop B t))) :
    G * dCoup B ρ 2 t - (1 - 4 * SA.abar) * gU * dDamp B ρ 2 t ≤ dRs B ρ t := by
  have h56 := log56_le_supTop h1 hl hle
  have h2856 : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)
  have hz1 : ContinuousOn (zU B 2 t) (Icc (Real.log 28) (Real.log 56)) := hz.mono (Icc_subset_Icc le_rfl h56)
  have hz2 : ContinuousOn (zU B 2 t) (Icc (Real.log 56) (supTop B t)) := hz.mono (Icc_subset_Icc h2856 le_rfl)
  have hGn : 0 ≤ GhL 2 2 := GhL_nonneg 2 2
  rw [rate_diff h1 hl hle G _ hz, ← intervalIntegral.integral_add_adjacent_intervals
    (ii_lin h1 hl h2856 hz1 G _) (ii_lin h1 hl h56 hz2 G _)]
  have p1 : (∫ s in Real.log 28..Real.log 56, (G * DU s - (1 - 4 * SA.abar) * gU) * (fW B ρ t s * zU B 2 t s ^ 2))
      ≤ dRs B ρ t := by
    unfold dRs
    refine intervalIntegral.integral_mono_on h2856 (ii_lin h1 hl h2856 hz1 G _) (ii_rs h2856 hz1)
      fun s hs => ?_
    have hes : Real.exp s ≤ 56 := by
      calc Real.exp s ≤ Real.exp (Real.log 56) := Real.exp_le_exp.2 hs.2
        _ = 56 := Real.exp_log (by norm_num)
    have hchi : chiU B.lam1 (B.lam t * Real.exp s) = 1 :=
      chiU_of_le h1 (mul_pos hl (Real.exp_pos s)) (by
        have := mul_le_mul_of_nonneg_left hes hl.le
        unfold rChi; nlinarith)
    have hf : 0 ≤ fW B ρ t s * zU B 2 t s ^ 2 := mul_nonneg (fW_nonneg B ρ t s) (sq_nonneg _)
    have hb : G * DU s - (1 - 4 * SA.abar) * gU ≤ max 0 (GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU) :=
      (by nlinarith [mul_le_mul_of_nonneg_right hG (DU_pos s).le] :
        G * DU s - (1 - 4 * SA.abar) * gU ≤ GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU).trans (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hb hf
    refine this.trans (le_of_eq ?_)
    unfold fW; rw [hchi]; ring
  have p2 : (∫ s in Real.log 56..supTop B t, (G * DU s - (1 - 4 * SA.abar) * gU) * (fW B ρ t s * zU B 2 t s ^ 2))
      ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := Real.log 56) (b := supTop B t)]
    refine intervalIntegral.integral_mono_on h56 (ii_lin h1 hl h56 hz2 G _) intervalIntegrable_const fun s hs => ?_
    have hD := DU_le_of_ge (by norm_num) hs.1
    have hR2 := R2_PU
    have hp1 : (1 : ℝ) ≤ phi28L := by norm_num [phi28L]
    have hc0 : 0 ≤ 1 + gU / 56 ^ 4 := by norm_num [gU]
    have hf : 0 ≤ fW B ρ t s * zU B 2 t s ^ 2 := mul_nonneg (fW_nonneg B ρ t s) (sq_nonneg _)
    have hb : G * DU s - (1 - 4 * SA.abar) * gU ≤ 0 := by
      have e1 := mul_le_mul_of_nonneg_right hG (DU_pos s).le
      have e2 := mul_le_mul_of_nonneg_left hD hGn
      have e3 : GhL 2 2 * (1 + gU / 56 ^ 4) ≤ GhL 2 2 * (1 + gU / 56 ^ 4) * phi28L :=
        le_mul_of_one_le_right (mul_nonneg hGn hc0) hp1
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hb hf
  linarith

end PerTime

/-- **`BaseSpec` from the Step-1 core bound** (Step 2, `LU:317`). -/
theorem baseSpec_of_core {B : BSData} {ρ τρ σ : ℝ} {Tm : UTerms} {j : ℕ} {G : ℕ → ℝ} (hj : j < 3)
    (hreg : ∀ t ∈ Ioo τρ σ, 0 < B.lam1 ∧ 0 < B.lam t ∧ B.lam t ≤ B.lam1 ∧
      ∀ k ≤ j, ContinuousOn (zU B k t) (Icc (Real.log 28) (supTop B t)))
    (hG : ∀ k ≤ j, G k ≤ GhL j k) (hcore : BaseCore B ρ τρ σ Tm j G) : BaseSpec B ρ τρ σ Tm j := by
  intro t ht
  obtain ⟨h1, hl, hle, hz⟩ := hreg t ht
  have hc := hcore t ht
  have d0 := dCoup_nonneg (ρ := ρ) h1 hl hle 0
  have d1 := dCoup_nonneg (ρ := ρ) h1 hl hle 1
  unfold coreSum at hc
  interval_cases j
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc
    have r := rate_low (ρ := ρ) h1 hl hle (le_refl _ |>.trans (by norm_num)) (hG 0 le_rfl) (hz 0 le_rfl)
    simp only [cpD, rsD]
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc
    have r := rate_low (ρ := ρ) h1 hl hle le_rfl (hG 1 le_rfl) (hz 1 le_rfl)
    have c0 := mul_le_mul_of_nonneg_right (hG 0 (by norm_num)) d0
    simp only [cpD, rsD]
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc
    have r := rate_two (ρ := ρ) h1 hl hle (hG 2 le_rfl) (hz 2 le_rfl)
    have c0 := mul_le_mul_of_nonneg_right (hG 0 (by norm_num)) d0
    have c1 := mul_le_mul_of_nonneg_right (hG 1 (by norm_num)) d1
    simp only [cpD, rsD, retS, zero_mul, sub_zero]
    linarith

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.baseSpec_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseSpec_of_core

set_option pp.parens true in
#print BaseCore

end CWFlow.Hairclip.Step3.LemmaU.PU
