import CWFlow.Hairclip.TipRay.ChartId2
import CWFlow.Hairclip.SAD1.TheoremT
import CWFlow.Hairclip.K5JoinCalc

/-!
# TipRay A6, unit U5 (`R_A5/DESIGN_A5.md` §3.3): the charts `RampChartC`, `CoreChartT` and the shell data

* `rampChartC_of_box` : `TR.RampChartC (−σ_tip) D B τ` from `ChartNum` and the ramp box on the chart range;
* `coreChartT_of_box` : `SA.D1.CoreChartT S D B τ` from `ChartNum` and the two-zone core box (where `x < 60`);
  the witness is `chartW` for `σ − σ_tip < 60` and the `w = 0` jet beyond (`chartWcut`);
* `shellChart_of_box` : at every `x ∈ [57, 60)`, `σ = x + σ_tip`, the master identity for `k ≤ 4` and the
  `ChartNum.shell` bounds at `cv σ` (`ShellBounds`); `|α| ≤ 2.5·10⁻⁴`.

Continuity of `χ^add_k` along the curve (for the integrability conjuncts) is proved from the atomised form
(`CE.continuousOn_eval`, `continuousOn_Ek`). Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue CE

/-! ### Continuity of the atomised objects -/

theorem CE.continuousOn_eval {β : Type} (e : CE β) {m : ℝ → β → ℝ} {s : Set ℝ}
    (h : ∀ a, ContinuousOn (fun σ => m σ a) s) : ContinuousOn (fun σ => e.eval (m σ)) s := by
  induction e with
  | atom a => exact h a
  | const c => exact continuousOn_const
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf

theorem continuousOn_Ek (k : ℕ) {V : ℝ → BA → ℝ} {s : Set ℝ} (hV : ∀ a, ContinuousOn (fun σ => V σ a) s)
    (h0 : ∀ σ ∈ s, (PJ 0).eval (V σ) ≠ 0) : ContinuousOn (fun σ => Ek k (V σ)) s := by
  refine CE.continuousOn_eval (ECE k) (m := fun σ => menvOf (V σ)) ?_
  intro a
  cases a with
  | Y => exact hV .Y
  | iq => exact continuousOn_const.div (CE.continuousOn_eval (PJ 0) hV) h0
  | N i => exact CE.continuousOn_eval (NJ i) hV
  | P i => exact CE.continuousOn_eval (PJ i) hV

theorem continuous_iteratedDeriv_psi3 (D : SlowData) {i : ℕ} (hi : i ≤ 4) : Continuous (iteratedDeriv i D.psi3) :=
  D.psi3_contDiff.continuous_iteratedDeriv i (by exact_mod_cast hi)
theorem continuous_iteratedDeriv_h2 (D : SlowData) {i : ℕ} (hi : i ≤ 4) : Continuous (iteratedDeriv i D.h2) :=
  D.h2_contDiff.continuous_iteratedDeriv i (by exact_mod_cast hi)

theorem continuous_Pj (D : SlowData) (α cs : ℝ) {j : ℕ} (hj : j ≤ 3) :
    Continuous (fun σ => Pj D α j (σ + cs)) :=
  ((continuous_const.mul (continuous_iteratedDeriv_psi3 D (by omega))).add
    (continuous_const.mul (continuous_iteratedDeriv_h2 D (by omega)))).comp (continuous_id.add continuous_const)

theorem continuous_wj (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ) {i : ℕ} (hi : i ≤ 4) :
    Continuous (wj D cs α ub i) :=
  ((contDiff_wOf D hub α).continuous_iteratedDeriv i (by exact_mod_cast hi)).comp
    (continuous_id.add continuous_const)

theorem continuous_cv_atom (S : Shrinker) (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ)
    (a : BA) : Continuous (fun σ => cv S D cs α ub σ a) := by
  have hsh : Continuous (fun σ : ℝ => σ + cs) := continuous_id.add continuous_const
  have hu0 : Continuous (fun σ => u0 D α (σ + cs)) :=
    ((continuous_const.mul D.psi3_contDiff.continuous).add (continuous_const.mul D.h2_contDiff.continuous)).comp hsh
  cases a with
  | Y =>
    exact ((contDiff_rayY_comp S S.smooth).continuous.comp hsh).sub
      (((continuous_wj D hub cs α (i := 0) (by norm_num)).add hu0).mul
        ((contDiff_rayH_comp S S.contDiff_T).continuous.comp hsh))
  | rY => exact (contDiff_rayY_comp S S.contDiff_T).continuous.comp hsh
  | rH => exact (contDiff_rayH_comp S S.contDiff_T).continuous.comp hsh
  | u => exact (continuous_wj D hub cs α (i := 0) (by norm_num)).add hu0
  | k i =>
    exact ((GraphOp.Fr.contDiff_k S).continuous_iteratedDeriv i (by exact_mod_cast le_top)).comp hsh
  | b i =>
    rcases i with _ | _ | i
    · exact (continuous_wj D hub cs α (i := 1) (by norm_num)).add (continuous_Pj D α cs (j := 0) (by norm_num))
    · exact (continuous_wj D hub cs α (i := 2) (by norm_num)).add (continuous_Pj D α cs (j := 1) (by norm_num))
    · exact continuous_const

theorem continuous_setB_cv_atom (S : Shrinker) (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ)
    (t2 t3 t4 : ℝ) (a : BA) : Continuous (fun σ => setB (cv S D cs α ub σ) t2 t3 t4 a) := by
  cases a with
  | Y => exact continuous_cv_atom S D hub cs α .Y
  | rY => exact continuous_cv_atom S D hub cs α .rY
  | rH => exact continuous_cv_atom S D hub cs α .rH
  | u => exact continuous_cv_atom S D hub cs α .u
  | k i => exact continuous_cv_atom S D hub cs α (.k i)
  | b i =>
    rcases i with _ | _ | _ | _ | _ | i
    · exact continuous_cv_atom S D hub cs α (.b 0)
    · exact continuous_cv_atom S D hub cs α (.b 1)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_cv_atom S D hub cs α (.b (i + 5))

theorem continuousOn_Ek_setB_cv (S : Shrinker) (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ)
    (k : ℕ) (t2 t3 t4 : ℝ) {s : Set ℝ} (hP : ∀ σ ∈ s, (PJ 0).eval (cv S D cs α ub σ) ≠ 0) :
    ContinuousOn (fun σ => Ek k (setB (cv S D cs α ub σ) t2 t3 t4)) s :=
  continuousOn_Ek k (fun a => (continuous_setB_cv_atom S D hub cs α t2 t3 t4 a).continuousOn)
    (fun σ hσ => by rw [PJ_setB_0]; exact hP σ hσ)

theorem continuousOn_chi (S : Shrinker) (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ)
    {k : ℕ} (hk : k ≤ 4) {s : Set ℝ} (hs : ∀ σ ∈ s, σ ≠ 0)
    (hP : ∀ σ ∈ s, (PJ 0).eval (cv S D cs α ub σ) ≠ 0) :
    ContinuousOn (fun σ => chiAddV D k α cs σ (wj D cs α ub 2 σ) (cv S D cs α ub σ)) s := by
  have E := fun t2 t3 t4 => continuousOn_Ek_setB_cv S D hub cs α k t2 t3 t4 hP
  have hEA : ContinuousOn (fun σ => EA k (cv S D cs α ub σ)) s := E 0 0 0
  have hEB2 : ContinuousOn (fun σ => EB2 k (cv S D cs α ub σ)) s := ((E 1 0 0).sub (E (-1) 0 0)).div_const 2
  have hEB3 : ContinuousOn (fun σ => EB3 k (cv S D cs α ub σ)) s := (E 0 1 0).sub (E 0 0 0)
  have hb0 := (continuous_cv_atom S D hub cs α (.b 0)).continuousOn (s := s)
  have hb1 := (continuous_cv_atom S D hub cs α (.b 1)).continuousOn (s := s)
  have hDat : ContinuousOn (fun σ => ChartSys.Dat k σ (fun m => setB (cv S D cs α ub σ) 0 0 0 (.b m))) s := by
    interval_cases k <;> simp only [ChartSys.Dat, setB_b0, setB_b1, setB_b2, setB_b3, setB_b4]
    · exact hb0
    · exact continuousOn_id.mul hb1
    · exact (continuousOn_id.mul hb1).add ((continuousOn_id.pow 2).mul continuousOn_const)
    · exact ((continuousOn_id.mul hb1).add ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
        continuousOn_const)).add ((continuousOn_id.pow 3).mul continuousOn_const)
    · exact (((continuousOn_id.mul hb1).add ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
        continuousOn_const)).add ((continuousOn_const.mul (continuousOn_id.pow 3)).mul continuousOn_const)).add
        ((continuousOn_id.pow 4).mul continuousOn_const)
  have hA : ContinuousOn (fun σ => Ak k σ (cv S D cs α ub σ)) s := hEA.sub hDat
  have hB2 : ContinuousOn (fun σ => Bk2 k σ (cv S D cs α ub σ)) s :=
    hEB2.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hB3 : ContinuousOn (fun σ => Bk3 k σ (cv S D cs α ub σ)) s :=
    hEB3.sub (continuousOn_const.mul (continuousOn_id.pow 3))
  have hU : Continuous (Uprof α) := continuous_const.mul (Real.continuous_rpow_const (by norm_num [pExp]))
  have hY := (continuous_cv_atom S D hub cs α .Y).continuousOn (s := s)
  have hP2 := (continuous_Pj D α cs (j := 2) (by norm_num)).continuousOn (s := s)
  have hP3 := (continuous_Pj D α cs (j := 3) (by norm_num)).continuousOn (s := s)
  have hw2 := (continuous_wj D hub cs α (i := 2) (by norm_num)).continuousOn (s := s)
  have hs2 : ∀ σ ∈ s, σ ^ 2 ≠ 0 := fun σ hσ => pow_ne_zero _ (hs σ hσ)
  exact ((((hA.add (hB2.mul hP2)).add (hB3.mul hP3)).sub
    (((hB2.div continuousOn_id hs).sub ((continuousOn_const.mul hB3).div (continuousOn_id.pow 2) hs2)).mul hw2)).add
    (continuousOn_const.mul (hU.continuousOn.sub (hU.comp_continuousOn hY))))

/-! ### The ramp chart -/

theorem ramp_range {S : Shrinker} (hTE : SA.D1.TR.TipEncl S) {σ : ℝ} (hσ : σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19)) :
    0 < σ ∧ σ + -S.sigmaTip ∈ Ioo (15 : ℝ) XS := by
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hw : SA.ws19 = 1 / 524288 := rfl
  rw [hw] at hσ
  refine ⟨by linarith [hσ.1], ⟨by linarith [hσ.1], ?_⟩⟩
  unfold XS; linarith [hσ.2]

/-- **Ramp chart from the box**, generic `BSData`. `ub` is any `C^∞` representative of `B.uAt τ` on `[−60, 60]`. -/
theorem rampChartC_of_box (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ alpha1) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hbox : ∀ σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19),
      RampBox (wj D (-S.sigmaTip) (B.alpha τ) ub 0 σ) (wj D (-S.sigmaTip) (B.alpha τ) ub 1 σ)
        (wj D (-S.sigmaTip) (B.alpha τ) ub 2 σ)) :
    SA.D1.TR.RampChartC (-S.sigmaTip) D B τ := by
  obtain ⟨hGS, hG⟩ := hReg
  obtain ⟨-, -, hk, hd⟩ := hGS
  have hch := hG.1
  have hc : Differentiable ℝ ((B.P τ).curve γ) := (Glue.curve_contDiff hγ ht).differentiable (by simp)
  have hg := gsub_of_charts S hub heq hk hd
  set cs := -S.sigmaTip with hcs
  set α := B.alpha τ with hαdef
  set W := chartW S D cs α ub with hW
  have hJ := fun σ (hσ : σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19)) =>
    hCN.ramp_jet σ hσ α _ _ _ hα (hbox σ hσ)
  have hYeq : ∀ σ, W.Y σ = cv S D cs α ub σ .Y := chartW_Y S D hub
  have hdYeq : ∀ σ, W.dY σ = (PJ 0).eval (cv S D cs α ub σ) := chartW_dY S D hub
  have hdYpos : ∀ σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19), 0 < W.dY σ := fun σ hσ =>
    yp_pos S hR (Odom_Icc (ramp_range hTE hσ).2) (hg.k _ (ramp_range hTE hσ).2) (hg.d _ (ramp_range hTE hσ).2)
  have hab : (14 - SA.ws19 : ℝ) ≤ 28 + SA.ws19 := by norm_num [SA.ws19]
  have hYcont : Continuous W.Y :=
    (contDiff_tipY S hub).continuous.comp (continuous_id.add continuous_const)
  have hrng : ∀ σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19), σ ≠ 0 := fun σ hσ => (ramp_range hTE hσ).1.ne'
  have hPne : ∀ σ ∈ Icc (14 - SA.ws19) (28 + SA.ws19), (PJ 0).eval (cv S D cs α ub σ) ≠ 0 := fun σ hσ => by
    rw [← hdYeq]; exact (hdYpos σ hσ).ne'
  have hint : ∀ k : Fin 4, IntervalIntegrable (fun σ => wW (σ + cs) * W.χ k σ ^ 2) volume
      (14 - SA.ws19) (28 + SA.ws19) := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ((K5.continuous_wW.comp (continuous_id.add continuous_const)).continuousOn).mul
      ((continuousOn_chi S D hub cs α (k := k) (by omega) hrng hPne).pow 2)
  refine ⟨W, ?_, ?_, ?_, hint⟩
  · -- cover by IVT
    intro y hy
    have hea : |W.Y (14 - SA.ws19) - (14 - SA.ws19)| ≤ SA.eR := by
      rw [hYeq]; exact (hJ _ ⟨le_rfl, hab⟩).2.2.2.2.1
    have heb : |W.Y (28 + SA.ws19) - (28 + SA.ws19)| ≤ SA.eR := by
      rw [hYeq]; exact (hJ _ ⟨hab, le_rfl⟩).2.2.2.2.1
    have hlo : W.Y (14 - SA.ws19) ≤ y := by
      have := (abs_le.1 hea).2; norm_num [SA.ws19, SA.eR] at this ⊢; linarith [hy.1]
    have hhi : y ≤ W.Y (28 + SA.ws19) := by
      have := (abs_le.1 heb).1; norm_num [SA.ws19, SA.eR] at this ⊢; linarith [hy.2]
    obtain ⟨σ, hσ, hσe⟩ := intermediate_value_Icc hab hYcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨σ, hσ, hσe⟩
  · intro σ hσ
    obtain ⟨hσ0, hx⟩ := ramp_range hTE hσ
    obtain ⟨hD, hpos, hId⟩ := chartIdC_of_charts S hN hR D hc hch hYm hub heq hk hd (α := α) hσ0 hx
    obtain ⟨j22, j32, j33, jd, je, jeps, jw⟩ := hJ σ hσ
    refine ⟨hD, hpos, hId, ?_, ?_, ?_, ?_, j22, j32, j33, ?_⟩
    · rw [hYeq]; exact je
    · rw [hYeq, hdYeq]; exact jeps
    · intro m hm; rw [hYeq, hdYeq]; exact jw m hm
    · intro k
      obtain ⟨M, -, -, hM⟩ := hCN.ramp_chi k
      exact ((hM σ hσ).2 α _ _ _ hα (hbox σ hσ)).trans (hM σ hσ).1
    · rw [chartW_dbeta22 S hR D hub hg.k hg.d hσ0 hx]; exact jd
  · intro k
    obtain ⟨M, hMi, hMX, hM⟩ := hCN.ramp_chi k
    refine le_trans ?_ hMX
    refine intervalIntegral.integral_mono_on hab (hint k) hMi fun σ hσ => ?_
    have hle := (hM σ hσ).2 α _ _ _ hα (hbox σ hσ)
    have h2 : W.χ k σ ^ 2 ≤ M σ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact mul_le_mul_of_nonneg_left h2 (wW_pos _).le

/-! ### The core chart -/

/-- The chart witness cut at `x = 60`: `chartW` where `σ + cs < 60`, the `w = 0` jet beyond. -/
def chartWcut (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) : SA.ChartW where
  Y σ := if σ + cs < XS then (chartW S D cs α ub).Y σ else chartVal S D cs α σ 0 0 0 .Y
  dY σ := (chartW S D cs α ub).dY σ
  χ k σ := if σ + cs < XS then (chartW S D cs α ub).χ k σ else chiAddV D (k : ℕ) α cs σ 0 (chartVal S D cs α σ 0 0 0)
  β22 σ := (chartW S D cs α ub).β22 σ
  β32 σ := (chartW S D cs α ub).β32 σ
  β33 σ := (chartW S D cs α ub).β33 σ

/-- **Core chart from the two-zone box.** -/
theorem coreChartT_of_box (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ alpha1) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hbox : ∀ σ ∈ Icc (28 : ℝ) 60, σ + -S.sigmaTip < XS →
      CoreBox σ (wj D (-S.sigmaTip) (B.alpha τ) ub 0 σ) (wj D (-S.sigmaTip) (B.alpha τ) ub 1 σ)
        (wj D (-S.sigmaTip) (B.alpha τ) ub 2 σ)) :
    SA.D1.CoreChartT S D B τ := by
  obtain ⟨hGS, hG⟩ := hReg
  obtain ⟨-, -, hk, hd⟩ := hGS
  have hch := hG.1
  have hc : Differentiable ℝ ((B.P τ).curve γ) := (Glue.curve_contDiff hγ ht).differentiable (by simp)
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  set cs := -S.sigmaTip with hcs
  set α := B.alpha τ with hαdef
  refine ⟨chartWcut S D cs α ub, fun σ hσ => ?_⟩
  by_cases hx : σ + cs < XS
  · have hW := hCN.core σ hσ α _ _ _ hα (hbox σ hσ hx)
    have hYc : (chartWcut S D cs α ub).Y σ = cv S D cs α ub σ .Y := by
      simp only [chartWcut, if_pos hx]; exact chartW_Y S D hub σ
    have hχ : ∀ k, (chartWcut S D cs α ub).χ k σ = (chartW S D cs α ub).χ k σ := fun k => by
      simp only [chartWcut, if_pos hx]
    refine ⟨by rw [hYc]; exact hW.1, fun _ => ?_, by rw [hχ]; exact hW.2.1, by rw [hχ]; exact hW.2.2⟩
    have hσ0 : 0 < σ := by linarith [hσ.1]
    have hxI : σ + cs ∈ Ioo (15 : ℝ) XS := ⟨by rw [hcs]; linarith [hσ.1], hx⟩
    have hId := (chartIdC_of_charts S hN hR D hc hch hYm hub heq hk hd (α := α) hσ0 hxI).2.2
    have hYW : (chartWcut S D cs α ub).Y σ = (chartW S D cs α ub).Y σ := by simp only [chartWcut, if_pos hx]
    intro h14
    rw [hYW] at h14 ⊢
    obtain ⟨e0, e1, e2, e3⟩ := hId h14
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hχ]; exact e0
    · rw [hχ]; exact e1
    · rw [hχ]; exact e2
    · rw [hχ]; exact e3
  · have hz : CoreBox σ 0 0 0 := by
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [RampBox, abs_zero, wR0, wR1, wR2]; norm_num
      · simp only [abs_zero]; norm_num
    have hW := hCN.core σ hσ α 0 0 0 hα hz
    refine ⟨?_, fun h => absurd h hx, ?_, ?_⟩
    · simp only [chartWcut, if_neg hx]; exact hW.1
    · simp only [chartWcut, if_neg hx]; exact hW.2.1
    · simp only [chartWcut, if_neg hx]; exact hW.2.2

/-! ### The shell -/

/-- The nine `ChartNum.shell` conjuncts at a base jet `v`. -/
def ShellBounds (σ α : ℝ) (v : BA → ℝ) : Prop :=
  (∀ k : Fin 5, |Ak k σ v + pExp ^ (k : ℕ) * (Uprof α σ - Uprof α (v .Y))| ≤ AshK k) ∧
    |Bk2 2 σ v| ≤ Bsh22 ∧ |Bk2 3 σ v| ≤ Bsh32 ∧ |Bk3 3 σ v| ≤ Bsh33 ∧ |Bk2 4 σ v| ≤ Bsh42 ∧
    |Bk3 4 σ v| ≤ Bsh43 ∧ |Bk4 4 σ v| ≤ Bsh44 ∧ |EQ 4 v| ≤ Bsh422 ∧ |v .Y - σ| ≤ eSh ∧
    |v .Y / (σ * (PJ 0).eval v) - 1| ≤ epsSh ∧
    ∀ m : ℕ, m ≤ 8 → (PJ 0).eval v * (σ / v .Y) ^ m ≤ 1 + rhoSh ∧ (v .Y / σ) ^ m / (PJ 0).eval v ≤ 1 + rhoSh

/-- **Shell data for the flux lemma**: at every `x ∈ [57, 60)`, `σ = x + σ_tip`, the master identity for `k ≤ 4` and
the `ChartNum.shell` bounds at `cv σ`. No B1(a): `|α| ≤ 2.5·10⁻⁴`. -/
theorem shellChart_of_box (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ 2.5e-4) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hbox : ∀ x ∈ Ico (57 : ℝ) 60, ShellBox (wOf D (B.alpha τ) ub x) (deriv (wOf D (B.alpha τ) ub) x)
      (iteratedDeriv 2 (wOf D (B.alpha τ) ub) x)) :
    ∀ x ∈ Ico (57 : ℝ) 60,
      (∀ k ≤ 4,
        sDer k (B.vA τ) (Real.log ((chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip))) =
          sDer k (fun σ' => deriv (B.w D τ) (σ' + -S.sigmaTip) + SA.D1.TR.dProfC D (B.alpha τ) (-S.sigmaTip) σ')
              (Real.log (x + S.sigmaTip))
            + (Ak k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip))
                + pExp ^ k * (Uprof (B.alpha τ) (x + S.sigmaTip)
                  - Uprof (B.alpha τ) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y)))
            + Bk2 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x
            + Bk3 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 4 ub x
            + Bk4 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 5 ub x
            + EQ k (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x ^ 2) ∧
      ShellBounds (x + S.sigmaTip) (B.alpha τ) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) := by
  obtain ⟨hGS, hG⟩ := hReg
  obtain ⟨-, -, hk, hd⟩ := hGS
  have hch := hG.1
  have hc : Differentiable ℝ ((B.P τ).curve γ) := (Glue.curve_contDiff hγ ht).differentiable (by simp)
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  intro x hx
  have hxx : x + S.sigmaTip + -S.sigmaTip = x := by ring
  have hσr : x + S.sigmaTip ∈ Icc (54.75 : ℝ) 57.76 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbx : ShellBox (wj D (-S.sigmaTip) (B.alpha τ) ub 0 (x + S.sigmaTip))
      (wj D (-S.sigmaTip) (B.alpha τ) ub 1 (x + S.sigmaTip)) (wj D (-S.sigmaTip) (B.alpha τ) ub 2 (x + S.sigmaTip)) := by
    simp only [wj, hxx, iteratedDeriv_zero, iteratedDeriv_one]; exact hbox x hx
  have hS := hCN.shell _ hσr (B.alpha τ) _ _ _ hα hbx
  refine ⟨fun k hk4 => ?_, hS⟩
  have hσ0 : 0 < x + S.sigmaTip := by linarith [hx.1]
  have hxI : x + S.sigmaTip + -S.sigmaTip ∈ Ioo (15 : ℝ) XS := by
    rw [hxx]; exact ⟨by linarith [hx.1], by unfold XS; exact hx.2⟩
  have h14 : 14 < (chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) := by
    rw [chartW_Y S D hub]
    have hYs : |cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y - (x + S.sigmaTip)| ≤ eSh :=
      hS.2.2.2.2.2.2.2.2.1
    have := (abs_le.1 hYs).1
    norm_num [eSh] at this ⊢
    linarith [hσr.1]
  have M := chart_master S hN hR D hc hch hYm hub heq hk hd (α := B.alpha τ) hσ0 hxI h14 hk4
  rw [hxx] at M
  exact M

/-- info: 'CWFlow.Hairclip.TipRay.rampChartC_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChartC_of_box

/-- info: 'CWFlow.Hairclip.TipRay.coreChartT_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartT_of_box

/-- info: 'CWFlow.Hairclip.TipRay.shellChart_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shellChart_of_box

end CWFlow.Hairclip.TipRay
