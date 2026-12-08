import CWFlow.Hairclip.SAD1.TheoremT
import CWFlow.Hairclip.SAD1.ConvCalc
import CWFlow.Hairclip.SAD1.PW0Final
import CWFlow.Hairclip.SAD1.PW1Final
import CWFlow.Hairclip.SAD1.PW2Final

/-!
# Proof of `SA_coreChartT_statement` and Full Assembly of Theorem `A:thm:A` (`SA_theorem_statementT SAlit`)

Closes the remaining open conjunct `(c)-chart` (`SA_coreChartT_statement K`) of `SAD1/TheoremT.lean`
and assembles `SA_level_statementT SAlit` and `SA_theorem_statementT SAlit` from the proved
levels `PW0.SA_level_atT_0`, `PW1.SA_level_atT_1`, and `PW2.M.SA_level_atT_2`.
Also proves `SA_F1_statement K` (`SA/Statement.lean`).
-/

open Set Real Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open TR Conv

private lemma iteratedDerivWithin_Icc_interior' {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n f x := by
  have h1 : iteratedDerivWithin n f (Icc a b ∩ Ioo a b) x = iteratedDerivWithin n f (Icc a b) x := by
    simp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_inter' (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))]
  rw [← h1, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

private lemma w_contDiffOn_XS {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ 4 (B.w D τ) (Icc (-XS) XS) := by
  have hmap : MapsTo (fun x : ℝ => (τ, x)) (Icc (-XS) XS) (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS) :=
    fun x hx => ⟨hτ, hx⟩
  have hu : ContDiffOn ℝ 4 (fun x => B.u (τ, x)) (Icc (-XS) XS) :=
    (h.u_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).of_le
      (WithTop.coe_le_coe.2 le_top)
  show ContDiffOn ℝ 4 (fun x => B.u (τ, x) - B.alpha τ * D.psi3 x - B.alpha τ ^ 2 * D.h2 x) _
  exact (hu.sub (contDiffOn_const.mul D.psi3_contDiff.contDiffOn)).sub
    (contDiffOn_const.mul D.h2_contDiff.contDiffOn)

/-- **Proof of `SA_coreChartT_statement K`** (`SAD1/TheoremT.lean:106`):
on `x ∈ [34.25, 60)`, `ChartIdC (-S.sigmaTip)` identifies `z^A_1(Y(σ)) = σ w″(x) + Dd_c(σ) + χ_1(σ)`
with `σ = x + S.sigmaTip ∈ [31.99, 57.76] ⊂ [28, 60]` and `Y(σ) ∈ [28, 60]`; the endpoint `x = 60`
follows by continuity of `wD2` on `[-60, 60]`. -/
theorem SA_coreChartT_holds (K : SAConsts) : SA_coreChartT_statement K := by
  intro S D B τ' N2 hH ha τ hτ hcc
  obtain ⟨W, hW⟩ := hcc
  have hcore := SA_theorem_coreT K hH ha τ hτ
  have htip := tipEncl_bounds hH.tip
  have hw4 : ContDiffOn ℝ 4 (B.w D τ) (Icc (-XS) XS) := w_contDiffOn_XS hH hτ
  have hw3o : ContDiffOn ℝ 3 (B.w D τ) (Ioo (-XS) XS) :=
    (hw4.mono Ioo_subset_Icc_self).of_le (by exact_mod_cast (show 3 ≤ 4 by norm_num))
  have hw2c : ContDiffOn ℝ 2 (B.w D τ) (Icc (-XS) XS) :=
    hw4.of_le (by exact_mod_cast (show 2 ≤ 4 by norm_num))
  set RHS := S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1
  -- First prove the bound on the half-open interval `[34.25, 60)` where `σ + c = x < XS`.
  have hIco : ∀ x ∈ Ico (34.25 : ℝ) 60,
      (x + S.sigmaTip) * |wD2 (B.w D τ) x| ≤ RHS := by
    intro x hx
    set c : ℝ := -S.sigmaTip
    set σ : ℝ := x + S.sigmaTip
    have hσc : σ + c = x := by simp [σ, c]
    have hσ_mem : σ ∈ Icc (28 : ℝ) 60 := ⟨by linarith [hx.1, htip.1], by linarith [hx.2.le, htip.2]⟩
    have hσ_pos : 0 < σ := by linarith [hσ_mem.1]
    have hlt_XS : σ + c < XS := by rw [hσc]; norm_num [XS]; exact hx.2
    obtain ⟨heY, hcid, _, hχ1⟩ := hW σ hσ_mem
    have hY_mem : W.Y σ ∈ Icc (28 : ℝ) 60 := by
      have he := abs_le.1 heY
      have hσ_lo : (32 : ℝ) ≤ σ := by linarith [hx.1, htip.1]
      have hσ_hi : σ ≤ 57.751 := by linarith [hx.2.le, htip.2]
      constructor <;> norm_num [eC] at he <;> linarith
    have hY14 : 14 < W.Y σ := by linarith [hY_mem.1]
    have hcid1 := (hcid hlt_XS hY14).2.1
    -- Differentiability of `σ' ↦ deriv w (σ' + c)` and `dProfC` at `σ = exp (log σ)`
    have hxI : x ∈ Ioo (-XS) XS := ⟨by norm_num [XS]; linarith [hx.1], by norm_num [XS]; exact hx.2⟩
    have hd_w : HasDerivAt (deriv (B.w D τ)) (iteratedDeriv 2 (B.w D τ) x) x := by
      simpa [iteratedDeriv_one] using hasDerivAt_iD isOpen_Ioo hw3o hxI (j := 1) (by norm_num)
    have hd_wc : HasDerivAt (fun σ' => deriv (B.w D τ) (σ' + c)) (iteratedDeriv 2 (B.w D τ) x) σ := by
      have h1 := (hσc ▸ hd_w).comp σ ((hasDerivAt_id σ).add_const c)
      rw [hσc, mul_one] at h1
      exact h1
    have hd_d_cont : ContDiffOn ℝ 3 (dProfC D (B.alpha τ) c) (Ioi 0) :=
      dProfC_contDiffOn D (B.alpha τ) c
    have hd_d : DifferentiableAt ℝ (dProfC D (B.alpha τ) c) σ :=
      ((hd_d_cont.contDiffAt (isOpen_Ioi.mem_nhds hσ_pos)).of_le
        (by exact_mod_cast (show 1 ≤ 3 by norm_num))).differentiableAt one_ne_zero
    have hexp : Real.exp (Real.log σ) = σ := Real.exp_log hσ_pos
    have hs1_sum : sDer 1 (fun σ' => deriv (B.w D τ) (σ' + c) + dProfC D (B.alpha τ) c σ') (Real.log σ) =
        σ * iteratedDeriv 2 (B.w D τ) x + sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ) := by
      have hdiff_wc : DifferentiableAt ℝ (fun σ' => deriv (B.w D τ) (σ' + c)) (Real.exp (Real.log σ)) := by
        rw [hexp]; exact hd_wc.differentiableAt
      have hdiff_d : DifferentiableAt ℝ (dProfC D (B.alpha τ) c) (Real.exp (Real.log σ)) := by
        rw [hexp]; exact hd_d
      have hsd : sDer 1 (fun σ' => deriv (B.w D τ) (σ' + c) + dProfC D (B.alpha τ) c σ') (Real.log σ) =
          Real.exp (Real.log σ) *
            deriv (fun σ' => deriv (B.w D τ) (σ' + c) + dProfC D (B.alpha τ) c σ') (Real.exp (Real.log σ)) :=
        sDer_one (hdiff_wc.add hdiff_d)
      rw [hsd, sDer_one hdiff_d, hexp]
      have hderiv_add : deriv (fun σ' => deriv (B.w D τ) (σ' + c) + dProfC D (B.alpha τ) c σ') σ =
          iteratedDeriv 2 (B.w D τ) x + deriv (dProfC D (B.alpha τ) c) σ := by
        exact (hd_wc.add hd_d.hasDerivAt).deriv
      rw [hderiv_add]
      ring
    rw [hs1_sum] at hcid1
    have hwD2_eq : wD2 (B.w D τ) x = iteratedDeriv 2 (B.w D τ) x :=
      iteratedDerivWithin_Icc_interior' 2 hxI
    rw [hwD2_eq]
    have h_eq : σ * iteratedDeriv 2 (B.w D τ) x =
        sDer 1 (B.vA τ) (Real.log (W.Y σ)) - sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ) - W.χ 1 σ := by
      linarith
    have habs : σ * |iteratedDeriv 2 (B.w D τ) x| = |σ * iteratedDeriv 2 (B.w D τ) x| := by
      rw [abs_mul, abs_of_pos hσ_pos]
    have hz1_le : |sDer 1 (B.vA τ) (Real.log (W.Y σ))| ≤ S1core (K.EhVec N2 HOdat) :=
      (hcore (W.Y σ) hY_mem).2
    have hd1_le : |sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ)| ≤ dCore 1 :=
      hH.dprof.core (B.alpha τ) (hH.alpha_le τ hτ) 1 σ hσ_mem
    calc σ * |iteratedDeriv 2 (B.w D τ) x|
        = |sDer 1 (B.vA τ) (Real.log (W.Y σ)) - sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ) - W.χ 1 σ| := by
          rw [habs, h_eq]
      _ ≤ |sDer 1 (B.vA τ) (Real.log (W.Y σ)) - sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ)| + |W.χ 1 σ| :=
          abs_sub _ _
      _ ≤ |sDer 1 (B.vA τ) (Real.log (W.Y σ))| + |sDer 1 (dProfC D (B.alpha τ) c) (Real.log σ)| + |W.χ 1 σ| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1 := by linarith
  -- Extend to `x = 60` by continuity of `(x + S.sigmaTip) * |wD2 (B.w D τ) x|` on `[-XS, XS]`.
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hcont_wD2 : ContinuousOn (wD2 (B.w D τ)) (Icc (-XS) XS) :=
      hw2c.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num [XS]))
    have hsub : Icc (34.25 : ℝ) 60 ⊆ Icc (-XS) XS := fun y hy =>
      ⟨by norm_num [XS]; linarith [hy.1], by norm_num [XS]; exact hy.2⟩
    have hcont : ContinuousOn (fun y => (y + S.sigmaTip) * |wD2 (B.w D τ) y|) (Icc (34.25 : ℝ) 60) :=
      (continuousOn_id.add continuousOn_const).mul (hcont_wD2.mono hsub).abs
    have hcl : (60 : ℝ) ∈ closure (Ico (34.25 : ℝ) 60) := by
      rw [closure_Ico (by norm_num : (34.25 : ℝ) ≠ 60)]
      exact ⟨by norm_num, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl
      ((hcont 60 ⟨by norm_num, le_rfl⟩).mono Ico_subset_Icc_self)
      continuousWithinAt_const hIco
  · exact hIco x ⟨hx.1, hlt⟩

/-- **All three levels of `(D1)` in the true reading (`SA_level_statementT SAlit`)**,
assembled from `PW0.SA_level_atT_0`, `PW1.SA_level_atT_1`, and `PW2.M.SA_level_atT_2`. -/
theorem SA_level_holdsT (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) : SA_level_statementT SAlit := by
  rw [SA_level_statementT_iff]
  intro j
  fin_cases j
  · exact PW0.SA_level_atT_0 hN
  · exact PW1.SA_level_atT_1 hN
  · exact PW2.M.SA_level_atT_2 hN hN2

/-- **Full Theorem `A:thm:A` (a)–(c) in the true reading (`SA_theorem_statementT SAlit`)**,
proved from `NumD1` and `NumD1L2`. -/
theorem SA_theorem_holdsT (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) : SA_theorem_statementT SAlit :=
  SA_theorem_statementT_of_level SAlit SAlit_gp_pos SAlit_Gh_nonneg SAlit_kap_nonneg SAlit_F2_nonneg
    (SA_level_holdsT hN hN2) (SA_coreChartT_holds SAlit)

/-- **Theorem `A:thm:A` (e), `(BΦ)` window part (`SA_F1_statement K`)**, proved unconditionally. -/
theorem SA_F1_holds (K : SAConsts) : SA_F1_statement K := by
  intro B KB τ' N2 hKB hwin τ hτ
  have hstrong : ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ →
      (∫ τ'' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
          Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ'') s ^ 2)
        ≤ KB.C0 k + KB.C1 k * T := by
    intro k hk τa T h1 hT h2
    have hW : Window B.τ₁ τ' τa T := ⟨h1, hT, h2.trans hτ.2⟩
    rcases hk with rfl | rfl
    · obtain ⟨hC0, hC1⟩ := hKB 1 (by decide)
      have hC0' : KB.C0 1 = K.C0of N2 HOdat 1 := by simpa using hC0
      have hC1' : KB.C1 1 = K.C1of N2 HOdat 1 := by simpa using hC1
      have hw := hwin 1 τa T hW
      simpa [XA, Xd, epsOm, hC0', hC1'] using hw
    · obtain ⟨hC0, hC1⟩ := hKB 2 (by decide)
      have hC0' : KB.C0 2 = K.C0of N2 HOdat 2 := by simpa using hC0
      have hC1' : KB.C1 2 = K.C1of N2 HOdat 2 := by simpa using hC1
      have hw := hwin 2 τa T hW
      simpa [XA, Xd, epsOm, hC0', hC1'] using hw
  refine ⟨fun k hk τa T h1 hT h2 => ?_, hstrong⟩
  have hle := hstrong k hk τa T h1 hT h2
  have hnn : 0 ≤ ∫ τ'' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
      Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ'') s ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith) fun τ'' _ => ?_
    refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => ?_
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (Real.exp_pos _).le)) (sq_nonneg _)
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_coreChartT_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_coreChartT_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_level_holdsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_holdsT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_theorem_holdsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_holdsT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_F1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_F1_holds

end CWFlow.Hairclip.Step3.SA.D1
