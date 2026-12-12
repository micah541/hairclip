import CWFlow.Hairclip.LemmaU.PUSpec
import CWFlow.Hairclip.LemmaU.WJ.WeightJets

/-!
# Lemma U: Step 7 pointwise coupling bound `CoupSpec` (`LU:335`)

`ε Ψ ≤ D(28) · ε η² χ² W φ ≤ D28φ28 · ε η² χ² W φ` on `s ≥ ln 28`, so `dCoup k t ≤ D28pL * dDamp k t`
for every `k` and `t` with `ln 28 ≤ supTop B t`. Since `DU` is continuous and `≥ 1` everywhere, integrability of
the `dCoup` integrand and the `dDamp` integrand are equivalent, so `coupSpec_holds` needs no regularity hypothesis.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3

theorem DU_le_DU_log28 {s : ℝ} (hs : Real.log 28 ≤ s) : DU s ≤ DU (Real.log 28) := by
  unfold DU
  have h1 : Real.exp (-(4 * s)) ≤ Real.exp (-(4 * Real.log 28)) :=
    Real.exp_le_exp.2 (by linarith)
  have hg : (0 : ℝ) ≤ gU := by norm_num [gU]
  gcongr

theorem DU_log28_le_D28pL : DU (Real.log 28) ≤ D28pL := by
  unfold DU
  have h : Real.exp (-(4 * Real.log 28)) = 1 / 28 ^ 4 := by
    rw [Real.exp_neg, show 4 * Real.log 28 = (4 : ℕ) * Real.log 28 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num), one_div]
  rw [h]
  norm_num [gU, D28pL]

theorem D28pL_nonneg : (0 : ℝ) ≤ D28pL := by norm_num [D28pL]

theorem DU_le_D28pL {s : ℝ} (hs : Real.log 28 ≤ s) : DU s ≤ D28pL :=
  (DU_le_DU_log28 hs).trans DU_log28_le_D28pL

/-- Pointwise `CoupSpec` at any time `t` with `0 < lam1`, `0 < lam t ≤ lam1`. -/
theorem dCoup_le_D28pL_dDamp {B : BSData} {ρ t : ℝ} (k : ℕ) (h1 : 0 < B.lam1) (hl : 0 < B.lam t)
    (hle : B.lam t ≤ B.lam1) :
    dCoup B ρ k t ≤ D28pL * dDamp B ρ k t := by
  set lo := Real.log 28
  set hi := supTop B t
  have hlh : lo ≤ hi := (WJ.log28_lt_3795 h1 hl hle).le
  set g : ℝ → ℝ := fun s =>
    epsU s * etaU (Real.exp s) ^ 2 * chiU B.lam1 (B.lam t * Real.exp s) ^ 2 *
      WU (s - Real.log (ρ / B.lam t)) * phiU s * zU B k t s ^ 2
  set f : ℝ → ℝ := fun s => epsU s * PsiU B.lam1 (B.lam t) ρ s * zU B k t s ^ 2
  have hf : f = fun s => DU s * g s := by
    funext s
    simp only [f, g, PsiU]
    ring
  have hg : g = fun s => (DU s)⁻¹ * f s := by
    funext s
    rw [hf, inv_mul_cancel_left₀ (WJ.DU_pos' s).ne']
  have hfc : Continuous DU := WJ.contDiff_DU.continuous
  have hfic : Continuous fun s => (DU s)⁻¹ := hfc.inv₀ fun s => (WJ.DU_pos' s).ne'
  show (∫ s in lo..hi, f s) ≤ D28pL * (∫ s in lo..hi, g s)
  by_cases hgi : IntervalIntegrable g volume lo hi
  · rw [← intervalIntegral.integral_const_mul]
    have hfi : IntervalIntegrable f volume lo hi := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh] at hgi ⊢
      rw [hf]
      exact hgi.continuousOn_mul hfc.continuousOn isCompact_Icc
    refine intervalIntegral.integral_mono_on hlh hfi (hgi.const_mul D28pL) fun s hs => ?_
    rw [hf]
    have hg0 : 0 ≤ g s := by
      unfold g epsU
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (sq_nonneg _)) (WU_pos _).le) (WJ.phiU_pos' s).le) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (DU_le_D28pL hs.1) hg0
  · have hfi : ¬ IntervalIntegrable f volume lo hi := by
      intro hfint
      apply hgi
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh] at hfint ⊢
      rw [hg]
      exact hfint.continuousOn_mul hfic.continuousOn isCompact_Icc
    rw [intervalIntegral.integral_undef hfi, intervalIntegral.integral_undef hgi, mul_zero]

/-- **Step 7 pointwise (`CoupSpec`)**: `dCoup k t ≤ D28pL * dDamp k t` (`k < 2`, `t ∈ [τρ, σ]`). -/
theorem coupSpec_holds {B : BSData} {ρ τρ σ : ℝ} (h1 : 0 < B.lam1)
    (hl : ∀ t ∈ Icc τρ σ, 0 < B.lam t) (hle : ∀ t ∈ Icc τρ σ, B.lam t ≤ B.lam1) :
    CoupSpec B ρ τρ σ :=
  fun k _ t ht => dCoup_le_D28pL_dDamp k h1 (hl t ht) (hle t ht)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.dCoup_le_D28pL_dDamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dCoup_le_D28pL_dDamp
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.coupSpec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coupSpec_holds

end CWFlow.Hairclip.Step3.LemmaU.PU
