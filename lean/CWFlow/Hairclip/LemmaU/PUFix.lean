import CWFlow.Hairclip.LemmaU.PUBridge

/-!
# Lemma U, unit M4a (part 1): review fixes F-1, F-3, N-1 of `R_PUT/REVIEW_PUT.md`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4A/`. New file; nothing existing is edited.

* **N-1** `hasDerivAt_chiSqExp`: `s ↦ χ(λe^s)²` is differentiable everywhere (the `χ` analogue of
  `hasDerivAt_etaSqExp`), with the explicit derivative `2χ·(−S′(·)/ℓ₁)`.
* **F-3** `puTermsU U B ρ cθ := puTerms U.P B ρ cθ` (so the six specs cannot drift in `P`).
* **F-1** `W33Out_le_lit`, `W33Out_nonneg`: one constant `W = W33Out` can be used on both ramps:
  `0 ≤ W33Out ≤ lit_W33`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### N-1 -/

/-- The `s`-argument of the `S` in `χ(λe^s)` (`WJ.chiU_exp`). -/
def chiArg (lam1 lam s : ℝ) : ℝ := (s - (Real.log 253 + Real.log (lam1 / lam))) / ell1

/-- `ds χ(λe^s) = −S′(arg)/ℓ₁`. -/
def dChi (lam1 lam s : ℝ) : ℝ := -(LemmaO.sstep1 (chiArg lam1 lam s) * (1 / ell1))

/-- `d/ds χ(λe^s)²`. -/
def dChiSq (lam1 lam s : ℝ) : ℝ := 2 * chiU lam1 (lam * Real.exp s) * dChi lam1 lam s

theorem hasDerivAt_chiExp {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    HasDerivAt (fun s => chiU lam1 (lam * Real.exp s)) (dChi lam1 lam s) s := by
  have e : (fun s => chiU lam1 (lam * Real.exp s)) = fun s => 1 - LemmaO.sstep (chiArg lam1 lam s) :=
    funext fun s => WJ.chiU_exp h1 hl s
  rw [e]
  have ha : HasDerivAt (chiArg lam1 lam) (1 / ell1) s := by
    unfold chiArg
    simpa using ((hasDerivAt_id s).sub_const (Real.log 253 + Real.log (lam1 / lam))).div_const ell1
  have hc := (LemmaO.hasDerivAt_sstep (chiArg lam1 lam s)).comp s ha
  have := hc.const_sub 1
  unfold dChi
  simpa [Function.comp_def] using this

/-- **N-1.** `s ↦ χ(λe^s)²` has the classical derivative `dChiSq` everywhere. -/
theorem hasDerivAt_chiSqExp {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    HasDerivAt (fun s => chiU lam1 (lam * Real.exp s) ^ 2) (dChiSq lam1 lam s) s := by
  have := (hasDerivAt_chiExp h1 hl s).pow 2
  unfold dChiSq
  refine this.congr_deriv ?_
  push_cast; ring

theorem continuous_dChiSq {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) : Continuous (dChiSq lam1 lam) := by
  have hc : Continuous (fun s => chiU lam1 (lam * Real.exp s)) := by
    have e : (fun s => chiU lam1 (lam * Real.exp s)) = fun s => 1 - LemmaO.sstep (chiArg lam1 lam s) :=
      funext fun s => WJ.chiU_exp h1 hl s
    rw [e]
    refine continuous_const.sub (LemmaO.contDiff_sstep.continuous.comp ?_)
    unfold chiArg; fun_prop
  have hd : Continuous (dChi lam1 lam) := by
    unfold dChi chiArg
    exact (((LemmaO.continuous_sstep1).comp (by fun_prop : Continuous fun s : ℝ =>
      (s - (Real.log 253 + Real.log (lam1 / lam))) / ell1)).mul continuous_const).neg
  unfold dChiSq
  exact (continuous_const.mul hc).mul hd

theorem deriv_chiSqExp {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    deriv (fun s => chiU lam1 (lam * Real.exp s) ^ 2) s = dChiSq lam1 lam s :=
  (hasDerivAt_chiSqExp h1 hl s).deriv

/-- `etaSq` derivative as a named continuous function. -/
def dEtaSq (s : ℝ) : ℝ :=
  2 * etaU (Real.exp s) * (LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) * (1 / Real.log 2))

theorem continuous_dEtaSq : Continuous dEtaSq := by
  unfold dEtaSq
  have h : Continuous fun s => etaU (Real.exp s) := by
    have e : (fun s => etaU (Real.exp s)) = fun s => LemmaO.sstep ((s - Real.log 28) / Real.log 2) :=
      funext WJ.etaU_exp
    rw [e]; exact LemmaO.contDiff_sstep.continuous.comp (by fun_prop)
  exact (continuous_const.mul h).mul
    ((LemmaO.continuous_sstep1.comp (by fun_prop : Continuous fun s : ℝ => (s - Real.log 28) / Real.log 2)).mul
      continuous_const)

theorem dEtaSq_nonneg (s : ℝ) : 0 ≤ dEtaSq s := by
  unfold dEtaSq
  have h0 : 0 ≤ etaU (Real.exp s) := by
    rw [WJ.etaU_exp]; exact LemmaO.sstep_nonneg _
  have h1 := LemmaO.sstep1_nonneg ((s - Real.log 28) / Real.log 2)
  have h2 : 0 < 1 / Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  positivity

theorem hasDerivAt_etaSq' (s : ℝ) : HasDerivAt (fun s => etaU (Real.exp s) ^ 2) (dEtaSq s) s :=
  hasDerivAt_etaSqExp s

theorem deriv_etaSq' (s : ℝ) : deriv (fun s => etaU (Real.exp s) ^ 2) s = dEtaSq s :=
  (hasDerivAt_etaSqExp s).deriv

/-! ### F-3 -/

/-- **F-3.** The term record at the instantiation `P = U.P` (the specs are only true there). -/
def puTermsU (U : UData) (B : BSData) (ρ cθ : ℝ) : UTerms := puTerms U.P B ρ cθ

theorem puTermsU_eq (U : UData) (B : BSData) (ρ cθ : ℝ) : puTermsU U B ρ cθ = puTerms U.P B ρ cθ := rfl

/-! ### F-1 -/

/-- **F-1.** `W33Out ≤ lit_W33` (so one constant `W = W33Out` serves both ramps). -/
theorem W33Out_le_lit (hQ : QLink QHair) : W33Out ≤ lit_W33 := by
  have h := (coefO_mono hQ EO_W33_out_2).trans W33_out_2_le_lit
  unfold W33Out lit_W33
  exact h

theorem W33Out_nonneg (hQ : QLink QHair) : 0 ≤ W33Out := by
  unfold W33Out
  exact PE.eval_nonneg (fun i => (xBaseO_bnd hQ i).1) _

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.hasDerivAt_chiSqExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_chiSqExp
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.continuous_dChiSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_dChiSq
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.continuous_dEtaSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_dEtaSq
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.dEtaSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dEtaSq_nonneg
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.W33Out_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W33Out_le_lit
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.W33Out_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W33Out_nonneg

end CWFlow.Hairclip.Step3.LemmaU.PU
