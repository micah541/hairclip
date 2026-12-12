import CWFlow.Hairclip.LemmaU.PURRatio
import CWFlow.Hairclip.LemmaU.QOuterDelta

/-!
# Lemma U: `QLink QHair` with the two route-[L] conjuncts discharged (`PUQLinkR`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M8B/` (review `R_W5LU` R-1, PL-3). New file; nothing existing is edited
(`QHLink`, `PUCubic` are committed and unchanged).

* `qD_summable_holds : Summable qDSeries` (PL-3): `W(σ) ≤ e^{−4(σ − ℓ₁ − 3/10)}`, so
  `qDSeries i ≤ C·(e^{−4ℓ₁})^i` with `e^{−4ℓ₁} < 1`. No numeric literal.
* `qLink_hair_of` (R-1): `QLink QHair` from the `L_max` conjunct and a producer of the remaining conjuncts; the
  `R_ratio` conjunct is filled by `R_ratio_of_L_max`, `qD_summable` by `qD_summable_holds`. Consumers that read
  `hQ.R_ratio` (e.g. `PUCubic`) are then fed by a Lean proof, not a certificate premise.
* `numUCanonO_of`: the same at the level of `NumUCanonO`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-- `W(σ) ≤ e^{−4(σ − ℓ₁ − 3/10)}`. -/
theorem WU_le_exp (σ : ℝ) : WU σ ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) := by
  unfold WU
  rw [Real.exp_neg (4 * (σ - ell1 - 3 / 10))]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (-(4 * (σ + 3 / 10)))])

/-- **PL-3**: `QLink.qD_summable` proved in Lean (geometric `W` tail). -/
theorem qD_summable_holds : Summable qDSeries := by
  have hl : 0 < ell1 := Real.log_pos (by norm_num)
  set r : ℝ := Real.exp (-(4 * ell1)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.2 (show -(4 * ell1) < 0 by linarith)
    rwa [Real.exp_zero] at h
  set C : ℝ := Real.exp (-(4 * (Real.log (350 / 56) - ell1 - 3 / 10))) with hC
  refine Summable.of_nonneg_of_le (fun i => (WU_pos _).le) (fun i => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  show WU (Real.log (350 / 56) + i * ell1) ≤ C * r ^ i
  refine (WU_le_exp _).trans (le_of_eq ?_)
  rw [hC, hr, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- **R-1**: `QLink QHair` with `R_ratio` filled by `R_ratio_of_L_max` and `qD_summable` by `qD_summable_holds`. -/
theorem qLink_hair_of (hL : PwLe kLmax InnerDomU QHair.L_max)
    (h : PwLe kRatio RatioDom QHair.R_ratio → Summable qDSeries → QLink QHair) : QLink QHair :=
  h (R_ratio_of_L_max hL) qD_summable_holds

/-- `NumUCanonO` with the two route-[L] conjuncts of `QLink` discharged in Lean. -/
theorem numUCanonO_of (hN : NumUHair QHair) (hO : QLinkOuter QoHair) (hL : PwLe kLmax InnerDomU QHair.L_max)
    (h : PwLe kRatio RatioDom QHair.R_ratio → Summable qDSeries → QLink QHair) : NumUCanonO :=
  ⟨⟨hN, qLink_hair_of hL h⟩, hO⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.qD_summable_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qD_summable_holds
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.qLink_hair_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qLink_hair_of
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.numUCanonO_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numUCanonO_of

end CWFlow.Hairclip.Step3.LemmaU.PU
