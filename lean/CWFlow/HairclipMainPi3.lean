import CWFlow.HairclipMainPi2
import CWFlow.HairclipGlue.Cert4SplitFinal
import CWFlow.Hairclip.CertRed.Cert1S

/-!
# `hairclip_blowupPi3`: `hairclip_blowupPi2` with `S := S1` and the step-4 premise split

* the shrinker is `S1Ex.S1` (exists, `exists_S1`); its tip fields are proved;
* `Cert1_ShrinkerS1S` (no `hTE`, `hN`);
* `Cert4_Step4HandoffPi` is replaced by `EnclosureCert`, `Cert4P2`, `ClosureSigns` (`cert4Pi_of_split`).

Same conclusion as `hairclip_blowupPi`, token for token.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupPi3 (f3 : ℝ → ℝ) (hdef : F3Def.IsF3Def S1Ex.S1 f3)
    (hC1 : Main.Cert1_ShrinkerS1S
      (SDDef.slowData6F S1Ex.S1 SDDef.slowLAMT f3 S1Ex.S1_tipEncl hdef))
    (hC2 : Main.Cert2_LinearCoercivityLM S1Ex.S1
      (SDDef.slowData6F S1Ex.S1 SDDef.slowLAMT f3 S1Ex.S1_tipEncl hdef))
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1
      (SDDef.slowData6F S1Ex.S1 SDDef.slowLAMT f3 S1Ex.S1_tipEncl hdef))
    (hEnc : Cert4Split.EnclosureCert)
    (hP2 : Cert4Split.Cert4P2 S1Ex.S1
      (SDDef.slowData6F S1Ex.S1 SDDef.slowLAMT f3 S1Ex.S1_tipEncl hdef))
    (hSigns : Main.ClosureSigns) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowupPi2 S1Ex.S1 f3 S1Ex.S1_tipEncl hdef hC1.toL hC2 hC3
    (cert4Pi_of_split hSigns hEnc hP2)

/-- info: 'CWFlow.Hairclip.hairclip_blowupPi3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupPi3

end CWFlow.Hairclip
