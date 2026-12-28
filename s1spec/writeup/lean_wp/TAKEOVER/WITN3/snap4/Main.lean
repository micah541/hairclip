import CWFlow.Hairclip.Main.Final
import CWFlow.Hairclip.P2W4.CertE

/-!
# P2W4 6: the main theorem with `P2W4.BaseCertE` in place of `P2A.BaseCert`

All other premises and the conclusion are copied from `hairclip_blowup_finite` (`Main/Final.lean`).
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

/-- `hairclip_blowup_finite` with the late-phase premise on cells. -/
theorem hairclip_blowup_finiteE
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hP1 : P1X.P1Cert)
    (hP2 : P2W4.BaseCertE)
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
  hairclip_blowup_finite hC1 hC2 hC3 hP1 (P2W.baseCert_of_N (P2W2.baseCertN_of_M (P2W3.baseCertM_of_D (P2W4.baseCertD_of_E hP2)))) hSigns

/-- info: 'CWFlow.Hairclip.hairclip_blowup_finiteE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_finiteE

end CWFlow.Hairclip
