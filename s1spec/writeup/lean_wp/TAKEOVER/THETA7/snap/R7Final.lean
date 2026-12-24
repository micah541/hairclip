import CWFlow.Hairclip.F3Ex.Main
import CWFlow.Hairclip.ThetaL.R7Plug

/-!
# THETA7: `hairclip_blowupF3S`: the main theorem with Cert 2 from finite data

`hairclip_blowupF3` (`F3Ex/Main.lean`) with `Cert2F` replaced by `Cert2FS` = `Cert2_LinearCoercivityLS S1 DF3`: the four fields of
`Cert2F` that quantify over a test function (`proj123`, `q2lead`, `gb`, `qfull`) follow from `ThetaL.SpecCert`.
All other premises and the conclusion are those of `hairclip_blowupF3`, token for token.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- `Cert2F` with `proj123, q2lead, gb, qfull` replaced by the 13 comparisons `SpecCert`. -/
abbrev Cert2FS : Prop := Cert2_LinearCoercivityLS S1Ex.S1 DF3

theorem Cert2_LinearCoercivityLS.toF (h : Cert2FS) : Cert2F S1Ex.S1 DF3 :=
  have hb := Step3.SA.D1.TR.tipEncl_bounds S1Ex.S1_tipEncl
  { hTh := h.hTh
    hSpec := ThetaL.numSpectralU_of hb.1 hb.2 DF3.f3_cont h.hSC h.hSpec
    hMod := ThetaL.numModU_of hb.1 hb.2 DF3.f3_cont h.hSC h.hMod
    hE0M := ThetaL.numModE0_of hb.1 hb.2 DF3.f3_cont h.hSC h.h2c
    hNl0 := h.hNl0, hHJW := h.hHJW }

end CWFlow.Hairclip.Main

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupF3S
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hEnc : Cert4Split.EnclosureCert)
    (hP2 : Cert4Split.Cert4P2 S1Ex.S1 Main.DF3)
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
  hairclip_blowupF3 hC1 (Main.Cert2_LinearCoercivityLS.toF hC2) hC3 hEnc hP2 hSigns

/-- info: 'CWFlow.Hairclip.hairclip_blowupF3S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupF3S

end CWFlow.Hairclip
