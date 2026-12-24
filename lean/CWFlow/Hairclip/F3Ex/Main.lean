import CWFlow.Hairclip.F3Ex.Reduce
import CWFlow.Hairclip.ThetaL.Plug
import CWFlow.HairclipMainPi3

/-!
# F3Ex 7: `hairclip_blowupF3`: the main theorem without `f₃`

`hairclip_blowupPi3` with `f₃ := F3 S1` (constructed, `Adj.lean`):

* no `f3`, no `IsF3Def` hypothesis; the field `hF3def` of Cert 1 is dropped (`Cert1F`);
* Cert 2: `theta` replaced by the finite certificate `ThetaCert` (`ThetaL/Plug.lean`); `u3res` and `u3` replaced by two bounds of the explicit `u₃` (`Cert2F`; `NumSpectralU`, `NumModU`).

The conclusion is the one of `hairclip_blowupPi3`, token for token.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **The slow data of the main theorem**: shrinker `S1`, `ψ̂₃, ĥ₂` of `SDDef`, `λ̃ = slowLAMT`, `f₃ = F3 S1`. No free object. -/
def DF3 : SlowData6 :=
  SDDef.slowData6F S1Ex.S1 SDDef.slowLAMT (F3Ex.F3 S1Ex.S1) S1Ex.S1_tipEncl (F3Ex.isF3Def_F3 S1Ex.S1)

/-- `Cert1_ShrinkerS1S` without `hF3def`. -/
structure Cert1F (D : SlowData6) : Prop where
  hA : ArmEndS S1Ex.S1
  hR : ArmRampS S1Ex.S1
  hCore : ArmCoreS S1Ex.S1
  hGC : GS2Cells S1Ex.S1 D.toSlowData
  hGP : GS2Sups S1Ex.S1 D.toSlowData
  hCN : TipRay.ChartNum S1Ex.S1 D.toSlowData
  hDP : SA.DProfFacts D.toSlowData
  hDPC : SA.D1.TR.DProfFactsC (-S1Ex.S1.sigmaTip) D.toSlowData

/-- `Cert2_LinearCoercivityLT` (coercivity as a finite certificate) with `u₃` explicit. -/
structure Cert2F (S : Shrinker) (D : SlowData6) : Prop where
  /-- The finite coercivity certificate (`ThetaL`). -/
  hTh : ThetaL.ThetaCert S D.toSlowData
  hSpec : E02S.NumSpectralU S D.toSlowData E02S.e02C
  hMod : ModM.NumModU S D.toSlowData ModM.modC E02S.e02C
  hE0M : ModM.NumModE0 S D.toSlowData ModM.modC
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  hHJW : HJWN.HJWCertN

theorem Cert1F.toS (h : Cert1F DF3) : Cert1_ShrinkerS1S DF3 :=
  { hA := h.hA, hR := h.hR, hCore := h.hCore, hGC := h.hGC, hGP := h.hGP, hCN := h.hCN, hDP := h.hDP, hDPC := h.hDPC
    hF3def := F3Ex.isF3Def_F3 S1Ex.S1 }

theorem Cert2F.toLM (h : Cert2F S1Ex.S1 DF3) : Cert2_LinearCoercivityLM S1Ex.S1 DF3 :=
  have hb := Step3.SA.D1.TR.tipEncl_bounds S1Ex.S1_tipEncl
  have hf : F3Def.IsF3Def S1Ex.S1 DF3.toSlowData.f3 := F3Ex.isF3Def_F3 S1Ex.S1
  Cert2_LinearCoercivityLT.toLM
  { hTh := h.hTh
    hSpec := F3Ex.numSpectralT_of_U hb.1 hb.2 hf h.hSpec
    hMod := F3Ex.numModR_of_U hb.1 hb.2 hf h.hMod h.hSpec.u3n
    hE0M := h.hE0M, hNl0 := h.hNl0, hHJW := h.hHJW }

end CWFlow.Hairclip.Main

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupF3
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2F S1Ex.S1 Main.DF3)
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
  hairclip_blowupPi3 (F3Ex.F3 S1Ex.S1) (F3Ex.isF3Def_F3 S1Ex.S1) hC1.toS hC2.toLM hC3 hEnc hP2 hSigns

/-- info: 'CWFlow.Hairclip.hairclip_blowupF3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupF3

end CWFlow.Hairclip
