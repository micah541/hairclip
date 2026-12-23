import CWFlow.HairclipMainPi
import CWFlow.Hairclip.CertRed.Cert

/-!
# `hairclip_blowupPi2`: `hairclip_blowupPi` with fewer certificate fields (task CERTRED)

Same hypotheses as `hairclip_blowupPi` except that `Cert2_LinearCoercivityL` and `Cert3_PointwiseTablesL` are replaced by
`Cert2_LinearCoercivityLM`, `Cert3_PointwiseTablesLM` (`CertRed/Cert.lean`).  Same conclusion, token for token.

Fields removed (each is a Lean theorem, `CertRed/Derive.lean`, `CertRed/IntW.lean`):
* `NumSpectral.lamt`          : `CertRed.lamt_of_slow` (`SDDef.slowLAMT_eq`);
* `NumMod.EA0-2, EB0-2, SU0-2`: `ModM.Ge_fields_of_FF`, `ModM.Gf_fields_of_FF` (from `NumModFF`, `CertRed.numMod_of`);
* `NumMod.SR0-2`              : `CertRed.SR_of_FF` (one integration by parts, `CertRed/SR.lean`);
* `NumModFF.f3c1`             : `CertRed.f3c1_of_def` (`F3Def.f3Reg_of_tipEncl`, from `IsF3Def` and `TipEncl`);
* `QLinkL.int_W_integrable`   : `CertRed.int_W_integrable_holds`.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupPi2 (S : Shrinker) (f3 : ℝ → ℝ)
    (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC1 : Main.Cert1_ShrinkerS1L S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC2 : Main.Cert2_LinearCoercivityLM S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC3 : Main.Cert3_PointwiseTablesLM S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC4 : Cert4_Step4HandoffPi S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar := by
  obtain ⟨hC2', hC3'⟩ := Main.cert23_toL S f3 hTE hdef hC2 hC3
  exact hairclip_blowupPi S f3 hTE hdef hC1 hC2' hC3' hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupPi2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupPi2

end CWFlow.Hairclip
