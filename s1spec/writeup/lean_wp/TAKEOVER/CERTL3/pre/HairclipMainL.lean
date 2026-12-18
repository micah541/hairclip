import CWFlow.HairclipMain
import CWFlow.Hairclip.Main.StatementL

/-!
# `hairclip_blowupL`: the main theorem under the reduced certificate `Cert3_PointwiseTablesL` (task CERTL)

Same conclusion as `CWFlow.Hairclip.hairclip_blowup`.  Certificate fields removed vs `hairclip_blowup`:
* `FluxShellNumW.W57` (`W ≤ W(57)` on `OR`): the `Cert3.hSW` premise is now `Flux3.FluxShellNum`;
  discharged by `Flux3.fluxShellNumW_of` / `W57.wW_le_W57`.
* 25 closed-form route-[L] fields of `QLinkC` inside `Cert3.hNumU` (now `NumUCanonOL`):
  `D28phi28, phi28, ell1_lo, Fa_0_*, deltaU_0..2, exp_0p6, U1_84, U1_c*, pU1_3795`; discharged by
  `QLeaf.qleaf_*` and `LemmaU.PU.numUCanonOC_of_L`.
* `HJW.HJWCert` in `Cert2.hHJW`: replaced by the four pure-numerics facts `HJWN.HJWCertN`
  (`marchBox, marchRad, anchorBox, anchorRad`); discharged by `HJWN.hjwCert_of_N`.
Conversions: `Cert2_LinearCoercivityL.toCert2`, `Cert3_PointwiseTablesL.toCert3`.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupL (S : Shrinker) (D : SlowData6) {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Main.Cert2_LinearCoercivityL S D)
    (hC3 : Main.Cert3_PointwiseTablesL S D)
    (hC4 : Cert4_Step4Handoff S D) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowup S D hC1 hC2.toCert2 hC3.toCert3 hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupL

end CWFlow.Hairclip
