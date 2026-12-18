import CWFlow.HairclipMain
import CWFlow.Hairclip.Main.StatementL

/-!
# `hairclip_blowupL`: the main theorem under the reduced certificate `Cert3_PointwiseTablesL` (task CERTL)

Same conclusion as `CWFlow.Hairclip.hairclip_blowup`; `Cert3_PointwiseTables` is replaced by
`Main.Cert3_PointwiseTablesL`, which lacks `FluxShellNumW.W57` and the 25 closed-form route-[L] fields of
`QLinkC` (all now Lean theorems).
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupL (S : Shrinker) (D : SlowData6) {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Cert2_LinearCoercivity S D)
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
  hairclip_blowup S D hC1 hC2 hC3.toCert3 hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupL

end CWFlow.Hairclip
