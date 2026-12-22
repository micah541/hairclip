import CWFlow.HairclipMain
import CWFlow.Hairclip.Main.StatementL

/-!
# `hairclip_blowupL`: the main theorem under the reduced certificate `Cert3_PointwiseTablesL` (task CERTL)

Same conclusion as `CWFlow.Hairclip.hairclip_blowup`.

**WARNING (tip parameter).** `Cert4_Step4Handoff` / `Main.Step4HandOff` put the tip at parameter `0`. That is FALSE for the real clip, whose tip is at `θ = π`. Use `hairclip_blowupPi` (`CWFlow/HairclipMainPi.lean`, `Main/StatementPi.lean`), which has the hand-off at the true tip `π`.
  Certificate fields removed vs `hairclip_blowup`:
* `FluxShellNumW.W57` (`W ≤ W(57)` on `OR`): the `Cert3.hSW` premise is now `Flux3.FluxShellNum`;
  discharged by `Flux3.fluxShellNumW_of` / `W57.wW_le_W57`.
* 25 closed-form route-[L] fields of `QLinkC` inside `Cert3.hNumU` (now `NumUCanonOL`):
  `D28phi28, phi28, ell1_lo, Fa_0_*, deltaU_0..2, exp_0p6, U1_84, U1_c*, pU1_3795`; discharged by
  `QLeaf.qleaf_*` and `LemmaU.PU.numUCanonOC_of_L`.
* `HJW.HJWCert` in `Cert2.hHJW`: replaced by the four pure-numerics facts `HJWN.HJWCertN`
  (`marchBox, marchRad, anchorBox, anchorRad`); discharged by `HJWN.hjwCert_of_N`.
* `Cert1.hF3R : F3Reg D.toSlowData Bf` (free break set `Bf`): replaced by `Cert1_ShrinkerS1L.hF3def : F3Def.IsF3Def S D.f3`
  with `Bf := F3Def.BfOf S` fixed; discharged by `F3Def.f3Reg_of_tipEncl` (and `f3_cont_of_tipEncl`). `Bf` occurs only in
  `Cert1` (not in Cert2-4 nor the conclusion), so fixing it changes no meaning.
REMAINING premise (plainly): `IsF3Def S D.f3` says exactly: there exist `F` that is `C^4` on an open interval around
`[0, 32 - sigma_tip]` and `D.f3` equals the construction `f3Of S F` from that `F`. `F` is not otherwise constrained in Lean;
that the actual profile is `C^4` there is a hand step (a property of the slow-data instance, not a Lean theorem here).
Conversions: `Cert1_ShrinkerS1L.toCert1`, `Cert2_LinearCoercivityL.toCert2`, `Cert3_PointwiseTablesL.toCert3`.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupL (S : Shrinker) (D : SlowData6)
    (hC1 : Main.Cert1_ShrinkerS1L S D)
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
  hairclip_blowup S D hC1.toCert1 hC2.toCert2 hC3.toCert3 hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupL

end CWFlow.Hairclip
