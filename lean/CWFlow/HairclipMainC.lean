import CWFlow.HairclipMainL
import CWFlow.Hairclip.SDDef.Plug
import CWFlow.Hairclip.SDDef.Lamt

/-!
# `hairclip_blowupC`: `hairclip_blowupL` at the concrete slow data (unit SDPLUG)

The slow data is `SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef`. Its construction fields are now proved in Lean
(unit SDDEF): `psi3`, `h2` are the concrete `C^4` functions `psi3C`, `h2C` (even, piecewise `C^∞`), `f3_cont` comes
from `TipEncl` + `IsF3Def`, and `lamt` is fixed to the certified double `slowLAMT = -LAMTabs`
(`SDDef.slowLAMT_eq`). The conclusion is token-identical to `hairclip_blowupL`.

**WARNING (tip parameter).** `Cert4_Step4Handoff` / `Main.Step4HandOff` put the tip at parameter `0`. That is FALSE for the real clip, whose tip is at `θ = π`. Use `hairclip_blowupPi` (`CWFlow/HairclipMainPi.lean`, `Main/StatementPi.lean`), which has the hand-off at the true tip `π`.

Caveat, stated factually: some certificates inside `Cert1L..Cert3L` were computed on `C^3` versions of the slow
data. Their transfer to these `C^4` functions was done by the certified stage `step3nl_v4c_c4repad`: the
literals were re-padded and recertified for the `C^4` functions (the earlier `step3nl_v4c_c4transfer` stage found
73 literals not covered, and is superseded). `hTE` and `hdef` duplicate the Cert1L fields `hTE`, `hF3def`.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupC (S : Shrinker) (f3 : ℝ → ℝ)
    (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC1 : Main.Cert1_ShrinkerS1L S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC2 : Main.Cert2_LinearCoercivityL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC3 : Main.Cert3_PointwiseTablesL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC4 : Cert4_Step4Handoff S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowupL S _ hC1 hC2 hC3 hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupC

end CWFlow.Hairclip
