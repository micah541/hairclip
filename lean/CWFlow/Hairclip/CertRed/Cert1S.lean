import CWFlow.Hairclip.S1Ex.S1
import CWFlow.Hairclip.Main.StatementL

/-!
# `Cert1_ShrinkerS1S`: Cert 1 for the proved shrinker `S1`

`Cert1_ShrinkerS1L S1 D` without `hTE` and `hN`, which `S1_facts` proves (`S1_tipEncl`, `S1_tipS`).  Every other field is
copied verbatim from `Cert1_ShrinkerS1L` (`Main/StatementL.lean`).  (`ClosureSigns` is not a field of Cert 1.)
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **Cert 1 for `S1`**, without the tip fields. -/
structure Cert1_ShrinkerS1S (D : SlowData6) : Prop where
  hA : ArmEndS S1Ex.S1
  hR : ArmRampS S1Ex.S1
  hCore : ArmCoreS S1Ex.S1
  hGC : GS2Cells S1Ex.S1 D.toSlowData
  hGP : GS2Sups S1Ex.S1 D.toSlowData
  hCN : TipRay.ChartNum S1Ex.S1 D.toSlowData
  hDP : SA.DProfFacts D.toSlowData
  hDPC : SA.D1.TR.DProfFactsC (-S1Ex.S1.sigmaTip) D.toSlowData
  /-- Definitional premise on `D.f3`. -/
  hF3def : F3Def.IsF3Def S1Ex.S1 D.f3

/-- The reduced `Cert1` for `S1` gives `Cert1_ShrinkerS1L`. -/
theorem Cert1_ShrinkerS1S.toL {D : SlowData6} (h : Cert1_ShrinkerS1S D) :
    Cert1_ShrinkerS1L S1Ex.S1 D where
  hTE := S1Ex.S1_tipEncl
  hN := S1Ex.S1_tipS
  hA := h.hA
  hR := h.hR
  hCore := h.hCore
  hGC := h.hGC
  hGP := h.hGP
  hCN := h.hCN
  hDP := h.hDP
  hDPC := h.hDPC
  hF3def := h.hF3def

/-- info: 'CWFlow.Hairclip.Main.Cert1_ShrinkerS1S.toL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cert1_ShrinkerS1S.toL

end CWFlow.Hairclip.Main
