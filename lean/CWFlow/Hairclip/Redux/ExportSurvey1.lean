import CWFlow.Hairclip.Redux.Export
import CWFlow.Hairclip.F3Ex.Reduce
import CWFlow.Hairclip.ThetaL.Defs
import CWFlow.Hairclip.CertRed.Cert
import CWFlow.Hairclip.Glue.GS2Boot

/-! REDUX T3, survey: which premise fields can be printed (export only). Not for an aggregator. -/

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.U1 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

#export_premise fun (S : Shrinker) => Glue.ArmEndS S
#export_premise fun (S : Shrinker) => Glue.ArmRampS S
#export_premise fun (S : Shrinker) => Glue.ArmCoreS S
#export_premise fun (S : Shrinker) (D : SlowData) => Glue.GS2Cells S D
#export_premise fun (S : Shrinker) (D : SlowData) => Glue.GS2Sups S D
#export_premise fun (D : SlowData) => SA.DProfFacts D
#export_premise fun (S : Shrinker) (D : SlowData) => TipRay.ChartNum S D
