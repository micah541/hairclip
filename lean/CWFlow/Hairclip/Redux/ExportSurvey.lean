import CWFlow.Hairclip.Redux.Export
import CWFlow.Hairclip.F3Ex.Reduce
import CWFlow.Hairclip.ThetaL.Defs
import CWFlow.Hairclip.CertRed.Cert
import CWFlow.Hairclip.Glue.GS2Boot

/-! REDUX T3, survey: which premise fields can be printed (export only). Not for an aggregator. -/

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.U1 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

#export_premise fun (S : Shrinker) (D : SlowData) => E02S.NumSpectralU S D E02S.e02C
#export_premise fun (S : Shrinker) (D : SlowData) => ModM.NumModE0 S D ModM.modC
#export_premise fun (S : Shrinker) (D : SlowData) => ModM.NumNl0 S D ModM.modC
#export_premise fun (S : Shrinker) (D : SlowData) => NumEIW S eiC
#export_premise fun (S : Shrinker) (D : SlowData) => NumEIT S D (BU1 S) eiC
#export_premise fun (S : Shrinker) (D : SlowData) => E02Num S D e02C
#export_premise fun (S : Shrinker) (D : SlowData) => ModM.NumModFFR S D ModM.modC
#export_premise fun (S : Shrinker) (D : SlowData) => Flux3.FluxShellNum S D (BU1 S)
#export_premise HJWN.HJWCertN
