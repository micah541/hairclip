import CWFlow.Hairclip.Redux.Export
import CWFlow.Hairclip.F3Ex.Reduce
import CWFlow.Hairclip.SAD1.ChartTrue
import CWFlow.Hairclip.E02S.NumE0T

/-! REDUX T3, prototype run (not for an aggregator: it prints). -/

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp

#export_premise fun (S : Shrinker) (D : SlowData) => ModM.NumModU S D ModM.modC E02S.e02C
