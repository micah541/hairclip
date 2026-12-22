import CWFlow.Hairclip.SDDef.Data
import CWFlow.Hairclip.E02S.Const

/-!
# SDDEF Lamt: the slow-data `lamt` is the certified double `-LAMTabs`

`SDDef.slowLAMT` (`gen_hs3.LAMT`) equals `-(E02S.e02C.LAMTabs)`, exactly (rational arithmetic).
This is the shape of `NumSpectral.lamt : D.lamt = -C.LAMTabs` (`E02S/Spectral.lean:66`).
-/

noncomputable section

namespace CWFlow.Hairclip.SDDef

theorem slowLAMT_eq : slowLAMT = -(E02S.e02C.LAMTabs) := by
  unfold slowLAMT E02S.e02C
  norm_num

/-- info: 'CWFlow.Hairclip.SDDef.slowLAMT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slowLAMT_eq

end CWFlow.Hairclip.SDDef
