import CWFlow.Hairclip.S1Ex.Exists

/-!
# `S1`: the self-similar shrinker, chosen from `exists_S1`

`S1` is an arbitrary witness of `exists_S1`; every fact used by the main theorem is a consequence of `S1Facts`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- The shrinker `S₁` (a witness of `exists_S1`). -/
def S1 : Shrinker := Classical.choose exists_S1

/-- The explicit bounds of `S₁`. -/
theorem S1_facts : S1Facts Tail.TailSet S1 := Classical.choose_spec exists_S1

/-- The certified tip enclosure of `S₁`. -/
theorem S1_tipEncl : Step3.SA.D1.TR.TipEncl S1 := S1_facts.tipEncl

/-- The tip data of `S₁` used by the main theorem. -/
theorem S1_tipS : Hairclip.Num.TipS S1 := S1_facts.tipS

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.S1_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.S1Ex.S1_facts
