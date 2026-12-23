import CWFlow.Hairclip.S1Ex.Main
import CWFlow.Hairclip.S1Ex.TailMain

/-!
# S1Ex: existence of the self-similar shrinker `S₁`

The finite part (`Main.lean`) applied to the far field (`TailMain.lean`). No hypothesis is left.
-/

namespace CWFlow.Hairclip.S1Ex

/-- **The self-similar shrinker `S₁` exists**, with the explicit bounds `S1Facts`. -/
theorem exists_S1 : ∃ S : Shrinker, S1Facts Tail.TailSet S := exists_S1_of_tail Tail.tailHyp

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.exists_S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_S1
