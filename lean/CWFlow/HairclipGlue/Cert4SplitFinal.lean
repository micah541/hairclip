import CWFlow.HairclipGlue.Cert4Split
import CWFlow.Hairclip.Cert4Split.GaugeLink

/-!
# `Cert4_Step4HandoffPi` from the two step-4 premises, no link hypothesis (unit GAUGEL, heavy)

`Cert4P2 S D` is meant only for the real shrinker `S₁` and step 4's slow data `D`; see its docstring.
-/

namespace CWFlow.HairclipGlue

open CWFlow.Hairclip CWFlow.Hairclip.Cert4Split U1P

/-- **The split, closed.** The closing signs, the P1 premise and the P2 premise give the hand-off premise of `hairclip_blowupPi`. -/
theorem cert4Pi_of_split {S : Shrinker} {D : SlowData6} :
    Main.ClosureSigns → EnclosureCert → Cert4P2 S D → Cert4_Step4HandoffPi S D :=
  cert4Pi_of_links gaugeLink

/-- info: 'CWFlow.HairclipGlue.cert4Pi_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert4Pi_of_split

end CWFlow.HairclipGlue
