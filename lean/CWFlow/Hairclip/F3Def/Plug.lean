import CWFlow.Hairclip.F3Def.Def
import CWFlow.Hairclip.SAD1.ChartTrue
import CWFlow.Hairclip.U1P.Misc

/-!
# F3DEF unit 4: plug-in constructor for `Cert1.hF3R` and axiom guards

Records: `writeup/lean_wp/TAKEOVER/F3DEF/`. `f3Reg_of_tipEncl` takes exactly what `Cert1_ShrinkerS1` already
carries for the tip (`hTE : Step3.SA.D1.TR.TipEncl S`) plus the definitional premise `IsF3Def S D.f3`, and returns the
field type of `Cert1_ShrinkerS1.hF3R` at `Bf := BfOf S` (`Bf` is a free parameter of `hairclip_blowup`, used
only by `F3Reg`). Not wired into `Main/` (another agent owns those files).
-/

noncomputable section

namespace CWFlow.Hairclip.F3Def

open CWFlow.Hairclip ModM

/-- **Constructor for `Cert1.hF3R`** from the tip enclosure and the definition of `f₃`. -/
theorem f3Reg_of_tipEncl {S : Shrinker} {D : U1P.SlowData6} (hTE : Step3.SA.D1.TR.TipEncl S)
    (h : IsF3Def S D.f3) : F3Reg D.toSlowData (BfOf S) :=
  f3Reg_of_def (Step3.SA.D1.TR.tipEncl_bounds hTE).1 (Step3.SA.D1.TR.tipEncl_bounds hTE).2 h

/-- `Continuous D.f3` from the tip enclosure and the definition of `f₃`. -/
theorem f3_cont_of_tipEncl {S : Shrinker} {f3 : ℝ → ℝ} (hTE : Step3.SA.D1.TR.TipEncl S) (h : IsF3Def S f3) :
    Continuous f3 :=
  f3_cont_of_def (Step3.SA.D1.TR.tipEncl_bounds hTE).1 (Step3.SA.D1.TR.tipEncl_bounds hTE).2 h

/-- info: 'CWFlow.Hairclip.F3Def.contDiffOn_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_ext

/-- info: 'CWFlow.Hairclip.F3Def.bump_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bump_jet_bound

/-- info: 'CWFlow.Hairclip.F3Def.f3Half_d3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3Half_d3

/-- info: 'CWFlow.Hairclip.F3Def.f3Reg_of_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3Reg_of_def

/-- info: 'CWFlow.Hairclip.F3Def.f3Reg_of_tipEncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3Reg_of_tipEncl

/-- info: 'CWFlow.Hairclip.F3Def.f3_cont_of_tipEncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3_cont_of_tipEncl

end CWFlow.Hairclip.F3Def
