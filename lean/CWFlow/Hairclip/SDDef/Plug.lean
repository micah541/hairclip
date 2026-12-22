import CWFlow.Hairclip.SDDef.Def
import CWFlow.Hairclip.F3Def.Plug

/-!
# SDDEF unit Plug: the `SlowData6` instance with the concrete `ψ̂₃, ĥ₂` and the `F3Def` `f₃`

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`. `slowData6F S lamt f3 hTE hdef` takes the tip enclosure and the
definitional premise `IsF3Def S f3` (both already carried by `Cert1_ShrinkerS1L`) and supplies `f3_cont` by
`F3Def.f3_cont_of_tipEncl`. Not wired into `Main/`.
-/

noncomputable section

namespace CWFlow.Hairclip.SDDef

open CWFlow.Hairclip

/-- The slow data with concrete `ψ̂₃, ĥ₂` and `f₃` given by the `F3Def` construction. -/
def slowData6F (S : Shrinker) (lamt : ℝ) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3) :
    U1P.SlowData6 :=
  slowData6C lamt f3 (F3Def.f3_cont_of_tipEncl hTE hdef)

@[simp] theorem slowData6F_psi3 (S : Shrinker) (lamt : ℝ) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S)
    (hdef : F3Def.IsF3Def S f3) : (slowData6F S lamt f3 hTE hdef).psi3 = psi3C := rfl

@[simp] theorem slowData6F_h2 (S : Shrinker) (lamt : ℝ) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S)
    (hdef : F3Def.IsF3Def S f3) : (slowData6F S lamt f3 hTE hdef).h2 = h2C := rfl

/-- info: 'CWFlow.Hairclip.SDDef.slowData6F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slowData6F

end CWFlow.Hairclip.SDDef
