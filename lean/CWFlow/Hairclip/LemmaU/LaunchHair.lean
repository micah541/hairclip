import CWFlow.Hairclip.LemmaU.Launch
import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.Glue.ChartReg

/-!
# Lemma U, unit U2: `launch_statement` at the production constants and at `bsCanon`

`launch_holds` (`LemmaU/Launch.lean`) at `K = Cells.bsConsts T τ₁ hairK` (whose `Bh` is `hairK.Bh`, the re-tuned
`B̂`), in particular at the antecedent of `Glue.endgame_handOff''''` (`Glue/EndgameCanon5.lean`):
`LemmaU.launch_statement NumU (bsCanon S D γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ hairK)`
with `NumU := NumUHair Q`, for every `Q` with `LaunchLink Q`. No trajectory hypothesis beyond those inside
`launch_statement` itself.
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open NumUHair Glue

theorem BhU_le_hairK : ∀ j < 3, BhU j ≤ hairK.Bh j := by
  intro j hj
  interval_cases j <;> norm_num [BhU, hairK]

/-- `launch_statement (NumUHair Q)` at `K = Cells.bsConsts T τ₁ hairK`, every `B`. -/
theorem launch_hairK (Q : UHairTrue) (hQ : LaunchLink Q) (B : BSData) (T : Cells.Table) (τ₁ : ℝ) :
    launch_statement (NumUHair Q) B (Cells.bsConsts T τ₁ hairK) :=
  launch_holds Q hQ B _ BhU_le_hairK

/-- **The `launch_statement` antecedent of `endgame_handOff''''`** at `NumU := NumUHair Q`. -/
theorem launch_bsCanon_hair (Q : UHairTrue) (hQ : LaunchLink Q) (S : Shrinker) (D : SlowData)
    (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P : ℝ → U1.P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) :
    launch_statement (NumUHair Q) (bsCanon S D γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ hairK) :=
  launch_hairK Q hQ _ _ _

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.launch_bsCanon_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_bsCanon_hair

end CWFlow.Hairclip.Step3.LemmaU
