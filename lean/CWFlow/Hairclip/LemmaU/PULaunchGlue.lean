import CWFlow.Hairclip.LemmaU.PULaunch2

/-!
# Lemma U, unit M8b: launch-time glue (`PULaunchGlue`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M8B/`. New file; nothing existing is edited.

For a centre `ρ` launched by `τ ∈ [τ₁, σ]` that is not present (`ρ < 56λ₁`), the launch time `τ_ρ` exists
(`ρ = 56λ(τ_ρ)`, `τ_ρ ∈ [τ₁, τ]`), the centre stays launched after `τ_ρ`, and Lemma launch (b) holds at `τ_ρ`
with the late cell `uLit_late` (`launchSpec_of_launched_late`). For a present centre (`56λ₁ ≤ ρ`) the launch time
is `τ₁` (`launchTime_present`); its `LaunchSpec` comes from a `y_c`-cell via `L2.launchSpec_present` (M9).
No new numeric fact.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.LG

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}

/-- **Late centres**: launch time, persistence and Lemma launch (b) (`LaunchSpec uLit_late`) at the launch time. -/
theorem launchSpec_of_launched_late (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hQ : QLink QHair)
    (hK : HairKEq K) {τ ρ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ τ ρ)
    (hlate : ρ < 56 * B.lam1) :
    ∃ τρ ∈ Icc B.τ₁ τ, ρ = 56 * B.lam τρ ∧ LaunchSpec uLit_late B ρ τρ ∧
      ∀ t, τρ ≤ t → Launched B.lam1 B.lam B.τ₁ t ρ := by
  obtain ⟨τρ, hτρ, hcase, hpers⟩ := L2.launchTime_exists hτ hL
  have he : ρ = 56 * B.lam τρ := by
    rcases hcase with ⟨-, h⟩ | h
    · exact absurd h (not_le.2 hlate)
    · exact h
  have hτρσ : τρ ∈ Icc B.τ₁ σ := ⟨hτρ.1, hτρ.2.trans hτ.2⟩
  refine ⟨τρ, hτρ, he, ?_, hpers⟩
  rw [he]
  exact L2.launchSpec_late hBS hIn hQ hK hτρσ

/-- **Present centres**: the launch time is `τ₁` and the centre is launched at every time. -/
theorem launchTime_present {ρ : ℝ} (h0 : 0 < ρ) (hhi : ρ ≤ rChi * B.lam1) (hpres : 56 * B.lam1 ≤ ρ) :
    ∀ t, Launched B.lam1 B.lam B.τ₁ t ρ := fun _ => ⟨h0, hhi, Or.inl hpres⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.LG.launchSpec_of_launched_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms launchSpec_of_launched_late

end CWFlow.Hairclip.Step3.LemmaU.PU.LG
