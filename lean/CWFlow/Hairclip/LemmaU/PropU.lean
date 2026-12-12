import CWFlow.Hairclip.LemmaU.PUM9Cells
import CWFlow.Hairclip.LemmaU.PUQLinkC

/-!
# Lemma U, unit M9 (3/3): **Prop. U** — `uCrude_holds`, `uFine_holds`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M9/`.

* `launch_dispatch_in` (`R_W6LU` D-1): `LD.launch_dispatch` with `λ₁ > 0`, smoothness at `τ₁`, (H2), (H3) taken from
  `UInputs`.
* **`uCrude_holds : uCrudeHolds`** (T1): every launched centre, every `τ ∈ [τ₁, σ]`, `𝔈^ρ_j(τ) ≤ B̂_j`. Late centres
  go through `uLit_late` (`ρ/λ(τ_ρ) = 56`), present centres through their `y_c`-cell of `LD.presentCells`
  (`τ_ρ = τ₁`); each by `M9.propU_cell` and the (K2) bounds of `PUArith`.
* **`uFine_holds : uFineHolds`** (T2): `ρ ∈ [150, 168.67]λ₁` through the cells `c150_159`, `c159_16867_100` and
  `centreB_le_BhFine_all`.
* `uCrude_holdsC`, `uFine_holdsC` (`R_W6LU` Q-1): the same targets with the certificate premise `NumUCanonOC`
  (no `R_ratio`, no `qD_summable` field; both are proved in Lean, `PUQLinkC`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.M9

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU NumUHair

section disp

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}

/-- Smoothness at `τ₁` from smoothness on `[τ₁, σ]`. -/
theorem smooth_t1 (hσ : B.τ₁ ≤ σ) (hsm : smooth_input B σ) : smooth_input B B.τ₁ :=
  hsm.mono fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans hσ⟩, hq.2⟩

/-- `R_W6LU` D-1: the dispatcher with its hand-off premises taken from `UInputs`. -/
theorem launch_dispatch_in (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hQ : QLink QHair)
    (hK : HairKEq K) {τ ρ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ τ ρ) :
    ∃ τρ ∈ Icc B.τ₁ τ, ∃ U : UData, LaunchSpec U B ρ τρ ∧
      (∀ t, τρ ≤ t → Launched B.lam1 B.lam B.τ₁ t ρ) ∧
      ((U = uLit_late ∧ ρ = 56 * B.lam τρ ∧ ρ < 56 * B.lam1) ∨
        (τρ = B.τ₁ ∧ ∃ a b, (a, b, U) ∈ LD.presentCells ∧ ρ / B.lam1 ∈ Icc a b)) :=
  LD.launch_dispatch hBS hIn hQ hK hIn.1 (smooth_t1 (hτ.1.trans hτ.2) hIn.2.2.2.2.2.2.2.2.1) hIn.2.2.1
    hIn.2.2.2.1 hτ hL

end disp

/-- **T1, Prop. U (U-crude)** at `NumUCanonO`, for every `K` with `HairKEq`. -/
theorem uCrude_holds : uCrudeHolds := by
  intro S Ds γ θ₀ B K hK hNum σ hBS hIn τ hτ ρ hL j hj
  obtain ⟨⟨hN, hQ⟩, hO⟩ := hNum
  have hpos : lamPos_input B σ := hIn.2.2.2.2.1
  obtain ⟨cθ, hcθ, hsl⟩ := slopeOn_of_input hIn.2.2.2.2.2.2.2.2.2.1
  obtain ⟨τρ, hτρ, U, hLS, hpers, hcase⟩ := launch_dispatch_in hBS hIn hQ hK hτ hL
  have hρ : 0 < ρ := hL.1
  have hτ' : τ ∈ Icc τρ σ := ⟨hτρ.2, hτ.2⟩
  have hσ' : τρ ≤ σ := hτρ.2.trans hτ.2
  rw [hK.2.1 j]
  rcases hcase with ⟨rfl, he, -⟩ | ⟨rfl, a, b, hmem, hab⟩
  · have hl : 0 < B.lam τρ := hpos τρ ⟨hτρ.1, hσ'⟩
    have hyc : (56 : ℝ) ≤ ρ / B.lam τρ := by
      rw [he, mul_div_assoc, div_self hl.ne', mul_one]
    exact propU_cell hBS hIn hN hQ hO hK hcθ hsl cellGood_late hτρ.1 hσ' hρ hyc hpers hLS centreB_late
      τ hτ' j hj
  · obtain ⟨hG, hb⟩ := cellGood_present (a, b, U) hmem
    exact propU_cell hBS hIn hN hQ hO hK hcθ hsl hG le_rfl hσ' hρ hab.1 hpers hLS hb τ hτ' j hj

/-- **T2, Prop. U-fine** at `NumUCanonO`, for every `K` with `HairKEq`. -/
theorem uFine_holds : uFineHolds := by
  intro S Ds γ θ₀ B K hK hNum σ hBS hIn τ hτ ρ hρI j hj
  obtain ⟨⟨hN, hQ⟩, hO⟩ := hNum
  have h1 : lam1Pos_input B := hIn.1
  have hl1 : 0 < B.lam1 := h1
  have hσ1 : B.τ₁ ≤ σ := hτ.1.trans hτ.2
  have hsm1 := smooth_t1 hσ1 hIn.2.2.2.2.2.2.2.2.1
  obtain ⟨cθ, hcθ, hsl⟩ := slopeOn_of_input hIn.2.2.2.2.2.2.2.2.2.1
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρI.1
  have hlo : (150 : ℝ) ≤ ρ / B.lam1 := (le_div_iff₀ hl1).2 hρI.1
  have hhi : ρ / B.lam1 ≤ 16867 / 100 := (div_le_iff₀ hl1).2 (by linarith [hρI.2])
  have hpers : ∀ t, B.τ₁ ≤ t → Launched B.lam1 B.lam B.τ₁ t ρ := fun t _ =>
    Launched.of_present hρ (by unfold rChi; nlinarith [hρI.2]) (by nlinarith [hρI.1])
  obtain ⟨q2_0, q3_0, q2_1, q3_1, q2_2, q3_2, q2_3, q3_3, q2_4, q3_4, q2_5, q3_5, q2_6, q3_6, q2_7, q3_7, q2_8, q3_8, q2_9, q3_9, q2_10, q3_10, q2_11, q3_11, q2_12, q3_12, q2_13, q3_13, q2_14, q3_14, q2_15, q3_15, q2_16, q3_16, q2_17, q3_17⟩ := hQ.launch
  obtain ⟨hf1, hf2⟩ := centreB_le_BhFine_all
  rcases le_or_gt (ρ / B.lam1) 159 with hb | hb
  · have hLS := LD.launchSpec_c150_159 h1 hsm1 hIn.2.2.1 hIn.2.2.2.1 ⟨hlo, hb⟩ q2_12 q3_12
    refine propU_cell hBS hIn hN hQ hO hK hcθ hsl cellGood_c150_159 le_rfl hσ1 hρ hlo hpers hLS ?_ τ hτ j hj
    intro i hi
    interval_cases i
    · exact hf1.1
    · exact hf1.2.1
    · exact hf1.2.2
  · have hLS := LD.launchSpec_c159_16867_100 h1 hsm1 hIn.2.2.1 hIn.2.2.2.1 ⟨hb.le, hhi⟩ q2_13 q3_13
    refine propU_cell hBS hIn hN hQ hO hK hcθ hsl cellGood_c159_16867_100 le_rfl hσ1 hρ hb.le hpers hLS ?_
      τ hτ j hj
    intro i hi
    interval_cases i
    · exact hf2.1
    · exact hf2.2.1
    · exact hf2.2.2

/-- T1 with the certificate premise `NumUCanonOC` (`R_W6LU` Q-1). -/
theorem uCrude_holdsC (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (hK : HairKEq K) : uCrude_statement NumUCanonOC S Ds γ θ₀ B K :=
  fun h => uCrude_holds S Ds γ θ₀ B K hK (numUCanonO_of_C h)

/-- T2 with the certificate premise `NumUCanonOC` (`R_W6LU` Q-1). -/
theorem uFine_holdsC (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (hK : HairKEq K) : uFine_statement NumUCanonOC S Ds γ θ₀ B K :=
  fun h => uFine_holds S Ds γ θ₀ B K hK (numUCanonO_of_C h)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.uCrude_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uCrude_holds
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.uFine_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uFine_holds
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.uCrude_holdsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uCrude_holdsC
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.uFine_holdsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uFine_holdsC
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.launch_dispatch_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_dispatch_in

set_option pp.parens true in
#check @uCrude_holds
set_option pp.parens true in
#check @uFine_holds
set_option pp.parens true in
#check @uCrude_holdsC

end CWFlow.Hairclip.Step3.LemmaU.PU.M9
