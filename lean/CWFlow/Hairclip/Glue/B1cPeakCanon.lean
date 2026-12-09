import CWFlow.Hairclip.Glue.B1cPeak
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.Glue.GS2Boot

/-!
# A2: improve's `.b1c` member for `bsCanon` (`qB1c ≤ 0.9 = bsC′ .b1c` on `[τ₁, σ]` under `BS(σ)`)

Track A2 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.3. Inputs: `Glue/B1cPeak.lean` (`qB1c_le_09_rep`, one state).

At every `τ ∈ [τ₁, σ]` (including `σ = τ₁`, rule R1), from the members at `τ` and the modulation solution clause:
* the regular representative: `Traj.hrep_bsCanon` (member GS + `P τ ∈ 𝒪`; no U-1 window chart, so `τ₁ < σ` is not
  needed);
* `Λ(τ) ≤ peak²`: B1(b) + `LbarPeakK K τ₁` (for the production constants `lbarPeakK_bsConsts lbarPeak_A15`);
* `|α(τ)| ≤ α₁`: B1(a) + `K.alphaBar ≤ α₁` (for the production constants `abar_A15_le_alpha1`, H-3);
* `|w′| ≤ 0.0153 + 1.1·10⁻⁵` on `[34.25, 60]`: `Traj.be0_window_bsOfMod` at level `r = 1` from the members on
  `[τ₁, τ]` (GS, G, B1(c) `α`, B2′ `f0`, `s0`; `700 ≤ Ymax(τ)` from (F2)).

Results: `qB1c_le_09_bsCanon_at` (one `τ`), `improve_b1c_bsCanon` (the `.b1c` index of `improve_statement`, generic
`K` with the two numeric premises on `K`).

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number premise.
Records `writeup/lean_wp/TAKEOVER/A2/`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue.B1cPeak

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The twelve `qB1c` rows at ratio `0.9` at one time `τ ∈ [τ₁, σ]` under `BS(σ)`** (`bsCanon`). Premises: flow
(`hγ`, `hsym`), shrinker numbers (`htip`, `hNE`, `hN`, `hR`, `hCo`), the modulation solution clause (`hτm`, `hsol`),
the numeric premises on the constants `K` (`hLP`: barrier peak; `hAB`: `ᾱ ≤ α₁`). -/
theorem qB1c_le_09_bsCanon_at (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    qB1c S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ ≤ 0.9 := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hs := hsol_window (D := D) hτm hsol hσ
  have hM : ∀ τ' ∈ Icc τ₁ σ, Step3.Mem S D.toSlowData γ θtip B K τ' := hBS
  obtain ⟨hReg, ⟨-, -, hB2, -, -⟩, -, hB1a, hB1b⟩ := hM τ hτ
  obtain ⟨Bf, wb, hr, ht, hEq⟩ := hrep_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hs τ hτ).1 hReg.1
  have hp : SA.peak = 5.3085e-8 := rfl
  have hpk : LamOf S D.toSlowData (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2 := by
    rw [hp]; exact hB1b.trans (hLP τ hτ.1)
  have hal : |B.alpha τ| ≤ alpha1 := hB1a.trans (hAB τ hτ.1)
  have hsub : ∀ τ' ∈ Icc τ₁ τ, τ' ∈ Icc τ₁ σ := fun τ' hτ' => ⟨hτ'.1, hτ'.2.trans hτ.2⟩
  have hbe : ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w D.toSlowData τ) x| ≤ 1 * 0.0153 + 1.1e-5 :=
    be0_window_bsOfMod S hN hR hCo hγ hτ.1 (fun τ' hτ' => hs τ' (hsub τ' hτ'))
      (fun τ' hτ' => by
        obtain ⟨a, b, c, -⟩ := hM τ' (hsub τ' hτ')
        exact ⟨a, b, c⟩)
      (fun y hy y' hy' => by rw [one_mul]; exact hB2.s0 y hy y' hy')
  exact qB1c_le_09_rep hNE htip hr ht hEq hpk hal fun x hx => by
    have := hbe x hx; rwa [one_mul] at this

/-- **Improve's `.b1c` member for `bsCanon`** (the `.b1c` index of `improve_statement`): under `BS(σ)`,
`qB1c ≤ 0.9 = bsC′ K .b1c` on `[τ₁, σ]`, for every `σ < τ_mod` (in particular `σ = τ₁`). Generic constants `K` with
the two numeric premises `LbarPeakK K τ₁` and `K.alphaBar ≤ α₁`. -/
theorem improve_b1c_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b1c τ ≤ bsC' K .b1c :=
  fun _ hσ hBS _ hτ =>
    qB1c_le_09_bsCanon_at hγ hsym htip hNE hN hR hCo hτm hsol hLP hAB hσ hBS hτ

end canon

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.qB1c_le_09_bsCanon_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB1c_le_09_bsCanon_at

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.improve_b1c_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b1c_bsCanon

end CWFlow.Hairclip.Glue.B1cPeak
