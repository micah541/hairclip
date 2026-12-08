import CWFlow.Hairclip.Glue.HandOffDet

/-!
# M7 `InitF2` of `SCOPE_TIP_BOX.md`: `(F2)` at `τ₁`, `|a(τ₁)|, |b(τ₁)| ≤ 10⁻⁶`

`B.a τ₁ = AMod (P τ₁) 0`, `B.b τ₁ = AMod (P τ₁) 1` for `B = bsCanon …` (`Glue/FrameOfMod.lean:99`, `extPath_of_le`).
Route (`ab_handOff`): `ModM.modBoundsR2_holds` (`ModM/FromHyp.lean:392`) for a `ModHyp` built on the M2
representative `w̄` at `Q₁ = P τ₁`:

| `ModHyp` field | source |
|---|---|
| `arith num spec e0t e0n nl numT agmin f3c tipLo tipHi` | `ModM.ModNum S D (BU1 S)` (existing fixed-number predicate) |
| `reg`, `tip` | M2 `exists_regular_handOff` |
| `cons` | `HandOffWith.h1_constr` + `ModM.constraints_congr_XS` |
| `modEq` | `ModM.bridgeM_holds` at `Q₁ ∈ 𝒪` (M8 `mem_OMod_handOff`) + `ModM.modEq_congr_XS` |
| `valid e0box jet16 ebox d1core` | M4 `tipBox_of_Lam` |

then M1 `tipNum_modR2_le_1e6` at the M4 norms (`A ≤ 5e-8`, `W₁ ≤ 9e-7`, `B ≤ 1.5812e-5`, `|α| ≤ 1.5e-4`):
`√(a² + b²) ≤ 2.06·10⁻⁷ ≤ 10⁻⁶`. `P τ₁ ∈ 𝒪` is not assumed (no `hsol`): it is M8.

Premises: flow `IsCDF`, `SymAbout`; `HandOffWith`, `toFP (P τ₁) = P₁`, `t₁ ∈ I`; `ModNum S D (BU1 S)`,
`NumEIW S eiC`. `D : SlowData5` (for `bootstrapHyp_bsCanon`'s `D : SlowData6`, use `D.toSlowData5`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-- **`|(a, b)(P₁)| ≤ 10⁻⁶` componentwise** for the modulation functions `AMod` at the hand-off frame. -/
theorem ab_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hM : ModM.ModNum S D.toSlowData (BU1 S))
    (hN : NumEIW S eiC) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) :
    |AMod S D.toSlowData γ θtip Q 0| ≤ 1e-6 ∧ |AMod S D.toSlowData γ θtip Q 1| ≤ 1e-6 := by
  have hO := mem_OMod_handOff S D hγ hsym hM hN H ht
  obtain ⟨wb, hr, hT, hAt, hu⟩ := exists_regular_handOff S D hγ hsym H ht
  have htip := hM.tip
  have hlo := htip.1
  have hhi := htip.2
  have hLwb : Lam S wb ≤ 2.5e-15 := by rw [Lam_congr_XS hlo hhi hu]; exact H.h1_Lam'
  have hα : |Q.2.2.2| ≤ 1.5e-4 := H.h1_alpha.trans (by norm_num [alpha1])
  obtain ⟨hV, hC, -⟩ := tipBox_of_Lam hN htip hr hT hLwb hα
  obtain ⟨hA, hW, hB, -⟩ := tipNorms_of_Lam hN htip hr hLwb
  have hm := ModM.bridgeM_holds S D.toSlowData I γ θtip (BU1 S) Q hγ hsym htip hM.f3c hO ⟨wb, hr, hAt⟩
  have HH : ModM.ModHyp S D.toSlowData ModM.modC eiC e02C (BU1 S) Q.2.2.2 (AMod S D.toSlowData γ θtip Q 0)
      (-(AMod S D.toSlowData γ θtip Q 1)) (AMod S D.toSlowData γ θtip Q 2) wb :=
    { arith := hM.arith, num := hM.num, spec := hM.spec, e0t := hM.e0t, e0n := hM.e0n, nl := hM.nl,
      tipLo := hlo, tipHi := hhi, reg := hr, tip := hT, f3c := hM.f3c,
      cons := ModM.constraints_congr_XS hlo hhi hu H.h1_constr,
      modEq := ModM.modEq_congr_XS hlo hhi hAt hm,
      valid := hV, e0box := hC.e0box, jet16 := hC.jet16, agmin := hM.agmin, ebox := hC.ebox,
      numT := hM.numT, d1core := hC.d1core }
  obtain ⟨-, hab⟩ := ModM.modBoundsR2_holds S D.toSlowData (BU1 S) _ _ _ _ wb HH (hα.trans (by norm_num))
  have hR := tipNum_modR2_le_1e6 (normsOf S wb) |Q.2.2.2| (abs_nonneg _) hα (Real.sqrt_nonneg _) hA
    (Real.sqrt_nonneg _) hW (Real.sqrt_nonneg _) hB
  have hs := hab.trans hR
  refine ⟨ModM.abs_le_sqrt_add.trans hs, ?_⟩
  have e : |AMod S D.toSlowData γ θtip Q 1| = |-(AMod S D.toSlowData γ θtip Q 1)| := (abs_neg _).symm
  rw [e]
  have h2 : |-(AMod S D.toSlowData γ θtip Q 1)|
      ≤ Real.sqrt ((-(AMod S D.toSlowData γ θtip Q 1)) ^ 2 + AMod S D.toSlowData γ θtip Q 0 ^ 2) :=
    ModM.abs_le_sqrt_add
  rw [add_comm] at h2
  exact h2.trans hs

/-- **`hF2 : MemF2 (bsCanon …) τ₁`** of `bootstrapHyp_bsCanon` (`Glue/BootstrapCanon.lean`). -/
theorem memF2_τ₁_bsCanon (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hM : ModM.ModNum S D.toSlowData (BU1 S))
    (hN : NumEIW S eiC) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁)
    (ht : P₁.t ∈ I) : MemF2 (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁ := by
  subst hP
  show |AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ₁) 0| ≤ 1e-6 ∧
    |AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ₁) 1| ≤ 1e-6
  rw [extPath_of_le le_rfl]
  exact ab_handOff S D hγ hsym hM hN H ht

/-- info: 'CWFlow.Hairclip.Glue.ab_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ab_handOff

/-- info: 'CWFlow.Hairclip.Glue.memF2_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memF2_τ₁_bsCanon

end CWFlow.Hairclip.Glue
