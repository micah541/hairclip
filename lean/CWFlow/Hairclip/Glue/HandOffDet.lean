import CWFlow.Hairclip.Glue.TipBoxLam
import CWFlow.Hairclip.ModM.ContSetComplete

/-!
# M8 of `SCOPE_TIP_BOX.md`: `det m(P₁) ≠ 0` at the hand-off, hence `P₁ ∈ 𝒪` without that premise

`Glue.mem_OMod_of_handOff` (`Glue/HandOffInst.lean:107`) needs `(mMod S D γ θtip Q₁).det ≠ 0`, which is not a
`HandOffWith` field. Here it is proved through the (now public) `ModM.subM_point` (`ModM/ContSetComplete.lean`,
Neumann contraction `ν < 1` of `ModArith`), applied at `Q₁ ∈ ModM.BmodM S D I γ θtip 2.5·10⁻¹⁵`:

* `BmodSet`: (GS) at `P₁` (`HandOffWith.gsAt`); `ValidityBox` and `CoreBoxes` of `wAt Q₁` from M4 `tipBox_of_Lam`
  for the M2 representative `w̄`, transported by `TipCongr`; `Λ(wAt Q₁) = Λ(w̄) = Λ(wOf α₁ u) ≤ 2.5·10⁻¹⁵`
  (`Lam_congr_XS`, `HandOffWith.h1_Lam'`);
* `t₁ ∈ I` (premise), `λ₁ > 0` (`lam_pos`), `c_j(Q₁) = 0` (`cMod_handOff`);
* the `hreg` premise of `subM_point`: M2 `exists_regular_handOff`.

Premises: flow `IsCDF I γ`, `SymAbout I γ θtip`; hand-off `HandOffWith`, `t₁ ∈ I`; existing fixed-number
predicates `ModM.ModNum S D (BU1 S)` (contains `SigmaTipBox S`) and `EIS.NumEIW S eiC`. `D : SlowData5`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-- **The hand-off point lies in unit M's `𝔅` at `Λ̄ = 2.5·10⁻¹⁵`.** -/
theorem mem_BmodM_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : NumEIW S eiC) (htip : SigmaTipBox S) {Q : P4}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend)
    (ht : Q.1 ∈ I) : Q ∈ ModM.BmodM S D.toSlowData I γ θtip 2.5e-15 := by
  obtain ⟨wb, hr, hT, hAt, hu⟩ := exists_regular_handOff S D hγ hsym H ht
  have hlo := htip.1
  have hhi := htip.2
  have hLwb : Lam S wb ≤ 2.5e-15 := by rw [Lam_congr_XS hlo hhi hu]; exact H.h1_Lam'
  have hα : |Q.2.2.2| ≤ 1.5e-4 := H.h1_alpha.trans (by norm_num [alpha1])
  obtain ⟨hV, hC, -⟩ := tipBox_of_Lam hN htip hr hT hLwb hα
  have hAt' := hAt.symm
  refine ⟨⟨H.gsAt, ModM.validityBox_congr_XS hlo hhi hAt' hV, ?_⟩, ht, H.lam_pos,
    fun j => cMod_handOff htip H j, ModM.CoreBoxes.congr_XS hlo hhi hAt' hC⟩
  show Lam S (ModM.wAt S D.toSlowData γ θtip Q) ≤ 2.5e-15
  rw [Lam_congr_XS hlo hhi hAt']
  exact hLwb

/-- **`P₁ ∈ 𝒪` at the hand-off, without the `det` premise** (via `ModM.subM_point`). -/
theorem mem_OMod_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hM : ModM.ModNum S D.toSlowData (BU1 S))
    (hN : NumEIW S eiC) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) :
    Q ∈ OMod S D.toSlowData I γ θtip := by
  obtain ⟨wb, hr, hT, hAt, -⟩ := exists_regular_handOff S D hγ hsym H ht
  exact ModM.subM_point hγ hsym hM subset_rfl (mem_BmodM_handOff S D hγ hsym hN hM.tip H ht) ⟨wb, hr, hT, hAt⟩

/-- **`det m(P₁) ≠ 0`** (the premise of `mem_OMod_of_handOff`). -/
theorem det_mMod_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hM : ModM.ModNum S D.toSlowData (BU1 S))
    (hN : NumEIW S eiC) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) :
    (mMod S D.toSlowData γ θtip Q).det ≠ 0 :=
  (mem_OMod_handOff S D hγ hsym hM hN H ht).2

/-- info: 'CWFlow.Hairclip.Glue.mem_BmodM_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_BmodM_handOff

/-- info: 'CWFlow.Hairclip.Glue.mem_OMod_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_OMod_handOff

/-- info: 'CWFlow.Hairclip.Glue.det_mMod_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms det_mMod_handOff

end CWFlow.Hairclip.Glue
