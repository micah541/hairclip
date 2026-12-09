import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.SAProof.LeafR2

/-!
# N2PAD: the leaf values against `hairK` on the padded box `N̄² ≤ N2supR2`

`hairK_leafR2`, `hairK_F1R2`: `Glue/HairConsts.lean` `hairK_leaf`, `hairK_F1` with the box `N2supR ↦ N2supR2`
(`SA/ConstsR2.lean`), from `SA_leaf_holdsR2`. `hairK` itself is unchanged: the padded box keeps every `hairK` literal
(gate `TAKEOVER/N2PAD/gate/n2pad_gate.py`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip Step3 Step3.SA

/-- **The leaf values are `≤ hairK`** for every outer datum `0 ≤ N̄² ≤ N2supR2`. -/
theorem hairK_leafR2 {N2 : Fin 3 → ℝ} (h0 : ∀ k, 0 ≤ N2 k) (hN : ∀ k, N2 k ≤ N2supR2 k) :
    (∀ j : Fin 3, SAlit.EhVec N2 HOdat j ≤ hairK.Eh j) ∧
    SAlit.C0of N2 HOdat 0 ≤ hairK.C0 0 ∧ SAlit.C0of N2 HOdat 1 ≤ hairK.C0 1 ∧
    SAlit.C0of N2 HOdat 2 ≤ hairK.C0 2 ∧
    SAlit.C1of N2 HOdat 0 ≤ hairK.C1 0 ∧ SAlit.C1of N2 HOdat 1 ≤ hairK.C1 1 ∧
    SAlit.C1of N2 HOdat 2 ≤ hairK.C1 2 := by
  obtain ⟨h1, h2, h3, -⟩ := SA_leaf_holdsR2
  obtain ⟨hE, c00, c01, c10, c11⟩ := h1 N2 h0 hN
  have h4 : ∀ k, N2 k ≤ 4 * N2ref k := fun k => (hN k).trans (h3 k)
  obtain ⟨c02, c12⟩ := h2 N2 h0 h4
  refine ⟨fun j => (hE j).trans_eq (hairK_Eh_eq j).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hairK] using c00
  · simpa [hairK] using c01
  · simpa [hairK] using c02
  · simpa [hairK] using c10
  · simpa [hairK] using c11
  · simpa [hairK] using c12

/-- (F1) window form on the padded box: `C0_k + C1_k T ≤ hairK.C0 k + hairK.C1 k T` for `k = 1, 2`, `T ≥ 0`,
`0 ≤ N̄² ≤ N2supR2`. -/
theorem hairK_F1R2 {N2 : Fin 3 → ℝ} (h0 : ∀ k, 0 ≤ N2 k) (hN : ∀ k, N2 k ≤ N2supR2 k) {T : ℝ} (hT : 0 ≤ T)
    (k : Fin 3) (hk : k = 1 ∨ k = 2) :
    SAlit.C0of N2 HOdat k + SAlit.C1of N2 HOdat k * T ≤ hairK.C0 (k : ℕ) + hairK.C1 (k : ℕ) * T := by
  obtain ⟨-, -, c01, c02, -, c11, c12⟩ := hairK_leafR2 h0 hN
  rcases hk with rfl | rfl
  · exact add_le_add c01 (mul_le_mul_of_nonneg_right c11 hT)
  · exact add_le_add c02 (mul_le_mul_of_nonneg_right c12 hT)

/-- info: 'CWFlow.Hairclip.Glue.hairK_leafR2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairK_leafR2

/-- info: 'CWFlow.Hairclip.Glue.hairK_F1R2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairK_F1R2

end CWFlow.Hairclip.Glue
