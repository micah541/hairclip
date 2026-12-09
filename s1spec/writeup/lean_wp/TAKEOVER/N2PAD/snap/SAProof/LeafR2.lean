import CWFlow.Hairclip.SAProof.LeafR
import CWFlow.Hairclip.SAProof.LeafBoxR2
import CWFlow.Hairclip.SA.LeafR2

/-!
# N2PAD: `SA_leaf_statementR2`, proved

Item 1 from `SAProof/LeafBoxR2.lean` (the witness chain on the padded box `N̄² ≤ N2supR2`), item 3 by `norm_num`,
items 2, 4, 5 from `SA_leaf_holdsR` (they do not involve the box). Gate `TAKEOVER/N2PAD/gate/n2pad_gate.py`:
rooms `Ê₂ ×1.00000038`, `C1₁ ×1.00000046` (exact rationals, `gate/out/leaf_litsR2.json`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **The closed arithmetic of Lemma S(A) on the padded box `N̄² ≤ N2supR2`** holds (`SA_leaf_statementR2`). -/
theorem SA_leaf_holdsR2 : SA_leaf_statementR2 := by
  obtain ⟨-, h2, -, h4⟩ := SA_leaf_holdsR
  refine ⟨fun N2 _ hN => ⟨fun j => ?_, C0_0_supR2 hN, C0_1_supR2 hN, C1_0_supR2 hN, C1_1_supR2 hN⟩,
    h2, fun k => ?_, h4⟩
  · have hb := eh_box_supR2 hN
    fin_cases j
    · exact hb.1.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons])
    · exact hb.2.1.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons])
    · exact hb.2.2.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons])
  · fin_cases k <;> norm_num [N2supR2, N2ref, N2_0R2, N2_1R2, N2_2R2]

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_leaf_holdsR2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_leaf_holdsR2

end CWFlow.Hairclip.Step3.SA
