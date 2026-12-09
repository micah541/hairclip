import CWFlow.Hairclip.SAProof.Leaf
import CWFlow.Hairclip.SAProof.LeafBoxR
import CWFlow.Hairclip.SA.LeafR

/-!
# Re-tune bhat101: `SA_leaf_statementR`, proved

Copy of `SAProof/Leaf.lean` (`SA_leaf_holds`) at the re-tuned supersolution: item 1 from `SAProof/LeafBoxR.lean`,
item 2 from `SAProof/LeafBox.lean` (unchanged), items 4, 5 with the `score_le` witnesses re-chosen for
`EhdispR` (12 digits, exact-rational check `s1spec/writeup/lean_wp/TAKEOVER/WAVE0/tools/check_wave0.py`; the old
witnesses of `S1_Ehdisp_le`, `S1_2Ehdisp_le` fail at `Ê₂ = 0.0567904` by `2.46e-5` relative, DESIGN1 §5.2).
`S0core` uses `Ê₀, Ê₁` only, which are unchanged, so `S0_EhdispR_le` keeps the old witnesses.
Lemma A:lem:z1: `S^v_1(2Ê) ≤ 0.146564137… < 0.148` (×1.0098).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

theorem S0_EhdispR_le : S0core EhdispR ≤ 223972007561 / 31250000000000 := by
  unfold S0core
  exact score_le (y := 29988729707 / 1250000000000000) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

theorem S1_EhdispR_le : S1core EhdispR ≤ 12954561899 / 125000000000 := by
  unfold S1core
  exact score_le (y := 104460337107 / 20000000000000) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

theorem S1_2EhdispR_le : S1core (fun j => 2 * EhdispR j) ≤ 73282068529 / 500000000000 := by
  unfold S1core
  exact score_le (y := 104460337107 / 10000000000000) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

/-- **The closed arithmetic of Lemma S(A) at the re-tuned supersolution** holds (`SA_leaf_statementR`). -/
theorem SA_leaf_holdsR : SA_leaf_statementR := by
  have h0 := S0_EhdispR_le; have h1 := S1_EhdispR_le; have h2 := S1_2EhdispR_le
  have u60 := U60_le; have u28 := U28_le
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have u60p := mul_le_mul_of_nonneg_left u60 hp
  have u28p := mul_le_mul_of_nonneg_left u28 hp
  refine ⟨fun N2 _ hN => ⟨fun j => ?_, C0_0_supR hN, C0_1_supR hN, C1_0_supR hN, C1_1_supR hN⟩,
    fun N2 _ hN => ⟨C0_2_ref4 hN, C1_2_ref4 hN⟩, fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := eh_box_supR hN
    fin_cases j
    · exact hb.1.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
    · exact hb.2.1.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
    · exact hb.2.2.trans (by norm_num [EhdispR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
  · fin_cases k <;> norm_num [N2supR, N2ref, N2_0R, N2_1R, N2_2R]
  · have : dCore 0 = dC0 := rfl
    rw [this]; norm_num [dC0] at h0 ⊢; linarith
  · have e1 : dCore 1 = dC1 := rfl
    rw [e1]; norm_num [dC1, chiC1] at h1 ⊢; linarith
  · norm_num [cU, alpha1] at u60 h0 ⊢; linarith
  · norm_num [cU, alpha1, pExp] at u60p h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith
  · have e0 : dRamp 0 = dR0 := rfl; have e0' : chiRamp 0 = chiR0 := rfl
    rw [e0, e0']; norm_num [cU, alpha1, sI1, dR0, chiR0] at u28 ⊢; linarith
  · have e0 : dRamp 0 = dR0 := rfl; have e0' : chiRamp 0 = chiR0 := rfl
    rw [e0, e0']; norm_num [sI1, dR0, chiR0]
  · have e1 : dRamp 1 = dR1 := rfl; have e1' : chiRamp 1 = chiR1 := rfl
    rw [e1, e1']; norm_num [M1ver, ws19, dR1, chiR1]
  · have e1 : dRamp 1 = dR1 := rfl; have e1' : chiRamp 1 = chiR1 := rfl
    rw [e1, e1']; norm_num [M1ver, ws19, dR1, chiR1, cU, alpha1, pExp] at u28p ⊢; linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.S1_2EhdispR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S1_2EhdispR_le
/-- info: 'CWFlow.Hairclip.Step3.SA.SA_leaf_holdsR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_leaf_holdsR

end CWFlow.Hairclip.Step3.SA
