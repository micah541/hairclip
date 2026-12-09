import CWFlow.Hairclip.SA.LeafR
import CWFlow.Hairclip.SA.ConstsR2

/-!
# N2PAD: the closed arithmetic of Lemma S(A) on the padded box `N̄² ≤ N2supR2` (`SA_leaf_statementR2`)

`SA_leaf_statementR` (`SA/LeafR.lean`) with `N2supR ↦ N2supR2` (items 1 and 3); the targets (`EhdispR`,
`C0_{0,1} ≤ (1.1328e-6, 1.6626e-4)`, `C1_{0,1} ≤ (1.5226e-9, 5.52694e-8)`) and items 2, 4, 5 are verbatim.
Proof: `SAProof/LeafR2.lean` (`SA_leaf_holdsR2`). Gate `TAKEOVER/N2PAD/gate/n2pad_gate.py`.
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **The values on the padded supersolution box, as closed arithmetic** (kind (a)): `SA_leaf_statementR` with the
box `N̄² ≤ N2supR2` in items 1 and 3. -/
def SA_leaf_statementR2 : Prop :=
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ N2supR2 k) →
    (∀ j, SAlit.EhVec N2 HOdat j ≤ EhdispR j) ∧
    SAlit.C0of N2 HOdat 0 ≤ 1.1328e-6 ∧ SAlit.C0of N2 HOdat 1 ≤ 1.6626e-4 ∧
    SAlit.C1of N2 HOdat 0 ≤ 1.5226e-9 ∧ SAlit.C1of N2 HOdat 1 ≤ 5.52694e-8) ∧
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ 4 * N2ref k) →
    SAlit.C0of N2 HOdat 2 ≤ 116.3593 ∧ SAlit.C1of N2 HOdat 2 ≤ 0.2605999) ∧
  (∀ k, N2supR2 k ≤ 4 * N2ref k) ∧
  S0core EhdispR + dCore 0 < 0.0153 ∧
  S1core EhdispR + dCore 1 + chiC1 < 0.6 ∧
  cU * alpha1 * (60 : ℝ) ^ pExp + S0core EhdispR < 0.11 ∧
  pExp * (cU * alpha1 * (60 : ℝ) ^ pExp) + S1core EhdispR < 0.52 ∧
  S1core (fun j => 2 * EhdispR j) < 0.148 ∧
  sI1 + cU * alpha1 * (28 : ℝ) ^ pExp + dRamp 0 + chiRamp 0 < 1 / 20 ∧
  sI1 + dRamp 0 + chiRamp 0 < 1 / 50 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 < 52 / 100 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 + pExp * (cU * alpha1 * (28 : ℝ) ^ pExp) < 52 / 100

end CWFlow.Hairclip.Step3.SA
