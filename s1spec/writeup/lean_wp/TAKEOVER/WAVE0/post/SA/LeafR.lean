import CWFlow.Hairclip.SA.Statement
import CWFlow.Hairclip.SA.ConstsR

/-!
# Re-tune bhat101: the closed arithmetic of Lemma S(A) at the re-tuned supersolution (`SA_leaf_statementR`)

`SA_leaf_statement` (`SA/Statement.lean`) with `N2sup ↦ N2supR`, `Ehdisp ↦ EhdispR` and `C1₁ ≤ 5.52694e-8`
(was `5.5258e-8`); items 2 (the `4N₂^ref` box) and 5 (the ramp box) verbatim. Certified values:
`s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` `facts.{Ehat, C0, C1, N2sup}`.
Proof: `SAProof/LeafR.lean` (`SA_leaf_holdsR`).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **The values at the re-tuned supersolution, as closed arithmetic** (kind (a)):

1. at `0 ≤ N̄² ≤ N2supR`: `Ê ≤ (1.2004e-6, 1.0442e-4, 0.0567904)`, `C0_{0,1} ≤ (1.1328e-6, 1.6626e-4)`,
   `C1_{0,1} ≤ (1.5226e-9, 5.52694e-8)`;
2. at `0 ≤ N̄² ≤ 4N₂^ref`: `C0₂ ≤ 116.3593`, `C1₂ ≤ 0.2605999` (unchanged);
3. `N2supR ≤ 4N₂^ref`;
4. B2′ strictly and Lemma A:lem:z1 `S^v_1(2Ê) < 0.148`, at `EhdispR`;
5. the ramp box (unchanged). -/
def SA_leaf_statementR : Prop :=
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ N2supR k) →
    (∀ j, SAlit.EhVec N2 HOdat j ≤ EhdispR j) ∧
    SAlit.C0of N2 HOdat 0 ≤ 1.1328e-6 ∧ SAlit.C0of N2 HOdat 1 ≤ 1.6626e-4 ∧
    SAlit.C1of N2 HOdat 0 ≤ 1.5226e-9 ∧ SAlit.C1of N2 HOdat 1 ≤ 5.52694e-8) ∧
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ 4 * N2ref k) →
    SAlit.C0of N2 HOdat 2 ≤ 116.3593 ∧ SAlit.C1of N2 HOdat 2 ≤ 0.2605999) ∧
  (∀ k, N2supR k ≤ 4 * N2ref k) ∧
  S0core EhdispR + dCore 0 < 0.0153 ∧
  S1core EhdispR + dCore 1 + chiC1 < 0.6 ∧
  cU * alpha1 * (60 : ℝ) ^ pExp + S0core EhdispR < 0.11 ∧
  pExp * (cU * alpha1 * (60 : ℝ) ^ pExp) + S1core EhdispR < 0.52 ∧
  S1core (fun j => 2 * EhdispR j) < 0.148 ∧
  sI1 + cU * alpha1 * (28 : ℝ) ^ pExp + dRamp 0 + chiRamp 0 < 1 / 20 ∧
  sI1 + dRamp 0 + chiRamp 0 < 1 / 50 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 < 52 / 100 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 + pExp * (cU * alpha1 * (28 : ℝ) ^ pExp) < 52 / 100

set_option pp.parens true in
#print SA_leaf_statementR

end CWFlow.Hairclip.Step3.SA
