import CWFlow.Hairclip.LemmaU.PUForm

/-!
# Lemma U, PU-S fix round F-4: side conditions on fixed literals (`UX:80–84`)

Records `TAKEOVER/LU_PUS/` (review `R_PUS/REVIEW_PUS.md` F-4). New file next to `PUForm.lean` (not edited).

* `R2_PU` — (R2) `Ĝ₂₂(1 + g/56⁴)φ(28) ≤ (1 − 4ā)g` (`LU:255`; UX:83), consumed by M5 (`BaseSpec` at `j = 2`);
* `theta28_PU` — `θ(28) = g/(28⁴ + g) ≤ 3/5` (validity of the `Γ_m` enclosures; UX:84);
* `babs_ge71` — the b-absorber factor `c⁻K_b/(2b̄(C₂ + K_b/28)) ≥ 71` (Lemma T(iii); UX:82).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-- (R2) at the literals (`UX:83`, G-PU room ×1.01626). -/
theorem R2_PU : GhL 2 2 * (1 + gU / 56 ^ 4) * phi28L ≤ (1 - 4 * SA.abar) * gU := by
  norm_num [GhL, lit_Ghat_22, phi28L, gU, SA.abar]

/-- `θ(28) ≤ 3/5` (`UX:84`). -/
theorem theta28_PU : gU / (28 ^ 4 + gU) ≤ 3 / 5 := by
  rw [div_le_iff₀ (by norm_num [gU])]; norm_num [gU]

/-- The b-absorber factor `≥ 71` (`UX:82`, G-PU 73.00033). -/
theorem babs_ge71 : 71 ≤ babs := by
  unfold babs
  rw [le_div_iff₀ (by norm_num [SA.abar, Gam1L, Kb])]
  norm_num [cminU, SA.abar, Gam1L, Kb]

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.R2_PU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms R2_PU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.theta28_PU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta28_PU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.babs_ge71' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms babs_ge71

end CWFlow.Hairclip.Step3.LemmaU.PU
