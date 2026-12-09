import CWFlow.Hairclip.SA.ConstsR

/-!
# N2PAD: the padded outer data `N2supR2` (Lemma N room for the zone-III premise)

`N2supR` (`SA/ConstsR.lean`) is the 17-digit outward rounding of the Lemma N formula itself, so the zone-III budget
`nIIIneed = N2supR − inner` of `Glue/LemmaNCanon.lean` exceeds the certified `n^III` by only `9.4e-19 / 2.4e-19 /
4.5e-18` (abs; `TAKEOVER/LN/LN_REPORT.md`). `N2supR2` pads `N2supR` by `4.06e-7 / 4.18e-7 / 4.19e-7` (relative); the
leaf targets (`EhdispR`, `hairK.C0`, `hairK.C1`) still hold on the box `N̄² ≤ N2supR2` (`SA/LeafR2.lean`), and the
zone-III budget gets `2.905e-8 / 1.381e-7 / 2.121e-6` (abs) of room. Gate:
`s1spec/writeup/lean_wp/TAKEOVER/N2PAD/gate/n2pad_gate.py` (`out/n2pad_gate.json`, ALL PASS).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- the padded outer data `N̄_0²` (`≥` Lemma N at `B̂_new`, padding `4.06e-7` relative over `N2_0R`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.0 raw=0.071470642948610722061 lit=0.071470672 dir=up kind=c -/
def N2_0R2 : ℝ := 0.071470672

/-- the padded outer data `N̄_1²` (`≥` Lemma N at `B̂_new`, padding `4.18e-7` relative over `N2_1R`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.1 raw=0.33013997192884239976 lit=0.33014011 dir=up kind=c -/
def N2_1R2 : ℝ := 0.33014011

/-- the padded outer data `N̄_2²` (`≥` Lemma N at `B̂_new`, padding `4.19e-7` relative over `N2_2R`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.2 raw=5.0625469789651516955 lit=5.0625491 dir=up kind=c -/
def N2_2R2 : ℝ := 5.0625491

/-- The padded outer data `N̄²` (N2PAD). -/
def N2supR2 : Fin 3 → ℝ := ![N2_0R2, N2_1R2, N2_2R2]

theorem N2supR_le_N2supR2 : ∀ k, N2supR k ≤ N2supR2 k := by
  intro k; fin_cases k <;> norm_num [N2supR, N2supR2, N2_0R, N2_1R, N2_2R, N2_0R2, N2_1R2, N2_2R2]

theorem N2supR2_nonneg : ∀ k, 0 ≤ N2supR2 k := by
  intro k; fin_cases k <;> norm_num [N2supR2, N2_0R2, N2_1R2, N2_2R2]

/-- info: 'CWFlow.Hairclip.Step3.SA.N2supR_le_N2supR2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N2supR_le_N2supR2

end CWFlow.Hairclip.Step3.SA
