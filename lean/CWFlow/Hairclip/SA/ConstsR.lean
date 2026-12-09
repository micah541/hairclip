import CWFlow.Hairclip.SA.Consts

/-!
# Re-tune bhat101: the outer data `N̄²` and the display values `Ê` at the raised `B̂ = B̂_cert · 1.01`

`B̂` of Lemma U was raised by `δ = 10⁻²` (`s1spec/step3nl_v4c_lemmaU_bhat101/RETUNE_REPORT.md`). Lemma N then gives
the larger supersolution data `N2supR` (below), hence the display energies `EhdispR` with `Ê₂ = 0.0567904`
(was `0.056789`). The old `N2sup`, `Ehdisp`, `SA_leaf_holds` (`SA/Consts.lean`, `SA/Statement.lean`,
`SAProof/Leaf*.lean`) are left unchanged: they remain true closed arithmetic about the old supersolution and are
superseded by the `…R` declarations (`SA/LeafR.lean`, `SAProof/LeafBoxR.lean`, `SAProof/LeafR.lean`; TAKEOVER
DESIGN1 §5.3 batch E-B, decision D5).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- the outer data `N̄_0²` at the re-tuned supersolution (Lemma N at `B̂_new`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.0 raw=0.071470642948610722061 lit=0.071470642948610723 dir=up kind=c -/
def N2_0R : ℝ := 0.071470642948610723

/-- the outer data `N̄_1²` at the re-tuned supersolution (Lemma N at `B̂_new`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.1 raw=0.33013997192884239976 lit=0.3301399719288424 dir=up kind=c -/
def N2_1R : ℝ := 0.3301399719288424

/-- the outer data `N̄_2²` at the re-tuned supersolution (Lemma N at `B̂_new`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.2 raw=5.0625469789651516955 lit=5.0625469789651517 dir=up kind=c -/
def N2_2R : ℝ := 5.0625469789651517

/-- The outer data `N̄²` at the re-tuned supersolution. -/
def N2supR : Fin 3 → ℝ := ![N2_0R, N2_1R, N2_2R]

/-- The display values of `Ê` at the re-tuned supersolution (`Ê₂` raised from `0.056789`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.Ehat.{0,1,2} raw=(1.2003047417919826e-6,0.000104413123353029630,0.0567903784170841410) lit=(1.2004e-6,1.0442e-4,0.0567904) dir=up kind=c -/
def EhdispR : Fin 3 → ℝ := ![1.2004e-6, 1.0442e-4, 0.0567904]

end CWFlow.Hairclip.Step3.SA
