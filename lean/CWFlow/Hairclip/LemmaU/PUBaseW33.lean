import CWFlow.Hairclip.LemmaU.PUBasePt
import CWFlow.Hairclip.LemmaU.QOuterDelta

/-!
# Lemma U, unit M5 (5/n): the single `W₃₃` constant (`PUBaseW33`, review `R_PUT` F-1)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file. The two `{2,3,3}` items of the level-2 pointwise algebra
(`PUBaseAlg`: `cB_2_8`, `cB_2_10`) at the true sups add up to exactly `W33Out = PE.eval xBaseO EO_W33_out_2`
(the constant of `rOut`, `PUTerms`), so one constant `W = W33Out` serves the global `{2,3,3}` integration by parts on
both ramps; `W33Out ≤ lit_W33` (the constant of `rIn`) via `PUFix`/`QHOuter` (`W33_out_2_le_lit`, `QLink`).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BA

open CWFlow.Hairclip.Step3.LemmaU.NumUHair

/-- `W₃₃ = 6 Fa₁ + 11 Fb₀` (true sups) is the sum of the level-2 `{2,3,3}` item coefficients. -/
theorem w33_items (G1 G2 G3 : ℝ) :
    cB_2_8 FaT FbT G1 G2 G3 + cB_2_10 FaT FbT G1 G2 G3 = W33Out := by
  simp only [cB_2_8, cB_2_10, cq_2_15_1, cq_2_25_1, cq_2_17_2, cq_2_26_2, cp_2_15_1, cp_2_25_1, cp_2_17_2,
    cp_2_26_2, W33Out, EO_W33_out_2, o2198, o2190, o2115, o2189, o2197, o2195, o2196, PE.eval, xBaseO, FaT, FbT]
  push_cast
  ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BA.w33_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w33_items

end CWFlow.Hairclip.Step3.LemmaU.PU.BA
