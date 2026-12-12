import CWFlow.Hairclip.LemmaU.PUAJets
import CWFlow.Hairclip.LemmaU.PUOuterCoefAlg
import CWFlow.Hairclip.LemmaU.PUOuterDefs
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge

/-!
# Lemma U, `OuterCoefPt` (2/2): discharge of M7's pointwise premise from the outer A-jet box (`PUOuterCoef`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_W3/` (pre-check `tools/pre_outer.py`, PASS; generators
`tools/gen_outer_coef.py`, `tools/gen_outer_glue.py`).

**Main theorem** `outerCoefPt_of_box`: `OuterCoefPt B ρ t j` (`PUOuterDefs.lean:120`, statement unchanged) for `j < 3`,
from the frame facts `0 < λ₁`, `0 < λ(t) ≤ λ₁`, `0 < ρ`, the certificate structures `QLink QHair`, `NumUHair QHair`,
and **one box premise** on the open outer ramp: at every `s ∈ (outLo, supTop)` the slice `V = SA.D1.Vsl B t` is `C^∞`
on an open neighbourhood of `s`, `|V(s)| ≤ 3/20`, `|V'(s)| ≤ 52/100`, `|U₁(s)| ≤ 9/100` (the base box of the chain,
`NumUOuter` docstring / `LU_M2/COEFF_LIST.md` item 3; `UBox.uBox_zone3` gives the sharper `0.10032`, `0.42016`).

Route: `η² = 1` and `rem^χ_m Θφ = remOut_m · Θφ` on the open outer ramp (`WJ.remChiJ_eq_remOut`), `X₀ = 0`; the
A-jets by `PUAJets.aJ_i_r_le` at `baseAJetBox`, with the `Fa/Fb_base` literals (`aLit_i_r`, exact); then the generated
algebra `OC.lvlAlg_j`; the class sum is `coefRhs` with the `comps` literals read as rationals.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.OC

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

theorem fa0 (hN : NumUHair QHair) : QHair.Fa_0_base ≤ (1000000091 / 1000000000 : ℝ) :=
  hN.Fa_0_base.trans_eq (by norm_num)

theorem fb0 (hN : NumUHair QHair) : QHair.Fb_0_base ≤ (168421367 / 400000000 : ℝ) :=
  hN.Fb_0_base.trans_eq (by norm_num)

theorem fa1 (hN : NumUHair QHair) : QHair.Fa_1_base ≤ (5614045579 / 10000000000 : ℝ) :=
  hN.Fa_1_base.trans_eq (by norm_num)

theorem fb1 (hN : NumUHair QHair) : QHair.Fb_1_base ≤ (1500000611 / 500000000 : ℝ) :=
  hN.Fb_1_base.trans_eq (by norm_num)

theorem fa2 (hN : NumUHair QHair) : QHair.Fa_2_base ≤ (100000041 / 25000000 : ℝ) :=
  hN.Fa_2_base.trans_eq (by norm_num)

theorem fb2 (hN : NumUHair QHair) : QHair.Fb_2_base ≤ (1395694393 / 200000000 : ℝ) :=
  hN.Fb_2_base.trans_eq (by norm_num)

theorem fa3 (hN : NumUHair QHair) : QHair.Fa_3_base ≤ (9304629297 / 1000000000 : ℝ) :=
  hN.Fa_3_base.trans_eq (by norm_num)

theorem fb3 (hN : NumUHair QHair) : QHair.Fb_3_base ≤ (2700002441 / 50000000 : ℝ) :=
  hN.Fb_3_base.trans_eq (by norm_num)

theorem fa4 (hN : NumUHair QHair) : QHair.Fa_4_base ≤ (7200006509 / 100000000 : ℝ) :=
  hN.Fa_4_base.trans_eq (by norm_num)

theorem fb4 (hN : NumUHair QHair) : QHair.Fb_4_base ≤ (2486368187 / 10000000 : ℝ) :=
  hN.Fb_4_base.trans_eq (by norm_num)

theorem aLit_0_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 0 0 s| ≤ (1673987627048457717 / 62500000000000000000 : ℝ) := by
  have h := aJ_0_0_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_0_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 0 1 s| ≤ (55722614456159017692579 / 625000000000000000000000 : ℝ) := by
  have h := aJ_0_1_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_0_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 0 2 s| ≤ (47616207787938754392248388537 / 125000000000000000000000000000 : ℝ) + (3420737596511878257 / 50000000000000000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_0_2_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_1_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 1 0 s| ≤ (251554977588269 / 200000000000000 : ℝ) := by
  have h := aJ_1_0_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_1_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 1 1 s| ≤ (663274464096074167 / 500000000000000000 : ℝ) + (168421367 / 400000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_1_1_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_1_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 1 2 s| ≤ (1959063214462201441953947 / 625000000000000000000000 : ℝ) + (1379512144226377 / 250000000000000 : ℝ) * |zU B 2 t s| + (168421367 / 400000000 : ℝ) * |zU B 3 t s| := by
  have h := aJ_1_2_le H
  simp only [FaBaseLit, FbBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_2_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 2 0 s| ≤ (1000000091 / 1000000000 : ℝ) := by
  have h := aJ_2_0_le H
  simp only [FaBaseLit] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_2_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 2 1 s| ≤ (72982592527 / 250000000000 : ℝ) := by
  have h := aJ_2_1_le H
  simp only [FaBaseLit] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLit_2_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :
    |aJ B t 2 2 s| ≤ (28366083240294612219 / 25000000000000000000 : ℝ) + (5614045579 / 10000000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_2_2_le H
  simp only [FaBaseLit, pExp] at h
  linarith [fa0 hN, fa1 hN, fa2 hN, fa3 hN, fa4 hN, fb0 hN, fb1 hN, fb2 hN, fb3 hN, fb4 hN,
    mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fa4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fb4 hN) (abs_nonneg (zU B 3 t s))]



theorem XOut_zero (B : BSData) (ρ t s : ℝ) : XOut B ρ t 0 s = 0 := by
  simp [XOut, remChiJ]

theorem XOut_eq {B : BSData} {ρ t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1)
    (hρ : 0 < ρ) (hs : s ∈ Ioo (outLo B t) (supTop B t)) {m : ℕ} (hm : m ≤ 3) :
    XOut B ρ t m s = thPhi B ρ t s * remOut m (wO B ρ) gU (vSh B t) s := by
  have hlo : outLo B t = Real.log 253 + Real.log (B.lam1 / B.lam t) := log_253_eq h1 hl
  have hhi : supTop B t = Real.log 253 + Real.log (B.lam1 / B.lam t) + ell1 := log_3795_eq h1 hl
  have h56 : Real.log 56 ≤ s := (log56_lt_253 h1 hl hle).le.trans hs.1.le
  have he : etaSqJ 0 s = 1 := (etaSqJ_of_ge56 h56).1
  have hθ : thPhi B ρ t s = ThPhiOut (Real.log (253 * B.lam1 / ρ)) gU (Real.log (B.lam1 / B.lam t)) s :=
    congrFun (ThPhi_eq_ThPhiOut h1 hl hρ) s
  have h0 : 0 < (s - Real.log 253 - Real.log (B.lam1 / B.lam t)) / ell1 :=
    div_pos (by linarith [hs.1]) ell1_pos
  have h1' : (s - Real.log 253 - Real.log (B.lam1 / B.lam t)) / ell1 < 1 :=
    (div_lt_one ell1_pos).2 (by linarith [hs.2])
  show etaSqJ 0 s * remChiJ (Real.log (B.lam1 / B.lam t)) (Real.log (ρ / B.lam t)) m s = _
  rw [he, one_mul, remChiJ_eq_remOut h1 hl hρ hm h0 h1', hθ, mul_comm]
  rfl

theorem thPhi_nonneg' {B : BSData} {ρ t : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hρ : 0 < ρ) (s : ℝ) :
    0 ≤ thPhi B ρ t s := by
  have hθ : thPhi B ρ t s = ThPhiOut (Real.log (253 * B.lam1 / ρ)) gU (Real.log (B.lam1 / B.lam t)) s :=
    congrFun (ThPhi_eq_ThPhiOut h1 hl hρ) s
  rw [hθ]; exact (thPhiOut_pos _ _ _).le

/-- **`OuterCoefPt` from the outer A-jet box** (discharges M7's pointwise premise; statement of `OuterCoefPt`
unchanged). -/
theorem outerCoefPt_of_box {B : BSData} {ρ t : ℝ} {j : ℕ} (hj : j < 3)
    (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) (hρ : 0 < ρ)
    (hQ : QLink QHair) (hN : NumUHair QHair)
    (hbox : ∀ s ∈ Ioo (outLo B t) (supTop B t), ∃ I : Set ℝ, IsOpen I ∧ s ∈ I ∧
      ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I ∧ |SA.D1.Vsl B t s| ≤ 3 / 20 ∧
      |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100 ∧ |U1s B t s| ≤ 9 / 100) :
    OuterCoefPt B ρ t j := by
  intro s hs
  obtain ⟨I, hI, hsI, hV, hV0, hV1, hU0⟩ := hbox s hs
  have H := baseAJetBox h1 hl hI hsI hV hQ hV0 hV1 hU0
  have he : 0 ≤ epsU s := (Real.exp_pos _).le
  have hΘ := thPhi_nonneg' h1 hl hρ s (B := B)
  have hX0 := XOut_zero B ρ t s
  have hX1 := XOut_eq h1 hl hle hρ hs (m := 1) (by norm_num)
  have hX2 := XOut_eq h1 hl hle hρ hs (m := 2) (by norm_num)
  have hX3 := XOut_eq h1 hl hle hρ hs (m := 3) (by norm_num)
  have a00 := aLit_0_0 hN H; have a01 := aLit_0_1 hN H; have a02 := aLit_0_2 hN H
  have a10 := aLit_1_0 hN H; have a11 := aLit_1_1 hN H; have a12 := aLit_1_2 hN H
  have a20 := aLit_2_0 hN H; have a21 := aLit_2_1 hN H; have a22 := aLit_2_2 hN H
  interval_cases j
  · refine (lvlAlg_0 (X := fun m => XOut B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3
      a00 a10 a20 a21).trans_eq ?_
    simp only [coefRhs, kS, comps_Ko_00, comps_Ko_01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    norm_num
    ring
  · refine (lvlAlg_1 (X := fun m => XOut B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3
      a00 a01 a02 a10 a11 a12 a20 a21).trans_eq ?_
    simp only [coefRhs, kS, comps_Ko_10, comps_Ko_11, comps_Ko_12, comps_Kzo_1_012, comps_Kzo_1_112,
      comps_Kzo_1_113, comps_Kzo_1_122, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    norm_num
    ring
  · refine (lvlAlg_2 (X := fun m => XOut B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3
      a00 a01 a02 a10 a11 a12 a20 a21 a22).trans_eq ?_
    simp only [coefRhs, kS, comps_Ko_20, comps_Ko_21, comps_Ko_22, comps_Ko_23, comps_Kzo_2_022, comps_Kzo_2_023,
      comps_Kzo_2_122, comps_Kzo_2_123, comps_Kzo_2_133, comps_Kzo_2_222, comps_Kzo_2_223, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    norm_num
    ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.OC.outerCoefPt_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerCoefPt_of_box

end CWFlow.Hairclip.Step3.LemmaU.PU.OC
