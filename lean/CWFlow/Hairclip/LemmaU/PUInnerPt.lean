import CWFlow.Hairclip.LemmaU.PUAJets
import CWFlow.Hairclip.LemmaU.PUInnerAlg
import CWFlow.Hairclip.LemmaU.PUTerms
import CWFlow.Hairclip.LemmaU.QHFold
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge

/-!
# Lemma U, M6a (2/3): the pointwise inner inequality (`PUInnerPt`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_W3/` (pre-check `tools/pre_inner.py`, PASS; generator
`tools/gen_inner.py` for `aLitR_i_r` and the per-level kernel/fold steps).

**Main theorem** `innerPt_le`: on the open inner ramp `s ∈ (ln 28, ln 56)`, at level `j < 3`,
`max(czSum_j(ε, XIn, A-jets, z), 0) + Y_{j+1}·εΘφ|ρ̂_in|z_j² + [j=2](W₃₃/3)·εΘφ|c_η||z₂|³ ≤ εΘφ·innerRhs_j`,
`innerRhs_j = Σ_k lit_K_jk z_k² + [j=2](lit_c33|z₂|³ + lit_c223 z₂²|z₃|)` (Steps 3–5, `LU:320–331`).
Inputs: `QLink QHair` (kernel sups at the point `(s, s_ρ − ln 56, gU) ∈ InnerDom`), `NumUHair QHair` (literals;
`QHFold.Kf_jk_le`), `56λ ≤ ρ`, and the inner box at `s`: `V` smooth near `s`, `|V| ≤ 11/100`, `|V'| ≤ 52/100`,
`|U₁| ≤ 1/80` (A-jets, `rampAJetBox`) and `|z₀| ≤ 11/100`, `|z₁| ≤ 267/500` (the Kz folds of `QHFold`).
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.OC

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

theorem fold3 {x y w c : ℝ} (hx : |x| ≤ c) : |x| * |y| * |w| ≤ c * (y ^ 2 + w ^ 2) / 2 := by
  have h0 : 0 ≤ |y| * |w| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : |y| * |w| ≤ (y ^ 2 + w ^ 2) / 2 := young y w
  have hc : 0 ≤ c := (abs_nonneg _).trans hx
  calc |x| * |y| * |w| = |x| * (|y| * |w|) := by ring
    _ ≤ c * (|y| * |w|) := mul_le_mul_of_nonneg_right hx h0
    _ ≤ c * ((y ^ 2 + w ^ 2) / 2) := mul_le_mul_of_nonneg_left h1 hc
    _ = c * (y ^ 2 + w ^ 2) / 2 := by ring

theorem fold2 {x y c : ℝ} (hx : |x| ≤ c) : |x| * y ^ 2 ≤ c * y ^ 2 :=
  mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem c33_arith (hN : NumUHair QHair) : lit_W33 / 3 * QHair.C_eta + QHair.Kz_2_222 ≤ lit_c33 := by
  have h1 := hN.C_eta
  have h2 := hN.Kz_2_222
  unfold lit_W33 lit_c33
  norm_num at h1 h2 ⊢
  nlinarith

theorem combine {c e G y r1 r2 W k1 k2 R : ℝ} (hc : c ≤ e * G) (he : 0 ≤ e)
    (h : G + y * (r1 * r2) + W * (k1 * k2) ≤ R) : c + y * (e * r1 * r2) + W * (e * k1 * k2) ≤ e * R :=
  calc c + y * (e * r1 * r2) + W * (e * k1 * k2) ≤ e * G + y * (e * r1 * r2) + W * (e * k1 * k2) := by linarith
    _ = e * (G + y * (r1 * r2) + W * (k1 * k2)) := by ring
    _ ≤ e * R := mul_le_mul_of_nonneg_left h he

theorem combineM {c e G y r1 r2 W k1 k2 R : ℝ} (hc : c ≤ e * G) (he : 0 ≤ e) (hG : 0 ≤ G)
    (h : G + y * (r1 * r2) + W * (k1 * k2) ≤ R) : max c 0 + y * (e * r1 * r2) + W * (e * k1 * k2) ≤ e * R :=
  combine (max_le hc (mul_nonneg he hG)) he h

/-- `[j = 2] W₃₃/3`. -/
def wmI : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => lit_W33 / 3

/-- The inner column/cubic majorant per unit `εΘφ`. -/
def innerRhs (j : ℕ) (B : BSData) (t s : ℝ) : ℝ :=
  match j with
  | 0 => lit_K_00 * zU B 0 t s ^ 2 + lit_K_01 * zU B 1 t s ^ 2
  | 1 => lit_K_10 * zU B 0 t s ^ 2 + lit_K_11 * zU B 1 t s ^ 2 + lit_K_12 * zU B 2 t s ^ 2
      + lit_K_13 * zU B 3 t s ^ 2
  | _ => lit_K_20 * zU B 0 t s ^ 2 + lit_K_21 * zU B 1 t s ^ 2 + lit_K_22 * zU B 2 t s ^ 2
      + lit_K_23 * zU B 3 t s ^ 2 + lit_c33 * |zU B 2 t s| ^ 3 + lit_c223 * (zU B 2 t s ^ 2 * |zU B 3 t s|)

theorem far0 (hN : NumUHair QHair) : QHair.Fa_0_ramp ≤ (1000000049 / 1000000000 : ℝ) :=
  hN.Fa_0_ramp.trans_eq (by norm_num)

theorem fbr0 (hN : NumUHair QHair) : QHair.Fb_0_ramp ≤ (318350799 / 1000000000 : ℝ) :=
  hN.Fb_0_ramp.trans_eq (by norm_num)

theorem far1 (hN : NumUHair QHair) : QHair.Fa_1_ramp ≤ (2122338659 / 5000000000 : ℝ) :=
  hN.Fa_1_ramp.trans_eq (by norm_num)

theorem fbr1 (hN : NumUHair QHair) : QHair.Fb_1_ramp ≤ (1500000327 / 500000000 : ℝ) :=
  hN.Fb_1_ramp.trans_eq (by norm_num)

theorem far2 (hN : NumUHair QHair) : QHair.Fa_2_ramp ≤ (500000109 / 125000000 : ℝ) :=
  hN.Fa_2_ramp.trans_eq (by norm_num)

theorem fbr2 (hN : NumUHair QHair) : QHair.Fb_2_ramp ≤ (171307117 / 31250000 : ℝ) :=
  hN.Fb_2_ramp.trans_eq (by norm_num)

theorem far3 (hN : NumUHair QHair) : QHair.Fa_3_ramp ≤ (7309103653 / 1000000000 : ℝ) :=
  hN.Fa_3_ramp.trans_eq (by norm_num)

theorem fbr3 (hN : NumUHair QHair) : QHair.Fb_3_ramp ≤ (1080000527 / 20000000 : ℝ) :=
  hN.Fb_3_ramp.trans_eq (by norm_num)

theorem far4 (hN : NumUHair QHair) : QHair.Fa_4_ramp ≤ (1440000701 / 20000000 : ℝ) :=
  hN.Fa_4_ramp.trans_eq (by norm_num)

theorem fbr4 (hN : NumUHair QHair) : QHair.Fb_4_ramp ≤ (2062255171 / 10000000 : ℝ) :=
  hN.Fb_4_ramp.trans_eq (by norm_num)

theorem aLitR_0_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 0 0 s| ≤ (50066479177013271 / 80000000000000000000 : ℝ) := by
  have h := aJ_0_0_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_0_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 0 1 s| ≤ (453668845461022828321 / 200000000000000000000000 : ℝ) := by
  have h := aJ_0_1_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_0_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 0 2 s| ≤ (85122208128839769633498277 / 10000000000000000000000000000 : ℝ) + (10797268757964313 / 5000000000000000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_0_2_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_1_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 1 0 s| ≤ (467847896935277 / 400000000000000 : ℝ) := by
  have h := aJ_1_0_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_1_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 1 1 s| ≤ (1060258259520182671 / 1000000000000000000 : ℝ) + (318350799 / 1000000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_1_1_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_1_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 1 2 s| ≤ (795345791648175474627149 / 400000000000000000000000 : ℝ) + (1028578252083221 / 200000000000000 : ℝ) * |zU B 2 t s| + (318350799 / 1000000000 : ℝ) * |zU B 3 t s| := by
  have h := aJ_1_2_le H
  simp only [FaRampLit, FbRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_2_0 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 2 0 s| ≤ (1000000049 / 1000000000 : ℝ) := by
  have h := aJ_2_0_le H
  simp only [FaRampLit] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_2_1 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 2 1 s| ≤ (27590402567 / 125000000000 : ℝ) := by
  have h := aJ_2_1_le H
  simp only [FaRampLit] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem aLitR_2_2 {B : BSData} {t s : ℝ} {I : Set ℝ} (hN : NumUHair QHair)
    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :
    |aJ B t 2 2 s| ≤ (10871703409775142011 / 10000000000000000000 : ℝ) + (2122338659 / 5000000000 : ℝ) * |zU B 2 t s| := by
  have h := aJ_2_2_le H
  simp only [FaRampLit, pExp] at h
  linarith [far0 hN, far1 hN, far2 hN, far3 hN, far4 hN, fbr0 hN, fbr1 hN, fbr2 hN, fbr3 hN, fbr4 hN,
    mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr0 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr1 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr2 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr3 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 2 t s)), mul_le_mul_of_nonneg_right (far4 hN) (abs_nonneg (zU B 3 t s)), mul_le_mul_of_nonneg_right (fbr4 hN) (abs_nonneg (zU B 3 t s))]


theorem XIn_zero (B : BSData) (ρ t s : ℝ) : XIn B ρ t 0 s = 0 := by
  simp [XIn, remEtaJ]

theorem XIn_eq {B : BSData} {ρ t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1)
    (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) {m : ℕ} (hm : m ≤ 3) :
    XIn B ρ t m s = thPhi B ρ t s * remIn m (sRho B ρ t - Real.log 56) gU s := by
  have hlo : Real.log (253 * B.lam1 / B.lam t) = Real.log 253 + Real.log (B.lam1 / B.lam t) := log_253_eq h1 hl
  have h56 := log56_lt_253 h1 hl hle
  have hc : chiSqJ (vSh B t) 0 s = 1 := (chiSqJ_of_le (v := vSh B t) (by
    show s ≤ Real.log 253 + Real.log (B.lam1 / B.lam t); linarith [hs.2])).1
  have hθ : thPhi B ρ t s = ThPhiIn (sRho B ρ t - Real.log 56) gU s :=
    congrFun (ThPhi_eq_ThPhiIn (sRho B ρ t)) s
  unfold XIn
  rw [hc, one_mul, remEtaJ_eq_remIn _ hm hs, hθ, mul_comm]

theorem thPhi_nonnegI (B : BSData) (ρ t s : ℝ) : 0 ≤ thPhi B ρ t s :=
  (ThPhi_pos (sRho B ρ t) s).le

/-- **The pointwise inner inequality** (Steps 3–5 per unit `εΘφ`). -/
theorem innerPt_le {B : BSData} {ρ t : ℝ} {j : ℕ} (hj : j < 3)
    (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1) (hρ56 : 56 * B.lam t ≤ ρ)
    (hQ : QLink QHair) (hN : NumUHair QHair) {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56))
    {I : Set ℝ} (hI : IsOpen I) (hsI : s ∈ I) (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I)
    (hV0 : |SA.D1.Vsl B t s| ≤ 11 / 100) (hV1 : |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100)
    (hU0 : |U1s B t s| ≤ 1 / 80) (hz0 : |zU B 0 t s| ≤ 11 / 100) (hz1 : |zU B 1 t s| ≤ 267 / 500) :
    max (czSum j (epsU s) (fun m => XIn B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)) 0
      + YnL j * (epsU s * thPhi B ρ t s * |rhoIn (sRho B ρ t - Real.log 56) gU s| * zU B j t s ^ 2)
      + wmI j * (epsU s * thPhi B ρ t s * |cetaIn (sRho B ρ t - Real.log 56) gU s| * |zU B 2 t s| ^ 3)
      ≤ epsU s * thPhi B ρ t s * innerRhs j B t s := by
  have H := rampAJetBox h1 hl hI hsI hV hQ hV0 hV1 hU0
  have he : 0 ≤ epsU s := (Real.exp_pos _).le
  have hΘ := thPhi_nonnegI B ρ t s
  have heΘ : 0 ≤ epsU s * thPhi B ρ t s := mul_nonneg he hΘ
  have hX0 := XIn_zero B ρ t s
  have hX1 := XIn_eq (ρ := ρ) h1 hl hle hs (m := 1) (by norm_num)
  have hX2 := XIn_eq (ρ := ρ) h1 hl hle hs (m := 2) (by norm_num)
  have hX3 := XIn_eq (ρ := ρ) h1 hl hle hs (m := 3) (by norm_num)
  set w := sRho B ρ t - Real.log 56 with hw
  have hw0 : 0 ≤ w := by
    have : Real.log 56 ≤ Real.log (ρ / B.lam t) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; linarith)
    simp only [hw, sRho]; linarith
  have hmem : (s, w, gU) ∈ InnerDom := ⟨Ioo_subset_Icc_self hs, hw0, by norm_num [gU]⟩
  have a00 := aLitR_0_0 hN H; have a01 := aLitR_0_1 hN H; have a02 := aLitR_0_2 hN H
  have a10 := aLitR_1_0 hN H; have a11 := aLitR_1_1 hN H; have a12 := aLitR_1_2 hN H
  have a20 := aLitR_2_0 hN H; have a21 := aLitR_2_1 hN H; have a22 := aLitR_2_2 hN H
  have hY0 : (0 : ℝ) ≤ lit_Ynext_0 := by norm_num [lit_Ynext_0]
  have hY1 : (0 : ℝ) ≤ lit_Ynext_1 := by norm_num [lit_Ynext_1]
  have hY2 : (0 : ℝ) ≤ lit_Ynext_2 := by norm_num [lit_Ynext_2]
  interval_cases j
  · -- level 0
    have lvl := lvlAlgI_0 (X := fun m => XIn B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3 a00 a10 a20 a21
    have kKraw_00 := hQ.Kraw_00 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_00, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_00
    norm_num at kKraw_00
    have pKraw_00 := mul_le_mul_of_nonneg_right kKraw_00 (sq_nonneg (zU B 0 t s))
    have kKraw_01 := hQ.Kraw_01 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_01
    norm_num at kKraw_01
    have pKraw_01 := mul_le_mul_of_nonneg_right kKraw_01 (sq_nonneg (zU B 1 t s))
    have K00 := Kf_00_le hN
    simp only [Kf_00] at K00
    have P00 := mul_le_mul_of_nonneg_right K00 (sq_nonneg (zU B 0 t s))
    have K01 := Kf_01_le hN
    simp only [Kf_01] at K01
    have P01 := mul_le_mul_of_nonneg_right K01 (sq_nonneg (zU B 1 t s))

    refine combineM lvl heΘ (GI_nonneg_0 (remIn 1 w gU s) (remIn 2 w gU s) (remIn 3 w gU s) (fun k => zU B k t s)) ?_
    simp only [YnL, wmI, innerRhs]
    linarith [pKraw_00, pKraw_01, P00, P01, abs_nonneg (rhoIn w gU s)]
  · -- level 1
    have lvl := lvlAlgI_1 (X := fun m => XIn B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3 a00 a01 a02 a10 a11 a12 a20 a21
    have kKraw_10 := hQ.Kraw_10 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_10
    norm_num at kKraw_10
    have pKraw_10 := mul_le_mul_of_nonneg_right kKraw_10 (sq_nonneg (zU B 0 t s))
    have kKraw_11 := hQ.Kraw_11 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_11
    norm_num at kKraw_11
    have pKraw_11 := mul_le_mul_of_nonneg_right kKraw_11 (sq_nonneg (zU B 1 t s))
    have kKraw_12 := hQ.Kraw_12 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_12
    norm_num at kKraw_12
    have pKraw_12 := mul_le_mul_of_nonneg_right kKraw_12 (sq_nonneg (zU B 2 t s))
    have kKz_1_012 := hQ.Kz_1_012 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_1_012, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_1_012
    norm_num at kKz_1_012
    have pKz_1_012 := mul_le_mul_of_nonneg_right kKz_1_012 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 0 t s)) (abs_nonneg (zU B 1 t s))) (abs_nonneg (zU B 2 t s)))
    have nKz_1_012 : 0 ≤ QHair.Kz_1_012 := le_trans (by positivity) kKz_1_012
    have fKz_1_012 := mul_le_mul_of_nonneg_left (fold3 (y := zU B 1 t s) (w := zU B 2 t s) hz0) nKz_1_012
    have kKz_1_112 := hQ.Kz_1_112 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_1_112, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_1_112
    norm_num at kKz_1_112
    have pKz_1_112 := mul_le_mul_of_nonneg_right kKz_1_112 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 1 t s)) (abs_nonneg (zU B 1 t s))) (abs_nonneg (zU B 2 t s)))
    have nKz_1_112 : 0 ≤ QHair.Kz_1_112 := le_trans (by positivity) kKz_1_112
    have fKz_1_112 := mul_le_mul_of_nonneg_left (fold3 (y := zU B 1 t s) (w := zU B 2 t s) hz1) nKz_1_112
    have kKz_1_113 := hQ.Kz_1_113 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_1_113, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_1_113
    norm_num at kKz_1_113
    have pKz_1_113 := mul_le_mul_of_nonneg_right kKz_1_113 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 1 t s)) (abs_nonneg (zU B 1 t s))) (abs_nonneg (zU B 3 t s)))
    have nKz_1_113 : 0 ≤ QHair.Kz_1_113 := le_trans (by positivity) kKz_1_113
    have fKz_1_113 := mul_le_mul_of_nonneg_left (fold3 (y := zU B 1 t s) (w := zU B 3 t s) hz1) nKz_1_113
    have kKz_1_122 := hQ.Kz_1_122 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_1_122, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_1_122
    norm_num at kKz_1_122
    have pKz_1_122 := mul_le_mul_of_nonneg_right kKz_1_122 (mul_nonneg (abs_nonneg (zU B 1 t s)) (sq_nonneg (zU B 2 t s)))
    have nKz_1_122 : 0 ≤ QHair.Kz_1_122 := le_trans (by positivity) kKz_1_122
    have fKz_1_122 := mul_le_mul_of_nonneg_left (fold2 (y := zU B 2 t s) hz1) nKz_1_122
    have K10 := Kf_10_le hN
    simp only [Kf_10] at K10
    have P10 := mul_le_mul_of_nonneg_right K10 (sq_nonneg (zU B 0 t s))
    have K11 := Kf_11_le hN
    simp only [Kf_11, Z0ramp, M1zU] at K11
    have P11 := mul_le_mul_of_nonneg_right K11 (sq_nonneg (zU B 1 t s))
    have K12 := Kf_12_le hN
    simp only [Kf_12, Z0ramp, M1zU] at K12
    have P12 := mul_le_mul_of_nonneg_right K12 (sq_nonneg (zU B 2 t s))
    have K13 := Kf_13_le hN
    simp only [Kf_13, M1zU] at K13
    have P13 := mul_le_mul_of_nonneg_right K13 (sq_nonneg (zU B 3 t s))

    refine combineM lvl heΘ (GI_nonneg_1 (remIn 1 w gU s) (remIn 2 w gU s) (remIn 3 w gU s) (fun k => zU B k t s)) ?_
    simp only [YnL, wmI, innerRhs]
    linarith [pKraw_10, pKraw_11, pKraw_12, pKz_1_012, fKz_1_012, pKz_1_112, fKz_1_112, pKz_1_113, fKz_1_113, pKz_1_122, fKz_1_122, P10, P11, P12, P13, abs_nonneg (rhoIn w gU s)]
  · -- level 2
    have lvl := lvlAlgI_2 (X := fun m => XIn B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s) he hΘ hX0 hX1 hX2 hX3 a00 a01 a02 a10 a11 a12 a20 a21 a22
    have kKraw_20 := hQ.Kraw_20 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_20, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_20
    norm_num at kKraw_20
    have pKraw_20 := mul_le_mul_of_nonneg_right kKraw_20 (sq_nonneg (zU B 0 t s))
    have kKraw_21 := hQ.Kraw_21 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_21, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_21
    norm_num at kKraw_21
    have pKraw_21 := mul_le_mul_of_nonneg_right kKraw_21 (sq_nonneg (zU B 1 t s))
    have kKraw_22 := hQ.Kraw_22 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_22
    norm_num at kKraw_22
    have pKraw_22 := mul_le_mul_of_nonneg_right kKraw_22 (sq_nonneg (zU B 2 t s))
    have kKraw_23 := hQ.Kraw_23 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kraw_23, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKraw_23
    norm_num at kKraw_23
    have pKraw_23 := mul_le_mul_of_nonneg_right kKraw_23 (sq_nonneg (zU B 3 t s))
    have kKz_2_022 := hQ.Kz_2_022 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_022, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_022
    norm_num at kKz_2_022
    have pKz_2_022 := mul_le_mul_of_nonneg_right kKz_2_022 (mul_nonneg (abs_nonneg (zU B 0 t s)) (sq_nonneg (zU B 2 t s)))
    have nKz_2_022 : 0 ≤ QHair.Kz_2_022 := le_trans (by positivity) kKz_2_022
    have fKz_2_022 := mul_le_mul_of_nonneg_left (fold2 (y := zU B 2 t s) hz0) nKz_2_022
    have kKz_2_023 := hQ.Kz_2_023 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_023, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_023
    norm_num at kKz_2_023
    have pKz_2_023 := mul_le_mul_of_nonneg_right kKz_2_023 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 0 t s)) (abs_nonneg (zU B 2 t s))) (abs_nonneg (zU B 3 t s)))
    have nKz_2_023 : 0 ≤ QHair.Kz_2_023 := le_trans (by positivity) kKz_2_023
    have fKz_2_023 := mul_le_mul_of_nonneg_left (fold3 (y := zU B 2 t s) (w := zU B 3 t s) hz0) nKz_2_023
    have kKz_2_122 := hQ.Kz_2_122 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_122, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_122
    norm_num at kKz_2_122
    have pKz_2_122 := mul_le_mul_of_nonneg_right kKz_2_122 (mul_nonneg (abs_nonneg (zU B 1 t s)) (sq_nonneg (zU B 2 t s)))
    have nKz_2_122 : 0 ≤ QHair.Kz_2_122 := le_trans (by positivity) kKz_2_122
    have fKz_2_122 := mul_le_mul_of_nonneg_left (fold2 (y := zU B 2 t s) hz1) nKz_2_122
    have kKz_2_123 := hQ.Kz_2_123 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_123, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_123
    norm_num at kKz_2_123
    have pKz_2_123 := mul_le_mul_of_nonneg_right kKz_2_123 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 1 t s)) (abs_nonneg (zU B 2 t s))) (abs_nonneg (zU B 3 t s)))
    have nKz_2_123 : 0 ≤ QHair.Kz_2_123 := le_trans (by positivity) kKz_2_123
    have fKz_2_123 := mul_le_mul_of_nonneg_left (fold3 (y := zU B 2 t s) (w := zU B 3 t s) hz1) nKz_2_123
    have kKz_2_133 := hQ.Kz_2_133 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_133, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_133
    norm_num at kKz_2_133
    have pKz_2_133 := mul_le_mul_of_nonneg_right kKz_2_133 (mul_nonneg (abs_nonneg (zU B 1 t s)) (sq_nonneg (zU B 3 t s)))
    have nKz_2_133 : 0 ≤ QHair.Kz_2_133 := le_trans (by positivity) kKz_2_133
    have fKz_2_133 := mul_le_mul_of_nonneg_left (fold2 (y := zU B 3 t s) hz1) nKz_2_133
    have kKz_2_222 := hQ.Kz_2_222 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_222, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_222
    norm_num at kKz_2_222
    have pKz_2_222 := mul_le_mul_of_nonneg_right kKz_2_222 (mul_nonneg (abs_nonneg (zU B 2 t s)) (sq_nonneg (zU B 2 t s)))
    have kKz_2_223 := hQ.Kz_2_223 (s, w, gU) hmem
    simp only [kK, kerK, comps_Kz_2_223, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at kKz_2_223
    norm_num at kKz_2_223
    have pKz_2_223 := mul_le_mul_of_nonneg_right kKz_2_223 (mul_nonneg (mul_nonneg (abs_nonneg (zU B 2 t s)) (abs_nonneg (zU B 2 t s))) (abs_nonneg (zU B 3 t s)))
    have K20 := Kf_20_le hN
    simp only [Kf_20] at K20
    have P20 := mul_le_mul_of_nonneg_right K20 (sq_nonneg (zU B 0 t s))
    have K21 := Kf_21_le hN
    simp only [Kf_21] at K21
    have P21 := mul_le_mul_of_nonneg_right K21 (sq_nonneg (zU B 1 t s))
    have K22 := Kf_22_le hN
    simp only [Kf_22, Z0ramp, M1zU] at K22
    have P22 := mul_le_mul_of_nonneg_right K22 (sq_nonneg (zU B 2 t s))
    have K23 := Kf_23_le hN
    simp only [Kf_23, Z0ramp, M1zU] at K23
    have P23 := mul_le_mul_of_nonneg_right K23 (sq_nonneg (zU B 3 t s))
    have hce := hQ.C_eta (s, w, gU) hmem
    simp only [kCeta] at hce
    have m222 : 0 ≤ |zU B 2 t s| * zU B 2 t s ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have m223 : 0 ≤ |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s| := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hW : (0 : ℝ) ≤ lit_W33 / 3 := by norm_num [lit_W33]
    have pce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce hW) m222
    have c33 := mul_le_mul_of_nonneg_right (c33_arith hN) m222
    have hc223 : QHair.Kz_2_223 ≤ lit_c223 := (hN.Kz_2_223).trans (by norm_num [lit_c223])
    have c223 := mul_le_mul_of_nonneg_right hc223 m223
    have e3 : |zU B 2 t s| ^ 3 = |zU B 2 t s| * zU B 2 t s ^ 2 := by rw [← sq_abs (zU B 2 t s)]; ring
    have e223 : zU B 2 t s ^ 2 * |zU B 3 t s| = |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s| := by rw [← sq_abs (zU B 2 t s)]; ring

    refine combineM lvl heΘ (GI_nonneg_2 (remIn 1 w gU s) (remIn 2 w gU s) (remIn 3 w gU s) (fun k => zU B k t s)) ?_
    simp only [YnL, wmI, innerRhs]
    have cub : lit_W33 / 3 * (|cetaIn w gU s| * |zU B 2 t s| ^ 3)
        + (21223386596001 / 10000000000000 : ℝ) * |remIn 2 w gU s| * (|zU B 2 t s| * zU B 2 t s ^ 2)
        + (21223386596001 / 10000000000000 : ℝ) * |remIn 1 w gU s| * (|zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|)
        ≤ lit_c33 * |zU B 2 t s| ^ 3 + lit_c223 * (zU B 2 t s ^ 2 * |zU B 3 t s|) := by
      rw [e3, e223]
      linarith [pKz_2_222, pKz_2_223, pce, c33, c223]
    linarith [pKraw_20, pKraw_21, pKraw_22, pKraw_23, pKz_2_022, fKz_2_022, pKz_2_023, fKz_2_023, pKz_2_122, fKz_2_122, pKz_2_123, fKz_2_123, pKz_2_133, fKz_2_133, P20, P21, P22, P23, cub]

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.OC.innerPt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms innerPt_le

end CWFlow.Hairclip.Step3.LemmaU.PU.OC
