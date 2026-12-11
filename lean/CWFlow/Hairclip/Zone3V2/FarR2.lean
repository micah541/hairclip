import CWFlow.Hairclip.Zone3V2.FarPsi

/-!
# Zone III v2, unit Z5c (far regime), part 5: one cylinder time, own member and two side members

Unit Z5CP. A far base `C` (`L = 113 λ₁`, `X = 2`) covered by the own member (`x ∈ [−1, 1]`) and two side members
centred on its `t₁` arc at `ξ = ∓145 λ₁` (`x ∈ [−2, −1]`, `[1, 2]`; region radius `111.9 ≤ 113(1 − 0.08²/2 −
0.08093·0.08)`, `Cover.side_cover`). Used for regime R2 (both sides) and, through `selfPt`/`selfSeg`, in R1.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

theorem hR_own : (113 : ℝ) ≤ 113 * ((1 - (0 : ℝ) ^ 2 / 2) - (0.08 + 0.00093) * 0) := by norm_num
theorem hR_side : (111.9 : ℝ) ≤ 113 * ((1 - (0.08 : ℝ) ^ 2 / 2) - (0.08 + 0.00093) * 0.08) := by norm_num

/-- Abbreviation of the far piece with member family `farFam`. -/
abbrev PF (len : ℝ) : ℝ := piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 113 farFam.n3 devF.d3
  (tanAdd farFam.s0 devF.d1) len

theorem farK3_sq : farK3_2 devC devF ^ 2 =
    piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1)
        lenF300 ^ 2
    + piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1)
        lenF380 ^ 2 + PF lenFown ^ 2 + 2 * PF lenFside ^ 2 := by
  unfold farK3_2; rw [Real.sq_sqrt (by positivity)]

section r2

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t lam1 : ℝ} {C Mm Mp : Cyl}
  {umC upC umM upM umP upP : ℝ → ℝ} {ac bc am bm ap bp θm θp : ℝ}

/-- The data of regime R2 at one cylinder time. -/
structure R2Data (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ t lam1 : ℝ) (C Mm Mp : Cyl) (umC upC umM upM umP upP : ℝ → ℝ)
    (ac bc am bm ap bp θF θm θp τ : ℝ) : Prop where
  hl : 0 < lam1
  hCL : C.L = 113 * lam1
  hCX : C.X = 2
  Ho : MemberHyp I γ t₁ t C C C umC upC umC upC farFam farFam ac bc ac bc θF 0.00093 devF.d1 devF.d2
    (1 - (0 : ℝ) ^ 2 / 2) 0 1.53e-4 dAc dKf
  hdo : ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx C.X (graphFn γ C t₁ umC upC) 3 τ y - dx C.X (graphFn γ C t₁ umC upC) 3 0 y) ^ 2 ≤ devF.d3 ^ 2
  Hm : MemberHyp I γ t₁ t C Mm C umC upC umM upM farFam farFam ac bc am bm θm 0.00093 devF.d1 devF.d2
    (1 - (0.08 : ℝ) ^ 2 / 2) 0.08 1.53e-4 dAc dKf
  hLm : Mm.L = 113 * lam1
  hcm : C.xi Mm.z0 = -145 * lam1
  hdm : ∀ τ ∈ Icc 0 ((t - t₁) / Mm.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx Mm.X (graphFn γ Mm t₁ umM upM) 3 τ y - dx Mm.X (graphFn γ Mm t₁ umM upM) 3 0 y) ^ 2 ≤ devF.d3 ^ 2
  Hp : MemberHyp I γ t₁ t C Mp C umC upC umP upP farFam farFam ac bc ap bp θp 0.00093 devF.d1 devF.d2
    (1 - (0.08 : ℝ) ^ 2 / 2) 0.08 1.53e-4 dAc dKf
  hLp : Mp.L = 113 * lam1
  hcp : C.xi Mp.z0 = 145 * lam1
  hdp : ∀ τ ∈ Icc 0 ((t - t₁) / Mp.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx Mp.X (graphFn γ Mp t₁ umP upP) 3 τ y - dx Mp.X (graphFn γ Mp t₁ umP upP) 3 0 y) ^ 2 ≤ devF.d3 ^ 2
  hτ : τ ∈ Icc 0 ((t - t₁) / C.L ^ 4)

theorem own_c (hl : 0 < lam1) : C.xi C.z0 = 0 * lam1 := by simp [Cyl.xi]

theorem R2Data.pt {θF τ : ℝ}
    (D : R2Data I γ t₁ t lam1 C Mm Mp umC upC umM upM umP upP ac bc am bm ap bp θF θm θp τ) :
    ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ umC upC) 1 τ x| ≤ farSlope2 devC devF ∧
      |dx C.X (graphFn γ C t₁ umC upC) 2 τ x| ≤ farK2_2 devC devF := by
  intro x hx
  have hx' := hx; rw [D.hCX] at hx'
  rcases le_or_gt x (-1) with h1 | h1
  · refine selfPt D.Hm D.hl D.hCL D.hLm D.hcm hR_side D.hτ hx ?_
    rw [abs_le]; constructor <;> linarith [hx'.1]
  rcases le_or_gt x 1 with h2 | h2
  · refine selfPt D.Ho D.hl D.hCL D.hCL (own_c D.hl) hR_own D.hτ hx ?_
    rw [abs_le]; constructor <;> linarith
  · refine selfPt D.Hp D.hl D.hCL D.hLp D.hcp hR_side D.hτ hx ?_
    rw [abs_le]; constructor <;> linarith [hx'.2]

theorem R2Data.l2 {θF τ : ℝ}
    (D : R2Data I γ t₁ t lam1 C Mm Mp umC upC umM upM umP upP ac bc am bm ap bp θF θm θp τ) :
    ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ umC upC) 3 τ x ^ 2 ≤ farK3_2 devC devF ^ 2 := by
  have hgS : ContDiffOn ℝ ∞ (fun x => graphFn γ C t₁ umC upC (τ, x)) (Icc (-C.X) C.X) :=
    slice_smooth D.Ho.hγ D.Ho.hsub D.Ho.hlt D.Ho.hJC D.hτ
  have hf : ContinuousOn (fun x => dx C.X (graphFn γ C t₁ umC upC) 3 τ x ^ 2) (Icc (-C.X) C.X) :=
    (hgS.continuousOn_iteratedDerivWithin (m := 3) (WithTop.coe_le_coe.2 le_top)
      (uniqueDiffOn_Icc (by linarith [C.X_pos]))).pow 2
  have hX := D.hCX
  have b1 := selfSeg D.Hm D.hdm D.hl D.hCL D.hLm D.hcm hR_side D.hτ (a := -C.X) (b := -1) (len := lenFside)
    (by rw [hX]; norm_num) le_rfl (by rw [hX]; norm_num) (fun x hx => by
      rw [abs_le]; rw [hX] at hx; constructor <;> linarith [hx.1, hx.2]) (by rw [hX]; norm_num [lenFside])
  have b2 := selfSeg D.Ho D.hdo D.hl D.hCL D.hCL (own_c D.hl) hR_own D.hτ (a := -1) (b := 1) (len := lenFown)
    (by norm_num) (by rw [hX]; norm_num) (by rw [hX]; norm_num) (fun x hx => by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by norm_num [lenFown])
  have b3 := selfSeg D.Hp D.hdp D.hl D.hCL D.hLp D.hcp hR_side D.hτ (a := 1) (b := C.X) (len := lenFside)
    (by rw [hX]; norm_num) (by rw [hX]; norm_num) le_rfl (fun x hx => by
      rw [abs_le]; rw [hX] at hx; constructor <;> linarith [hx.1, hx.2]) (by rw [hX]; norm_num [lenFside])
  have := l2_split3 hf (by rw [hX]; norm_num) (by norm_num) (by rw [hX]; norm_num) b1 b2 b3
  rw [farK3_sq]
  nlinarith [sq_nonneg (piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3
    (tanAdd coneFam.s0 devC.d1) lenF300), sq_nonneg (piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv)
    50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenF380)]

end r2

end CWFlow.Hairclip.Zone3V2.Cone
