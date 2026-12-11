import CWFlow.Hairclip.Zone3V2.FarR1

/-!
# Zone III v2, unit Z5c (far regime), part 8: regime R1, pointwise and `L²` bounds

Unit Z5CP. `R1Data.pt`, `R1Data.l2`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
variable {s : ℝ} {hs : s = 1 ∨ s = -1} {yF : ℝ} {C Ms M38 M49 : Cyl}
  {um up ums ups um38 up38 um49 up49 : ℝ → ℝ} {ac bc as bs a38 b38 a49 b49 θs τ : ℝ}

theorem h300_num : (46 : ℝ) ≤ 50 * ((1 - AX300 ^ 2 / 2) - (0.08 + 0.00227) * AX300) := by norm_num [AX300]
theorem h380_num : (40 : ℝ) ≤ 50 * ((1 - AXcone ^ 2 / 2) - (0.08 + 0.00227) * AXcone) := by norm_num [AXcone]
theorem h490_num : (70 : ℝ) ≤ 113 * ((1 - AX490 ^ 2 / 2) - (0.08 + 0.00093) * AX490) := by norm_num [AX490]

theorem R1Data.Phi_eq (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) (x : ℝ) :
    PhiF S B γ C um up τ x = yF + s * psiF S B γ s C um up τ x := by
  have h := T.psi_eq x
  rcases hs with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith

/-- **R1, pointwise bounds at one cylinder time.** -/
theorem R1Data.pt (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) :
    ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C B.t1 um up) 1 τ x| ≤ farSlope2 devC devF ∧
      |dx C.X (graphFn γ C B.t1 um up) 2 τ x| ≤ farK2_2 devC devF := by
  obtain ⟨hl, -, hCL, hCX, -⟩ := T.basic
  obtain ⟨-, -, hψb, hψlo, hψhi, -, -⟩ := T.psiProps
  intro x hx
  have hx2 : x ∈ Icc (-2 : ℝ) 2 := by rw [hCX] at hx; exact hx
  have hyF := T.hyF
  by_cases h1 : |x| ≤ 1
  · refine selfPt T.Ho hl hCL hCL (own_c hl) hR_own T.hτ hx ?_
    rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  push Not at h1
  by_cases h2 : 1 ≤ s * x
  · refine selfPt T.Hs hl hCL T.hLs T.hcs hR_side T.hτ hx ?_
    rcases hs with h | h <;> rw [h] at h2 ⊢ <;> rw [abs_le] <;> constructor <;> linarith [hx2.1, hx2.2]
  push Not at h2
  have hsψ : s * psiF S B γ s C um up τ x ≤ -102.5 := by
    rcases hs with h | h <;> subst h
    · have hxm : x ≤ -1 := by
        rcases le_or_gt 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at h1; linarith
        · rw [abs_of_neg h0] at h1; linarith
      linarith [hψlo x hx2 hxm]
    · have hxp : 1 ≤ x := by
        rcases le_or_gt 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at h1; linarith
        · rw [abs_of_neg h0] at h1; linarith
      linarith [hψhi x hx2 hxp]
  have hsψ2 : -235.04 ≤ s * psiF S B γ s C um up τ x := by
    have := abs_le.1 (hψb x hx2)
    rcases hs with h | h <;> subst h <;> linarith [this.1, this.2]
  have hΦ := T.Phi_eq x
  by_cases h3 : PhiF S B γ C um up τ x ≤ 340
  · have hy : yF ≤ 576 := by linarith
    obtain ⟨M3, um3, up3, a3, b3, H, hL, -⟩ := T.H3 hy
    refine chartPt T.hP hs H ⟨by norm_num [yG0], by norm_num⟩ hL T.hτ hx ?_
    have := h300_num
    rw [abs_le]; constructor <;> linarith [hyF.1]
  push Not at h3
  by_cases h4 : PhiF S B γ C um up τ x ≤ 420
  · refine chartPt T.hP hs T.H38 ⟨by norm_num [yG0], by norm_num⟩ T.hL38 T.hτ hx ?_
    have := h380_num
    rw [abs_le]; constructor <;> linarith
  push Not at h4
  refine chartPt T.hP hs T.H49 ⟨by norm_num [yG0], by norm_num⟩ T.hL49 T.hτ hx ?_
  have := h490_num
  rw [abs_le]; constructor <;> linarith [hyF.2]

/-- **R1, the `L²` bound at one cylinder time.** -/
theorem R1Data.l2 (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) :
    ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 τ x ^ 2 ≤ farK3_2 devC devF ^ 2 := by
  obtain ⟨hl, -, hCL, hCX, -⟩ := T.basic
  obtain ⟨hψc, hψm, hψb, -, -, hψ1, hψ1'⟩ := T.psiProps
  have hyF := T.hyF
  have hgS : ContDiffOn ℝ ∞ (fun x => graphFn γ C B.t1 um up (τ, x)) (Icc (-C.X) C.X) :=
    slice_smooth T.Ho.hγ T.Ho.hsub T.Ho.hlt T.Ho.hJC T.hτ
  set F : ℝ → ℝ := fun x => dx C.X (graphFn γ C B.t1 um up) 3 τ x ^ 2 with hFdef
  have hf : ContinuousOn F (Icc (-C.X) C.X) :=
    (hgS.continuousOn_iteratedDerivWithin (m := 3) (WithTop.coe_le_coe.2 le_top)
      (uniqueDiffOn_Icc (by linarith [C.X_pos]))).pow 2
  have hXI : Icc (-C.X) C.X = Icc (-2 : ℝ) 2 := by rw [hCX]
  rw [hXI] at hf
  have h300I : (300 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h380I : (380 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h490I : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have seg3 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 →
      (a < b → yF ≤ 576 ∧ ∀ x ∈ Icc a b, 254 ≤ PhiF S B γ C um up τ x ∧ PhiF S B γ C um up τ x ≤ 340) →
      113 * (b - a) ≤ lenF300 → ∫ x in a..b, F x ≤ piece 113 (sCovDrift devC devF dAng)
        (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenF300 ^ 2 := by
    intro a b ha hab hb hc hlen
    rcases eq_or_lt_of_le hab with he | hlt
    · rw [he]; exact int_same_le
    obtain ⟨hy, hr⟩ := hc hlt
    obtain ⟨M3, um3, up3, a3, b3, H, hL, hd⟩ := T.H3 hy
    exact chartSeg T.hP hs H h300I (by norm_num) hL hCL hd (by norm_num [devC]) hsmC
      (smc_bounds.2.trans (by norm_num)) T.hτ hab (by rw [hCX]; exact ha) (by rw [hCX]; exact hb)
      (fun _ x hx => by
        have := hr x hx; have := h300_num
        rw [abs_le]; constructor <;> linarith) hlen
  have seg38 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 →
      (a < b → ∀ x ∈ Icc a b, 340 ≤ PhiF S B γ C um up τ x ∧ PhiF S B γ C um up τ x ≤ 420) →
      113 * (b - a) ≤ lenF380 → ∫ x in a..b, F x ≤ piece 113 (sCovDrift devC devF dAng)
        (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenF380 ^ 2 := by
    intro a b ha hab hb hc hlen
    exact chartSeg T.hP hs T.H38 h380I (by norm_num) T.hL38 hCL T.hd38 (by norm_num [devC]) hsmC
      (smc_bounds.2.trans (by norm_num)) T.hτ hab (by rw [hCX]; exact ha) (by rw [hCX]; exact hb)
      (fun hlt x hx => by
        have := hc hlt x hx; have := h380_num
        rw [abs_le]; constructor <;> linarith) hlen
  have seg49 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 →
      (a < b → ∀ x ∈ Icc a b, 420 ≤ PhiF S B γ C um up τ x ∧ PhiF S B γ C um up τ x ≤ 530) →
      113 * (b - a) ≤ lenFside → ∫ x in a..b, F x ≤ PF lenFside ^ 2 := by
    intro a b ha hab hb hc hlen
    exact chartSeg T.hP hs T.H49 h490I (by norm_num) T.hL49 hCL T.hd49 (by norm_num [devF]) hsmF
      (smf_bounds.2.trans (by norm_num)) T.hτ hab (by rw [hCX]; exact ha) (by rw [hCX]; exact hb)
      (fun hlt x hx => by
        have := hc hlt x hx; have := h490_num
        rw [abs_le]; constructor <;> linarith) hlen
  have bo : ∫ x in (-1 : ℝ)..1, F x ≤ PF lenFown ^ 2 :=
    selfSeg T.Ho T.hdo hl hCL hCL (own_c hl) hR_own T.hτ (by norm_num) (by rw [hCX]; norm_num)
      (by rw [hCX]; norm_num) (fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by norm_num [lenFown])
  have hsq := farK3_sq
  rcases hs with h | h
  · have hcs : C.xi Ms.z0 = 145 * B.lam1 := by rw [T.hcs, h]; ring
    have bs : ∫ x in (1 : ℝ)..2, F x ≤ PF lenFside ^ 2 :=
      selfSeg T.Hs T.hds hl hCL T.hLs hcs hR_side T.hτ (by norm_num) (by rw [hCX]; norm_num)
        (by rw [hCX]) (fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
        (by norm_num [lenFside])
    have hΦ : ∀ x ∈ Icc (-2 : ℝ) 2, PhiF S B γ C um up τ x = yF + psiF S B γ s C um up τ x := fun x _ => by
      rw [T.Phi_eq x, h, one_mul]
    have := branchF_pos hyF hf hψc hψm (by have := abs_le.1 (hψb (-2) ⟨le_rfl, by norm_num⟩); linarith [this.1])
      hψ1 hΦ seg3 seg38 seg49 bo bs
    rw [hCX]
    linarith
  · have hcs : C.xi Ms.z0 = -145 * B.lam1 := by rw [T.hcs, h]; ring
    have bs : ∫ x in (-2 : ℝ)..(-1), F x ≤ PF lenFside ^ 2 :=
      selfSeg T.Hs T.hds hl hCL T.hLs hcs hR_side T.hτ (by norm_num) (by rw [hCX])
        (by rw [hCX]; norm_num) (fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
        (by norm_num [lenFside])
    have hΦ : ∀ x ∈ Icc (-2 : ℝ) 2, PhiF S B γ C um up τ x = yF - psiF S B γ s C um up τ x := fun x _ => by
      rw [T.Phi_eq x, h]; ring
    have := branchF_neg hyF hf hψc hψm (by have := abs_le.1 (hψb 2 ⟨by norm_num, le_rfl⟩); linarith [this.2])
      hψ1' hΦ seg3 seg38 seg49 bo bs
    rw [hCX]
    linarith

end CWFlow.Hairclip.Zone3V2.Cone
