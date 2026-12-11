import CWFlow.Hairclip.Zone3V2.FarR1b
import CWFlow.Hairclip.Zone3V2.FarHandOff

/-!
# Zone III v2, unit Z5c: the theorem `h6GeomFar_v2_holds : h6GeomFar_v2_statement`

Unit Z5CP. Setup (as `ConeThm`), the side members on the base's `t₁` arc (`mkSide`; centres of the far family or of
its mirror about `θend` by `side_mem`), the regime split (`regime_alt` at the chart point `ϑ₁ 640`, which lies in
the far family by the far-order premise `hfar`), regime R1 (`R1Data`) and regime R2 (`R2Data`).

The far-order premise `hfar` is used exactly once, in `theta1_640_far` (author decision Dec 9: it is the step-4
hand-off hypothesis `HandOffFar`, see `FarHandOff.lean`). The premises `0 ≤ sS, kS, nS` and the U-fine strip
bound are not used (far bases never meet the strip).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

theorem dKF_cone : farFam.Lrel / coneFam.Lrel * (devC.d2 + coneFam.n3 * √(3.73e-4 : ℝ)) ≤ dKf := by
  have h1 := sqrt373
  rw [dKf_eq, show farFam.Lrel / coneFam.Lrel = 113 / 50 by norm_num [coneFam, farFam],
    show devC.d2 = 0.03956 from rfl, show coneFam.n3 = 0.004 by norm_num [coneFam]]
  nlinarith

theorem dKF_far : farFam.Lrel / farFam.Lrel * (devF.d2 + farFam.n3 * √(1.53e-4 : ℝ)) ≤ dKf := by
  have h1 := sqrt153
  have h0 := Real.sqrt_nonneg (1.53e-4 : ℝ)
  rw [dKf_eq, div_self (by norm_num [farFam]), show devF.d2 = 0.038095 from rfl,
    show farFam.n3 = 0.004 by norm_num [farFam]]
  nlinarith

section side

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t lam1 : ℝ}

/-- **A side member** centred at a parameter `θ'` of the base's `t₁` arc with `ξ = c λ₁`. -/
theorem mkSide (hγ : IsCDF I γ) (hwin : Icc t₁ t ⊆ I) (hlt : t₁ < t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4) {Θ : Set ℝ}
    (h5F : OHandOff farFam γ t₁ lam1 Θ) (hDF : MemberDev farFam γ t₁ lam1 Θ t devF)
    {C : Cyl} {θc : ℝ} (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X C)
    {um up : ℝ → ℝ} {ac bc : ℝ} (hJ : GraphArc γ C t₁ t um up) (hθJ : θc ∈ Icc (um t₁) (up t₁))
    (hA : HypA C.X ((t - t₁) / C.L ^ 4) farFam.K farFam.K (graphFn γ C t₁ um up))
    (hArcC : ArcAt γ C t₁ θc ac bc) (hODC : OData farFam γ C t₁ ac bc) (hmaC : um t₁ = ac) (hpbC : up t₁ = bc)
    (hetaC : ∀ σ ∈ Icc t₁ t, ∀ u ∈ Icc (um σ) (up σ), |C.eta (γ (σ, u))| ≤ 56.606 * lam1)
    {θ' c : ℝ} (hθ' : θ' ∈ Icc (um t₁) (up t₁)) (hxi : C.xi (γ (t₁, θ')) = c * lam1) (hmem : θ' ∈ Θ) :
    ∃ (M : Cyl) (umM upM : ℝ → ℝ) (am bm : ℝ),
      MemberHyp I γ t₁ t C M C um up umM upM farFam farFam ac bc am bm θ' 0.00093 devF.d1 devF.d2
        (1 - (0.08 : ℝ) ^ 2 / 2) 0.08 1.53e-4 dAc dKf ∧ M.L = 113 * lam1 ∧ C.xi M.z0 = c * lam1 ∧
      ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∫ y in (-1 : ℝ)..1,
        (dx M.X (graphFn γ M t₁ umM upM) 3 τ y - dx M.X (graphFn γ M t₁ umM upM) 3 0 y) ^ 2 ≤ devF.d3 ^ 2 := by
  have ht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, hlt.le⟩
  have ht1I : t₁ ∈ I := hwin ht1
  obtain ⟨M, hM⟩ := exists_memberCyl hγ ht1I θ' (farFam.Lrel * lam1) farFam.X
    (mul_pos (by norm_num [farFam]) hl) (by norm_num [farFam])
  obtain ⟨umM, upM, hJM, hθM, hAM, hdev⟩ := hDF θ' hmem M hM
  obtain ⟨am, bm, hArcM, hODM⟩ := h5F θ' hmem M hM
  obtain ⟨hmaM, hpbM⟩ := arcAt_unique (graphArc_slice hJM ht1) hArcM.1 hθM hArcM.2
  have hML : M.L = 113 * lam1 := by rw [hM.2.2.1]; norm_num [farFam]
  have hC0M := member_C0 (P := LemmaO.farP) (ρ := 6.134e-9) (d0 := 0.00093) hγ hwin hlt.le hArcM hODM hJM
    hθM hAM LemmaO.far_adm (by rw [hM.2.2.2]; norm_num [farFam, LemmaO.farP])
    (by norm_num [farFam, LemmaO.farP]) rfl (by norm_num [farFam, LemmaO.farP])
    (tratio_far hl htime hML) far_C0_dev (by norm_num)
  obtain ⟨hq0, hq⟩ := side_angle hγ hwin hlt hJ hA.slope hmaC hpbC hODC (by norm_num [farFam]) hθ' hM
  refine ⟨M, umM, upM, am, bm, mkSideHyp hγ hwin hlt hl hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC hM hJM hθM hAM
    hArcM hODM hmaM hpbM hθ' (by norm_num) (by norm_num) hq0 hq hdev hC0M, hML, ?_,
    fun τ hτ => (hdev τ hτ).2⟩
  have hz : M.z0 = γ (t₁, θ') := hM.1
  rw [hz]; exact hxi

/-- The parameter of the base's `t₁` arc at `ξ = c λ₁`, `|c| ≤ 226`. -/
theorem exists_xi {C : Cyl} {um up : ℝ → ℝ} (hJ : GraphArc γ C t₁ t um up) (hlt : t₁ < t)
    (hCL : C.L = 113 * lam1) (hCX : C.X = 2) (hl : 0 < lam1) {c : ℝ} (hc : |c| ≤ 226) :
    ∃ θ' ∈ Icc (um t₁) (up t₁), C.xi (γ (t₁, θ')) = c * lam1 := by
  have hcI : c * lam1 ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [hCX, hCL]; obtain ⟨h1, h2⟩ := abs_le.1 hc
    constructor <;> nlinarith
  exact MonoArc.exists_root hJ ⟨le_rfl, hlt.le⟩ hcI

end side

/-- **Unit Z5c: the far part of the restated covering/transfer is proved.** -/
theorem h6GeomFar_v2_holds : h6GeomFar_v2_statement := by
  intro S I γ θ₀ B τ' sS kS nS hγ hsym hwin hP h5 hend hfar hB4 hax _hsS _hkS _hnS _hU θc hθc C hC
  have hl := pd_lam1 hP
  obtain ⟨htm, -, -, htime⟩ := Glue.frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have htt : B.t1 ≤ (B.P τ').t := (htm τ' ⟨hP.le, le_rfl⟩).1
  have ht1 : B.t1 ∈ Icc B.t1 (B.P τ').t := ⟨le_rfl, htt⟩
  have ht1I : B.t1 ∈ I := hwin ht1
  have hDC := memberDev_cone' hγ hwin htt hl htime h5.1 hB4.1
  have hDF := memberDev_far' hγ hwin htt hl htime h5.2 hB4.2
  obtain ⟨um, up, hJ, hθJ, hA, hdevC⟩ := hDF _ hθc C hC
  refine ⟨um, up, hJ, hθJ, ?_⟩
  obtain ⟨ac, bc, hArcC, hODC⟩ := h5.2 _ hθc C hC
  obtain ⟨hmaC, hpbC⟩ := arcAt_unique (graphArc_slice hJ ht1) hArcC.1 hθJ hArcC.2
  have hCL : C.L = 113 * B.lam1 := by rw [hC.2.2.1]; norm_num [farFam]
  have hCX : C.X = 2 := by rw [hC.2.2.2]; norm_num [farFam]
  intro τ hτ
  rcases eq_or_lt_of_le htt with heq | hlt
  · -- `t = t₁`: the (H5) data of `C`
    have hτ0 : τ = 0 := by
      apply le_antisymm _ hτ.1
      have := hτ.2; rw [← heq, sub_self, zero_div] at this; exact this
    subst hτ0
    refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
    · rw [dx_zero hmaC hpbC]
      refine (hODC.slope x hx).trans ?_
      rw [show farFam.s0 = 0.08 by norm_num [farFam]]
      exact sCovF_ge
    · rw [dx_zero hmaC hpbC]
      refine (hODC.curv x hx).trans ?_
      rw [show farFam.m2 = 0.04 by norm_num [farFam]]
      exact kCovF_ge
    · simp only [dx_zero hmaC hpbC]
      refine hODC.l2.trans ?_
      rw [show farFam.n3 = 0.004 by norm_num [farFam]]
      exact pow_le_pow_left₀ (by norm_num) farK3_ge 2
  -- `t₁ < t`
  have hetaC := Glue.eta_far hγ hwin htt hl htime hC hArcC hODC hJ hθJ hA
  have hC0C := member_C0 (P := LemmaO.farP) (ρ := 6.134e-9) (d0 := 0.00093) hγ hwin htt hArcC hODC hJ
    hθJ hA LemmaO.far_adm (by rw [hCX]; norm_num [LemmaO.farP])
    (by norm_num [farFam, LemmaO.farP]) rfl (by norm_num [farFam, LemmaO.farP])
    (tratio_far hl htime hCL) far_C0_dev (by norm_num)
  have Ho := mkSideHyp hγ hwin hlt hl hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC hC hJ hθJ hA hArcC hODC hmaC hpbC
    hθJ (A := 0) le_rfl (by norm_num) (by rw [mul_conj_unit C.norm_e]; norm_num)
    (by rw [mul_conj_unit C.norm_e]; simp) hdevC hC0C
  have hdo := fun τ hτ => (hdevC τ hτ).2
  -- the full far family (with the mirror about `θend`)
  obtain ⟨h5F, -, hDFF⟩ := fullFam hγ hsym hend hwin htt h5.2 hB4.2 hDF
  have hR := refl_of_symAbout_end hγ hsym hend
  have hxc : C.xi (γ (B.t1, θc)) = 0 := by
    have hz : γ (B.t1, θc) = C.z0 := hC.1.symm
    rw [hz]; simp [Cyl.xi]
  have hq640 := theta1_640_far hP hfar
  have hθc' : θc ∈ uIcc (B.ϑ₁ 490) B.θend := hθc
  have hq640' : B.ϑ₁ 640 ∈ uIcc (B.ϑ₁ 490) B.θend := hq640
  have hside : ∀ {θ' c : ℝ}, θ' ∈ Icc (um B.t1) (up B.t1) → C.xi (γ (B.t1, θ')) = c * B.lam1 → |c| = 145 →
      (θ' ∈ uIcc (B.ϑ₁ 490) B.θend ∨ 2 * B.θend - θ' ∈ uIcc (B.ϑ₁ 490) B.θend ∨
        (B.ϑ₁ 490 ∈ uIcc θc θ' ∧ B.ϑ₁ 640 ∈ uIcc θc θ') ∨
        (2 * B.θend - B.ϑ₁ 490 ∈ uIcc θc θ' ∧ 2 * B.θend - B.ϑ₁ 640 ∈ uIcc θc θ')) →
      ∃ (M : Cyl) (umM upM : ℝ → ℝ) (am bm : ℝ),
        MemberHyp I γ B.t1 (B.P τ').t C M C um up umM upM farFam farFam ac bc am bm θ' 0.00093 devF.d1 devF.d2
          (1 - (0.08 : ℝ) ^ 2 / 2) 0.08 1.53e-4 dAc dKf ∧ M.L = 113 * B.lam1 ∧ C.xi M.z0 = c * B.lam1 ∧
        ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M.L ^ 4), ∫ y in (-1 : ℝ)..1,
          (dx M.X (graphFn γ M B.t1 umM upM) 3 τ y - dx M.X (graphFn γ M B.t1 umM upM) 3 0 y) ^ 2 ≤
            devF.d3 ^ 2 := by
    intro θ' c hθ' hxi hc hord
    have h145 : |C.xi (γ (B.t1, θ')) - C.xi (γ (B.t1, θc))| ≤ 145 * B.lam1 := by
      rw [hxi, hxc, sub_zero, abs_mul, abs_of_pos hl, hc]
    have hmem := side_mem hP hR hγ hwin hlt hJ hmaC hpbC hODC hθJ hθ' h145 hord
    exact mkSide hγ hwin hlt hl htime h5F hDFF hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC hθ' hxi hmem
  rcases regime_alt hθc' hq640' with hR2 | hR1
  · -- regime R2: own and two side members
    obtain ⟨θm, hθm, hxm⟩ := exists_xi hJ hlt hCL hCX hl (c := -145) (by norm_num)
    obtain ⟨θp, hθp, hxp⟩ := exists_xi hJ hlt hCL hCX hl (c := 145) (by norm_num)
    obtain ⟨Mm, umM, upM, am, bm, Hm, hLm, hcm, hdm⟩ := hside hθm hxm (by norm_num)
      (side_order_R2 hθc' hR2)
    obtain ⟨Mp, umP, upP, ap, bp, Hp, hLp, hcp, hdp⟩ := hside hθp hxp (by norm_num)
      (side_order_R2 hθc' hR2)
    have D : R2Data I γ B.t1 (B.P τ').t B.lam1 C Mm Mp um up umM upM umP upP ac bc am bm ap bp θc θm θp τ :=
      { hl := hl, hCL := hCL, hCX := hCX, Ho := Ho, hdo := hdo, Hm := Hm, hLm := hLm, hcm := hcm, hdm := hdm,
        Hp := Hp, hLp := hLp, hcp := hcp, hdp := hdp, hτ := hτ }
    exact ⟨D.pt, D.l2⟩
  -- regime R1: the base centre is a chart point `ϑ₁(y_F)`, `y_F ∈ [490, 640]`
  obtain ⟨yF, hyF, rfl⟩ := theta1_surj hP hR1
  have hyFI : yF ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hyF.1], by linarith [hyF.2]⟩
  obtain ⟨s, hs, haxs⟩ := axis_sign hγ ht1I hP
  obtain ⟨hqC0, hqC1⟩ := haxs yF hyFI hC
  have hqC : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AX640 * (C.e * conj ((s : ℂ) * S.rayDir)).re :=
    hqC1.trans (mul_le_mul_of_nonneg_right (hax.2.2.2.1 yF hyF) hqC0.le)
  have hLpos : ∀ F : OFamily, 0 < F.Lrel → 0 < F.Lrel * B.lam1 := fun F h => mul_pos h hl
  have h490I : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h640I : (640 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hs0 : farFam.s0 ≤ 0.08 := by norm_num [farFam]
  -- the chart points `ϑ₁ 490`, `ϑ₁ 640` lie on the `t₁` arc of `C`
  have hp490 := chart_mem_arc hP hs hyFI h490I (by norm_num [AX640]) hC hqC0 hqC hJ ht1 hθJ (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hyF.1])]; norm_num [AX640, farFam]; linarith [hyF.2])
  have hp640 := chart_mem_arc hP hs hyFI h640I (by norm_num [AX640]) hC hqC0 hqC hJ ht1 hθJ (by
    rw [abs_of_nonneg (by linarith [hyF.2])]; norm_num [AX640, farFam]; linarith [hyF.1])
  have hqh : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ 1 / 2 * (C.e * conj ((s : ℂ) * S.rayDir)).re :=
    hqC.trans (mul_le_mul_of_nonneg_right (by norm_num [AX640]) hqC0.le)
  have hY490 := Yh_chart hP h490I
  have hY640 := Yh_chart hP h640I
  have hmono := t1_xi_mono hJ htt
  -- the side member at `ξ = 145 s λ₁`
  obtain ⟨θs, hθs, hxs⟩ := exists_xi hJ hlt hCL hCX hl (c := s * 145) (by
    rcases hs with rfl | rfl <;> norm_num)
  have hdir : B.ϑ₁ 640 ≠ B.ϑ₁ 490 ∧ 0 < (θs - B.ϑ₁ yF) * (B.ϑ₁ 640 - B.ϑ₁ 490) := by
    rcases hs with h | h
    · have h1 := t1_order_ray hP (Or.inl h) hγ hwin hlt hJ hmaC hpbC hODC hs0 hqC0
        hqh hp640 hp490 (by rw [hY490, hY640, h]; norm_num)
      have h2 : B.ϑ₁ yF < θs := by
        by_contra hc; push Not at hc
        have := hmono.monotoneOn hθs hθJ hc
        rw [hxs, hxc, h] at this; nlinarith
      exact ⟨h1.ne', mul_pos (by linarith) (by linarith)⟩
    · have h1 := t1_order_ray hP (Or.inr h) hγ hwin hlt hJ hmaC hpbC hODC hs0 hqC0
        hqh hp490 hp640 (by rw [hY490, hY640, h]; norm_num)
      have h2 : θs < B.ϑ₁ yF := by
        by_contra hc; push Not at hc
        have := hmono.monotoneOn hθJ hθs hc
        rw [hxs, hxc, h] at this; nlinarith
      exact ⟨h1.ne, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  have hordS := side_order_R1 hθc' hq640' hdir.1 hdir.2
  obtain ⟨Ms, ums, ups, as, bs, Hs, hLs, hcs, hds⟩ := hside hθs hxs (by rcases hs with rfl | rfl <;> norm_num)
    (by rcases hordS with h | h | h; exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))])
  -- the chart members: cone 380, far 490, cone 300 (when `y_F ≤ 576`)
  have mkCone : ∀ ym y0 AM : ℝ, ym ∈ Icc (300 : ℝ) 380 → y0 ∈ Icc yG0 700 → 0 ≤ AM → AM < 4 →
      (∀ {L X : ℝ} {K : Cyl}, IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ ym) L X K →
        |(K.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AM * (K.e * conj ((s : ℂ) * S.rayDir)).re) →
      |y0 - yF| * (1 + AX640 / 2) < farFam.X * farFam.Lrel →
      |y0 - ym| * (1 + AM / 2) < coneFam.X * coneFam.Lrel → |y0 - ym| * (1 + AM / 2) ≤ 3 / 2 * coneFam.Lrel →
      ∃ (M : Cyl) (umM upM : ℝ → ℝ) (am bm : ℝ),
        MemberHyp I γ B.t1 (B.P τ').t C M (dCyl S B s hs) um up umM upM farFam coneFam ac bc am bm (B.ϑ₁ ym)
          0.00227 devC.d1 devC.d2 (1 - AM ^ 2 / 2) AM 3.73e-4 dAc dKf ∧ M.L = 50 * B.lam1 ∧
        ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M.L ^ 4), ∫ y in (-1 : ℝ)..1,
          (dx M.X (graphFn γ M B.t1 umM upM) 3 τ y - dx M.X (graphFn γ M B.t1 umM upM) 3 0 y) ^ 2 ≤
            devC.d3 ^ 2 := by
    intro ym y0 AM hym hy0 hAM0 hAM4 hqM hu0C hu0M hu0xi
    have hymI : ym ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hym.1], by linarith [hym.2]⟩
    have hc : B.ϑ₁ ym ∈ coneCentres B.ϑ₁ := ⟨ym, by simpa [coneR0, coneR1] using hym, rfl⟩
    obtain ⟨M, hM⟩ := exists_memberCyl hγ ht1I (B.ϑ₁ ym) (coneFam.Lrel * B.lam1) coneFam.X
      (hLpos _ (by norm_num [coneFam])) (by norm_num [coneFam])
    obtain ⟨umM, upM, hJM, hθM, hAM, hdev⟩ := hDC _ hc M hM
    obtain ⟨am, bm, hArcM, hODM⟩ := h5.1 _ hc M hM
    obtain ⟨hmaM, hpbM⟩ := arcAt_unique (graphArc_slice hJM ht1) hArcM.1 hθM hArcM.2
    have hL : M.L = 50 * B.lam1 := by rw [hM.2.2.1]; norm_num [coneFam]
    have hC0 := member_C0 (P := LemmaO.coneP) (ρ := 1.6001e-7) (d0 := 0.00227) hγ hwin htt hArcM hODM hJM
      hθM hAM LemmaO.cone_adm (by rw [hM.2.2.2]; norm_num [coneFam, LemmaO.coneP])
      (by norm_num [coneFam, LemmaO.coneP]) rfl (by norm_num [coneFam, LemmaO.coneP])
      (tratio_cone hl htime hL) cone_C0_dev (by norm_num)
    have hqM0 := (haxs ym hymI hM).1
    refine ⟨M, umM, upM, am, bm, mkMemberHypF hP hγ hwin hlt hs hyFI hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC
      (AC := AX640) (by norm_num [AX640]) (by norm_num [AX640]) hqC0 hqC hymI hM hJM hθM hAM hArcM hODM
      hmaM hpbM hAM0 hAM4 hqM0 (hqM hM) hdev hC0 hy0 hu0C hu0M hu0xi (by norm_num [coneFam])
      (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
      (Δ := 3.73e-4) (dA := dAc) (dK := dKf) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dAc_eq]; norm_num [devC, coneFam]) (by rw [dAc_eq]; norm_num) dKF_cone, hL,
      fun τ hτ => (hdev τ hτ).2⟩
  obtain ⟨M38, um38, up38, a38, b38, H38, hL38, hd38⟩ := mkCone 380 440 AXcone ⟨by norm_num, le_rfl⟩
    ⟨by norm_num [yG0], by norm_num⟩ (by norm_num [AXcone]) (by norm_num [AXcone])
    (fun hK => (haxs 380 ⟨by norm_num [yG0], by norm_num⟩ hK).2.trans
      (mul_le_mul_of_nonneg_right (hax.2.1 380 ⟨by norm_num, le_rfl⟩)
        (haxs 380 ⟨by norm_num [yG0], by norm_num⟩ hK).1.le))
    (by rw [abs_of_nonpos (by linarith [hyF.1])]; norm_num [AX640, farFam]; linarith [hyF.2])
    (by norm_num [AXcone, coneFam]) (by norm_num [AXcone, coneFam])
  have H3 : yF ≤ 576 → ∃ (M3 : Cyl) (um3 up3 : ℝ → ℝ) (a3 b3 : ℝ),
      MemberHyp I γ B.t1 (B.P τ').t C M3 (dCyl S B s hs) um up um3 up3 farFam coneFam ac bc a3 b3 (B.ϑ₁ 300)
        0.00227 devC.d1 devC.d2 (1 - AX300 ^ 2 / 2) AX300 3.73e-4 dAc dKf ∧ M3.L = 50 * B.lam1 ∧
      ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M3.L ^ 4), ∫ y in (-1 : ℝ)..1,
        (dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 τ y - dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 0 y) ^ 2 ≤
          devC.d3 ^ 2 := fun hy =>
    mkCone 300 370 AX300 ⟨le_rfl, by norm_num⟩ ⟨by norm_num [yG0], by norm_num⟩ (by norm_num [AX300])
      (by norm_num [AX300])
      (fun hK => (haxs 300 ⟨by norm_num [yG0], by norm_num⟩ hK).2.trans
        (mul_le_mul_of_nonneg_right (hax.1 300 ⟨by norm_num, le_rfl⟩)
          (haxs 300 ⟨by norm_num [yG0], by norm_num⟩ hK).1.le))
      (by rw [abs_of_nonpos (by linarith [hyF.1])]; norm_num [AX640, farFam]; linarith)
      (by norm_num [AX300, coneFam]) (by norm_num [AX300, coneFam])
  -- far member 490
  have hc49 : B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend := by unfold farCentres farR0; exact left_mem_uIcc
  obtain ⟨M49, hM49⟩ := exists_memberCyl hγ ht1I (B.ϑ₁ 490) (farFam.Lrel * B.lam1) farFam.X
    (hLpos _ (by norm_num [farFam])) (by norm_num [farFam])
  obtain ⟨um49, up49, hJ49, hθ49, hA49, hdev49⟩ := hDF _ hc49 M49 hM49
  obtain ⟨a49, b49, hArc49, hOD49⟩ := h5.2 _ hc49 M49 hM49
  obtain ⟨hma49, hpb49⟩ := arcAt_unique (graphArc_slice hJ49 ht1) hArc49.1 hθ49 hArc49.2
  have hL49 : M49.L = 113 * B.lam1 := by rw [hM49.2.2.1]; norm_num [farFam]
  have hC049 := member_C0 (P := LemmaO.farP) (ρ := 6.134e-9) (d0 := 0.00093) hγ hwin htt hArc49 hOD49 hJ49
    hθ49 hA49 LemmaO.far_adm (by rw [hM49.2.2.2]; norm_num [farFam, LemmaO.farP])
    (by norm_num [farFam, LemmaO.farP]) rfl (by norm_num [farFam, LemmaO.farP])
    (tratio_far hl htime hL49) far_C0_dev (by norm_num)
  obtain ⟨hq490, hq491⟩ := haxs 490 h490I hM49
  have hq49 := hq491.trans (mul_le_mul_of_nonneg_right (hax.2.2.1 490 ⟨by norm_num, le_rfl⟩) hq490.le)
  have H49 := mkMemberHypF hP hγ hwin hlt hs hyFI hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC
    (AC := AX640) (by norm_num [AX640]) (by norm_num [AX640]) hqC0 hqC h490I hM49 hJ49 hθ49 hA49 hArc49
    hOD49 hma49 hpb49 (AM := AX490) (by norm_num [AX490]) (by norm_num [AX490]) hq490 hq49 hdev49 hC049
    (y0 := yF) hyFI (by rw [sub_self, abs_zero]; norm_num [farFam])
    (by rw [abs_of_nonneg (by linarith [hyF.1])]; norm_num [AX490, farFam]; linarith [hyF.2])
    (by rw [abs_of_nonneg (by linarith [hyF.1])]; norm_num [AX490, farFam]; linarith [hyF.2])
    (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam])
    (by norm_num [farFam]) (Δ := 1.53e-4) (dA := dAc) (dK := dKf) (by norm_num) (by norm_num) (by norm_num)
    (by rw [dAc_eq]; norm_num [devF, farFam]) (by rw [dAc_eq]; norm_num) dKF_far
  have T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49 ac bc as bs a38 b38
      a49 b49 θs τ :=
    { hP := hP, hyF := hyF, hC := hC, hetaC := hetaC, hqC0 := hqC0, hqC := hqC, Ho := Ho, hdo := hdo,
      Hs := Hs, hLs := hLs, hcs := hcs, hds := hds, H38 := H38, hL38 := hL38, hd38 := hd38, H49 := H49,
      hL49 := hL49, hd49 := fun τ hτ => (hdev49 τ hτ).2, H3 := H3, hτ := hτ }
  exact ⟨T.pt, T.l2⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.Cone.h6GeomFar_v2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6GeomFar_v2_holds

/-- The far part with the far-order premise in its named hand-off form `HandOffFar`. -/
theorem h6GeomFar_v2_handOff : ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData)
    (τ' sS kS nS : ℝ),
    IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P τ').t) ⊆ I → PathData S γ θ₀ B τ' →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
    HandOffFar B.ϑ₁ B.θend → MemB4 γ B τ' → AxisAngles (B.f B.τ₁) →
    0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
    UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) sS kS nS →
    OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t)
        (farSlope2 devC devF) (farK2_2 devC devF) (farK3_2 devC devF) :=
  fun S I γ θ₀ B τ' sS kS nS h1 h2 h3 h4 h5 h6 hF => h6GeomFar_v2_holds S I γ θ₀ B τ' sS kS nS h1 h2 h3 h4 h5 h6
    hF.mem

/-- info: 'CWFlow.Hairclip.Zone3V2.Cone.h6GeomFar_v2_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6GeomFar_v2_handOff

end CWFlow.Hairclip.Zone3V2.Cone
