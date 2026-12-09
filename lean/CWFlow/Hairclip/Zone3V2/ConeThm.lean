import CWFlow.Hairclip.Zone3V2.ConeFinal

/-!
# Zone III v2, unit Z5a: the theorem `h6GeomCone_v2_holds : h6GeomCone_v2_statement`

Unit Z5AP. Setup from the premises (`PathData` (time window, `λ₁`, (F2) time bound, ray chart at `τ₁`),
(H5), B4, `AxisAngles`), the three members 300, 380 and far 490 (`mkMemberHyp`), then `cone_pt` and `cone_l2`
at every cylinder time; at `t = t₁` the (H5) data of the base itself.
The premises `U1.SymAbout` and `θend = θ₀ ± π` of the statement are not used by the cone regime.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

theorem sqrt373 : √(3.73e-4 : ℝ) ≤ 0.02 := sqrt_le_q (by norm_num) (by norm_num)
theorem sqrt153 : √(1.53e-4 : ℝ) ≤ 0.0124 := sqrt_le_q (by norm_num) (by norm_num)

theorem dAc_eq : dAc = 0.007497 := by
  unfold dAc dAng
  rw [max_eq_left (by norm_num [devC, devF] : devF.d1 ≤ devC.d1)]
  norm_num [devC]

theorem dKc_eq : dKc = 0.03964 := by
  unfold dKc dCurv
  rw [max_eq_left (by norm_num [devC, devF, coneFam, farFam] :
    coneFam.Lrel / farFam.Lrel * devF.d2 ≤ devC.d2)]
  norm_num [devC]

theorem dK_cone : coneFam.Lrel / coneFam.Lrel * (devC.d2 + coneFam.n3 * √(3.73e-4 : ℝ)) ≤ dKc := by
  have h1 := sqrt373
  rw [dKc_eq, show coneFam.Lrel / coneFam.Lrel = 1 by norm_num [coneFam],
    show devC.d2 = 0.03956 from rfl, show coneFam.n3 = 0.004 by norm_num [coneFam]]
  linarith

theorem dK_far : coneFam.Lrel / farFam.Lrel * (devF.d2 + farFam.n3 * √(1.53e-4 : ℝ)) ≤ dKc := by
  have h1 := sqrt153
  have h0 := Real.sqrt_nonneg (1.53e-4 : ℝ)
  rw [dKc_eq, show coneFam.Lrel / farFam.Lrel = 50 / 113 by norm_num [coneFam, farFam],
    show devF.d2 = 0.038095 from rfl, show farFam.n3 = 0.004 by norm_num [farFam]]
  nlinarith

theorem h6GeomCone_v2_holds : h6GeomCone_v2_statement := by
  intro S I γ θ₀ B τ' sS kS nS hγ _hsym hwin hP h5 _hend hB4 hax _hsS _hkS _hnS hU θc hθc C hC
  have hl := pd_lam1 hP
  obtain ⟨htm, -, -, htime⟩ := Glue.frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have htt : B.t1 ≤ (B.P τ').t := (htm τ' ⟨hP.le, le_rfl⟩).1
  have ht1 : B.t1 ∈ Icc B.t1 (B.P τ').t := ⟨le_rfl, htt⟩
  have ht1I : B.t1 ∈ I := hwin ht1
  obtain ⟨s, hs, haxs⟩ := axis_sign hγ ht1I hP
  have hDC := memberDev_cone' hγ hwin htt hl htime h5.1 hB4.1
  have hDF := memberDev_far' hγ hwin htt hl htime h5.2 hB4.2
  obtain ⟨yc, hyc, rfl⟩ := hθc
  have hyc' : yc ∈ Icc (300 : ℝ) 380 := by simpa [coneR0, coneR1] using hyc
  have hycI : yc ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hyc'.1], by linarith [hyc'.2]⟩
  have hcentC : B.ϑ₁ yc ∈ coneCentres B.ϑ₁ := ⟨yc, hyc, rfl⟩
  obtain ⟨um, up, hJ, hθJ, hA, -⟩ := hDC _ hcentC C hC
  refine ⟨um, up, hJ, hθJ, ?_⟩
  obtain ⟨ac, bc, hArcC, hODC⟩ := h5.1 _ hcentC C hC
  obtain ⟨hmaC, hpbC⟩ := arcAt_unique (graphArc_slice hJ ht1) hArcC.1 hθJ hArcC.2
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
      rw [s0_c]
      unfold coneSlope2 coneSlopeDrift
      exact sCov_ge.trans (le_max_left _ _)
    · rw [dx_zero hmaC hpbC]
      refine (hODC.curv x hx).trans ?_
      have hm2 : coneFam.m2 = 0.03 := by norm_num [coneFam]
      rw [hm2]
      unfold coneK2_2 coneK2Drift
      exact kCov_ge.trans (le_max_left _ _)
    · simp only [dx_zero hmaC hpbC]
      refine hODC.l2.trans ?_
      have hn3 : coneFam.n3 = 0.004 := by norm_num [coneFam]
      rw [hn3]
      exact pow_le_pow_left₀ (by norm_num) (K3_ge nS) 2
  -- `t₁ < t`
  have hetaC := Glue.eta_cone hγ hwin htt hl htime hC hArcC hODC hJ hθJ hA
  obtain ⟨hqC0, hqC1⟩ := haxs yc hycI hC
  have hqC : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AXcone * (C.e * conj ((s : ℂ) * S.rayDir)).re :=
    hqC1.trans (mul_le_mul_of_nonneg_right (hax.2.1 yc hyc') hqC0.le)
  have hLpos : ∀ F : OFamily, 0 < F.Lrel → 0 < F.Lrel * B.lam1 := fun F h => mul_pos h hl
  -- member 300
  have h300I : (300 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hc3 : B.ϑ₁ 300 ∈ coneCentres B.ϑ₁ := ⟨300, by norm_num [coneR0, coneR1], rfl⟩
  obtain ⟨M3, hM3⟩ := exists_memberCyl hγ ht1I (B.ϑ₁ 300) (coneFam.Lrel * B.lam1) coneFam.X
    (hLpos _ (by norm_num [coneFam])) (by norm_num [coneFam])
  obtain ⟨um3, up3, hJ3, hθ3, hA3, hdev3⟩ := hDC _ hc3 M3 hM3
  obtain ⟨a3, b3, hArc3, hOD3⟩ := h5.1 _ hc3 M3 hM3
  obtain ⟨hma3, hpb3⟩ := arcAt_unique (graphArc_slice hJ3 ht1) hArc3.1 hθ3 hArc3.2
  have hL3 : M3.L = 50 * B.lam1 := by rw [hM3.2.2.1]; norm_num [coneFam]
  have hC03 := member_C0 (P := LemmaO.coneP) (ρ := 1.6001e-7) (d0 := 0.00227) hγ hwin htt hArc3 hOD3 hJ3
    hθ3 hA3 LemmaO.cone_adm (by rw [hM3.2.2.2]; norm_num [coneFam, LemmaO.coneP])
    (by norm_num [coneFam, LemmaO.coneP]) rfl (by norm_num [coneFam, LemmaO.coneP])
    (tratio_cone hl htime hL3) cone_C0_dev (by norm_num)
  obtain ⟨hq30, hq31⟩ := haxs 300 h300I hM3
  have hq3 := hq31.trans (mul_le_mul_of_nonneg_right (hax.1 300 ⟨by norm_num, le_rfl⟩) hq30.le)
  have H3 := mkMemberHyp hP hγ hwin hlt hs hycI hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC
    (AC := AXcone) (by norm_num [AXcone]) (by norm_num [AXcone]) hqC0 hqC h300I hM3 hJ3 hθ3 hA3 hArc3 hOD3
    hma3 hpb3 (AM := AX300) (by norm_num [AX300]) (by norm_num [AX300]) hq30 hq3 hdev3 hC03 (y0 := 300) h300I
    (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hyc'.1])]; norm_num [AXcone, coneFam]; linarith [hyc'.2])
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (Δ := 3.73e-4) (dA := dAc)
    (dK := dKc) (by norm_num) (by norm_num) (by norm_num) (by rw [dAc_eq]; norm_num [devC, coneFam])
    (by rw [dAc_eq]; norm_num) dK_cone
  -- member 380
  have h380I : (380 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hc38 : B.ϑ₁ 380 ∈ coneCentres B.ϑ₁ := ⟨380, by norm_num [coneR0, coneR1], rfl⟩
  obtain ⟨M38, hM38⟩ := exists_memberCyl hγ ht1I (B.ϑ₁ 380) (coneFam.Lrel * B.lam1) coneFam.X
    (hLpos _ (by norm_num [coneFam])) (by norm_num [coneFam])
  obtain ⟨um38, up38, hJ38, hθ38, hA38, hdev38⟩ := hDC _ hc38 M38 hM38
  obtain ⟨a38, b38, hArc38, hOD38⟩ := h5.1 _ hc38 M38 hM38
  obtain ⟨hma38, hpb38⟩ := arcAt_unique (graphArc_slice hJ38 ht1) hArc38.1 hθ38 hArc38.2
  have hL38 : M38.L = 50 * B.lam1 := by rw [hM38.2.2.1]; norm_num [coneFam]
  have hC038 := member_C0 (P := LemmaO.coneP) (ρ := 1.6001e-7) (d0 := 0.00227) hγ hwin htt hArc38 hOD38 hJ38
    hθ38 hA38 LemmaO.cone_adm (by rw [hM38.2.2.2]; norm_num [coneFam, LemmaO.coneP])
    (by norm_num [coneFam, LemmaO.coneP]) rfl (by norm_num [coneFam, LemmaO.coneP])
    (tratio_cone hl htime hL38) cone_C0_dev (by norm_num)
  obtain ⟨hq380, hq381⟩ := haxs 380 h380I hM38
  have hq38 := hq381.trans (mul_le_mul_of_nonneg_right (hax.2.1 380 ⟨by norm_num, le_rfl⟩) hq380.le)
  have H38 := mkMemberHyp hP hγ hwin hlt hs hycI hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC
    (AC := AXcone) (by norm_num [AXcone]) (by norm_num [AXcone]) hqC0 hqC h380I hM38 hJ38 hθ38 hA38 hArc38
    hOD38 hma38 hpb38 (AM := AXcone) (by norm_num [AXcone]) (by norm_num [AXcone]) hq380 hq38 hdev38 hC038
    (y0 := 380) h380I
    (by rw [abs_of_nonneg (by linarith [hyc'.2])]; norm_num [AXcone, coneFam]; linarith [hyc'.1])
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (Δ := 3.73e-4) (dA := dAc)
    (dK := dKc) (by norm_num) (by norm_num) (by norm_num) (by rw [dAc_eq]; norm_num [devC, coneFam])
    (by rw [dAc_eq]; norm_num) dK_cone
  -- far member 490
  have h490I : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h420I : (420 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hc49 : B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend := by
    unfold farCentres farR0; exact left_mem_uIcc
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
  have H49 := mkMemberHyp hP hγ hwin hlt hs hycI hC hJ hθJ hA hArcC hODC hmaC hpbC hetaC
    (AC := AXcone) (by norm_num [AXcone]) (by norm_num [AXcone]) hqC0 hqC h490I hM49 hJ49 hθ49 hA49 hArc49
    hOD49 hma49 hpb49 (AM := AX490) (by norm_num [AX490]) (by norm_num [AX490]) hq490 hq49 hdev49 hC049
    (y0 := 420) h420I
    (by rw [abs_of_nonneg (by linarith [hyc'.2])]; norm_num [AXcone, coneFam]; linarith [hyc'.1])
    (by norm_num [farFam, AX490]) (by norm_num [farFam, AX490]) (by norm_num [farFam]) (by norm_num [farFam])
    (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam]) (Δ := 1.53e-4) (dA := dAc)
    (dK := dKc) (by norm_num) (by norm_num) (by norm_num) (by rw [dAc_eq]; norm_num [devF, farFam])
    (by rw [dAc_eq]; norm_num) dK_far
  -- one cylinder time
  have T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49 ac bc a3 b3 a38 b38
      a49 b49 τ :=
    { hP := hP, hlt := hlt, hyc := hyc', hC := hC, hJ := hJ, hetaC := hetaC, hqC0 := hqC0, hqC := hqC,
      H3 := H3, hL3 := hL3, hd3 := fun τ hτ => (hdev3 τ hτ).2, H38 := H38, hL38 := hL38,
      hd38 := fun τ hτ => (hdev38 τ hτ).2, H49 := H49, hL49 := hL49, hd49 := fun τ hτ => (hdev49 τ hτ).2,
      hτ := hτ }
  obtain ⟨hUp, hUi⟩ := hU _ hcentC C hC um up hJ hθJ τ hτ
  exact ⟨cone_pt T hUp, cone_l2 T hUi⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.Cone.h6GeomCone_v2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6GeomCone_v2_holds

end CWFlow.Hairclip.Zone3V2.Cone
