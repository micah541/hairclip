import CWFlow.Hairclip.Zone3V2.FarGeom

/-!
# Zone III v2, unit Z5c (far regime), part 2: member hypotheses for a far base

Unit Z5CP. `mkMemberHypF`: the copy of `ConeMk.mkMemberHyp` for a **far** base `C` (family `farFam`, height
`56.606 λ₁` from `Glue.eta_far`; gap `(56.606 + 0.08·2·113)·0.16 < X_m L_m − 1.5 L_m`), members through a common
`t₁` chart point, auxiliary axis `dCyl`. `side_angle`, `mkSideHyp`: members on the base's own `t₁` arc (the own
member and the side members at `ξ_F = ±145 λ₁`), auxiliary axis `E = C`, common point = the member centre.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem mkMemberHypF (hP : PathData S γ θ₀ B τ') (hγ : IsCDF I γ) (hwin : Icc B.t1 (B.P τ').t ⊆ I)
    (hlt : B.t1 < (B.P τ').t) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {C : Cyl} {yc : ℝ} (hyc : yc ∈ Icc yG0 700)
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (farFam.Lrel * B.lam1) farFam.X C)
    {umC upC : ℝ → ℝ} {ac bc : ℝ} (hJC : GraphArc γ C B.t1 (B.P τ').t umC upC)
    (hθC : B.ϑ₁ yc ∈ Icc (umC B.t1) (upC B.t1))
    (hAC : HypA C.X (((B.P τ').t - B.t1) / C.L ^ 4) farFam.K farFam.K (graphFn γ C B.t1 umC upC))
    (hArcC : ArcAt γ C B.t1 (B.ϑ₁ yc) ac bc) (hODC : OData farFam γ C B.t1 ac bc)
    (hmaC : umC B.t1 = ac) (hpbC : upC B.t1 = bc)
    (hetaC : ∀ σ ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (umC σ) (upC σ), |C.eta (γ (σ, u))| ≤ 56.606 * B.lam1)
    {AC : ℝ} (hAC0 : 0 ≤ AC) (hAC4 : AC < 4) (hqC0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hqC : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AC * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    {Fm : OFamily} {M : Cyl} {ym : ℝ} (hym : ym ∈ Icc yG0 700)
    (hM : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ ym) (Fm.Lrel * B.lam1) Fm.X M)
    {umM upM : ℝ → ℝ} {am bm : ℝ} (hJM : GraphArc γ M B.t1 (B.P τ').t umM upM)
    (hθM : B.ϑ₁ ym ∈ Icc (umM B.t1) (upM B.t1))
    (hAM : HypA M.X (((B.P τ').t - B.t1) / M.L ^ 4) Fm.K Fm.K (graphFn γ M B.t1 umM upM))
    (hArcM : ArcAt γ M B.t1 (B.ϑ₁ ym) am bm) (hODM : OData Fm γ M B.t1 am bm)
    (hmaM : umM B.t1 = am) (hpbM : upM B.t1 = bm)
    {AM : ℝ} (hAM0 : 0 ≤ AM) (hAM4 : AM < 4) (hqM0 : 0 < (M.e * conj ((s : ℂ) * S.rayDir)).re)
    (hqM : |(M.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AM * (M.e * conj ((s : ℂ) * S.rayDir)).re)
    {d : Dev} (hdev : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M.L ^ 4),
      (∀ x ∈ Icc (-1 : ℝ) 1,
        |dx M.X (graphFn γ M B.t1 umM upM) 1 τ x - dx M.X (graphFn γ M B.t1 umM upM) 1 0 x| ≤ d.d1 ∧
        |dx M.X (graphFn γ M B.t1 umM upM) 2 τ x - dx M.X (graphFn γ M B.t1 umM upM) 2 0 x| ≤ d.d2) ∧
      ∫ x in (-1 : ℝ)..1,
        (dx M.X (graphFn γ M B.t1 umM upM) 3 τ x - dx M.X (graphFn γ M B.t1 umM upM) 3 0 x) ^ 2 ≤ d.d3 ^ 2)
    {d0 : ℝ} (hC0 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ M B.t1 umM upM (τ, y) - graphFn γ M B.t1 umM upM (0, y)| ≤ d0)
    {y0 : ℝ} (hy0 : y0 ∈ Icc yG0 700) (hu0C : |y0 - yc| * (1 + AC / 2) < farFam.X * farFam.Lrel)
    (hu0M : |y0 - ym| * (1 + AM / 2) < Fm.X * Fm.Lrel) (hu0xi : |y0 - ym| * (1 + AM / 2) ≤ 3 / 2 * Fm.Lrel)
    (hgap : (56.606 + 0.08 * 2 * 113) * 0.16 < Fm.X * Fm.Lrel - 3 / 2 * Fm.Lrel)
    (hs0M : Fm.s0 ≤ 0.08) (hX2 : 2 ≤ Fm.X) (hn3 : 0 ≤ Fm.n3) (hLr : 0 < Fm.Lrel)
    {Δ dA dK : ℝ} (hΔ : d0 * 0.16 / 0.9742 ≤ Δ) (hd0 : 0 ≤ d0) (hΔ1 : Δ ≤ 1 / 2)
    (hdA : d.d1 + Fm.m2 * Δ ≤ dA) (hdA1 : dA ≤ 1 / 10)
    (hdK : farFam.Lrel / Fm.Lrel * (d.d2 + Fm.n3 * √Δ) ≤ dK) :
    MemberHyp I γ B.t1 (B.P τ').t C M (dCyl S B s hs) umC upC umM upM farFam Fm ac bc am bm (B.ϑ₁ ym) d0
      d.d1 d.d2 (1 - AM ^ 2 / 2) AM Δ dA dK := by
  have hl := pd_lam1 hP
  have htt := hlt.le
  have ht1 : B.t1 ∈ Icc B.t1 (B.P τ').t := ⟨le_rfl, htt⟩
  have hCX : C.X = farFam.X := hC.2.2.2
  have hCL : C.L = farFam.Lrel * B.lam1 := hC.2.2.1
  have hMX : M.X = Fm.X := hM.2.2.2
  have hML : M.L = Fm.Lrel * B.lam1 := hM.2.2.1
  -- the common point `ϑ₁(y₀)`
  have hu0c := chart_mem_arc hP hs hyc hy0 hAC0 hC hqC0 hqC hJC ht1 hθC hu0C
  have hu0m := chart_mem_arc hP hs hym hy0 hAM0 hM hqM0 hqM hJM ht1 hθM hu0M
  have hmxi : |M.xi (γ (B.t1, B.ϑ₁ y0))| ≤ 3 / 2 * M.L := by
    have := chart_xi_bound hP hs hym hy0 hAM0 hM hqM0 hqM
    rw [hML]
    calc _ ≤ B.lam1 * (|y0 - ym| * (1 + AM / 2)) := this
      _ ≤ B.lam1 * (3 / 2 * Fm.Lrel) := mul_le_mul_of_nonneg_left hu0xi hl.le
      _ = _ := by ring
  have hgap' : (56.606 * B.lam1 + (0.08 * C.X) * C.L) * 0.16 < M.X * M.L - 3 / 2 * M.L := by
    rw [hCX, hCL, hMX, hML]
    have e1 : (56.606 * B.lam1 + (0.08 * farFam.X) * (farFam.Lrel * B.lam1)) * 0.16 =
        ((56.606 + 0.08 * 2 * 113) * 0.16) * B.lam1 := by norm_num [farFam]; ring
    have e2 : Fm.X * (Fm.Lrel * B.lam1) - 3 / 2 * (Fm.Lrel * B.lam1) =
        (Fm.X * Fm.Lrel - 3 / 2 * Fm.Lrel) * B.lam1 := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hgap hl
  obtain ⟨hcos, hsin, -, hmeet, -⟩ := meet_of_overlap_H (Fc := farFam) (Fm := Fm) (by norm_num [farFam])
    hs0M hγ hwin htt hC hArcC hODC hArcM hODM hJC hθC hJM hθM hAC hu0c hu0m hmxi hetaC hgap'
  have hEe : (dCyl S B s hs).e = (s : ℂ) * S.rayDir := rfl
  have hqMn : ‖M.e * conj ((s : ℂ) * S.rayDir)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, M.norm_e, norm_sD hs, one_mul]
  obtain ⟨hcM, -, haM⟩ := unit_bounds hqMn hAM0 hqM0 hqM
  refine
    { hγ := hγ, hsub := hwin, hlt := hlt, hJC := hJC, hJM := hJM, hslC := hAC.slope, hslM := hAM.slope,
      hmaC := hmaC, hpbC := hpbC, hDC := hODC, hmaM := hmaM, hpbM := hpbM, hDM := hODM, hcz := hM.1,
      hArcM := hArcM, hθM := hθM, hs0C := by norm_num [farFam], hs0M := hs0M, hX2 := by rw [hMX]; exact hX2,
      hn3 := hn3, hC0 := hC0, hd1 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).1,
      hd2 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).2, hcos := hcos, hsin := hsin, hmeet := hmeet,
      hangC := ?_, hangM := ?_, hcM := by rw [hEe]; exact hcM, haM := by rw [hEe]; exact haM, hΔ := hΔ,
      hd0 := hd0, hΔ1 := hΔ1, hdA := hdA, hdA1 := hdA1, hdK := ?_ }
  · rw [hEe]
    exact lt_of_le_of_lt hqC (mul_lt_mul_of_pos_right hAC4 hqC0)
  · rw [hEe]
    exact lt_of_le_of_lt hqM (mul_lt_mul_of_pos_right hAM4 hqM0)
  · rw [hCL, hML, mul_div_mul_right _ _ hl.ne']; exact hdK


/-- `dK` for a far base: `max(d₂^f, (113/50) d₂^c) + (113/50)·8·10⁻⁵` (as in `kCovFDrift`). -/
def dKf : ℝ := max devF.d2 (farFam.Lrel / coneFam.Lrel * devC.d2) + farFam.Lrel / coneFam.Lrel * dCurv

theorem dKf_eq : dKf = 0.0895864 := by
  unfold dKf dCurv
  rw [max_eq_right (by norm_num [devC, devF, coneFam, farFam] :
    devF.d2 ≤ farFam.Lrel / coneFam.Lrel * devC.d2)]
  norm_num [devC, coneFam, farFam]

section side

variable {t₁ t : ℝ}

/-- **The axis of a member centred on the base's `t₁` arc** makes slope `≤ 0.08` with the base axis. -/
theorem side_angle (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t) {C M : Cyl} {um up : ℝ → ℝ}
    {F : OFamily} {a b θm L X : ℝ} (hJ : GraphArc γ C t₁ t um up)
    (hsl : ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ um up) 1 τ x| ≤ 1 / 4)
    (hma : um t₁ = a) (hpb : up t₁ = b) (hD : OData F γ C t₁ a b) (hs0 : F.s0 ≤ 0.08)
    (hθ : θm ∈ Icc (um t₁) (up t₁)) (hM : IsMemberCyl (fun θ => γ (t₁, θ)) θm L X M) :
    0 < (M.e * conj C.e).re ∧ |(M.e * conj C.e).im| ≤ 0.08 * (M.e * conj C.e).re := by
  have ht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, hlt.le⟩
  set d : ℂ := pθ γ (t₁, θm) with hd
  have hMe : M.e = d / (‖d‖ : ℂ) := hM.2.1
  have hdne : d ≠ 0 := hγ.reg t₁ (hsub ht1) θm
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hdne
  set w := d * conj C.e with hw
  have hpos : 0 < w.re := by
    have hang : |(C.e * conj C.e).im| < 4 * (C.e * conj C.e).re := by
      rw [mul_conj_unit C.norm_e]; norm_num
    have := posE_on_arc hγ hsub hlt hJ hsl hang ht1 θm hθ
    rwa [Gauge.pθ_xiOf hγ (hsub ht1)] at this
  have hs := slope_tq hγ hsub hlt hJ ht1 hθ
  obtain ⟨-, -, hx, -, -⟩ := pt_on_arc hJ ht1 hθ
  rw [sub_self, zero_div] at hs
  have hb : |tq w| ≤ 0.08 := by
    rw [← hs, dx_zero hma hpb]; exact (hD.slope _ hx).trans hs0
  unfold tq at hb
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hb
  have he : M.e * conj C.e = w / (‖d‖ : ℂ) := by rw [hMe, hw]; ring
  rw [he, Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_of_pos hdn]
  refine ⟨div_pos hpos hdn, ?_⟩
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hb hdn.le

/-- **Member hypotheses for a member centred on the base's `t₁` arc** (own member, side members), auxiliary
axis `E = C`, far base and far member. -/
theorem mkSideHyp (hγ : IsCDF I γ) (hwin : Icc t₁ t ⊆ I) (hlt : t₁ < t) {lam1 : ℝ} (hl : 0 < lam1)
    {C : Cyl} {θc : ℝ} (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X C)
    {umC upC : ℝ → ℝ} {ac bc : ℝ} (hJC : GraphArc γ C t₁ t umC upC) (hθC : θc ∈ Icc (umC t₁) (upC t₁))
    (hAC : HypA C.X ((t - t₁) / C.L ^ 4) farFam.K farFam.K (graphFn γ C t₁ umC upC))
    (hArcC : ArcAt γ C t₁ θc ac bc) (hODC : OData farFam γ C t₁ ac bc)
    (hmaC : umC t₁ = ac) (hpbC : upC t₁ = bc)
    (hetaC : ∀ σ ∈ Icc t₁ t, ∀ u ∈ Icc (umC σ) (upC σ), |C.eta (γ (σ, u))| ≤ 56.606 * lam1)
    {M : Cyl} {θm : ℝ} (hM : IsMemberCyl (fun θ => γ (t₁, θ)) θm (farFam.Lrel * lam1) farFam.X M)
    {umM upM : ℝ → ℝ} {am bm : ℝ} (hJM : GraphArc γ M t₁ t umM upM) (hθM : θm ∈ Icc (umM t₁) (upM t₁))
    (hAM : HypA M.X ((t - t₁) / M.L ^ 4) farFam.K farFam.K (graphFn γ M t₁ umM upM))
    (hArcM : ArcAt γ M t₁ θm am bm) (hODM : OData farFam γ M t₁ am bm)
    (hmaM : umM t₁ = am) (hpbM : upM t₁ = bm) (hθmC : θm ∈ Icc (umC t₁) (upC t₁))
    {A : ℝ} (hA0 : 0 ≤ A) (hA4 : A < 4) (hq0 : 0 < (M.e * conj C.e).re)
    (hq : |(M.e * conj C.e).im| ≤ A * (M.e * conj C.e).re)
    (hdev : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4),
      (∀ x ∈ Icc (-1 : ℝ) 1,
        |dx M.X (graphFn γ M t₁ umM upM) 1 τ x - dx M.X (graphFn γ M t₁ umM upM) 1 0 x| ≤ devF.d1 ∧
        |dx M.X (graphFn γ M t₁ umM upM) 2 τ x - dx M.X (graphFn γ M t₁ umM upM) 2 0 x| ≤ devF.d2) ∧
      ∫ x in (-1 : ℝ)..1,
        (dx M.X (graphFn γ M t₁ umM upM) 3 τ x - dx M.X (graphFn γ M t₁ umM upM) 3 0 x) ^ 2 ≤ devF.d3 ^ 2)
    (hC0 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ M t₁ umM upM (τ, y) - graphFn γ M t₁ umM upM (0, y)| ≤ 0.00093) :
    MemberHyp I γ t₁ t C M C umC upC umM upM farFam farFam ac bc am bm θm 0.00093 devF.d1 devF.d2
      (1 - A ^ 2 / 2) A 1.53e-4 dAc dKf := by
  have hCX : C.X = 2 := by rw [hC.2.2.2]; norm_num [farFam]
  have hCL : C.L = 113 * lam1 := by rw [hC.2.2.1]; norm_num [farFam]
  have hMX : M.X = 2 := by rw [hM.2.2.2]; norm_num [farFam]
  have hML : M.L = 113 * lam1 := by rw [hM.2.2.1]; norm_num [farFam]
  have hmxi : |M.xi (γ (t₁, θm))| ≤ 3 / 2 * M.L := by
    have hz : γ (t₁, θm) = M.z0 := hM.1.symm
    rw [hz]; simp only [Cyl.xi, sub_self, zero_mul, Complex.zero_re, abs_zero]; positivity [M.L_pos]
  have hgap : (56.606 * lam1 + (0.08 * C.X) * C.L) * 0.16 < M.X * M.L - 3 / 2 * M.L := by
    rw [hCX, hCL, hMX, hML]; nlinarith
  obtain ⟨hcos, hsin, -, hmeet, -⟩ := meet_of_overlap_H (Fc := farFam) (Fm := farFam) (by norm_num [farFam])
    (by norm_num [farFam]) hγ hwin hlt.le hC hArcC hODC hArcM hODM hJC hθC hJM hθM hAC hθmC hθM hmxi hetaC hgap
  have hqn : ‖M.e * conj C.e‖ = 1 := by rw [norm_mul, Complex.norm_conj, M.norm_e, C.norm_e, one_mul]
  obtain ⟨hcM, -, haM⟩ := unit_bounds hqn hA0 hq0 hq
  refine
    { hγ := hγ, hsub := hwin, hlt := hlt, hJC := hJC, hJM := hJM, hslC := hAC.slope, hslM := hAM.slope,
      hmaC := hmaC, hpbC := hpbC, hDC := hODC, hmaM := hmaM, hpbM := hpbM, hDM := hODM, hcz := hM.1,
      hArcM := hArcM, hθM := hθM, hs0C := by norm_num [farFam], hs0M := by norm_num [farFam],
      hX2 := by rw [hMX], hn3 := by norm_num [farFam], hC0 := hC0,
      hd1 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).1, hd2 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).2,
      hcos := hcos, hsin := hsin, hmeet := hmeet, hangC := ?_, hangM := ?_, hcM := hcM, haM := haM,
      hΔ := by norm_num, hd0 := by norm_num, hΔ1 := by norm_num, hdA := ?_, hdA1 := ?_, hdK := ?_ }
  · rw [mul_conj_unit C.norm_e]; norm_num
  · exact lt_of_le_of_lt hq (mul_lt_mul_of_pos_right hA4 hq0)
  · rw [dAc_eq]; norm_num [devF, farFam]
  · rw [dAc_eq]; norm_num
  · rw [hCL, hML, div_self (by positivity), one_mul, dKf_eq]
    have := sqrt153
    have h0 := Real.sqrt_nonneg (1.53e-4 : ℝ)
    rw [show devF.d2 = 0.038095 from rfl, show farFam.n3 = 0.004 by norm_num [farFam]]
    nlinarith

end side

end CWFlow.Hairclip.Zone3V2.Cone
