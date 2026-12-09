import CWFlow.Hairclip.Zone3V2.ConeL2

/-!
# Zone III v2, unit Z5a (cone regime), part 10: the member hypotheses from the hand-off

Unit Z5AP. `mkMemberHyp`: for a cone base `C` (centre `ϑ₁(y_c)`) and a member `M` (centre `ϑ₁(y_m)`, family
`F_m`) with their B4 arcs and (H5) data, a common `t₁` chart point `ϑ₁(y₀)` (inside both bases by
`chart_mem_arc`, `|ξ_M| ≤ 1.5 L_M` by `chart_xi_bound`) gives the meeting of the arcs on `[t₁, t]`
(`meet_of_overlap_H` with the cone height `37.6135 λ₁`) and hence all of `MemberHyp`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem mkMemberHyp (hP : PathData S γ θ₀ B τ') (hγ : IsCDF I γ) (hwin : Icc B.t1 (B.P τ').t ⊆ I)
    (hlt : B.t1 < (B.P τ').t) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {C : Cyl} {yc : ℝ} (hyc : yc ∈ Icc yG0 700)
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    {umC upC : ℝ → ℝ} {ac bc : ℝ} (hJC : GraphArc γ C B.t1 (B.P τ').t umC upC)
    (hθC : B.ϑ₁ yc ∈ Icc (umC B.t1) (upC B.t1))
    (hAC : HypA C.X (((B.P τ').t - B.t1) / C.L ^ 4) coneFam.K coneFam.K (graphFn γ C B.t1 umC upC))
    (hArcC : ArcAt γ C B.t1 (B.ϑ₁ yc) ac bc) (hODC : OData coneFam γ C B.t1 ac bc)
    (hmaC : umC B.t1 = ac) (hpbC : upC B.t1 = bc)
    (hetaC : ∀ σ ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (umC σ) (upC σ), |C.eta (γ (σ, u))| ≤ 37.6135 * B.lam1)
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
    {y0 : ℝ} (hy0 : y0 ∈ Icc yG0 700) (hu0C : |y0 - yc| * (1 + AC / 2) < coneFam.X * coneFam.Lrel)
    (hu0M : |y0 - ym| * (1 + AM / 2) < Fm.X * Fm.Lrel) (hu0xi : |y0 - ym| * (1 + AM / 2) ≤ 3 / 2 * Fm.Lrel)
    (hgap : (37.6135 + 0.08 * 3 * 50) * 0.16 < Fm.X * Fm.Lrel - 3 / 2 * Fm.Lrel)
    (hs0M : Fm.s0 ≤ 0.08) (hX2 : 2 ≤ Fm.X) (hn3 : 0 ≤ Fm.n3) (hLr : 0 < Fm.Lrel)
    {Δ dA dK : ℝ} (hΔ : d0 * 0.16 / 0.9742 ≤ Δ) (hd0 : 0 ≤ d0) (hΔ1 : Δ ≤ 1 / 2)
    (hdA : d.d1 + Fm.m2 * Δ ≤ dA) (hdA1 : dA ≤ 1 / 10)
    (hdK : coneFam.Lrel / Fm.Lrel * (d.d2 + Fm.n3 * √Δ) ≤ dK) :
    MemberHyp I γ B.t1 (B.P τ').t C M (dCyl S B s hs) umC upC umM upM coneFam Fm ac bc am bm (B.ϑ₁ ym) d0
      d.d1 d.d2 (1 - AM ^ 2 / 2) AM Δ dA dK := by
  have hl := pd_lam1 hP
  have htt := hlt.le
  have ht1 : B.t1 ∈ Icc B.t1 (B.P τ').t := ⟨le_rfl, htt⟩
  have hCX : C.X = coneFam.X := hC.2.2.2
  have hCL : C.L = coneFam.Lrel * B.lam1 := hC.2.2.1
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
  have hgap' : (37.6135 * B.lam1 + (0.08 * C.X) * C.L) * 0.16 < M.X * M.L - 3 / 2 * M.L := by
    rw [hCX, hCL, hMX, hML]
    have e1 : (37.6135 * B.lam1 + (0.08 * coneFam.X) * (coneFam.Lrel * B.lam1)) * 0.16 =
        ((37.6135 + 0.08 * 3 * 50) * 0.16) * B.lam1 := by norm_num [coneFam]; ring
    have e2 : Fm.X * (Fm.Lrel * B.lam1) - 3 / 2 * (Fm.Lrel * B.lam1) =
        (Fm.X * Fm.Lrel - 3 / 2 * Fm.Lrel) * B.lam1 := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hgap hl
  obtain ⟨hcos, hsin, -, hmeet, -⟩ := meet_of_overlap_H (Fc := coneFam) (Fm := Fm) (by norm_num [coneFam])
    hs0M hγ hwin htt hC hArcC hODC hArcM hODM hJC hθC hJM hθM hAC hu0c hu0m hmxi hetaC hgap'
  have hEe : (dCyl S B s hs).e = (s : ℂ) * S.rayDir := rfl
  have hqMn : ‖M.e * conj ((s : ℂ) * S.rayDir)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, M.norm_e, norm_sD hs, one_mul]
  obtain ⟨hcM, -, haM⟩ := unit_bounds hqMn hAM0 hqM0 hqM
  refine
    { hγ := hγ, hsub := hwin, hlt := hlt, hJC := hJC, hJM := hJM, hslC := hAC.slope, hslM := hAM.slope,
      hmaC := hmaC, hpbC := hpbC, hDC := hODC, hmaM := hmaM, hpbM := hpbM, hDM := hODM, hcz := hM.1,
      hArcM := hArcM, hθM := hθM, hs0C := by norm_num [coneFam], hs0M := hs0M, hX2 := by rw [hMX]; exact hX2,
      hn3 := hn3, hC0 := hC0, hd1 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).1,
      hd2 := fun τ hτ y hy => ((hdev τ hτ).1 y hy).2, hcos := hcos, hsin := hsin, hmeet := hmeet,
      hangC := ?_, hangM := ?_, hcM := by rw [hEe]; exact hcM, haM := by rw [hEe]; exact haM, hΔ := hΔ,
      hd0 := hd0, hΔ1 := hΔ1, hdA := hdA, hdA1 := hdA1, hdK := ?_ }
  · rw [hEe]
    exact lt_of_le_of_lt hqC (mul_lt_mul_of_pos_right hAC4 hqC0)
  · rw [hEe]
    exact lt_of_le_of_lt hqM (mul_lt_mul_of_pos_right hAM4 hqM0)
  · rw [hCL, hML, mul_div_mul_right _ _ hl.ne']; exact hdK

end CWFlow.Hairclip.Zone3V2.Cone
