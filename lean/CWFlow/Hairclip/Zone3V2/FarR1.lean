import CWFlow.Hairclip.Zone3V2.FarBranch

/-!
# Zone III v2, unit Z5c (far regime), part 7: regime R1 at one cylinder time

Unit Z5CP. A far base `C` with centre `ϑ₁(y_F)`, `y_F ∈ [490, 640]`; members: cone 300 (only needed when
`y_F ≤ 576`), cone 380, far 490 (chart members, auxiliary axis `dCyl`), own, one side member on the base's `t₁` arc
at `ξ = 145 s λ₁` (auxiliary axis `C`). `ψ = 113 (x Re q − h Im q)` with `s (Φ − y_F) = ψ`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

section chart

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

/-- The point over `x` at cylinder time `τ` is the curve point. -/
theorem pt_cyl {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up) {τ x u : ℝ}
    (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4)) (hu : u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ)))
    (hxu : C.xi (γ (ta + C.L ^ 4 * τ, u)) = C.L * x) :
    γ (ta + C.L ^ 4 * τ, u) = cylPt C x (graphFn γ C ta um up (τ, x)) := by
  have hσ := Gauge.mem_time C hτ
  obtain ⟨-, -, -, -, hG⟩ := pt_on_arc hJ hσ hu
  have hτσ : (ta + C.L ^ 4 * τ - ta) / C.L ^ 4 = τ := by rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']
  have hx' : C.xi (γ (ta + C.L ^ 4 * τ, u)) / C.L = x := by rw [hxu]; field_simp [C.L_pos.ne']
  rw [hτσ, hx'] at hG
  rw [hG, ← hx', cylPt_self]

/-- A segment covered by a chart member (auxiliary axis `dCyl`), far base. -/
theorem chartSeg (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) {C M : Cyl}
    {umC upC umM upM : ℝ → ℝ} {Fm : OFamily} {ac bc am bm ym d0 d1 d2 AM Δ : ℝ}
    (H : MemberHyp I γ B.t1 (B.P τ').t C M (dCyl S B s hs) umC upC umM upM farFam Fm ac bc am bm (B.ϑ₁ ym)
      d0 d1 d2 (1 - AM ^ 2 / 2) AM Δ dAc dKf)
    (hym : ym ∈ Icc yG0 700) {Lr d3 sm : ℝ} (hLr : 0 < Lr) (hML : M.L = Lr * B.lam1)
    (hCL : C.L = 113 * B.lam1)
    (hd3 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M.L ^ 4), ∫ y in (-1 : ℝ)..1,
      (dx M.X (graphFn γ M B.t1 umM upM) 3 τ y - dx M.X (graphFn γ M B.t1 umM upM) 3 0 y) ^ 2 ≤ d3 ^ 2)
    (hd30 : 0 ≤ d3) (hsm : 0.08 + d1 ≤ sm) (hsm1 : sm ≤ 1 / 4)
    {τ a b len : ℝ} (hτ : τ ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)) (hab : a ≤ b) (ha : -C.X ≤ a)
    (hb : b ≤ C.X)
    (hr : a < b → ∀ x ∈ Icc a b, |Yh S B (cylPt C x (graphFn γ C B.t1 umC upC (τ, x))) - ym| ≤
      Lr * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM))
    (hlen : 113 * (b - a) ≤ len) :
    ∫ x in a..b, dx C.X (graphFn γ C B.t1 umC upC) 3 τ x ^ 2 ≤
      piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) Lr Fm.n3 d3 sm len ^ 2 := by
  rcases eq_or_lt_of_le hab with he | hlt
  · rw [he]; exact int_same_le
  have hl := pd_lam1 hP
  have hσ := Gauge.mem_time C hτ
  have hτσ : (B.t1 + C.L ^ 4 * τ - B.t1) / C.L ^ 4 = τ := by rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']
  have := memberSegment H hσ hab ha hb (fun x hx u hu hxu => by
      refine hY_of hP hs H.hcz hym hML ?_
      rw [pt_cyl H.hJC hτ hu hxu]; exact hr hlt x hx)
    hsc_eq hkcF hsm hsm1 hd3 hd30 hl (by norm_num) hLr hCL hML hlen
  rwa [hτσ] at this

/-- Pointwise bounds at a base point covered by a chart member. -/
theorem chartPt (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) {C M : Cyl}
    {umC upC umM upM : ℝ → ℝ} {Fm : OFamily} {ac bc am bm ym d0 d1 d2 AM Δ : ℝ}
    (H : MemberHyp I γ B.t1 (B.P τ').t C M (dCyl S B s hs) umC upC umM upM farFam Fm ac bc am bm (B.ϑ₁ ym)
      d0 d1 d2 (1 - AM ^ 2 / 2) AM Δ dAc dKf)
    (hym : ym ∈ Icc yG0 700) {Lr : ℝ} (hML : M.L = Lr * B.lam1)
    {τ x : ℝ} (hτ : τ ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)) (hx : x ∈ Icc (-C.X) C.X)
    (hr : |Yh S B (cylPt C x (graphFn γ C B.t1 umC upC (τ, x))) - ym| ≤
      Lr * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM)) :
    |dx C.X (graphFn γ C B.t1 umC upC) 1 τ x| ≤ farSlope2 devC devF ∧
      |dx C.X (graphFn γ C B.t1 umC upC) 2 τ x| ≤ farK2_2 devC devF := by
  obtain ⟨u, hu, hpt, hxi⟩ := arc_pt H.hJC hτ hx
  have hσ := Gauge.mem_time C hτ
  have hτσ : (B.t1 + C.L ^ 4 * τ - B.t1) / C.L ^ 4 = τ := by rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']
  have hxe : C.xi (γ (B.t1 + C.L ^ 4 * τ, u)) / C.L = x := by rw [hxi]; field_simp [C.L_pos.ne']
  have hY := hY_of hP hs H.hcz hym hML (z := γ (B.t1 + C.L ^ 4 * τ, u)) (by rw [← hpt]; exact hr)
  obtain ⟨-, hs1, hk1⟩ := memberCase H hσ hu hY
  rw [hτσ, hxe] at hs1 hk1
  exact fin_memberF hs1 hk1

end chart

section r1

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

/-- The data of regime R1 at one cylinder time. -/
structure R1Data (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' s : ℝ)
    (hs : s = 1 ∨ s = -1) (yF : ℝ) (C : Cyl) (um up : ℝ → ℝ) (Ms M38 M49 : Cyl)
    (ums ups um38 up38 um49 up49 : ℝ → ℝ) (ac bc as bs a38 b38 a49 b49 θs τ : ℝ) : Prop where
  hP : PathData S γ θ₀ B τ'
  hyF : yF ∈ Icc (490 : ℝ) 640
  hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yF) (farFam.Lrel * B.lam1) farFam.X C
  hetaC : ∀ σ ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (um σ) (up σ), |C.eta (γ (σ, u))| ≤ 56.606 * B.lam1
  hqC0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re
  hqC : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AX640 * (C.e * conj ((s : ℂ) * S.rayDir)).re
  Ho : MemberHyp I γ B.t1 (B.P τ').t C C C um up um up farFam farFam ac bc ac bc (B.ϑ₁ yF) 0.00093 devF.d1
    devF.d2 (1 - (0 : ℝ) ^ 2 / 2) 0 1.53e-4 dAc dKf
  hdo : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx C.X (graphFn γ C B.t1 um up) 3 τ y - dx C.X (graphFn γ C B.t1 um up) 3 0 y) ^ 2 ≤ devF.d3 ^ 2
  Hs : MemberHyp I γ B.t1 (B.P τ').t C Ms C um up ums ups farFam farFam ac bc as bs θs 0.00093 devF.d1 devF.d2
    (1 - (0.08 : ℝ) ^ 2 / 2) 0.08 1.53e-4 dAc dKf
  hLs : Ms.L = 113 * B.lam1
  hcs : C.xi Ms.z0 = (s * 145) * B.lam1
  hds : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / Ms.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx Ms.X (graphFn γ Ms B.t1 ums ups) 3 τ y - dx Ms.X (graphFn γ Ms B.t1 ums ups) 3 0 y) ^ 2 ≤ devF.d3 ^ 2
  H38 : MemberHyp I γ B.t1 (B.P τ').t C M38 (dCyl S B s hs) um up um38 up38 farFam coneFam ac bc a38 b38
    (B.ϑ₁ 380) 0.00227 devC.d1 devC.d2 (1 - AXcone ^ 2 / 2) AXcone 3.73e-4 dAc dKf
  hL38 : M38.L = 50 * B.lam1
  hd38 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M38.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx M38.X (graphFn γ M38 B.t1 um38 up38) 3 τ y - dx M38.X (graphFn γ M38 B.t1 um38 up38) 3 0 y) ^ 2 ≤
      devC.d3 ^ 2
  H49 : MemberHyp I γ B.t1 (B.P τ').t C M49 (dCyl S B s hs) um up um49 up49 farFam farFam ac bc a49 b49
    (B.ϑ₁ 490) 0.00093 devF.d1 devF.d2 (1 - AX490 ^ 2 / 2) AX490 1.53e-4 dAc dKf
  hL49 : M49.L = 113 * B.lam1
  hd49 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M49.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx M49.X (graphFn γ M49 B.t1 um49 up49) 3 τ y - dx M49.X (graphFn γ M49 B.t1 um49 up49) 3 0 y) ^ 2 ≤
      devF.d3 ^ 2
  H3 : yF ≤ 576 → ∃ (M3 : Cyl) (um3 up3 : ℝ → ℝ) (a3 b3 : ℝ),
    MemberHyp I γ B.t1 (B.P τ').t C M3 (dCyl S B s hs) um up um3 up3 farFam coneFam ac bc a3 b3 (B.ϑ₁ 300)
      0.00227 devC.d1 devC.d2 (1 - AX300 ^ 2 / 2) AX300 3.73e-4 dAc dKf ∧ M3.L = 50 * B.lam1 ∧
    ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M3.L ^ 4), ∫ y in (-1 : ℝ)..1,
      (dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 τ y - dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 0 y) ^ 2 ≤ devC.d3 ^ 2
  hτ : τ ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)

variable {s : ℝ} {hs : s = 1 ∨ s = -1} {yF : ℝ} {C Ms M38 M49 : Cyl}
  {um up ums ups um38 up38 um49 up49 : ℝ → ℝ} {ac bc as bs a38 b38 a49 b49 θs τ : ℝ}

/-- `ψ` of the far base. -/
abbrev psiF (S : Shrinker) (B : BSData) (γ : ℝ × ℝ → ℂ) (s : ℝ) (C : Cyl) (um up : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  113 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re -
    graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im)

/-- `Φ` of the far base. -/
abbrev PhiF (S : Shrinker) (B : BSData) (γ : ℝ × ℝ → ℂ) (C : Cyl) (um up : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x)))

theorem R1Data.basic (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) :
    0 < B.lam1 ∧ yF ∈ Icc yG0 700 ∧ C.L = 113 * B.lam1 ∧ C.X = 2 ∧
      1 - AX640 ^ 2 / 2 ≤ (C.e * conj ((s : ℂ) * S.rayDir)).re ∧ (C.e * conj ((s : ℂ) * S.rayDir)).re ≤ 1 ∧
      |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AX640 := by
  have hl := pd_lam1 T.hP
  have hqn : ‖C.e * conj ((s : ℂ) * S.rayDir)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, C.norm_e, norm_sD hs, one_mul]
  obtain ⟨a, b, c⟩ := unit_bounds hqn (by norm_num [AX640]) T.hqC0 T.hqC
  exact ⟨hl, ⟨by unfold yG0; linarith [T.hyF.1], by linarith [T.hyF.2]⟩, by rw [T.hC.2.2.1]; norm_num [farFam],
    by rw [T.hC.2.2.2]; norm_num [farFam], a, b, c⟩

theorem R1Data.g_le (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) {x : ℝ} (hx : x ∈ Icc (-C.X) C.X) :
    |graphFn γ C B.t1 um up (τ, x)| ≤ 0.50094 := by
  obtain ⟨hl, -, hCL, -⟩ := T.basic
  obtain ⟨u, hu, hpt, -⟩ := arc_pt T.Ho.hJC T.hτ hx
  have h1 := T.hetaC _ (Gauge.mem_time C T.hτ) u hu
  rw [← hpt, (xi_cylPt C x _).2, hCL, abs_mul, abs_of_pos (by positivity)] at h1
  have h2 : 113 * B.lam1 * |graphFn γ C B.t1 um up (τ, x)| ≤ 113 * B.lam1 * 0.50094 := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem R1Data.g1_le (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    |graphFn γ C B.t1 um up (τ, y)| ≤ 0.08093 := by
  have H := T.Ho
  have h := member_h_le H.hγ H.hsub H.hlt.le H.hcz H.hArcM H.hDM H.hJM H.hθM (by linarith [H.hX2]) H.hC0
    τ T.hτ y (by rcases hy with rfl | rfl <;> norm_num)
  have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [hy1, show farFam.s0 = 0.08 by norm_num [farFam]] at h
  linarith

theorem R1Data.psi_eq (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) (x : ℝ) :
    s * (PhiF S B γ C um up τ x - yF) = psiF S B γ s C um up τ x := by
  obtain ⟨-, hyI, hCL, -⟩ := T.basic
  exact psi_eqL T.hP hs T.hC.1 hyI hCL x _

/-- The properties of `ψ` used by the split. -/
theorem R1Data.psiProps (T : R1Data S I γ θ₀ B τ' s hs yF C um up Ms M38 M49 ums ups um38 up38 um49 up49
    ac bc as bs a38 b38 a49 b49 θs τ) :
    ContinuousOn (psiF S B γ s C um up τ) (Icc (-2) 2) ∧
      (∀ x1 ∈ Icc (-2 : ℝ) 2, ∀ x2 ∈ Icc (-2 : ℝ) 2, x1 ≤ x2 →
        107 * (x2 - x1) ≤ psiF S B γ s C um up τ x2 - psiF S B γ s C um up τ x1) ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, |psiF S B γ s C um up τ x| ≤ 235.04) ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, x ≤ -1 → psiF S B γ s C um up τ x ≤ -102.5) ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 ≤ x → 102.5 ≤ psiF S B γ s C um up τ x) ∧
      psiF S B γ s C um up τ (-1) ≤ -110.1 ∧ 110.1 ≤ psiF S B γ s C um up τ 1 := by
  obtain ⟨-, -, -, hCX, hre, hre1, him⟩ := T.basic
  set g : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (τ, x) with hg
  set qr := (C.e * conj ((s : ℂ) * S.rayDir)).re with hqr
  set qi := (C.e * conj ((s : ℂ) * S.rayDir)).im with hqi
  have hA : AX640 = 0.1596 := rfl
  rw [hA] at hre him
  have hXI : Icc (-C.X) C.X = Icc (-2 : ℝ) 2 := by rw [hCX]
  have hgS : ContDiffOn ℝ ∞ g (Icc (-C.X) C.X) := slice_smooth T.Ho.hγ T.Ho.hsub T.Ho.hlt T.Ho.hJC T.hτ
  have hgl : ∀ x1 ∈ Icc (-C.X) C.X, ∀ x2 ∈ Icc (-C.X) C.X, |g x2 - g x1| ≤ 1 / 4 * |x2 - x1| :=
    fun x1 h1 x2 h2 => slice_lip hgS (fun y hy => T.Ho.hslC τ T.hτ y hy) h1 h2
  rw [hXI] at hgS hgl
  have hgb : ∀ x ∈ Icc (-2 : ℝ) 2, |g x| ≤ 0.50094 := fun x hx => T.g_le (by rw [hXI]; exact hx)
  have hgq : ∀ x ∈ Icc (-2 : ℝ) 2, |g x * qi| ≤ 0.50094 * 0.1596 := fun x hx => by
    rw [abs_mul]; exact mul_le_mul (hgb x hx) him (abs_nonneg _) (by norm_num)
  have hg1 : |g (-1) * qi| ≤ 0.08093 * 0.1596 := by
    rw [abs_mul]; exact mul_le_mul (T.g1_le (Or.inr rfl)) him (abs_nonneg _) (by norm_num)
  have hg1' : |g 1 * qi| ≤ 0.08093 * 0.1596 := by
    rw [abs_mul]; exact mul_le_mul (T.g1_le (Or.inl rfl)) him (abs_nonneg _) (by norm_num)
  have hqr0 : 0 < qr := by linarith
  refine ⟨continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).sub
    (hgS.continuousOn.mul continuousOn_const)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 h1 x2 h2 h12
    have hD : 0 ≤ x2 - x1 := by linarith
    have hl1 := hgl x1 h1 x2 h2
    rw [abs_of_nonneg hD] at hl1
    have hb : |(g x2 - g x1) * qi| ≤ 1 / 4 * (x2 - x1) * 0.1596 := by
      rw [abs_mul]; exact mul_le_mul hl1 him (abs_nonneg _) (by positivity)
    have hb' := (abs_le.1 hb).2
    have h4 : (1 - 0.1596 ^ 2 / 2) * (x2 - x1) ≤ qr * (x2 - x1) := mul_le_mul_of_nonneg_right hre hD
    show 107 * (x2 - x1) ≤ 113 * (x2 * qr - g x2 * qi) - 113 * (x1 * qr - g x1 * qi)
    nlinarith
  · intro x hx
    have h1 := abs_le.1 (hgq x hx)
    show |113 * (x * qr - g x * qi)| ≤ 235.04
    have hx2 : |x * qr| ≤ 2 := by
      rw [abs_mul]
      have : |x| ≤ 2 := abs_le.2 ⟨hx.1, hx.2⟩
      have : |qr| ≤ 1 := abs_le.2 ⟨by linarith, hre1⟩
      nlinarith [abs_nonneg x, abs_nonneg qr]
    rw [abs_le] at hx2 ⊢; constructor <;> nlinarith [h1.1, h1.2, hx2.1, hx2.2]
  · intro x hx h
    have h1 := (abs_le.1 (hgq x hx)).1
    show 113 * (x * qr - g x * qi) ≤ -102.5
    nlinarith
  · intro x hx h
    have h1 := (abs_le.1 (hgq x hx)).2
    show 102.5 ≤ 113 * (x * qr - g x * qi)
    nlinarith
  · have h1 := (abs_le.1 hg1).1
    show 113 * (-1 * qr - g (-1) * qi) ≤ -110.1
    nlinarith
  · have h1 := (abs_le.1 hg1').2
    show 110.1 ≤ 113 * (1 * qr - g 1 * qi)
    nlinarith

end r1

end CWFlow.Hairclip.Zone3V2.Cone
