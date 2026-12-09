import CWFlow.Hairclip.Zone3V2.ConeMain

/-!
# Zone III v2, unit Z5a: `h6GeomCone_v2_holds : h6GeomCone_v2_statement`

Unit Z5AP. `cone_pt` (pointwise bounds at one cylinder time), `cone_l2` (the `L²` bound at one cylinder time),
`cone_members` (the three members 300, 380, far 490 with their `MemberHyp`), and the theorem.
See `ConeMain.lean` for the argument.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

theorem h300_eq : h300 = 50 * ((1 - AX300 ^ 2 / 2) - (0.08 + 0.00227) * AX300) := by
  unfold h300 regHalf cosLo d0c; ring
theorem h380_eq : h380 = 50 * ((1 - AXcone ^ 2 / 2) - (0.08 + 0.00227) * AXcone) := by
  unfold h380 regHalf cosLo d0c; ring
theorem h490_eq : h490 = 113 * ((1 - AX490 ^ 2 / 2) - (0.08 + 0.00093) * AX490) := by
  unfold h490 regHalf cosLo d0f; ring

theorem cone_hi : 380 + (150 + 37.6135 * AXcone) ≤ 490 + h490 := by
  have := cone_base_hi
  unfold Y490hi d0c at this
  norm_num at this ⊢; linarith

section tau

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

/-- The common data at one cylinder time (all hypotheses of `cone_pt` and `cone_l2`). -/
structure TauData (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (yc : ℝ) (C : Cyl) (um up : ℝ → ℝ) (M3 M38 M49 : Cyl)
    (um3 up3 um38 up38 um49 up49 : ℝ → ℝ) (ac bc a3 b3 a38 b38 a49 b49 : ℝ) (τ : ℝ) : Prop where
  hP : PathData S γ θ₀ B τ'
  hlt : B.t1 < (B.P τ').t
  hyc : yc ∈ Icc (300 : ℝ) 380
  hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C
  hJ : GraphArc γ C B.t1 (B.P τ').t um up
  hetaC : ∀ σ ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (um σ) (up σ), |C.eta (γ (σ, u))| ≤ 37.6135 * B.lam1
  hqC0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re
  hqC : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AXcone * (C.e * conj ((s : ℂ) * S.rayDir)).re
  H3 : MemberHyp I γ B.t1 (B.P τ').t C M3 (dCyl S B s hs) um up um3 up3 coneFam coneFam ac bc a3 b3 (B.ϑ₁ 300)
    0.00227 devC.d1 devC.d2 (1 - AX300 ^ 2 / 2) AX300 3.73e-4 dAc dKc
  hL3 : M3.L = 50 * B.lam1
  hd3 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M3.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 τ y - dx M3.X (graphFn γ M3 B.t1 um3 up3) 3 0 y) ^ 2 ≤ devC.d3 ^ 2
  H38 : MemberHyp I γ B.t1 (B.P τ').t C M38 (dCyl S B s hs) um up um38 up38 coneFam coneFam ac bc a38 b38
    (B.ϑ₁ 380) 0.00227 devC.d1 devC.d2 (1 - AXcone ^ 2 / 2) AXcone 3.73e-4 dAc dKc
  hL38 : M38.L = 50 * B.lam1
  hd38 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M38.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx M38.X (graphFn γ M38 B.t1 um38 up38) 3 τ y - dx M38.X (graphFn γ M38 B.t1 um38 up38) 3 0 y) ^ 2 ≤
      devC.d3 ^ 2
  H49 : MemberHyp I γ B.t1 (B.P τ').t C M49 (dCyl S B s hs) um up um49 up49 coneFam farFam ac bc a49 b49
    (B.ϑ₁ 490) 0.00093 devF.d1 devF.d2 (1 - AX490 ^ 2 / 2) AX490 1.53e-4 dAc dKc
  hL49 : M49.L = 113 * B.lam1
  hd49 : ∀ τ ∈ Icc 0 (((B.P τ').t - B.t1) / M49.L ^ 4), ∫ y in (-1 : ℝ)..1,
    (dx M49.X (graphFn γ M49 B.t1 um49 up49) 3 τ y - dx M49.X (graphFn γ M49 B.t1 um49 up49) 3 0 y) ^ 2 ≤
      devF.d3 ^ 2
  hτ : τ ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)

variable {s : ℝ} {hs : s = 1 ∨ s = -1} {yc : ℝ} {C M3 M38 M49 : Cyl} {um up um3 up3 um38 up38 um49 up49 : ℝ → ℝ}
  {ac bc a3 b3 a38 b38 a49 b49 τ : ℝ}

/-- Basic consequences of `TauData`. -/
theorem TauData.basic (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) :
    0 < B.lam1 ∧ yc ∈ Icc yG0 700 ∧ C.L = 50 * B.lam1 ∧ C.X = 3 ∧
      B.t1 + C.L ^ 4 * τ ∈ Icc B.t1 (B.P τ').t ∧ (B.t1 + C.L ^ 4 * τ - B.t1) / C.L ^ 4 = τ ∧
      1 - AXcone ^ 2 / 2 ≤ (C.e * conj ((s : ℂ) * S.rayDir)).re ∧ (C.e * conj ((s : ℂ) * S.rayDir)).re ≤ 1 ∧
      |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AXcone := by
  have hl := pd_lam1 T.hP
  have hqn : ‖C.e * conj ((s : ℂ) * S.rayDir)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, C.norm_e, norm_sD hs, one_mul]
  obtain ⟨a, b, c⟩ := unit_bounds hqn (by norm_num [AXcone]) T.hqC0 T.hqC
  refine ⟨hl, ⟨by unfold yG0; linarith [T.hyc.1], by linarith [T.hyc.2]⟩, by rw [T.hC.2.2.1]; norm_num [coneFam],
    by rw [T.hC.2.2.2]; norm_num [coneFam], Gauge.mem_time C T.hτ, ?_, a, b, c⟩
  rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']

/-- `|h(τ, x)| ≤ 0.75227` on the base (the cone height). -/
theorem TauData.g_le (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) {x : ℝ} (hx : x ∈ Icc (-C.X) C.X) :
    |graphFn γ C B.t1 um up (τ, x)| ≤ 0.75227 := by
  obtain ⟨hl, -, hCL, -, hσ, -⟩ := T.basic
  obtain ⟨u, hu, hpt, -⟩ := arc_pt T.hJ T.hτ hx
  have h1 := T.hetaC _ hσ u hu
  rw [← hpt, (xi_cylPt C x _).2, hCL, abs_mul, abs_of_pos (by positivity)] at h1
  have h2 : 50 * B.lam1 * |graphFn γ C B.t1 um up (τ, x)| ≤ 50 * B.lam1 * 0.75227 := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The hand-off ray coordinate of the point over `x`, and its range. -/
theorem TauData.psi (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) {x : ℝ} (hx : x ∈ Icc (-C.X) C.X) :
    s * (Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x))) - yc) =
        50 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re -
          graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im) ∧
      |Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x))) - yc| ≤ 150 + 37.6135 * AXcone := by
  obtain ⟨-, hycI, hCL, hCX, -, -, hre, hre1, him⟩ := T.basic
  have hψ := psi_eq T.hP hs T.hC.1 hycI hCL x (graphFn γ C B.t1 um up (τ, x))
  refine ⟨hψ, ?_⟩
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hg := T.g_le hx
  have hx3 : |x| ≤ 3 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA2 : AXcone ^ 2 / 2 ≤ 1 / 2 := by norm_num [AXcone]
  have hre0 : |(C.e * conj ((s : ℂ) * S.rayDir)).re| ≤ 1 := abs_le.2 ⟨by linarith, hre1⟩
  have e : |Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x))) - yc| =
      |50 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re -
        graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im)| := by
    rw [← hψ, abs_mul, habs, one_mul]
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 50)]
  have h1 : |x * (C.e * conj ((s : ℂ) * S.rayDir)).re| ≤ 3 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (C.e * conj ((s : ℂ) * S.rayDir)).re]
  have h2 : |graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ 0.75227 * AXcone := by
    rw [abs_mul]; exact mul_le_mul hg him (abs_nonneg _) (by norm_num)
  have := abs_sub (x * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im)
  nlinarith

/-- The finishing step at a member point. -/
theorem fin_member {g1 g2 sS kS : ℝ} (h1 : |g1| ≤ Real.tan (Real.arctan 0.08 + dAc))
    (h2 : |g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2)| ≤ p32 (sq1 0.08) * coneFam.m2 + dKc) :
    |g1| ≤ coneSlope2 devC devF sS ∧ |g2| ≤ coneK2_2 devC devF kS := by
  unfold dAc at h1; unfold dKc at h2
  rw [sCov_eq] at h1
  rw [kCov_eq] at h2
  unfold coneSlope2 coneSlopeDrift coneK2_2 coneK2Drift
  exact ⟨h1.trans (le_max_left _ _), (abs_g2_le h1 h2).trans (le_max_left _ _)⟩

/-- **Pointwise bounds at one cylinder time.** -/
theorem cone_pt (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) {sS kS : ℝ}
    (hUτ : ∀ x ∈ stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τ,
      |dx C.X (graphFn γ C B.t1 um up) 1 τ x| ≤ sS ∧ |dx C.X (graphFn γ C B.t1 um up) 2 τ x| ≤ kS) :
    ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C B.t1 um up) 1 τ x| ≤ coneSlope2 devC devF sS ∧
      |dx C.X (graphFn γ C B.t1 um up) 2 τ x| ≤ coneK2_2 devC devF kS := by
  obtain ⟨-, -, -, -, hσ, hτσ, -⟩ := T.basic
  intro x hx
  obtain ⟨u, hu, hpt, hxi⟩ := arc_pt T.hJ T.hτ hx
  have hxe : C.xi (γ (B.t1 + C.L ^ 4 * τ, u)) / C.L = x := by rw [hxi]; field_simp [C.L_pos.ne']
  obtain ⟨-, hYr⟩ := T.psi hx
  rw [hpt] at hYr
  have hYr' := abs_le.1 hYr
  have h300I : (300 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h380I : (380 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h490I : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hcuts := regions_cuts
  have hhi := cone_hi
  have hyc := T.hyc
  by_cases h1 : Yh S B (γ (B.t1 + C.L ^ 4 * τ, u)) < 252
  · have hmem : x ∈ stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τ := by
      refine ⟨hx, ?_⟩
      rw [hpt]
      refine ⟨?_, h1⟩
      show Rlo + 1 ≤ Yh S B (γ (B.t1 + C.L ^ 4 * τ, u))
      norm_num [Rlo, AXcone] at hYr' ⊢; linarith [hyc.1]
    obtain ⟨hs1, hk1⟩ := hUτ x hmem
    unfold coneSlope2 coneSlopeDrift coneK2_2 coneK2Drift
    exact ⟨hs1.trans (le_max_right _ _), hk1.trans (le_max_right _ _)⟩
  push Not at h1
  by_cases h2 : Yh S B (γ (B.t1 + C.L ^ 4 * τ, u)) ≤ 340
  · have hY := hY_of T.hP hs T.H3.hcz h300I T.hL3 (Lr := 50) (AM := AX300) (d0 := 0.00227)
      (z := γ (B.t1 + C.L ^ 4 * τ, u)) (by
        rw [← h300_eq, abs_le]; constructor <;> linarith [hcuts.1, hcuts.2.2.1])
    obtain ⟨-, hs1, hk1⟩ := memberCase T.H3 hσ hu hY
    rw [hτσ, hxe] at hs1 hk1
    exact fin_member hs1 hk1
  push Not at h2
  by_cases h3 : Yh S B (γ (B.t1 + C.L ^ 4 * τ, u)) ≤ 420
  · have hY := hY_of T.hP hs T.H38.hcz h380I T.hL38 (Lr := 50) (AM := AXcone) (d0 := 0.00227)
      (z := γ (B.t1 + C.L ^ 4 * τ, u)) (by
        rw [← h380_eq, abs_le]; constructor <;> linarith [hcuts.2.2.2.1, hcuts.2.2.2.2.1])
    obtain ⟨-, hs1, hk1⟩ := memberCase T.H38 hσ hu hY
    rw [hτσ, hxe] at hs1 hk1
    exact fin_member hs1 hk1
  push Not at h3
  have hY := hY_of T.hP hs T.H49.hcz h490I T.hL49 (Lr := 113) (AM := AX490) (d0 := 0.00093)
    (z := γ (B.t1 + C.L ^ 4 * τ, u)) (by
      rw [← h490_eq, abs_le]; constructor <;> linarith [hcuts.2.2.2.2.2, hYr'.2, hyc.2])
  obtain ⟨-, hs1, hk1⟩ := memberCase T.H49 hσ hu hY
  rw [hτσ, hxe] at hs1 hk1
  exact fin_member hs1 hk1

/-! ### The `L²` bound -/

/-- `Φ(x)`: the hand-off ray coordinate of the base point over `x` at cylinder time `τ`. -/
abbrev PhiC (S : Shrinker) (B : BSData) (γ : ℝ × ℝ → ℂ) (C : Cyl) (um up : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x)))

/-- `ψ(x) = 50 (x Re q − h Im q)` (so that `s(Φ − y_c) = ψ`). -/
abbrev psiC (S : Shrinker) (B : BSData) (γ : ℝ × ℝ → ℂ) (s : ℝ) (C : Cyl) (um up : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  50 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re -
    graphFn γ C B.t1 um up (τ, x) * (C.e * conj ((s : ℂ) * S.rayDir)).im)

/-- The integrand `(h_xxx)²`. -/
abbrev f3C (γ : ℝ × ℝ → ℂ) (C : Cyl) (B : BSData) (um up : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  dx C.X (graphFn γ C B.t1 um up) 3 τ x ^ 2

theorem xlo_real {x qre gq : ℝ} (hq0 : 0 < qre) (hq1 : qre ≤ 1) (hg : -(0.75227 * AXcone) ≤ gq)
    (h : 40 ≤ 50 * (x * qre - gq)) : 0.7 ≤ x := by
  have hA : AXcone = 0.09308 := rfl
  rw [hA] at hg
  by_contra hc; push Not at hc
  rcases le_total 0 x with h0 | h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hq1)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hq0.le]

theorem xhi_real {x qre gq : ℝ} (hq0 : 0 < qre) (hq1 : qre ≤ 1) (hg : gq ≤ 0.75227 * AXcone)
    (h : 50 * (x * qre - gq) ≤ -40) : x ≤ -0.7 := by
  have hA : AXcone = 0.09308 := rfl
  rw [hA] at hg
  by_contra hc; push Not at hc
  rcases le_total 0 x with h0 | h0
  · nlinarith [mul_nonneg h0 hq0.le]
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hq1)]

theorem psiProps (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) :
    StrictMonoOn (psiC S B γ s C um up τ) (Icc (-C.X) C.X) ∧
      (∀ x1 ∈ Icc (-C.X) C.X, ∀ x2 ∈ Icc (-C.X) C.X, x1 ≤ x2 →
        48.5 * (x2 - x1) ≤ psiC S B γ s C um up τ x2 - psiC S B γ s C um up τ x1) ∧
      (∀ v : ℝ, -145 ≤ v → v ≤ 145 → ∃ x ∈ Icc (-C.X) C.X, psiC S B γ s C um up τ x = v) ∧
      (∀ x ∈ Icc (-C.X) C.X, 40 ≤ psiC S B γ s C um up τ x → 0.7 ≤ x) ∧
      (∀ x ∈ Icc (-C.X) C.X, psiC S B γ s C um up τ x ≤ -40 → x ≤ -0.7) := by
  obtain ⟨-, -, -, hCX, -, -, hre, hre1, him⟩ := T.basic
  set g : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (τ, x) with hg
  set qre := (C.e * conj ((s : ℂ) * S.rayDir)).re with hqre
  set qim := (C.e * conj ((s : ℂ) * S.rayDir)).im with hqim
  have hgS : ContDiffOn ℝ ∞ g (Icc (-C.X) C.X) := slice_smooth T.H3.hγ T.H3.hsub T.hlt T.hJ T.hτ
  have hgl : ∀ x1 ∈ Icc (-C.X) C.X, ∀ x2 ∈ Icc (-C.X) C.X, |g x2 - g x1| ≤ 1 / 4 * |x2 - x1| :=
    fun x1 h1 x2 h2 => slice_lip hgS (fun y hy => T.H3.hslC τ T.hτ y hy) h1 h2
  have hA : AXcone = 0.09308 := rfl
  have hq0 : 0 < qre := lt_of_lt_of_le (by rw [hA]; norm_num) hre
  have hgb : ∀ x ∈ Icc (-C.X) C.X, |g x * qim| ≤ 0.75227 * AXcone := fun x hx => by
    rw [abs_mul]; exact mul_le_mul (T.g_le hx) him (abs_nonneg _) (by norm_num)
  have hψc : ContinuousOn (psiC S B γ s C um up τ) (Icc (-C.X) C.X) :=
    continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).sub (hgS.continuousOn.mul continuousOn_const))
  have hψm : ∀ x1 ∈ Icc (-C.X) C.X, ∀ x2 ∈ Icc (-C.X) C.X, x1 ≤ x2 →
      48.5 * (x2 - x1) ≤ psiC S B γ s C um up τ x2 - psiC S B γ s C um up τ x1 := by
    intro x1 h1 x2 h2 h12
    have hD : 0 ≤ x2 - x1 := by linarith
    have hl1 := hgl x1 h1 x2 h2
    rw [abs_of_nonneg hD] at hl1
    have hb : |(g x2 - g x1) * qim| ≤ 1 / 4 * (x2 - x1) * AXcone := by
      rw [abs_mul]; exact mul_le_mul hl1 him (abs_nonneg _) (by positivity)
    have hb' := (abs_le.1 hb).2
    have h4 : (1 - AXcone ^ 2 / 2) * (x2 - x1) ≤ qre * (x2 - x1) := mul_le_mul_of_nonneg_right hre hD
    have e : psiC S B γ s C um up τ x2 - psiC S B γ s C um up τ x1 =
        50 * ((x2 - x1) * qre - (g x2 - g x1) * qim) := by simp only [psiC, g, qre, qim]; ring
    rw [e]
    rw [hA] at hb' h4
    nlinarith
  refine ⟨fun x1 h1 x2 h2 h12 => by have := hψm x1 h1 x2 h2 h12.le; linarith, hψm, ?_, ?_, ?_⟩
  · intro v h1 h2
    have hCXI : C.X ∈ Icc (-C.X) C.X := ⟨by linarith, le_rfl⟩
    have hmCXI : -C.X ∈ Icc (-C.X) C.X := ⟨le_rfl, by linarith⟩
    have e1 := (abs_le.1 (hgb C.X hCXI)).2
    have e2 := (abs_le.1 (hgb (-C.X) hmCXI)).1
    have hp : 145 ≤ psiC S B γ s C um up τ C.X := by
      show 145 ≤ 50 * (C.X * qre - g C.X * qim)
      rw [hCX] at e1 ⊢; rw [hA] at e1 hre; nlinarith
    have hm : psiC S B γ s C um up τ (-C.X) ≤ -145 := by
      show 50 * (-C.X * qre - g (-C.X) * qim) ≤ -145
      rw [hCX] at e2 ⊢; rw [hA] at e2 hre; nlinarith
    exact intermediate_value_Icc (by linarith) hψc ⟨by linarith, by linarith⟩
  · intro x hx h
    exact xlo_real hq0 hre1 (abs_le.1 (hgb x hx)).1 h
  · intro x hx h
    exact xhi_real hq0 hre1 (abs_le.1 (hgb x hx)).2 h

theorem TauData.ptu (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) {x : ℝ} {u : ℝ}
    (hu : u ∈ Icc (um (B.t1 + C.L ^ 4 * τ)) (up (B.t1 + C.L ^ 4 * τ)))
    (hxu : C.xi (γ (B.t1 + C.L ^ 4 * τ, u)) = C.L * x) :
    Yh S B (γ (B.t1 + C.L ^ 4 * τ, u)) = PhiC S B γ C um up τ x := by
  obtain ⟨-, -, -, -, hσ, hτσ, -⟩ := T.basic
  obtain ⟨-, -, -, -, hG⟩ := pt_on_arc T.hJ hσ hu
  have hx' : C.xi (γ (B.t1 + C.L ^ 4 * τ, u)) / C.L = x := by rw [hxu]; field_simp [C.L_pos.ne']
  rw [hτσ, hx'] at hG
  show _ = Yh S B (cylPt C x (graphFn γ C B.t1 um up (τ, x)))
  rw [hG, ← hx', cylPt_self]

theorem hsc_eq : Real.tan (Real.arctan 0.08 + dAc) ≤ sCovDrift devC devF dAng := by
  unfold dAc; rw [sCov_eq]
theorem hkc_eq : p32 (sq1 0.08) * coneFam.m2 + dKc ≤ kCovCDrift devC devF dCurv := by
  unfold dKc; rw [kCov_eq]
theorem arc_lt (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1 / 10) : Real.arctan 0.08 + d < π / 2 := by
  have : Real.arctan 0.08 ≤ π / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by norm_num)
  linarith [Real.two_le_pi]
theorem hsmC : 0.08 + devC.d1 ≤ tanAdd coneFam.s0 devC.d1 := by
  rw [s0_c]; exact add_le_tanAdd (by norm_num) (by norm_num [devC]) (arc_lt _ (by norm_num [devC]) (by norm_num [devC]))
theorem hsmF : 0.08 + devF.d1 ≤ tanAdd farFam.s0 devF.d1 := by
  rw [show farFam.s0 = 0.08 by norm_num [farFam]]
  exact add_le_tanAdd (by norm_num) (by norm_num [devF]) (arc_lt _ (by norm_num [devF]) (by norm_num [devF]))

theorem TauData.seg3 (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) (a b : ℝ) (ha : -C.X ≤ a) (hab : a ≤ b) (hb : b ≤ C.X)
    (hr : ∀ x ∈ Icc a b, 252 ≤ PhiC S B γ C um up τ x ∧ PhiC S B γ C um up τ x ≤ 340)
    (hlen : 50 * (b - a) ≤ lenC300) :
    ∫ x in a..b, f3C γ C B um up τ x ≤ piece 50 (sCovDrift devC devF dAng)
      (kCovCDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenC300 ^ 2 := by
  obtain ⟨hl, -, hCL, -, hσ, hτσ, -⟩ := T.basic
  have hcuts := regions_cuts
  have h300I : (300 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have := memberSegment T.H3 hσ hab ha hb (fun x hx u hu hxu => by
      refine hY_of T.hP hs T.H3.hcz h300I T.hL3 (Lr := 50) (AM := AX300) (d0 := 0.00227) ?_
      rw [T.ptu hu hxu, ← h300_eq, abs_le]
      have := hr x hx
      constructor <;> linarith [hcuts.1, hcuts.2.2.1])
    hsc_eq hkc_eq hsmC (smc_bounds.2.trans (by norm_num)) T.hd3 (by norm_num [devC]) hl (by norm_num)
    (by norm_num) hCL T.hL3 hlen
  rwa [hτσ] at this

theorem TauData.seg38 (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) (a b : ℝ) (ha : -C.X ≤ a) (hab : a ≤ b) (hb : b ≤ C.X)
    (hr : ∀ x ∈ Icc a b, 340 ≤ PhiC S B γ C um up τ x ∧ PhiC S B γ C um up τ x ≤ 420)
    (hlen : 50 * (b - a) ≤ lenC380) :
    ∫ x in a..b, f3C γ C B um up τ x ≤ piece 50 (sCovDrift devC devF dAng)
      (kCovCDrift devC devF dCurv) 50 coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenC380 ^ 2 := by
  obtain ⟨hl, -, hCL, -, hσ, hτσ, -⟩ := T.basic
  have hcuts := regions_cuts
  have h380I : (380 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have := memberSegment T.H38 hσ hab ha hb (fun x hx u hu hxu => by
      refine hY_of T.hP hs T.H38.hcz h380I T.hL38 (Lr := 50) (AM := AXcone) (d0 := 0.00227) ?_
      rw [T.ptu hu hxu, ← h380_eq, abs_le]
      have := hr x hx
      constructor <;> linarith [hcuts.2.2.2.1, hcuts.2.2.2.2.1])
    hsc_eq hkc_eq hsmC (smc_bounds.2.trans (by norm_num)) T.hd38 (by norm_num [devC]) hl (by norm_num)
    (by norm_num) hCL T.hL38 hlen
  rwa [hτσ] at this

theorem TauData.seg49 (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) (a b : ℝ) (ha : -C.X ≤ a) (hab : a ≤ b) (hb : b ≤ C.X)
    (hr : ∀ x ∈ Icc a b, 420 ≤ PhiC S B γ C um up τ x)
    (hlen : 50 * (b - a) ≤ lenC490) :
    ∫ x in a..b, f3C γ C B um up τ x ≤ piece 50 (sCovDrift devC devF dAng)
      (kCovCDrift devC devF dCurv) 113 farFam.n3 devF.d3 (tanAdd farFam.s0 devF.d1) lenC490 ^ 2 := by
  obtain ⟨hl, -, hCL, -, hσ, hτσ, -⟩ := T.basic
  have hcuts := regions_cuts
  have hhi := cone_hi
  have hyc := T.hyc
  have h490I : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have := memberSegment T.H49 hσ hab ha hb (fun x hx u hu hxu => by
      refine hY_of T.hP hs T.H49.hcz h490I T.hL49 (Lr := 113) (AM := AX490) (d0 := 0.00093) ?_
      rw [T.ptu hu hxu, ← h490_eq, abs_le]
      have h1 := hr x hx
      have hxI : x ∈ Icc (-C.X) C.X := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 := (abs_le.1 (T.psi hxI).2).2
      constructor <;> linarith [hcuts.2.2.2.2.2, hyc.2])
    hsc_eq hkc_eq hsmF (smf_bounds.2.trans (by norm_num)) T.hd49 (by norm_num [devF]) hl (by norm_num)
    (by norm_num) hCL T.hL49 hlen
  rwa [hτσ] at this

/-- `s = 1`: strip, 300, 380, 490 from left to right. -/
theorem branch_pos {X yc nS P3 P38 P49 : ℝ} {f ψ Φ : ℝ → ℝ} {SP : Set ℝ} (hX : X = 3)
    (hyc : yc ∈ Icc (300 : ℝ) 380) (hf : ContinuousOn f (Icc (-X) X)) (hψS : StrictMonoOn ψ (Icc (-X) X))
    (hψm : ∀ x1 ∈ Icc (-X) X, ∀ x2 ∈ Icc (-X) X, x1 ≤ x2 → 48.5 * (x2 - x1) ≤ ψ x2 - ψ x1)
    (hcut : ∀ v : ℝ, -145 ≤ v → v ≤ 145 → ∃ x ∈ Icc (-X) X, ψ x = v)
    (hxlo : ∀ x ∈ Icc (-X) X, 40 ≤ ψ x → 0.7 ≤ x)
    (hΦ : ∀ x ∈ Icc (-X) X, Φ x = yc + ψ x) (hlow : ∀ x ∈ Icc (-X) X, Rlo + 1 ≤ Φ x)
    (hSP : SP = {x | x ∈ Icc (-X) X ∧ (Rlo + 1 ≤ Φ x ∧ Φ x < 252)})
    (hUi : ∫ x in (-X)..X, SP.indicator f x ≤ nS ^ 2)
    (seg3 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 252 ≤ Φ x ∧ Φ x ≤ 340) →
      50 * (b - a) ≤ lenC300 → ∫ x in a..b, f x ≤ P3 ^ 2)
    (seg38 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 340 ≤ Φ x ∧ Φ x ≤ 420) →
      50 * (b - a) ≤ lenC380 → ∫ x in a..b, f x ≤ P38 ^ 2)
    (seg49 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 420 ≤ Φ x) →
      50 * (b - a) ≤ lenC490 → ∫ x in a..b, f x ≤ P49 ^ 2) :
    ∫ x in (-X)..X, f x ≤ nS ^ 2 + P3 ^ 2 + P38 ^ 2 + P49 ^ 2 := by
  obtain ⟨x1, hx1, e1⟩ := hcut (252 - yc) (by linarith [hyc.2]) (by linarith [hyc.1])
  obtain ⟨x2, hx2, e2⟩ := hcut (340 - yc) (by linarith [hyc.2]) (by linarith [hyc.1])
  obtain ⟨x3, hx3, e3⟩ := hcut (420 - yc) (by linarith [hyc.2]) (by linarith [hyc.1])
  have h12 : x1 ≤ x2 := (hψS.le_iff_le hx1 hx2).1 (by linarith)
  have h23 : x2 ≤ x3 := (hψS.le_iff_le hx2 hx3).1 (by linarith)
  have hmono := hψS.monotoneOn
  have hstrip : SP = Ico (-X) x1 := by
    rw [hSP]; ext x
    constructor
    · rintro ⟨hxI, -, h4⟩
      refine ⟨hxI.1, ?_⟩
      by_contra hc; push Not at hc
      have := hmono hx1 hxI hc
      rw [hΦ x hxI] at h4
      linarith
    · rintro ⟨h1, h2⟩
      have hxI : x ∈ Icc (-X) X := ⟨h1, by linarith [hx1.2]⟩
      refine ⟨hxI, hlow x hxI, ?_⟩
      have := hψS hxI hx1 h2
      rw [hΦ x hxI]; linarith
  have b1 : ∫ x in (-X)..x1, f x ≤ nS ^ 2 := by
    rw [← strip_lo hf hx1.1 hx1.2, ← hstrip]; exact hUi
  have b2 := seg3 x1 x2 hx1.1 h12 hx2.2 (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx.1, hx1.1], by linarith [hx.2, hx2.2]⟩
    have := hmono hx1 hxI hx.1; have := hmono hxI hx2 hx.2
    rw [hΦ x hxI]; constructor <;> linarith) (by
    have := hψm x1 hx1 x2 hx2 h12; norm_num [lenC300]; linarith)
  have b3 := seg38 x2 x3 hx2.1 h23 hx3.2 (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx.1, hx2.1], by linarith [hx.2, hx3.2]⟩
    have := hmono hx2 hxI hx.1; have := hmono hxI hx3 hx.2
    rw [hΦ x hxI]; constructor <;> linarith) (by
    have := hψm x2 hx2 x3 hx3 h23; norm_num [lenC380]; linarith)
  have hx3lo : 0.7 ≤ x3 := hxlo x3 hx3 (by linarith [hyc.2])
  have b4 := seg49 x3 X hx3.1 hx3.2 le_rfl (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx.1, hx3.1], hx.2⟩
    have := hmono hx3 hxI hx.1
    rw [hΦ x hxI]; linarith) (by rw [hX]; norm_num [lenC490]; linarith)
  have := l2_split hf hx1.1 h12 h23 hx3.2 b1 b2 b3 b4
  linarith

/-- `s = −1`: 490, 380, 300, strip from left to right. -/
theorem branch_neg {X yc nS P3 P38 P49 : ℝ} {f ψ Φ : ℝ → ℝ} {SP : Set ℝ} (hX : X = 3)
    (hyc : yc ∈ Icc (300 : ℝ) 380) (hf : ContinuousOn f (Icc (-X) X)) (hψS : StrictMonoOn ψ (Icc (-X) X))
    (hψm : ∀ x1 ∈ Icc (-X) X, ∀ x2 ∈ Icc (-X) X, x1 ≤ x2 → 48.5 * (x2 - x1) ≤ ψ x2 - ψ x1)
    (hcut : ∀ v : ℝ, -145 ≤ v → v ≤ 145 → ∃ x ∈ Icc (-X) X, ψ x = v)
    (hxhi : ∀ x ∈ Icc (-X) X, ψ x ≤ -40 → x ≤ -0.7)
    (hΦ : ∀ x ∈ Icc (-X) X, Φ x = yc - ψ x) (hlow : ∀ x ∈ Icc (-X) X, Rlo + 1 ≤ Φ x)
    (hSP : SP = {x | x ∈ Icc (-X) X ∧ (Rlo + 1 ≤ Φ x ∧ Φ x < 252)})
    (hUi : ∫ x in (-X)..X, SP.indicator f x ≤ nS ^ 2)
    (seg3 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 252 ≤ Φ x ∧ Φ x ≤ 340) →
      50 * (b - a) ≤ lenC300 → ∫ x in a..b, f x ≤ P3 ^ 2)
    (seg38 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 340 ≤ Φ x ∧ Φ x ≤ 420) →
      50 * (b - a) ≤ lenC380 → ∫ x in a..b, f x ≤ P38 ^ 2)
    (seg49 : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → (∀ x ∈ Icc a b, 420 ≤ Φ x) →
      50 * (b - a) ≤ lenC490 → ∫ x in a..b, f x ≤ P49 ^ 2) :
    ∫ x in (-X)..X, f x ≤ nS ^ 2 + P3 ^ 2 + P38 ^ 2 + P49 ^ 2 := by
  obtain ⟨x1, hx1, e1⟩ := hcut (yc - 420) (by linarith [hyc.1, hyc.2]) (by linarith [hyc.1, hyc.2])
  obtain ⟨x2, hx2, e2⟩ := hcut (yc - 340) (by linarith [hyc.1, hyc.2]) (by linarith [hyc.1, hyc.2])
  obtain ⟨x3, hx3, e3⟩ := hcut (yc - 252) (by linarith [hyc.1, hyc.2]) (by linarith [hyc.1, hyc.2])
  have h12 : x1 ≤ x2 := (hψS.le_iff_le hx1 hx2).1 (by linarith)
  have h23 : x2 ≤ x3 := (hψS.le_iff_le hx2 hx3).1 (by linarith)
  have hmono := hψS.monotoneOn
  have hstrip : SP = Ioc x3 X := by
    rw [hSP]; ext x
    constructor
    · rintro ⟨hxI, -, h4⟩
      refine ⟨?_, hxI.2⟩
      by_contra hc; push Not at hc
      have := hmono hxI hx3 hc
      rw [hΦ x hxI] at h4
      linarith
    · rintro ⟨h1, h2⟩
      have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx3.1], h2⟩
      refine ⟨hxI, hlow x hxI, ?_⟩
      have := hψS hx3 hxI h1
      rw [hΦ x hxI]; linarith
  have b4 : ∫ x in x3..X, f x ≤ nS ^ 2 := by
    rw [← strip_hi hf hx3.1 hx3.2, ← hstrip]; exact hUi
  have b3 := seg3 x2 x3 hx2.1 h23 hx3.2 (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx.1, hx2.1], by linarith [hx.2, hx3.2]⟩
    have := hmono hx2 hxI hx.1; have := hmono hxI hx3 hx.2
    rw [hΦ x hxI]; constructor <;> linarith) (by
    have := hψm x2 hx2 x3 hx3 h23; norm_num [lenC300]; linarith)
  have b2 := seg38 x1 x2 hx1.1 h12 hx2.2 (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨by linarith [hx.1, hx1.1], by linarith [hx.2, hx2.2]⟩
    have := hmono hx1 hxI hx.1; have := hmono hxI hx2 hx.2
    rw [hΦ x hxI]; constructor <;> linarith) (by
    have := hψm x1 hx1 x2 hx2 h12; norm_num [lenC380]; linarith)
  have hx1hi : x1 ≤ -0.7 := hxhi x1 hx1 (by linarith [hyc.2])
  have b1 := seg49 (-X) x1 le_rfl hx1.1 hx1.2 (fun x hx => by
    have hxI : x ∈ Icc (-X) X := ⟨hx.1, by linarith [hx.2, hx1.2]⟩
    have := hmono hxI hx1 hx.2
    rw [hΦ x hxI]; linarith) (by rw [hX]; norm_num [lenC490]; linarith)
  have := l2_split hf hx1.1 h12 h23 hx3.2 b1 b2 b3 b4
  linarith

/-- **The `L²` bound at one cylinder time.** -/
theorem cone_l2 (T : TauData S I γ θ₀ B τ' s hs yc C um up M3 M38 M49 um3 up3 um38 up38 um49 up49
    ac bc a3 b3 a38 b38 a49 b49 τ) {nS : ℝ}
    (hUi : ∫ x in (-C.X)..C.X, (stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τ).indicator
      (fun x => dx C.X (graphFn γ C B.t1 um up) 3 τ x ^ 2) x ≤ nS ^ 2) :
    ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 τ x ^ 2 ≤ coneK3_2 devC devF nS ^ 2 := by
  obtain ⟨-, -, -, hCX, -, -, -⟩ := T.basic
  obtain ⟨hψS, hψm, hcut, hxlo, hxhi⟩ := psiProps T
  have hyc := T.hyc
  have hgS : ContDiffOn ℝ ∞ (fun x => graphFn γ C B.t1 um up (τ, x)) (Icc (-C.X) C.X) :=
    slice_smooth T.H3.hγ T.H3.hsub T.hlt T.hJ T.hτ
  have hf : ContinuousOn (f3C γ C B um up τ) (Icc (-C.X) C.X) :=
    (hgS.continuousOn_iteratedDerivWithin (m := 3) (WithTop.coe_le_coe.2 le_top)
      (uniqueDiffOn_Icc (by linarith [C.X_pos]))).pow 2
  have hlow : ∀ x ∈ Icc (-C.X) C.X, Rlo + 1 ≤ PhiC S B γ C um up τ x := fun x hx => by
    have := (abs_le.1 (T.psi hx).2).1
    have hA : AXcone = 0.09308 := rfl
    rw [hA] at this
    norm_num [Rlo]; linarith [hyc.1]
  have hSP : stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τ =
      {x | x ∈ Icc (-C.X) C.X ∧ (Rlo + 1 ≤ PhiC S B γ C um up τ x ∧ PhiC S B γ C um up τ x < 252)} := rfl
  unfold coneK3_2
  rw [Real.sq_sqrt (by positivity)]
  rcases hs with hs1 | hs1
  · subst hs1
    have hΦ : ∀ x ∈ Icc (-C.X) C.X, PhiC S B γ C um up τ x = yc + psiC S B γ 1 C um up τ x := fun x hx => by
      have := (T.psi hx).1; simp only [PhiC, psiC]; linarith
    exact branch_pos hCX hyc hf hψS hψm hcut hxlo hΦ hlow hSP hUi T.seg3 T.seg38 T.seg49
  · subst hs1
    have hΦ : ∀ x ∈ Icc (-C.X) C.X, PhiC S B γ C um up τ x = yc - psiC S B γ (-1) C um up τ x := fun x hx => by
      have := (T.psi hx).1; simp only [PhiC, psiC]; linarith
    exact branch_neg hCX hyc hf hψS hψm hcut hxhi hΦ hlow hSP hUi T.seg3 T.seg38 T.seg49

end tau

end CWFlow.Hairclip.Zone3V2.Cone
