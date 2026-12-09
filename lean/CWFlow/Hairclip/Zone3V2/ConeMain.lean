import CWFlow.Hairclip.Zone3V2.ConeMk
import CWFlow.Hairclip.Zone3V2.Cover

/-!
# Zone III v2, unit Z5a: proof of `h6GeomCone_v2_statement` (the cone regime of Z5)

Unit Z5AP (`TAKEOVER/Z5AP/`). For a cone member `C` (centre `ϑ₁(y_c)`, `y_c ∈ [300, 380]`) we take its B4 arc
`(um, up)` (from `memberDev_cone'`) and prove, at every cylinder time `τ` and every `x ∈ [−3, 3]`:

* the point `p` over `x` has hand-off ray coordinate `Ŷ = Yh(p)` with `|Ŷ − y_c| ≤ 150 + 37.6135·AX_cone`
  (`xiE_range`, `Glue.eta_cone`, `axis_sign` with `AxisAngles`), so `146 ≤ Ŷ ≤ Y490hi`;
* `Ŷ < 252`: `p` is in the v2 strip, bounds `(sS, kS)` from `UFineStrip`;
* `Ŷ ∈ [252, 340]`, `[340, 420]`, `[420, Y490hi]`: `p` lies on the arc of member 300 / 380 / far 490 within
  `|x_m| ≤ 1` (`Cover.regions_cuts`, `Cover.cone_base_hi`), bounds `sCovDrift`, `(1 + sCovDrift²)^{3/2} kCovCDrift`
  (`memberCase`);
* `L²`: `[−3, 3]` splits at the points where `Ŷ = 252, 340, 420` (the order depends on the orientation sign `s`)
  into the strip segment (`UFineStrip`'s indicator integral) and three member segments (`memberSegment`, lengths
  `≤ 100, 85, 115` in units `λ₁`), so `∫ h_xxx² ≤ nS² + P₃₀₀² + P₃₈₀² + P₄₉₀² = coneK3_2²`.

When `t = t₁` the bounds are the (H5) data of `C` itself.

No `hϑc` premise is needed: nothing in the cone regime uses the ray chart at times `> t₁` (the strip and the member
regions are plane sets, and the member arcs meet `J_C` from a common `t₁` chart point).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

/-! ### Numbers -/

theorem s0_c : coneFam.s0 = 0.08 := by norm_num [coneFam]

theorem dA_le : max devC.d1 devF.d1 + dAng ≤ 1 / 10 := by norm_num [devC, devF, dAng]

theorem sCov_eq : Real.tan (Real.arctan 0.08 + (max devC.d1 devF.d1 + dAng)) = sCovDrift devC devF dAng := by
  unfold sCovDrift tanAdd; rw [s0_c]

theorem kCov_eq : p32 (sq1 0.08) * coneFam.m2 + (max devC.d2 (coneFam.Lrel / farFam.Lrel * devF.d2) + dCurv) =
    kCovCDrift devC devF dCurv := by
  unfold kCovCDrift kCovC; rw [s0_c]; ring

theorem sCov_ge : 0.08 ≤ sCovDrift devC devF dAng := by
  have h := add_le_tanAdd (s := 0.08) (d := max devC.d1 devF.d1 + dAng) (by norm_num)
    (by norm_num [devC, devF, dAng]) (by
      have h1 : Real.arctan 0.08 ≤ π / 4 := by
        rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by norm_num)
      have := dA_le
      linarith [Real.two_le_pi])
  rw [← sCov_eq]
  unfold tanAdd at h
  have : (0 : ℝ) ≤ max devC.d1 devF.d1 + dAng := by norm_num [devC, devF, dAng]
  linarith

theorem one_le_p32sq1 (x : ℝ) : 1 ≤ p32 (sq1 x) := by
  unfold p32 sq1
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : 1 ≤ √(1 + x ^ 2) := by have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_one] at this
  nlinarith

theorem kCov_ge : 0.03 ≤ p32 (sq1 (sCovDrift devC devF dAng)) * kCovCDrift devC devF dCurv := by
  rw [← kCov_eq]
  have h1 := one_le_p32sq1 (sCovDrift devC devF dAng)
  have h2 := one_le_p32sq1 0.08
  have hm2 : coneFam.m2 = 0.03 := by norm_num [coneFam]
  have h3 : 0 ≤ max devC.d2 (coneFam.Lrel / farFam.Lrel * devF.d2) + dCurv := by
    norm_num [devC, devF, dCurv, coneFam, farFam]
  rw [hm2]
  nlinarith

theorem K3_ge (nS : ℝ) : 0.004 ≤ coneK3_2 devC devF nS := by
  unfold coneK3_2
  set P := piece 50 (sCovDrift devC devF dAng) (kCovCDrift devC devF dCurv) 50 coneFam.n3 devC.d3
    (tanAdd coneFam.s0 devC.d1) lenC300
  have hP : 0.004 ≤ P := by
    simp only [P, piece]
    have hs := sCov_ge
    have hsm := smc_bounds.1
    have h1 : 1 ≤ sq1 (sCovDrift devC devF dAng) := by unfold sq1; nlinarith [sq_nonneg (sCovDrift devC devF dAng)]
    have h2 : 1 ≤ √(√(sq1 (tanAdd coneFam.s0 devC.d1))) := by
      have : 1 ≤ sq1 (tanAdd coneFam.s0 devC.d1) := by
        unfold sq1; nlinarith [sq_nonneg (tanAdd coneFam.s0 devC.d1)]
      have h3 : 1 ≤ √(sq1 (tanAdd coneFam.s0 devC.d1)) := by
        have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_one] at this
      have := Real.sqrt_le_sqrt h3; rwa [Real.sqrt_one] at this
    have hp : p32 ((50 : ℝ) / 50) = 1 := by norm_num [p32]
    rw [hp]
    have hn : coneFam.n3 + devC.d3 = 0.027915 := by norm_num [coneFam, devC]
    rw [hn]
    have h4 : 0 ≤ 3 * (sCovDrift devC devF dAng + tanAdd coneFam.s0 devC.d1) * kCovCDrift devC devF dCurv ^ 2 *
        √(lenC300 / 50) := by positivity
    have h5 : 0.027915 ≤ √(√(sq1 (tanAdd coneFam.s0 devC.d1))) * 1 * 0.027915 := by nlinarith
    have h6 : 1 ≤ sq1 (sCovDrift devC devF dAng) ^ 2 := by nlinarith
    nlinarith
  have hP0 : 0 ≤ P := by linarith
  calc (0.004 : ℝ) ≤ P := hP
    _ = √(P ^ 2) := (Real.sqrt_sq hP0).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by
        have := sq_nonneg nSLit
        nlinarith [sq_nonneg nS, sq_nonneg (piece 50 (sCovDrift devC devF dAng) (kCovCDrift devC devF dCurv) 50
          coneFam.n3 devC.d3 (tanAdd coneFam.s0 devC.d1) lenC380), sq_nonneg (piece 50 (sCovDrift devC devF dAng)
          (kCovCDrift devC devF dCurv) 113 farFam.n3 devF.d3 (tanAdd farFam.s0 devF.d1) lenC490)])


/-- `dA = max d₁ + 1.6·10⁻⁵`. -/
def dAc : ℝ := max devC.d1 devF.d1 + dAng
/-- `dK = max(d₂^c, (50/113) d₂^f) + 8·10⁻⁵`. -/
def dKc : ℝ := max devC.d2 (coneFam.Lrel / farFam.Lrel * devF.d2) + dCurv

/-! ### Two identities in the hand-off frame -/

section frame

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem Ed_abs (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) (z w : ℂ) :
    |(dCyl S B s hs).xi z - (dCyl S B s hs).xi w| = B.lam1 * |Yh S B z - Yh S B w| := by
  have hl := pd_lam1 hP
  rw [dCyl_xi hl hs, dCyl_xi hl hs, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hl]
  have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [this, one_mul]

theorem hY_of (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) {M : Cyl} {ym Lr AM d0 : ℝ}
    (hz : M.z0 = γ (B.t1, B.ϑ₁ ym)) (hym : ym ∈ Icc yG0 700) (hML : M.L = Lr * B.lam1) {z : ℂ}
    (h : |Yh S B z - ym| ≤ Lr * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM)) :
    |(dCyl S B s hs).xi z - (dCyl S B s hs).xi M.z0| ≤ M.L * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM) := by
  have hl := pd_lam1 hP
  rw [Ed_abs hP hs, hz, Yh_chart hP hym, hML]
  calc B.lam1 * |Yh S B z - ym| ≤ B.lam1 * (Lr * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM)) :=
        mul_le_mul_of_nonneg_left h hl.le
    _ = _ := by ring

theorem psi_eq (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) {C : Cyl} {yc : ℝ}
    (hz : C.z0 = γ (B.t1, B.ϑ₁ yc)) (hyc : yc ∈ Icc yG0 700) (hCL : C.L = 50 * B.lam1) (x v : ℝ) :
    s * (Yh S B (cylPt C x v) - yc) =
      50 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re - v * (C.e * conj ((s : ℂ) * S.rayDir)).im) := by
  have hl := pd_lam1 hP
  have h1 := xiE_sub (dCyl S B s hs) C (cylPt C x v)
  obtain ⟨hx1, hx2⟩ := xi_cylPt C x v
  rw [hx1, hx2, dCyl_xi hl hs, dCyl_xi hl hs, hz, Yh_chart hP hyc, hCL] at h1
  have hE : (dCyl S B s hs).e = (s : ℂ) * S.rayDir := rfl
  rw [hE] at h1
  have : B.lam1 * (s * (Yh S B (cylPt C x v) - yc)) = B.lam1 *
      (50 * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re - v * (C.e * conj ((s : ℂ) * S.rayDir)).im)) := by
    linear_combination h1
  exact mul_left_cancel₀ hl.ne' this

end frame

end CWFlow.Hairclip.Zone3V2.Cone
