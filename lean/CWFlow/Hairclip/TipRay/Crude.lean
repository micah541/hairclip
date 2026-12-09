import CWFlow.Hairclip.TipRay.Gen

/-!
# TipRay A2 (`DESIGN1.md` §2.2): crude level-0 tip↔ray transfer at a member time (the BeBox consumer)

At one time `τ` with the members GS, G, `Ymax(τ) ≥ 700` and `|α| ≤ 2.5·10⁻⁴`, on `x ∈ [34.25, 60]`:
`w′(x) = u′ − P(x)`, `P(x) = d(y_x) + U(y_x)`, `y_x = x − yShift` (`trc_slow_jets`), and `f(Y) = v_A(Y) + U(Y)`
at the matched ray point `Y = rayY(Ψ(x, u(x)))` (`tip_ray_first_gen`), so
`w′(x) = v_A(Y) − d(y_x) − (U(y_x) − U(Y)) + (u′ − f(Y))`, with `Y, y_x ∈ [28, 60]`.

* `trc_level1_core`: `|u′ − f| ≤ 10⁻⁵` from the level-1 identity with the member slope box `|f| ≤ 0.11`
  (`(0.11·6.1·10⁻⁵ + 1.0001·10⁻⁶ + 0.0121·10⁻⁶)/0.98 = 7.88·10⁻⁶`).
* `Uprof_lip_b1c`: `|U(α, a) − U(α, b)| ≤ 6.7·10⁻⁴ |a − b|` for `|α| ≤ 2.5·10⁻⁴` (`c_U p·2.5·10⁻⁴·2 = 6.69·10⁻⁴`).
* `be0_of_s0`: `|w′(x)| ≤ r·0.0153 + 1.1·10⁻⁵` (`6.7·10⁻⁴·1.1·10⁻³ = 7.4·10⁻⁷ ≤ 10⁻⁶`).

No smooth representative is needed: `tip_ray_key` is stated with `derivWithin u`.

Provenance: `DESIGN1.md` §2.2 (A2), §0 D1; records `writeup/lean_wp/TAKEOVER/W1A/`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift Glue

/-- Numeric level 1 with the member slope box `|f| ≤ 0.11`: `|u′ − f| ≤ 10⁻⁵` (true `≤ 7.88·10⁻⁶`). -/
theorem trc_level1_core {F rY rH al u1 : ℝ} (hkey : F * (al * rY - u1 * rH) = al * rH + u1 * rY)
    (hF : |F| ≤ 0.11) (hrY : 0.99 ≤ rY) (hrY1 : rY ≤ 1) (hrH : |rH| ≤ 1e-6) (hal : |al - 1| ≤ 6.1e-5) :
    |u1 - F| ≤ 1e-5 := by
  have hFrH : |F * rH| ≤ 0.11 * 1e-6 := trc_abs_mul_le hF hrH
  have hden : 0.98 ≤ rY + F * rH := by linarith [(abs_le.1 hFrH).1]
  have hrY' : |rY| ≤ 1 := abs_le.2 ⟨by linarith, hrY1⟩
  have hal1 : |al| ≤ 1.0001 := by
    have := abs_le.1 hal; exact abs_le.2 ⟨by linarith, by linarith⟩
  have he : (u1 - F) * (rY + F * rH) = F * rY * (al - 1) - al * rH - F * F * rH := by
    linear_combination (-1 : ℝ) * hkey
  have hb : |F * rY * (al - 1) - al * rH - F * F * rH| ≤ 7.73e-6 :=
    (trc_abs_sub_le (trc_abs_sub_le (trc_abs_mul_le (trc_abs_mul_le hF hrY') hal) (trc_abs_mul_le hal1 hrH))
      (trc_abs_mul_le (trc_abs_mul_le hF hF) hrH)).trans (by norm_num)
  rw [← he, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < rY + F * rH)] at hb
  have h2 := mul_le_mul_of_nonneg_left hden (abs_nonneg (u1 - F))
  linarith

/-- `|U′(α, y)| ≤ 6.7·10⁻⁴` for `|α| ≤ 2.5·10⁻⁴`, `0 < y ≤ 700` (`1.3056·2.5·10⁻⁴·1.0246·2 = 6.689·10⁻⁴`). -/
theorem abs_dUprof_le_b1c {α y : ℝ} (hα : |α| ≤ 2.5e-4) (hy0 : 0 < y) (hy : y ≤ 700) :
    |cU * α * (pExp * y ^ (pExp - 1))| ≤ 6.7e-4 := by
  have hz := trc_rpow_le_two hy0 hy
  have hz0 : 0 ≤ y ^ (pExp - 1) := Real.rpow_nonneg hy0.le _
  rw [show cU * α * (pExp * y ^ (pExp - 1)) = (cU * pExp) * (α * y ^ (pExp - 1)) by ring, abs_mul,
    abs_of_pos (by norm_num [cU, pExp] : (0 : ℝ) < cU * pExp), abs_mul, abs_of_nonneg hz0]
  have h1 : |α| * y ^ (pExp - 1) ≤ 2.5e-4 * 2 :=
    mul_le_mul hα hz hz0 (by norm_num)
  have h2 : cU * pExp * (|α| * y ^ (pExp - 1)) ≤ cU * pExp * (2.5e-4 * 2) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num [cU, pExp])
  have h3 : cU * pExp * (2.5e-4 * 2) ≤ 6.7e-4 := by norm_num [cU, pExp]
  linarith

/-- `|U(α, a) − U(α, b)| ≤ 6.7·10⁻⁴·|a − b|` for `|α| ≤ 2.5·10⁻⁴`, `a, b ∈ [14, 700]` (B1(c) level of `α`). -/
theorem Uprof_lip_b1c {α a b : ℝ} (hα : |α| ≤ 2.5e-4) (ha : a ∈ Icc (14 : ℝ) 700) (hb : b ∈ Icc (14 : ℝ) 700) :
    |Uprof α a - Uprof α b| ≤ 6.7e-4 * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Uprof α)
    (f' := fun z => cU * α * (pExp * z ^ (pExp - 1))) (C := 6.7e-4)
    (fun z hz => (hasDerivAt_Uprof α (by linarith [hz.1])).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact abs_dUprof_le_b1c hα (by linarith [hz.1]) hz.2)
    (convex_Icc (14 : ℝ) 700) hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- **Crude level-0 transfer at one time.** Generic `BSData`; premises are the members GS, G at `τ`,
`Ymax(τ) ≥ 700`, `|α(τ)| ≤ 2.5·10⁻⁴`, the slope box `|f| ≤ 0.11` and the sum bound `|v_A| + |d| ≤ r·0.0153` on
`[28, 60]`, and shrinker numbers. Conclusion: `|w′| ≤ r·0.0153 + 1.1·10⁻⁵` on `[34.25, 60]`. -/
theorem be0_of_s0 (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    {Ds : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ r : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I)
    (hGS : MemGS S γ θ₀ B τ) (hG : MemG S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ 2.5e-4)
    (hf0 : ∀ y ∈ Icc (28 : ℝ) 60, |B.f τ y| ≤ 0.11)
    (hs0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| + |dProf Ds (B.alpha τ) y'| ≤ r * 0.0153) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w Ds τ) x| ≤ r * 0.0153 + 1.1e-5 := by
  intro x hx
  have hc : Differentiable ℝ ((B.P τ).curve γ) := (curve_contDiff hγ ht).differentiable (by simp)
  obtain ⟨htip, -, hk, hd⟩ := hGS
  have hch := hG.1
  have hu61 := abs_le_61_of_gs S hN htip.u_contDiffOn hk hd
  obtain ⟨hYI, hYb, hkey⟩ := tip_ray_first_gen S hN hC hc hch hYm hu61 x hx
  have hxX : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; exact hx.2⟩
  have hys1 : yShift ≤ 2.25 := by norm_num [yShift]
  have hys2 : 2.249 ≤ yShift := by norm_num [yShift]
  set u := B.uAt τ with hudef
  set α := B.alpha τ with hαdef
  set Y := S.rayY (S.Psi x (u x)) with hYdef
  set u1 := derivWithin u (Icc (-XS) XS) x with hu1def
  -- level 1: `|u′ − f(Y)| ≤ 10⁻⁵`
  have hkey' : B.f τ Y * (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) - u1 * S.rayH (S.T x)) =
      GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + u1 * S.rayY (S.T x) := hkey
  have hF : |B.f τ Y| ≤ 0.11 := hf0 Y ⟨by linarith [hYI.1], by linarith [hYI.2]⟩
  obtain ⟨hk0, -, hrH, -⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
  have hrY := (hR.2 x ⟨by linarith [hx.1], hx.2⟩).1
  have hrY1 : S.rayY (S.T x) ≤ 1 := (le_abs_self _).trans ((abs_rayY_le S _).trans (S.norm_T x).le)
  have hal : |GraphOp.alG (S.k x) (u x) - 1| ≤ 6.1e-5 := by
    have h1 : |S.k x * u x| ≤ 1e-6 * 61 := trc_abs_mul_le hk0 (hu61 x hxX)
    rw [show GraphOp.alG (S.k x) (u x) - 1 = -(S.k x * u x) by unfold GraphOp.alG; ring, abs_neg]
    exact h1.trans (by norm_num)
  have h1 : |u1 - B.f τ Y| ≤ 1e-5 := trc_level1_core hkey' hF hrY hrY1 hrH hal
  -- `w′ = u′ − α ψ̂₃′ − α² ĥ₂′`
  have hψd : Differentiable ℝ Ds.psi3 := Ds.psi3_contDiff.differentiable (by norm_num)
  have hhd : Differentiable ℝ Ds.h2 := Ds.h2_contDiff.differentiable (by norm_num)
  have hud : HasDerivWithinAt u u1 (Icc (-XS) XS) x :=
    (htip.u_contDiffOn.differentiableOn (by norm_num) x hxX).hasDerivWithinAt
  have hwd : HasDerivWithinAt (wOf Ds α u) (u1 - α * deriv Ds.psi3 x - α ^ 2 * deriv Ds.h2 x)
      (Icc (-XS) XS) x :=
    (hud.sub ((hψd x).hasDerivAt.hasDerivWithinAt.const_mul α)).sub
      ((hhd x).hasDerivAt.hasDerivWithinAt.const_mul (α ^ 2))
  have hwD1 : wD1 (B.w Ds τ) x = u1 - α * deriv Ds.psi3 x - α ^ 2 * deriv Ds.h2 x :=
    hwd.derivWithin (uniqueDiffOn_Icc (by norm_num [XS]) x hxX)
  obtain ⟨hsj, -, -⟩ := trc_slow_jets Ds α (show 0 < x - yShift by linarith [hx.1])
  -- the four pieces
  have hyx : x - yShift ∈ Icc (28 : ℝ) 60 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hY28 : Y ∈ Icc (28 : ℝ) 60 := ⟨by linarith [hYI.1], by linarith [hYI.2]⟩
  have hs := hs0 Y hY28 (x - yShift) hyx
  have hU : |Uprof α Y - Uprof α (x - yShift)| ≤ 6.7e-4 * |Y - (x - yShift)| :=
    Uprof_lip_b1c hα ⟨by linarith [hY28.1], by linarith [hY28.2]⟩ ⟨by linarith [hyx.1], by linarith [hyx.2]⟩
  have hU' : |Uprof α Y - Uprof α (x - yShift)| ≤ 1e-6 :=
    hU.trans ((mul_le_mul_of_nonneg_left hYb (by norm_num)).trans (by norm_num))
  have e : wD1 (B.w Ds τ) x = (u1 - B.f τ Y) + B.vA τ Y + (Uprof α Y - Uprof α (x - yShift)) -
      dProf Ds α (x - yShift) := by
    rw [hwD1, show u1 - α * deriv Ds.psi3 x - α ^ 2 * deriv Ds.h2 x =
      u1 - (α * deriv Ds.psi3 x + α ^ 2 * deriv Ds.h2 x) by ring, hsj]
    show _ = (u1 - B.f τ Y) + (B.f τ Y - Uprof α Y) + _ - _
    ring
  rw [e]
  have := trc_abs_sub_le (trc_abs_add_le (trc_abs_add_le h1 (le_refl |B.vA τ Y|)) hU')
    (le_refl |dProf Ds α (x - yShift)|)
  linarith

/-- info: 'CWFlow.Hairclip.TipRay.trc_level1_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trc_level1_core

/-- info: 'CWFlow.Hairclip.TipRay.Uprof_lip_b1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uprof_lip_b1c

/-- info: 'CWFlow.Hairclip.TipRay.be0_of_s0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms be0_of_s0

end CWFlow.Hairclip.TipRay
