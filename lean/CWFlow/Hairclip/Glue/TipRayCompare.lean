import CWFlow.Hairclip.Glue.RegOpenField
import CWFlow.Hairclip.Glue.InitGapInst
import CWFlow.Hairclip.Glue.TipChartExt

/-!
# M5 `TipRayCompare` of `SCOPE_TIP_BOX.md`: tip chart against ray chart on `x ∈ [34.25, 60]` at the hand-off

At the hand-off time `τ₁` the tip chart `(u, θ)` (on `|x| ≤ 60`) and the ray chart `(h, ϑ)` (on `y ∈ [14, 700]`)
describe the same arc. On `x ∈ [34.25, 60]` the tip point `Ψ(x, u(x))` is a ray-chart point with ray coordinate
`Y(x) = rayY(Ψ(x, u(x))) = rayY(S₁(x)) − u(x)·rayH(S₁′(x))` (`tip_to_ray`, `tip_ray_key`). There, with
`α_g = 1 − k u`, `r_Y = rayY(T)`, `r_H = rayH(T)` (`T = S₁′(x)`) and `f = slopeOf 700 h`:

* **level 1** (`tip_ray_first`): `f(Y)·(α_g r_Y − u′ r_H) = α_g r_H + u′ r_Y`
  (the tangent of the curve in both charts; `chart_vec`, `ray_vec`);
* **level 2** (`tip_ray_second`, for a `C^∞` representative `ū` of `u`): differentiating the level-1 identity along
  `x ↦ Y(x)` (it holds on the whole interval `[34.25, 60]`, so its derivative within the interval vanishes):
  `ū″·(r_Y + f r_H) = f′(Y)·Y′² + E`, `Y′ = α_g r_Y − ū′ r_H`,
  `E = f·(α_g′ r_Y − α_g k r_H − ū′ k r_Y) − (α_g′ r_H + α_g k r_Y − ū′ k r_H)`, `α_g′ = −(k′ū + kū′)`
  (`r_Y′ = −k r_H`, `r_H′ = k r_Y`).

With the slow profiles, `α ψ̂₃′(x) + α² ĥ₂′(x) = d(y) + U(y)` and `α ψ̂₃″(x) + α² ĥ₂″(x) = d′(y) + U′(y)`,
`y = x − yShift` (`trc_slow_jets`; `d = dProf`), so `w′ = ū′ − d(y) − U(y)`, `w″ = ū″ − d′(y) − U′(y)`.

## Bounds (`tipRay_handOff`), for `x ∈ [34.25, 60]`
* `|w′(x)| ≤ |ū′ − f(Y)| + |f(Y) − U(Y)| + |U(Y) − U(y)| + |d(y)| ≤ 3·10⁻⁶ + 10⁻³ + 4.1·10⁻⁴·1.1·10⁻³ + 4.3·10⁻⁵
  ≤ 1.1·10⁻³` (true sum `1.0465·10⁻³`);
* `|w(x) − w(34.25)| ≤ 25.75·1.1·10⁻³ ≤ 0.0284`;
* `y|w″(x)| ≤ y|ū″| + y|d′(y)| + y|U′(y)| ≤ 0.1 + 8.6·10⁻⁵ + 58·4.1·10⁻⁴ ≤ 0.13`
  (`y|ū″| ≤ (0.98)⁻¹(1.0003·(0.095 + 3.4·10⁻⁶) + 58·3·10⁻⁶) ≈ 0.0972`).

Inputs: `sup_v_core_τ₁` (`|f − U| ≤ 10⁻³` on `[14, 60]`, from (H2)), `slopeD_τ₁_le` (`|y f_y| ≤ 0.07 + p|U|`, from
(H2), (H2f)), `abs_Uprof_le_lin` (`|U| ≤ 2c_Uα₁y`), `SA.DProfFacts` (`dC0 = 4.22·10⁻⁵`, `dC1 = 8.56·10⁻⁵` on
`[28, 60]`), the (GS) bounds of the hand-off (`|ku| ≤ ½`, `|u′| ≤ 1`, hence `|u| ≤ 61` with `Num.TipS`), the smooth
representative of M2 (`tipChartExt`), and the shrinker facts `ArmRampS` (`r_Y ≥ 0.99` on `[15, 60]`) and the NEW
`ArmCoreS` below.

## Premises (no trajectory hypothesis beyond the hand-off)
`Num.TipS S`, `ArmRampS S` (existing shrinker numerics), `ArmCoreS S` (NEW, fixed numbers about `S` only, OPEN
certificate item), `SA.DProfFacts D` (existing, fixed numbers about `D`), flow `IsCDF`, `SymAbout`, hand-off
`HandOffWith` and `t₁ ∈ I`.

Provenance: `SCOPE_TIP_BOX.md` §1.1 item 4, §1.2 (route "no `CoreChartT`"), module M5; `chart_lemma_body_v44.tex:25–51`
(C:lem:id, C:lem:bd(iv)); the tip↔ray technique of `ramp_slope_curve` (`Glue/RegOpenField.lean`).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift

/-! ### The new shrinker fact -/

/-- **Shrinker fact `ArmCoreS` (fixed numbers about `S₁` only; OPEN certificate item).** On the arm `x ∈ [28, 60]`:
* `|k(x)| ≤ 10⁻⁶` and `|k′(x)| ≤ 10⁻⁶` (curvature of `S₁` and its arclength derivative `m = k′`);
* `|rayH(S₁′(x))| = |sin(θ₁(x) − θ_∞)| ≤ 10⁻⁶` (arm-vs-ray angle);
* `|rayY(S₁(x)) − (x − yShift)| ≤ 10⁻³` (`yShift = 2.2490776515 ≈ −σ_tip`: the ray coordinate of the arm point is the
  CAPD arclength `σ = x + σ_tip` up to `10⁻³`).
Expected true values (`chart_lemma_body_v44.tex:46–48`, `hstail.profile_bounds`; `SCOPE_TIP_BOX.md` §3): `|k|, |k′|`
and the angle `≲ 10⁻¹³`, the position defect `≲ 3·10⁻²⁰` up to the `σ_tip` rounding (`|σ_tip + yShift| ≲ 10⁻¹⁰`);
the bounds asked here are therefore met with margins of many orders of magnitude.
What a certificate must verify: the rigorous (arb/interval) integration of the `S₁` profile ODE
(`p′ = −kq, q′ = 1 + kp, k′ = m, m′ = p/4`, `step3_proof_v32.tex:44–48`) from the tip to `x = 60` (enclosures of
`k, m, S₁(x)` and of the tangent angle `θ₁(x)` on a grid of `[28, 60]`, with derivative bounds between grid nodes),
plus the enclosure of `θ_∞` from the step-1 tail theorem (C:lem:bd(i), `|θ₁(σ) − θ_∞| ≤ k_b/μ`); then
`rayY(S₁(x)) = Re(e^{−iθ_∞}S₁(x))` and `sin(θ₁ − θ_∞)` are enclosed directly. Same pipeline as `ArmEndS`/`ArmRampS`
(one `ArmS` verifier). Used only in `tip_to_ray` (the matched ray point of `x ∈ [34.25, 60]`) and in the error terms of
`tipRay_handOff`.
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmCoreS.k/raw raw=5.404267152700243e-17 lit=1e-6 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmCoreS.dk/raw raw=1.0053433485905492e-16 lit=1e-6 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmCoreS.rayH_T/raw raw=2.9050874508396134e-17 lit=1e-6 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmCoreS.pos/raw raw=9.245276242509136e-10 lit=1e-3 dir=up kind=c -/
def ArmCoreS (S : Shrinker) : Prop :=
  ∀ x ∈ Icc (28 : ℝ) 60, |S.k x| ≤ 1e-6 ∧ |deriv S.k x| ≤ 1e-6 ∧ |S.rayH (S.T x)| ≤ 1e-6 ∧
    |S.rayY (S.Γ x) - (x - yShift)| ≤ 1e-3

/-! ### Small real-arithmetic helpers -/

section helpers

theorem trc_abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem trc_abs_add_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem trc_abs_sub_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans (by rw [abs_neg]; exact add_le_add ha hb)

theorem trc_iter2 (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]

theorem trc_hasDerivAt_rayY (S : Shrinker) {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => S.rayY (g z)) (S.rayY g') x := by
  have h : HasDerivAt (fun z => rayYL S (g z)) (rayYL S g') x := (rayYL S).hasFDerivAt.comp_hasDerivAt x hg
  simp only [rayYL_apply] at h
  exact h

theorem trc_hasDerivAt_rayH (S : Shrinker) {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => S.rayH (g z)) (S.rayH g') x := by
  have h : HasDerivAt (fun z => rayHL S (g z)) (rayHL S g') x := (rayHL S).hasFDerivAt.comp_hasDerivAt x hg
  simp only [rayHL_apply] at h
  exact h

/-- `rayY(k ν) = −k rayH(T)`, `rayH(k ν) = k rayY(T)` (`T′ = k ν`). -/
theorem trc_rayY_knu (S : Shrinker) (x : ℝ) :
    S.rayY ((S.k x : ℂ) * S.nu x) = -(S.k x * S.rayH (S.T x)) ∧
      S.rayH ((S.k x : ℂ) * S.nu x) = S.k x * S.rayY (S.T x) := by
  have h := ray_chartvec S x 0 (S.k x)
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at h
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- `y^{p−1} ≤ 2` for `0 < y ≤ 700` (`p − 1 = 0.0246`, `700^{0.0246} ≤ 700^{1/40} ≤ 2`). -/
theorem trc_rpow_le_two {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 700) : y ^ (pExp - 1) ≤ 2 := by
  rw [show pExp - 1 = 123 / 5000 by norm_num [pExp]]
  have h1 : y ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ (123 / 5000 : ℝ) := Real.rpow_le_rpow hy0.le hy (by norm_num)
  have h3 : (700 : ℝ) ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h4
  linarith

/-- `U′(α, y) = c_U α p y^{p−1}`. -/
theorem hasDerivAt_Uprof (α : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Uprof α) (cU * α * (pExp * y ^ (pExp - 1))) y :=
  (Real.hasDerivAt_rpow_const (p := pExp) (Or.inl hy.ne')).const_mul (cU * α)

/-- `|U′(α, y)| ≤ 4.1·10⁻⁴` for `|α| ≤ α₁`, `0 < y ≤ 700` (`1.3056·1.5·10⁻⁴·1.0246·2 = 4.013·10⁻⁴`). -/
theorem abs_dUprof_le {α y : ℝ} (hα : |α| ≤ alpha1) (hy0 : 0 < y) (hy : y ≤ 700) :
    |cU * α * (pExp * y ^ (pExp - 1))| ≤ 4.1e-4 := by
  have hz := trc_rpow_le_two hy0 hy
  have hz0 : 0 ≤ y ^ (pExp - 1) := Real.rpow_nonneg hy0.le _
  rw [show cU * α * (pExp * y ^ (pExp - 1)) = (cU * pExp) * (α * y ^ (pExp - 1)) by ring, abs_mul,
    abs_of_pos (by norm_num [cU, pExp] : (0 : ℝ) < cU * pExp), abs_mul, abs_of_nonneg hz0]
  have h1 : |α| * y ^ (pExp - 1) ≤ alpha1 * 2 :=
    mul_le_mul hα hz hz0 (by norm_num [alpha1])
  have h2 : cU * pExp * (|α| * y ^ (pExp - 1)) ≤ cU * pExp * (alpha1 * 2) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num [cU, pExp])
  have h3 : cU * pExp * (alpha1 * 2) ≤ 4.1e-4 := by norm_num [cU, pExp, alpha1]
  linarith

/-- Lipschitz bound of the frozen profile: `|U(α, a) − U(α, b)| ≤ 4.1·10⁻⁴ |a − b|` on `[14, 700]`. -/
theorem Uprof_lip {α a b : ℝ} (hα : |α| ≤ alpha1) (ha : a ∈ Icc (14 : ℝ) 700) (hb : b ∈ Icc (14 : ℝ) 700) :
    |Uprof α a - Uprof α b| ≤ 4.1e-4 * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Uprof α)
    (f' := fun z => cU * α * (pExp * z ^ (pExp - 1))) (C := 4.1e-4)
    (fun z hz => (hasDerivAt_Uprof α (by linarith [hz.1])).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact abs_dUprof_le hα (by linarith [hz.1]) hz.2)
    (convex_Icc (14 : ℝ) 700) hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- **The slow profiles along the arm.** For `y = x − yShift > 0`:
`α ψ̂₃′(x) + α² ĥ₂′(x) = d(y) + U(y)`, `d = dProf D α` is differentiable at `y`, and
`α ψ̂₃″(x) + α² ĥ₂″(x) = d′(y) + U′(y)` (from the definition of `dProf`, `Defs2Far.lean:71`). -/
theorem trc_slow_jets (D : SlowData) (α : ℝ) {x : ℝ} (hx : 0 < x - yShift) :
    α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x = dProf D α (x - yShift) + Uprof α (x - yShift) ∧
      DifferentiableAt ℝ (dProf D α) (x - yShift) ∧
      α * deriv (deriv D.psi3) x + α ^ 2 * deriv (deriv D.h2) x =
        deriv (dProf D α) (x - yShift) + cU * α * (pExp * (x - yShift) ^ (pExp - 1)) := by
  have e1 : dProf D α = fun y =>
      (α * deriv D.psi3 (y + yShift) + α ^ 2 * deriv D.h2 (y + yShift)) - Uprof α y := by
    funext y; unfold dProf Uprof; ring
  have hψ : Differentiable ℝ (deriv D.psi3) :=
    ContDiff.differentiable_deriv_two (D.psi3_contDiff.of_le (by norm_num))
  have hh : Differentiable ℝ (deriv D.h2) :=
    ContDiff.differentiable_deriv_two (D.h2_contDiff.of_le (by norm_num))
  have hg : HasDerivAt (fun z => α * deriv D.psi3 z + α ^ 2 * deriv D.h2 z)
      (α * deriv (deriv D.psi3) x + α ^ 2 * deriv (deriv D.h2) x) (x - yShift + yShift) := by
    rw [sub_add_cancel]
    exact ((hψ x).hasDerivAt.const_mul α).add ((hh x).hasDerivAt.const_mul (α ^ 2))
  have hd : HasDerivAt (dProf D α) (α * deriv (deriv D.psi3) x + α ^ 2 * deriv (deriv D.h2) x -
      cU * α * (pExp * (x - yShift) ^ (pExp - 1))) (x - yShift) := by
    rw [e1]
    exact (HasDerivAt.comp_add_const (x - yShift) yShift hg).sub (hasDerivAt_Uprof α hx)
  refine ⟨?_, hd.differentiableAt, ?_⟩
  · unfold dProf Uprof
    rw [sub_add_cancel]
    ring
  · rw [hd.deriv]; ring

end helpers

/-! ### Level-1 and level-2 numerics (pure real arithmetic) -/

section numerics

/-- From the level-1 identity: `|u′ − f| ≤ 3·10⁻⁶` (true `≤ 2.6·10⁻⁶`). -/
theorem trc_level1 {F rY rH al u1 : ℝ}
    (hkey : F * (al * rY - u1 * rH) = al * rH + u1 * rY)
    (hF : |F| ≤ 0.025) (hrY : 0.99 ≤ rY) (hrY1 : rY ≤ 1)
    (hrH : |rH| ≤ 1e-6) (hal : |al - 1| ≤ 6.1e-5) : |u1 - F| ≤ 3e-6 := by
  have hFrH : |F * rH| ≤ 0.025 * 1e-6 := trc_abs_mul_le hF hrH
  have hden : 0.98 ≤ rY + F * rH := by linarith [(abs_le.1 hFrH).1]
  have hrY' : |rY| ≤ 1 := abs_le.2 ⟨by linarith, hrY1⟩
  have hal1 : |al| ≤ 1.0001 := by
    have := abs_le.1 hal; exact abs_le.2 ⟨by linarith, by linarith⟩
  have he : (u1 - F) * (rY + F * rH) = F * rY * (al - 1) - al * rH - F * F * rH := by
    linear_combination (-1 : ℝ) * hkey
  have hb : |F * rY * (al - 1) - al * rH - F * F * rH| ≤ 2.6e-6 :=
    (trc_abs_sub_le (trc_abs_sub_le (trc_abs_mul_le (trc_abs_mul_le hF hrY') hal) (trc_abs_mul_le hal1 hrH))
      (trc_abs_mul_le (trc_abs_mul_le hF hF) hrH)).trans (by norm_num)
  rw [← he, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < rY + F * rH)] at hb
  have h2 := mul_le_mul_of_nonneg_left hden (abs_nonneg (u1 - F))
  linarith

/-- From the level-2 identity: `y|ū″| ≤ 0.1` (true `≤ 0.0972`). -/
theorem trc_level2 {F rY rH al u0 u1 u2 k kp fp Y y : ℝ}
    (heq : u2 * (rY + F * rH) = fp * (al * rY - u1 * rH) ^ 2 +
      F * (-(kp * u0 + k * u1) * rY - al * k * rH - u1 * k * rY) -
      (-(kp * u0 + k * u1) * rH + al * k * rY - u1 * k * rH))
    (hF : |F| ≤ 0.025) (hrY : 0.99 ≤ rY) (hrY1 : rY ≤ 1) (hrH : |rH| ≤ 1e-6) (hk : |k| ≤ 1e-6)
    (hkp : |kp| ≤ 1e-6) (hu0 : |u0| ≤ 61) (hu1 : |u1| ≤ 1) (hal : al = 1 - k * u0) (hY : 31 ≤ Y)
    (hy0 : 0 ≤ y) (hyY : y ≤ Y + 0.0011) (hy58 : y ≤ 58) (hfp : Y * |fp| ≤ 0.095) :
    y * |u2| ≤ 0.1 := by
  have hFrH : |F * rH| ≤ 0.025 * 1e-6 := trc_abs_mul_le hF hrH
  have hden : 0.98 ≤ rY + F * rH := by linarith [(abs_le.1 hFrH).1]
  have hrY' : |rY| ≤ 1 := abs_le.2 ⟨by linarith, hrY1⟩
  have hku : |k * u0| ≤ 1e-6 * 61 := trc_abs_mul_le hk hu0
  have hal1 : |al| ≤ 1.0001 := by
    rw [hal]; have := abs_le.1 hku; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hN : |al * rY - u1 * rH| ≤ 1.0001 * 1 + 1 * 1e-6 :=
    trc_abs_sub_le (trc_abs_mul_le hal1 hrY') (trc_abs_mul_le hu1 hrH)
  have hN2 : (al * rY - u1 * rH) ^ 2 ≤ 1.0003 := by
    rw [← sq_abs]
    have h0 := abs_nonneg (al * rY - u1 * rH)
    nlinarith
  have hap : |-(kp * u0 + k * u1)| ≤ 6.2e-5 := by
    rw [abs_neg]
    exact (trc_abs_add_le (trc_abs_mul_le hkp hu0) (trc_abs_mul_le hk hu1)).trans (by norm_num)
  have hE1 : |-(kp * u0 + k * u1) * rY - al * k * rH - u1 * k * rY| ≤ 6.4e-5 :=
    (trc_abs_sub_le (trc_abs_sub_le (trc_abs_mul_le hap hrY') (trc_abs_mul_le (trc_abs_mul_le hal1 hk) hrH))
      (trc_abs_mul_le (trc_abs_mul_le hu1 hk) hrY')).trans (by norm_num)
  have hE2 : |-(kp * u0 + k * u1) * rH + al * k * rY - u1 * k * rH| ≤ 1.0002e-6 :=
    (trc_abs_sub_le (trc_abs_add_le (trc_abs_mul_le hap hrH) (trc_abs_mul_le (trc_abs_mul_le hal1 hk) hrY'))
      (trc_abs_mul_le (trc_abs_mul_le hu1 hk) hrH)).trans (by norm_num)
  have hfpN : |fp * (al * rY - u1 * rH) ^ 2| ≤ |fp| * 1.0003 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (al * rY - u1 * rH))]
    exact mul_le_mul_of_nonneg_left hN2 (abs_nonneg _)
  have hmain : |u2| * (rY + F * rH) ≤ |fp| * 1.0003 + 3e-6 := by
    rw [← abs_of_pos (show (0 : ℝ) < rY + F * rH by linarith), ← abs_mul, heq]
    exact (trc_abs_sub_le (trc_abs_add_le hfpN (trc_abs_mul_le hF hE1)) hE2).trans (by linarith)
  have h31 : 31 * |fp| ≤ Y * |fp| := mul_le_mul_of_nonneg_right hY (abs_nonneg _)
  have hyfp : y * |fp| ≤ (Y + 0.0011) * |fp| := mul_le_mul_of_nonneg_right hyY (abs_nonneg _)
  have h1 : y * (|u2| * (rY + F * rH)) ≤ y * (|fp| * 1.0003 + 3e-6) := mul_le_mul_of_nonneg_left hmain hy0
  have h2 : y * |u2| * 0.98 ≤ y * |u2| * (rY + F * rH) :=
    mul_le_mul_of_nonneg_left hden (mul_nonneg hy0 (abs_nonneg _))
  linarith

/-- The final combination `y|ū″ − (d′ + U′)| ≤ 0.13`. -/
theorem trc_final {y u2 dd up : ℝ} (hy : 0 < y) (hy58 : y ≤ 58) (h1 : y * |u2| ≤ 0.1)
    (h2 : |y * dd| ≤ 8.6e-5) (h3 : |up| ≤ 4.1e-4) : y * |u2 - (dd + up)| ≤ 0.13 := by
  have e : y * |u2 - (dd + up)| = |y * u2 - y * dd - y * up| := by
    rw [show y * u2 - y * dd - y * up = y * (u2 - (dd + up)) by ring, abs_mul, abs_of_pos hy]
  have h1' : |y * u2| ≤ 0.1 := by rw [abs_mul, abs_of_pos hy]; exact h1
  have h3' : |y * up| ≤ 58 * 4.1e-4 := by
    rw [abs_mul, abs_of_pos hy]; exact mul_le_mul hy58 h3 (abs_nonneg _) (by norm_num)
  rw [e]
  exact (trc_abs_sub_le (trc_abs_sub_le h1' h2) h3').trans (by norm_num)

end numerics

/-! ### The matched ray point and the chart identities (one curve) -/

section curve

/-- `|u| ≤ 61` on `[−60, 60]` for a (GS) chart (`|k(0)u(0)| ≤ ½`, `k(0) ≥ 3/2`, `|u′| ≤ 1`). -/
theorem abs_le_61_of_gs (S : Shrinker) (hN : Hairclip.Num.TipS S) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (-XS) XS)) (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1) :
    ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61 := by
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  have hk0 := tipS_k0 hN
  have hu0 : |u 0| ≤ 1 := by
    have h1 : |S.k 0| * |u 0| ≤ 1 / 2 := by rw [← abs_mul]; exact hk 0 h0I
    have h2 : (3 / 2 : ℝ) ≤ |S.k 0| := hk0.trans (le_abs_self _)
    nlinarith [abs_nonneg (u 0)]
  intro x hx
  have hux : ‖u x - u 0‖ ≤ 1 * ‖x - 0‖ :=
    (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
      (hu.differentiableOn (by norm_num)) (fun y hy => by rw [Real.norm_eq_abs]; exact hd y hy) h0I hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, one_mul] at hux
  have hx60 : |x| ≤ 60 := by
    have a := hx.1; have b := hx.2
    unfold XS at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := abs_sub_abs_le_abs_sub (u x) (u 0)
  linarith

theorem trc_norm_Γ_le (S : Shrinker) (hN : Hairclip.Num.TipS S) (x : ℝ) : ‖S.Γ x‖ ≤ 3 + |x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := S.Γ) (C := 1)
    (fun z _ => S.differentiable_Γ z) (fun z _ => (S.unit z).le) convex_univ (mem_univ (0 : ℝ))
    (mem_univ x)
  rw [sub_zero, one_mul, Real.norm_eq_abs] at h
  have h3 := tipS_D hN
  have := norm_sub_norm_le (S.Γ x) (S.Γ 0)
  linarith

/-- **Locating the matched point.** For charts `IsCharts … 700 u θ h ϑ` with `|u| ≤ 61`, every tip point
`θ(x)`, `x ∈ [34.25, 60]`, is a ray-chart point `ϑ(z)`, `z ∈ [14, 700]`. Route: the link abscissa `x₀`
(`ϑ(14) = θ(x₀)`) satisfies `x₀ ≤ x`, since `rayY(c(θ x′)) ≥ x′ − yShift − 10⁻³ − 61·10⁻⁶ > 14` on `[34.25, 60]`
(`ArmCoreS`); and `rayY(c(θ x′)) ≤ ‖S₁(x′)‖ + |u| ≤ 124 < 700` on `[0, 60]`, so `θ(x)` cannot pass `ϑ(700)`
(IVT, as in `ramp_slope_curve`). Premises: `Num.TipS`, `ArmCoreS` (shrinker numbers). -/
theorem tip_to_ray (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ} {θ₀ : ℝ}
    {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ 700 u θ h ϑ)
    (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, ∃ z ∈ Icc yG0 700, ϑ z = θ x := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have hY14 : yG0 < 700 := by norm_num [yG0]
  have h14I : yG0 ∈ Icc yG0 700 := ⟨le_rfl, hY14.le⟩
  have hYI : (700 : ℝ) ∈ Icc yG0 700 := ⟨hY14.le, le_rfl⟩
  have hys : yShift ≤ 2.25 := by norm_num [yShift]
  have hfar : ∀ x ∈ Icc (34.25 : ℝ) 60, 14 < S.rayY (c (θ x)) := by
    intro x hx
    have hxX : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; exact hx.2⟩
    obtain ⟨-, -, hrH, hrY⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
    rw [hch.tip.graph x hxX, rayY_Psi]
    have h1 : |u x * S.rayH (S.T x)| ≤ 61 * 1e-6 := trc_abs_mul_le (hu61 x hxX) hrH
    linarith [(abs_le.1 hrY).1, (abs_le.1 h1).2, hx.1]
  have hnear : ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (c (θ x)) < 700 := by
    intro x hx
    rw [hch.tip.graph x (hsub hx)]
    have h1 : ‖S.Psi x (u x)‖ ≤ ‖S.Γ x‖ + |u x| := by
      unfold Shrinker.Psi
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, S.norm_nu, mul_one]
    have h2 := trc_norm_Γ_le S hN x
    have h3 := hu61 x (hsub hx)
    have h4 : |x| ≤ 60 := by
      rw [abs_of_nonneg hx.1]; have := hx.2; unfold XS at this; exact this
    linarith [rayY_le_norm S (S.Psi x (u x))]
  obtain ⟨x0, hx0, hx0e⟩ := hch.link
  have hx0f : S.rayY (c (θ x0)) = yG0 := by rw [← hx0e]; exact rayY_eq_of_ray hch.ray yG0 h14I
  have hθc : ContinuousOn θ (Icc 0 XS) := hch.tip.θ_contDiffOn.continuousOn.mono hsub
  have hmono := hθc.strictMonoOn_of_injOn_Icc' hXS.le (hch.tip.θ_injOn.mono hsub)
  have hϑc : ContinuousOn ϑ (Icc yG0 700) := hch.ray.ϑ_contDiffOn.continuousOn
  have hmono' := hϑc.strictMonoOn_of_injOn_Icc' hY14.le hch.ray.ϑ_injOn
  have hmem0 : (0 : ℝ) ∈ Icc 0 XS := ⟨le_rfl, hXS.le⟩
  have hmemX : XS ∈ Icc 0 XS := ⟨hXS.le, le_rfl⟩
  have hdir := hch.dir
  intro x hx
  have hxX : x ∈ Icc (0 : ℝ) XS := ⟨by linarith [hx.1], by unfold XS; exact hx.2⟩
  have hx0x : x0 ≤ x := by
    by_contra hcon
    have hlt : x < x0 := not_le.mp hcon
    have hx060 : x0 ≤ 60 := by have := hx0.2; unfold XS at this; exact this
    have h1 := hfar x0 ⟨by linarith [hx.1], hx060⟩
    rw [hx0f] at h1
    exact absurd h1 (by norm_num [yG0])
  have hθcx : ContinuousOn θ (Icc x0 x) := hθc.mono (Icc_subset_Icc hx0.1 hxX.2)
  rcases hmono with hm | ha
  · have hϑm : StrictMonoOn ϑ (Icc yG0 700) := by
      rcases hmono' with h' | h'
      · exact h'
      · exfalso
        have q1 := h' h14I hYI hY14
        have q2 : 0 < θ XS - θ 0 := by linarith [hm hmem0 hmemX hXS]
        linarith [mul_neg_of_pos_of_neg q2 (by linarith : ϑ 700 - ϑ yG0 < 0)]
    have a1 : θ x0 ≤ θ x := hm.monotoneOn hx0 hxX hx0x
    have a2 : ϑ yG0 ≤ ϑ 700 := hϑm.monotoneOn h14I hYI hY14.le
    by_cases hle : θ x ≤ ϑ 700
    · obtain ⟨z, hz, hze⟩ := intermediate_value_Icc hY14.le hϑc
        (show θ x ∈ Icc (ϑ yG0) (ϑ 700) from ⟨by rw [hx0e]; exact a1, hle⟩)
      exact ⟨z, hz, hze⟩
    · exfalso
      have hle' : ϑ 700 < θ x := not_le.mp hle
      obtain ⟨x', hx', hx'e⟩ := intermediate_value_Icc hx0x hθcx
        (show ϑ 700 ∈ Icc (θ x0) (θ x) from ⟨by rw [← hx0e]; exact a2, hle'.le⟩)
      have h1 := rayY_eq_of_ray hch.ray 700 hYI
      rw [← hx'e] at h1
      have h2 := hnear x' ⟨hx0.1.trans hx'.1, hx'.2.trans hxX.2⟩
      linarith
  · have hϑa : StrictAntiOn ϑ (Icc yG0 700) := by
      rcases hmono' with h' | h'
      · exfalso
        have q1 := h' h14I hYI hY14
        have q2 : θ XS - θ 0 < 0 := by linarith [ha hmem0 hmemX hXS]
        linarith [mul_neg_of_neg_of_pos q2 (by linarith : 0 < ϑ 700 - ϑ yG0)]
      · exact h'
    have a1 : θ x ≤ θ x0 := ha.antitoneOn hx0 hxX hx0x
    have a2 : ϑ 700 ≤ ϑ yG0 := hϑa.antitoneOn h14I hYI hY14.le
    by_cases hle : ϑ 700 ≤ θ x
    · obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hY14.le hϑc
        (show θ x ∈ Icc (ϑ 700) (ϑ yG0) from ⟨hle, by rw [hx0e]; exact a1⟩)
      exact ⟨z, hz, hze⟩
    · exfalso
      have hle' : θ x < ϑ 700 := not_le.mp hle
      obtain ⟨x', hx', hx'e⟩ := intermediate_value_Icc' hx0x hθcx
        (show ϑ 700 ∈ Icc (θ x) (θ x0) from ⟨hle'.le, by rw [← hx0e]; exact a2⟩)
      have h1 := rayY_eq_of_ray hch.ray 700 hYI
      rw [← hx'e] at h1
      have h2 := hnear x' ⟨hx0.1.trans hx'.1, hx'.2.trans hxX.2⟩
      linarith

/-- **The level-1 identity at a matched point.** If `ϑ(z) = θ(x)` then `z = rayY(Ψ(x, u(x)))` and
`f(z)·(α_g rayY T − u′ rayH T) = α_g rayH T + u′ rayY T` (`α_g = 1 − k u`, `T = S₁′(x)`; `chart_vec`, `ray_vec`). -/
theorem tip_ray_key (S : Shrinker) {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θ₀ : ℝ} {u θ h ϑ : ℝ → ℝ}
    (hch : IsCharts S c θ₀ 700 u θ h ϑ) {x z : ℝ} (hx : x ∈ Icc (-XS) XS) (hz : z ∈ Icc yG0 700)
    (hxz : ϑ z = θ x) :
    z = S.rayY (S.Psi x (u x)) ∧
      slopeOf 700 h z * (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) -
          derivWithin u (Icc (-XS) XS) x * S.rayH (S.T x)) =
        GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + derivWithin u (Icc (-XS) XS) x * S.rayY (S.T x) := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hY14 : yG0 < 700 := by norm_num [yG0]
  refine ⟨?_, ?_⟩
  · have := rayY_eq_of_ray hch.ray z hz
    rw [hxz, hch.tip.graph x hx] at this
    exact this.symm
  · have hv := chart_vec S hXS (hch.tip.u_contDiffOn.differentiableOn (by norm_num))
      (hch.tip.θ_contDiffOn.differentiableOn (by norm_num)) hch.tip.graph hx (hc (θ x)).hasDerivAt
    obtain ⟨r1, r2, -⟩ := ray_vec S hY14 (hch.ray.h_contDiffOn.differentiableOn (by norm_num))
      (hch.ray.ϑ_contDiffOn.differentiableOn (by norm_num)) hch.ray.graph hz (hc (ϑ z)).hasDerivAt
    rw [hxz] at r1 r2
    set t := derivWithin θ (Icc (-XS) XS) x with ht
    set A := S.rayY (deriv c (θ x)) with hAdef
    set Bv := S.rayH (deriv c (θ x)) with hBdef
    set al := GraphOp.alG (S.k x) (u x) with hal
    set up := derivWithin u (Icc (-XS) XS) x with hup
    have v1 : t * A = al * S.rayY (S.T x) - up * S.rayH (S.T x) := by
      have := congrArg S.rayY hv
      rw [rayY_smul', (ray_chartvec S x al up).1] at this; exact this
    have v2 : t * Bv = al * S.rayH (S.T x) + up * S.rayY (S.T x) := by
      have := congrArg S.rayH hv
      rw [rayH_smul', (ray_chartvec S x al up).2] at this; exact this
    show derivWithin h (Icc yG0 700) z * _ = _
    rw [← v1, ← v2]
    linear_combination (-(t * A)) * r2 + (t * Bv) * r1

/-- **Level 1 on `[34.25, 60]`** (`f` at the matched ray coordinate `Y(x) = rayY(Ψ(x, u(x)))`). -/
theorem tip_ray_first (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) {θ₀ : ℝ} {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ 700 u θ h ϑ)
    (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61) :
    ∀ x ∈ Icc (34.25 : ℝ) 60,
      slopeOf 700 h (S.rayY (S.Psi x (u x))) *
          (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) - derivWithin u (Icc (-XS) XS) x * S.rayH (S.T x)) =
        GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + derivWithin u (Icc (-XS) XS) x * S.rayY (S.T x) := by
  intro x hx
  have hxI : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; exact hx.2⟩
  obtain ⟨z, hz, hzx⟩ := tip_to_ray S hN hC hch hu61 x hx
  obtain ⟨hzY, hkey⟩ := tip_ray_key S hc hch hxI hz hzx
  rw [← hzY]; exact hkey

/-- **Level 2 on `[34.25, 60]`** for a `C^∞` tip chart `ū`: the second-derivative identity along `x ↦ Y(x)`,
`ū″·(r_Y + f r_H) = f′(Y)·Y′² + E` (see the module doc). Route: the level-1 expression `Φ(x)` vanishes on the whole
interval `[34.25, 60]`, so its derivative within the interval is `0`; `Φ` is differentiable at `x` (`ū` smooth,
`f` differentiable at `Y(x)` — premise `hf`, `k` smooth, `T′ = k ν`), and uniqueness of the derivative within
`[34.25, 60]` (also at the end points) gives the identity. -/
theorem tip_ray_second (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) {θ₀ : ℝ} {ub θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ 700 ub θ h ϑ)
    (hub : ContDiff ℝ ∞ ub) (hu61 : ∀ x ∈ Icc (-XS) XS, |ub x| ≤ 61)
    (hf : ∀ x ∈ Icc (34.25 : ℝ) 60, DifferentiableAt ℝ (slopeOf 700 h) (S.rayY (S.Psi x (ub x)))) :
    ∀ x ∈ Icc (34.25 : ℝ) 60,
      deriv (deriv ub) x * (S.rayY (S.T x) + slopeOf 700 h (S.rayY (S.Psi x (ub x))) * S.rayH (S.T x)) =
        deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x))) *
            (GraphOp.alG (S.k x) (ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x)) ^ 2 +
          slopeOf 700 h (S.rayY (S.Psi x (ub x))) *
            (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayY (S.T x) -
              GraphOp.alG (S.k x) (ub x) * S.k x * S.rayH (S.T x) - deriv ub x * S.k x * S.rayY (S.T x)) -
          (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayH (S.T x) +
            GraphOp.alG (S.k x) (ub x) * S.k x * S.rayY (S.T x) - deriv ub x * S.k x * S.rayH (S.T x)) := by
  have hdiffU : Differentiable ℝ ub := hub.differentiable (by simp)
  have hdiffU' : Differentiable ℝ (deriv ub) :=
    (contDiff_infty_iff_deriv.mp hub).2.differentiable (by simp)
  have hsubI : Icc (34.25 : ℝ) 60 ⊆ Icc (-XS) XS := fun y hy =>
    ⟨by unfold XS; linarith [hy.1], by unfold XS; exact hy.2⟩
  have hL1 := tip_ray_first S hN hC hc hch hu61
  have hΦ0 : ∀ y ∈ Icc (34.25 : ℝ) 60,
      slopeOf 700 h (S.rayY (S.Psi y (ub y))) *
          (GraphOp.alG (S.k y) (ub y) * S.rayY (S.T y) - deriv ub y * S.rayH (S.T y)) -
        (GraphOp.alG (S.k y) (ub y) * S.rayH (S.T y) + deriv ub y * S.rayY (S.T y)) = 0 := by
    intro y hy
    have hk := hL1 y hy
    rw [(hdiffU y).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num [XS]) y (hsubI hy))] at hk
    linarith
  intro x hx
  have hP : HasDerivAt (fun y => S.Psi y (ub y))
      ((GraphOp.alG (S.k x) (ub x) : ℂ) * S.T x + ((deriv ub x : ℝ) : ℂ) * S.nu x) x := by
    have := (NormalChart.Geom.hasDerivAt_Γ S x).add
      ((hdiffU x).hasDerivAt.ofReal_comp.mul (NormalChart.Geom.hasDerivAt_nu S x))
    refine this.congr_deriv ?_
    simp only [GraphOp.alG]; push_cast; ring
  have hY : HasDerivAt (fun y => S.rayY (S.Psi y (ub y)))
      (GraphOp.alG (S.k x) (ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x)) x := by
    have := trc_hasDerivAt_rayY S hP
    rwa [(ray_chartvec S x (GraphOp.alG (S.k x) (ub x)) (deriv ub x)).1] at this
  have hfY : HasDerivAt (fun y => slopeOf 700 h (S.rayY (S.Psi y (ub y))))
      (deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x))) *
        (GraphOp.alG (S.k x) (ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x))) x :=
    (hf x hx).hasDerivAt.comp x hY
  have hk : HasDerivAt S.k (deriv S.k x) x :=
    ((NormalChart.contDiff_k S).differentiable (by simp) x).hasDerivAt
  have hal : HasDerivAt (fun y => GraphOp.alG (S.k y) (ub y))
      (-(deriv S.k x * ub x + S.k x * deriv ub x)) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (hk.mul (hdiffU x).hasDerivAt)
    exact this.congr_deriv (by ring)
  have hrY : HasDerivAt (fun y => S.rayY (S.T y)) (-(S.k x * S.rayH (S.T x))) x := by
    have := trc_hasDerivAt_rayY S (NormalChart.Geom.hasDerivAt_T S x)
    rwa [(trc_rayY_knu S x).1] at this
  have hrH : HasDerivAt (fun y => S.rayH (S.T y)) (S.k x * S.rayY (S.T x)) x := by
    have := trc_hasDerivAt_rayH S (NormalChart.Geom.hasDerivAt_T S x)
    rwa [(trc_rayY_knu S x).2] at this
  have hu2 : HasDerivAt (deriv ub) (deriv (deriv ub) x) x := (hdiffU' x).hasDerivAt
  have hΦ := (hfY.mul ((hal.mul hrY).sub (hu2.mul hrH))).sub ((hal.mul hrH).add (hu2.mul hrY))
  have hD := (uniqueDiffOn_Icc (by norm_num : (34.25 : ℝ) < 60) x hx).eq_deriv _ hΦ.hasDerivWithinAt
    ((hasDerivWithinAt_const (x := x) (s := Icc (34.25 : ℝ) 60) (c := (0 : ℝ))).congr
      (fun y hy => hΦ0 y hy) (hΦ0 x hx))
  simp only [Pi.mul_apply, Pi.sub_apply] at hD
  linear_combination (-1 : ℝ) * hD

end curve

/-! ### At the hand-off -/

section handoff

/-- `f(τ₁) = slopeOf 700 h` is differentiable at interior points and `y f_y = y·f′(y)` there. -/
theorem slope_diff_τ₁ {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {y : ℝ} (hy : y ∈ Ioo (14 : ℝ) 700) :
    DifferentiableAt ℝ (slopeOf 700 h) y ∧ slopeD 700 h y = y * deriv (slopeOf 700 h) y := by
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    vexp_τ₁_contDiffOn hγ ht H
  have hAB : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hy0 : 0 < y := by linarith [hy.1]
  have hs : Real.log y ∈ Ioo (Real.log 14) (Real.log 700) :=
    ⟨Real.log_lt_log (by norm_num) hy.1, Real.log_lt_log hy0 hy.2⟩
  have hv' := hasDerivAt_iterWithin hAB hg 0 hs
  rw [iteratedDerivWithin_zero] at hv'
  have hU := hasDerivAt_Uexp P₁.alpha (Real.log y)
  have hsum : HasDerivAt (fun s => slopeOf 700 h (Real.exp s)) _ (Real.log y) :=
    (hv'.add hU).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [hv, Pi.add_apply]; ring)
  have h1 : HasDerivAt (fun z => slopeOf 700 h (Real.exp (Real.log z))) _ y :=
    hsum.comp y (Real.hasDerivAt_log hy0.ne')
  have hev : (fun z => slopeOf 700 h (Real.exp (Real.log z))) =ᶠ[𝓝 y] slopeOf 700 h := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    rw [Real.exp_log hz]
  have hd : DifferentiableAt ℝ (slopeOf 700 h) y := (h1.congr_of_eventuallyEq hev.symm).differentiableAt
  refine ⟨hd, ?_⟩
  unfold slopeD
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds (show yG0 < y from hy.1) hy.2)]

/-- **M5 at the hand-off: the tip-chart remainder on `[34.25, 60]` from the ray chart.** For the hand-off remainder
`w = wOf D α₁ u` (`α₁ = Q.2.2.2`), on `x ∈ [34.25, 60]`:
`|w′(x)| ≤ 1.1·10⁻³`, `|w(x) − w(34.25)| ≤ 0.0284`, `(x − yShift)|w″(x)| ≤ 0.13`
(`w′ = wD1`, `w″ = wD2`: derivatives within `[−60, 60]`). Premises: shrinker numbers `Num.TipS`, `ArmRampS`,
`ArmCoreS` (NEW); `d` tables `SA.DProfFacts D`; flow `IsCDF`, `SymAbout`; hand-off `HandOffWith`, `t₁ ∈ I`. -/
theorem tipRay_handOff (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (D : SlowData) (hDP : SA.DProfFacts D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) :
    (∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (wOf D Q.2.2.2 u) x| ≤ 1.1e-3) ∧
      (∀ x ∈ Icc (34.25 : ℝ) 60, |wOf D Q.2.2.2 u x - wOf D Q.2.2.2 u 34.25| ≤ 0.0284) ∧
      (∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (wOf D Q.2.2.2 u) x| ≤ 0.13) := by
  have hα : |Q.2.2.2| ≤ alpha1 := H.h1_alpha
  set α := Q.2.2.2 with hαdef
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hsubI : Icc (34.25 : ℝ) 60 ⊆ Icc (-XS) XS := fun y hy =>
    ⟨by unfold XS; linarith [hy.1], by unfold XS; exact hy.2⟩
  have hys1 : yShift ≤ 2.25 := by norm_num [yShift]
  have hys2 : 2.249 ≤ yShift := by norm_num [yShift]
  obtain ⟨ub, hub, heq0, -⟩ := tipChartExt S hγ hsym (Q := Q) ⟨ht, H.lam_pos, H.gsAt.gso⟩
  have heqU : EqOn ub u (Icc (-XS) XS) := fun x hx => (heq0 hx).trans (gsU_eq_of_handOff H hx)
  have hc : Differentiable ℝ ((toFP Q).curve γ) := (curve_contDiff hγ ht).differentiable (by simp)
  have hdiffU : Differentiable ℝ ub := hub.differentiable (by simp)
  have hchU : IsCharts S ((toFP Q).curve γ) θtip 700 ub θ h ϑ :=
    { tip := { u_contDiffOn := H.charts.tip.u_contDiffOn.congr fun x hx => heqU hx
               θ_contDiffOn := H.charts.tip.θ_contDiffOn
               θ_injOn := H.charts.tip.θ_injOn
               θ_deriv_ne := H.charts.tip.θ_deriv_ne
               graph := fun x hx => by rw [heqU hx]; exact H.charts.tip.graph x hx }
      tip0 := H.charts.tip0
      ray := H.charts.ray
      link := H.charts.link
      dir := H.charts.dir }
  have hdwU : ∀ x ∈ Icc (-XS) XS, derivWithin ub (Icc (-XS) XS) x = deriv ub x := fun x hx =>
    (hdiffU x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)
  have hk' : ∀ x ∈ Icc (-XS) XS, |S.k x * ub x| ≤ 1 / 2 := fun x hx => by
    rw [heqU hx]; exact H.gs_ku x hx
  have hd' : ∀ x ∈ Icc (-XS) XS, |derivWithin ub (Icc (-XS) XS) x| ≤ 1 := fun x hx => by
    rw [derivWithin_congr heqU (heqU hx)]; exact H.gs_du x hx
  have hu61 := abs_le_61_of_gs S hN hchU.tip.u_contDiffOn hk' hd'
  have hu1 : ∀ x ∈ Icc (-XS) XS, |deriv ub x| ≤ 1 := fun x hx => by
    rw [← hdwU x hx]; exact hd' x hx
  have hYb : ∀ x ∈ Icc (34.25 : ℝ) 60, |S.rayY (S.Psi x (ub x)) - (x - yShift)| ≤ 1.1e-3 := by
    intro x hx
    obtain ⟨-, -, hrH, hrY⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
    have h1 : |ub x * S.rayH (S.T x)| ≤ 61 * 1e-6 := trc_abs_mul_le (hu61 x (hsubI hx)) hrH
    rw [rayY_Psi, show S.rayY (S.Γ x) - ub x * S.rayH (S.T x) - (x - yShift) =
      (S.rayY (S.Γ x) - (x - yShift)) - ub x * S.rayH (S.T x) by ring]
    exact (trc_abs_sub_le hrY h1).trans (by norm_num)
  have hYI : ∀ x ∈ Icc (34.25 : ℝ) 60, S.rayY (S.Psi x (ub x)) ∈ Icc (31 : ℝ) 58 := by
    intro x hx
    have := abs_le.1 (hYb x hx)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hslope : ∀ x ∈ Icc (34.25 : ℝ) 60, DifferentiableAt ℝ (slopeOf 700 h) (S.rayY (S.Psi x (ub x))) ∧
      slopeD 700 h (S.rayY (S.Psi x (ub x))) =
        S.rayY (S.Psi x (ub x)) * deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x))) :=
    fun x hx => slope_diff_τ₁ hγ ht H ⟨by linarith [(hYI x hx).1], by linarith [(hYI x hx).2]⟩
  have hL1 := tip_ray_first S hN hC hc hchU hu61
  have hL2 := tip_ray_second S hN hC hc hchU hub hu61 (fun x hx => (hslope x hx).1)
  have hEq : EqOn (wOf D α u) (wOf D α ub) (Icc (-XS) XS) := fun x hx => by
    show u x - α * D.psi3 x - α ^ 2 * D.h2 x = ub x - α * D.psi3 x - α ^ 2 * D.h2 x
    rw [heqU hx]
  have hψd : Differentiable ℝ D.psi3 := D.psi3_contDiff.differentiable (by norm_num)
  have hhd : Differentiable ℝ D.h2 := D.h2_contDiff.differentiable (by norm_num)
  have hwd : ∀ z, HasDerivAt (wOf D α ub) (deriv ub z - α * deriv D.psi3 z - α ^ 2 * deriv D.h2 z) z :=
    fun z => ((hdiffU z).hasDerivAt.sub ((hψd z).hasDerivAt.const_mul α)).sub
      ((hhd z).hasDerivAt.const_mul (α ^ 2))
  have hwD1 : ∀ z ∈ Icc (-XS) XS,
      wD1 (wOf D α u) z = deriv ub z - α * deriv D.psi3 z - α ^ 2 * deriv D.h2 z := by
    intro z hz
    rw [ModM.wD1_congr_XS hEq hz]
    exact (hwd z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) z hz)
  -- pointwise data at `x ∈ [34.25, 60]`
  have hpt : ∀ x ∈ Icc (34.25 : ℝ) 60,
      |slopeOf 700 h (S.rayY (S.Psi x (ub x)))| ≤ 0.025 ∧
        |slopeOf 700 h (S.rayY (S.Psi x (ub x))) - Uprof α (S.rayY (S.Psi x (ub x)))| ≤ 1e-3 ∧
        |Uprof α (S.rayY (S.Psi x (ub x)))| ≤ 0.0235 ∧
        0.99 ≤ S.rayY (S.T x) ∧ S.rayY (S.T x) ≤ 1 := by
    intro x hx
    have hYx := hYI x hx
    have hv : |slopeOf 700 h (S.rayY (S.Psi x (ub x))) - Uprof α (S.rayY (S.Psi x (ub x)))| ≤ 1e-3 :=
      sup_v_core_τ₁ hγ ht H _ ⟨by linarith [hYx.1], by linarith [hYx.2]⟩
    have hUY := abs_Uprof_le_lin hα (show (0 : ℝ) < S.rayY (S.Psi x (ub x)) by linarith [hYx.1])
      (by linarith [hYx.2])
    have h2 : 2 * cU * alpha1 * S.rayY (S.Psi x (ub x)) ≤ 0.0235 := by
      unfold cU alpha1; linarith [hYx.2]
    have hU' : |Uprof α (S.rayY (S.Psi x (ub x)))| ≤ 0.0235 := hUY.trans h2
    have hrY := (hR.2 x ⟨by linarith [hx.1], hx.2⟩).1
    have hrY1 : S.rayY (S.T x) ≤ 1 := (le_abs_self _).trans ((abs_rayY_le S _).trans (S.norm_T x).le)
    refine ⟨?_, hv, hU', hrY, hrY1⟩
    have a := abs_le.1 hv; have b := abs_le.1 hU'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- (a) `|w′| ≤ 1.1e-3`
  have hA : ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (wOf D α u) x| ≤ 1.1e-3 := by
    intro x hx
    have hxI := hsubI hx
    obtain ⟨hk, -, hrH, -⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨hF, hv, -, hrY, hrY1⟩ := hpt x hx
    have hYx := hYI x hx
    have hal : |GraphOp.alG (S.k x) (ub x) - 1| ≤ 6.1e-5 := by
      have := trc_abs_mul_le hk (hu61 x hxI)
      rw [show GraphOp.alG (S.k x) (ub x) - 1 = -(S.k x * ub x) by simp only [GraphOp.alG]; ring, abs_neg]
      exact this.trans (by norm_num)
    have hkey := hL1 x hx
    rw [hdwU x hxI] at hkey
    have h1 := trc_level1 hkey hF hrY hrY1 hrH hal
    have hy0 : 0 < x - yShift := by linarith [hx.1]
    obtain ⟨hg, -, -⟩ := trc_slow_jets D α hy0
    have hyI : x - yShift ∈ Icc (28 : ℝ) 60 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd0 := hDP.core α hα 0 (x - yShift) hyI
    simp only [Fin.val_zero, sDer_zero, Real.exp_log hy0, SA.dCore, Matrix.cons_val_zero] at hd0
    have hc0 : SA.dC0 ≤ 4.3e-5 := by unfold SA.dC0; norm_num
    have hlip := Uprof_lip hα (a := S.rayY (S.Psi x (ub x))) (b := x - yShift)
      ⟨by linarith [hYx.1], by linarith [hYx.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlip' : |Uprof α (S.rayY (S.Psi x (ub x))) - Uprof α (x - yShift)| ≤ 4.1e-4 * 1.1e-3 :=
      hlip.trans (mul_le_mul_of_nonneg_left (hYb x hx) (by norm_num))
    rw [hwD1 x hxI, show deriv ub x - α * deriv D.psi3 x - α ^ 2 * deriv D.h2 x =
      deriv ub x - (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x) by ring, hg]
    rw [show deriv ub x - (dProf D α (x - yShift) + Uprof α (x - yShift)) =
      (deriv ub x - slopeOf 700 h (S.rayY (S.Psi x (ub x)))) +
        (slopeOf 700 h (S.rayY (S.Psi x (ub x))) - Uprof α (S.rayY (S.Psi x (ub x)))) +
        (Uprof α (S.rayY (S.Psi x (ub x))) - Uprof α (x - yShift)) - dProf D α (x - yShift) by ring]
    exact (trc_abs_sub_le (trc_abs_add_le (trc_abs_add_le h1 hv) hlip') (hd0.trans hc0)).trans (by norm_num)
  -- (b) `|w(x) − w(34.25)| ≤ 0.0284`
  have hB : ∀ x ∈ Icc (34.25 : ℝ) 60, |wOf D α u x - wOf D α u 34.25| ≤ 0.0284 := by
    intro x hx
    have h34 : (34.25 : ℝ) ∈ Icc (34.25 : ℝ) 60 := ⟨le_rfl, by norm_num⟩
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := wOf D α ub) (C := 1.1e-3)
      (fun z _ => (hwd z).differentiableAt)
      (fun z hz => by rw [(hwd z).deriv, ← hwD1 z (hsubI hz), Real.norm_eq_abs]; exact hA z hz)
      (convex_Icc (34.25 : ℝ) 60) h34 hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    rw [hEq (hsubI hx), hEq (hsubI h34)]
    have hx' : |x - 34.25| ≤ 25.75 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hm.trans ((mul_le_mul_of_nonneg_left hx' (by norm_num)).trans (by norm_num))
  -- (c) `y|w″| ≤ 0.13`
  refine ⟨hA, hB, fun x hx => ?_⟩
  have hxI := hsubI hx
  obtain ⟨hk, hkp, hrH, -⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hF, -, hU', hrY, hrY1⟩ := hpt x hx
  have hYx := hYI x hx
  have hY0 : 0 < S.rayY (S.Psi x (ub x)) := by linarith [hYx.1]
  have hsd : |slopeD 700 h (S.rayY (S.Psi x (ub x)))| ≤ 0.07 + pExp * |Uprof α (S.rayY (S.Psi x (ub x)))| :=
    slopeD_τ₁_le hγ ht H ⟨by linarith [hYx.1], by linarith [hYx.2]⟩
  have hfp : S.rayY (S.Psi x (ub x)) * |deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x)))| ≤ 0.095 := by
    have e : |S.rayY (S.Psi x (ub x)) * deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x)))| =
        S.rayY (S.Psi x (ub x)) * |deriv (slopeOf 700 h) (S.rayY (S.Psi x (ub x)))| := by
      rw [abs_mul, abs_of_pos hY0]
    rw [← e, ← (hslope x hx).2]
    have hp : pExp * |Uprof α (S.rayY (S.Psi x (ub x)))| ≤ 1.0246 * 0.0235 := by
      unfold pExp; linarith
    linarith
  have hy0 : 0 < x - yShift := by linarith [hx.1]
  have hl2 := trc_level2 (y := x - yShift) (hL2 x hx) hF hrY hrY1 hrH hk hkp (hu61 x hxI) (hu1 x hxI) rfl
    hYx.1 hy0.le (by linarith [(abs_le.1 (hYb x hx)).1]) (by linarith [hx.2]) hfp
  obtain ⟨-, hdd, hG⟩ := trc_slow_jets D α hy0
  have hyI : x - yShift ∈ Icc (28 : ℝ) 60 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd1 := hDP.core α hα 1 (x - yShift) hyI
  simp only [Fin.val_one, SA.dCore, Matrix.cons_val_one] at hd1
  rw [sDer_one (v := dProf D α) (s := Real.log (x - yShift)) (by rw [Real.exp_log hy0]; exact hdd),
    Real.exp_log hy0] at hd1
  have hc1 : SA.dC1 ≤ 8.6e-5 := by unfold SA.dC1; norm_num
  have hUp := abs_dUprof_le hα hy0 (by linarith [hx.2] : x - yShift ≤ 700)
  have hw2 : wD2 (wOf D α u) x =
      deriv (deriv ub) x - (α * deriv (deriv D.psi3) x + α ^ 2 * deriv (deriv D.h2) x) := by
    rw [ModM.wD2_congr_XS hEq hxI]
    have h24 : ((2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show (2 : ℕ) ≤ 4 by norm_num)
    have hu2c : ContDiffAt ℝ (2 : ℕ) ub x := hub.contDiffAt.of_le (Lift.natCast_le_infty 2)
    have hψ2 : ContDiffAt ℝ (2 : ℕ) D.psi3 x := D.psi3_contDiff.contDiffAt.of_le h24
    have hh2 : ContDiffAt ℝ (2 : ℕ) D.h2 x := D.h2_contDiff.contDiffAt.of_le h24
    have hw2c : ContDiffAt ℝ (2 : ℕ) (wOf D α ub) x := by
      show ContDiffAt ℝ (2 : ℕ) (fun y => ub y - α * D.psi3 y - α ^ 2 * D.h2 y) x
      exact (hu2c.sub (contDiffAt_const.mul hψ2)).sub (contDiffAt_const.mul hh2)
    unfold wD2
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hw2c hxI,
      iteratedDeriv_wOf hu2c hψ2 hh2, trc_iter2, trc_iter2, trc_iter2]
    ring
  rw [hw2, hG]
  exact trc_final hy0 (show x - yShift ≤ 58 by linarith [hx.2]) hl2 (hd1.trans hc1) hUp

end handoff

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.tip_to_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_to_ray

/-- info: 'CWFlow.Hairclip.Glue.tip_ray_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ray_first

/-- info: 'CWFlow.Hairclip.Glue.tip_ray_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ray_second

/-- info: 'CWFlow.Hairclip.Glue.tipRay_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipRay_handOff

end CWFlow.Hairclip.Glue
