import CWFlow.Hairclip.Zone3V2.Statements
import CWFlow.Hairclip.Glue.Zone3CoverLate

/-!
# Zone III v2, unit Z5a (cone regime), part 1: the hand-off geometry at `t₁`

Unit Z5AP (`TAKEOVER/Z5AP/`). Facts at the hand-off time `t₁ = t(τ₁)` from `PathData` alone:

* `pd_lam1`, `pd_ray`, `pd_slope`: `λ₁ > 0`, the ray chart `(h₁, ϑ₁)` on `[14, 700]` with `|f| ≤ ½`;
* `Yh`: the hand-off ray coordinate `rayY((z − ξ₁)/λ₁)`, linear in `z`; `Yh_chart`: `Yh(γ(t₁, ϑ₁ y)) = y`;
* `dCyl s`: the cylinder with origin `ξ₁` and axis `s·rayDir` (`s = ±1`), whose `ξ` is `s λ₁ Yh`;
* `axis_sign`: one sign `s` for all members with centres `ϑ₁(y)`, `y ∈ [14, 700]`: `q = e·conj(s D)` has
  `Re q > 0`, `|Im q| ≤ |f(t₁, y)| Re q` (the orientation of the ray chart is constant: `rayY(γ_θ) ≠ 0`, continuous);
* `chart_mem_arc`: a chart point `ϑ₁(y)` lies on the `t₁` arc of a member with centre `ϑ₁(y_K)` if
  `|y − y_K|(1 + A/2) < X Lrel` (`A ≥ |f(y_K)|`).
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

/-! ### `PathData` at `τ₁` -/

theorem pd_lam1 (hP : PathData S γ θ₀ B τ') : 0 < B.lam1 := hP.lam_pos _ ⟨le_rfl, hP.le⟩

theorem ymax_τ₁ (hl : 0 < B.lam1) : B.Ymax B.τ₁ = 700 := by
  unfold BSData.Ymax
  show 700 * B.lam1 / B.lam1 = 700
  field_simp

theorem pd_ray (hP : PathData S γ θ₀ B τ') :
    IsRayChart S ((B.P B.τ₁).curve γ) yG0 700 (fun y => B.h (B.τ₁, y)) (fun y => B.ϑ (B.τ₁, y)) := by
  have h := (hP.reg B.τ₁ ⟨le_rfl, hP.le⟩).2.1.ray
  rwa [ymax_τ₁ (pd_lam1 hP)] at h

theorem pd_slope (hP : PathData S γ θ₀ B τ') :
    ∀ y ∈ Icc yG0 700, |derivWithin (fun y => B.h (B.τ₁, y)) (Icc yG0 700) y| ≤ 1 / 2 := by
  intro y hy
  have h := (hP.reg B.τ₁ ⟨le_rfl, hP.le⟩).2.2.1
  rw [ymax_τ₁ (pd_lam1 hP)] at h
  have := h y hy
  unfold BSData.f slopeOf at this
  rwa [ymax_τ₁ (pd_lam1 hP)] at this

theorem f_τ₁_eq (hP : PathData S γ θ₀ B τ') (y : ℝ) :
    B.f B.τ₁ y = derivWithin (fun y => B.h (B.τ₁, y)) (Icc yG0 700) y := by
  unfold BSData.f slopeOf; rw [ymax_τ₁ (pd_lam1 hP)]

/-! ### The hand-off ray coordinate -/

/-- The hand-off ray coordinate of a point of the plane: `rayY((z − ξ₁)/λ₁)`. -/
def Yh (S : Shrinker) (B : BSData) (z : ℂ) : ℝ := S.rayY ((z - ((B.P B.τ₁).xi : ℂ)) / (B.lam1 : ℂ))

theorem rayY_ofReal_mul (r : ℝ) (z : ℂ) : S.rayY ((r : ℂ) * z) = r * S.rayY z := by
  unfold Shrinker.rayY
  rw [show conj S.rayDir * ((r : ℂ) * z) = (r : ℂ) * (conj S.rayDir * z) by ring, Complex.re_ofReal_mul]

theorem Yh_mul (hl : 0 < B.lam1) (z : ℂ) :
    B.lam1 * Yh S B z = S.rayY (z - ((B.P B.τ₁).xi : ℂ)) := by
  unfold Yh
  have hl' : ((B.lam1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [← rayY_ofReal_mul, mul_div_cancel₀ _ hl']

/-- The chart point at `t₁`. -/
theorem chart_pt (hP : PathData S γ θ₀ B τ') {y : ℝ} (hy : y ∈ Icc yG0 700) :
    γ (B.t1, B.ϑ₁ y) = (B.lam1 : ℂ) * S.rayPt y (B.h (B.τ₁, y)) + ((B.P B.τ₁).xi : ℂ) := by
  have hl := pd_lam1 hP
  rw [hP.theta1 y hy]
  show γ ((B.P B.τ₁).t, B.ϑ (B.τ₁, y)) = _
  rw [Glue.gamma_eq_curve (γ := γ) (B.P B.τ₁) hl.ne', (pd_ray hP).graph y hy]
  rfl

theorem Yh_chart (hP : PathData S γ θ₀ B τ') {y : ℝ} (hy : y ∈ Icc yG0 700) :
    Yh S B (γ (B.t1, B.ϑ₁ y)) = y := by
  have hl := pd_lam1 hP
  have hl' : ((B.lam1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold Yh
  rw [chart_pt hP hy, add_sub_cancel_right, mul_div_cancel_left₀ _ hl', S.rayY_rayPt S.norm_rayDir]

/-! ### The ray cylinder -/

theorem norm_sD {s : ℝ} (hs : s = 1 ∨ s = -1) : ‖(s : ℂ) * S.rayDir‖ = 1 := by
  rw [norm_mul, S.norm_rayDir]; rcases hs with rfl | rfl <;> simp

/-- The cylinder with origin `ξ₁` and axis `s·rayDir` (its `ξ` is `s λ₁ Yh`; `L`, `X` are dummies). -/
def dCyl (S : Shrinker) (B : BSData) (s : ℝ) (hs : s = 1 ∨ s = -1) : Cyl where
  z0 := ((B.P B.τ₁).xi : ℂ)
  e := (s : ℂ) * S.rayDir
  L := 1
  X := 1
  norm_e := norm_sD hs
  L_pos := one_pos
  X_pos := one_pos

theorem dCyl_xi (hl : 0 < B.lam1) {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    (dCyl S B s hs).xi z = s * (B.lam1 * Yh S B z) := by
  rw [Yh_mul hl]
  unfold Cyl.xi dCyl Shrinker.rayY
  simp only
  rw [map_mul, Complex.conj_ofReal,
    show (z - ((B.P B.τ₁).xi : ℂ)) * ((s : ℂ) * conj S.rayDir) =
      (s : ℂ) * (conj S.rayDir * (z - ((B.P B.τ₁).xi : ℂ))) by ring, Complex.re_ofReal_mul]

/-- In the frame of a cylinder `K`: `ξ_D(z) − ξ_D(z₀) = ξ_K(z) Re q − η_K(z) Im q`, `q = e_K conj(sD)`. -/
theorem dxi_sub (K : Cyl) {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    (dCyl S B s hs).xi z - (dCyl S B s hs).xi K.z0 =
      K.xi z * (K.e * conj ((s : ℂ) * S.rayDir)).re - K.eta z * (K.e * conj ((s : ℂ) * S.rayDir)).im := by
  have h := xi_sub_eq_of_cyl K (dCyl S B s hs) z K.z0
  have h0 : K.xi K.z0 = 0 := by simp [Cyl.xi]
  have h1 : K.eta K.z0 = 0 := by simp [Cyl.eta]
  rw [h0, h1, sub_zero, sub_zero] at h
  exact h

/-- `Re q ≥ 1 − A²/2` and `|Im q| ≤ A` for a unit `q` with `0 < Re q`, `|Im q| ≤ A Re q`. -/
theorem unit_bounds {q : ℂ} (hq : ‖q‖ = 1) {A : ℝ} (hA : 0 ≤ A) (h0 : 0 < q.re) (h1 : |q.im| ≤ A * q.re) :
    1 - A ^ 2 / 2 ≤ q.re ∧ q.re ≤ 1 ∧ |q.im| ≤ A := by
  have hsq : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq q
    rw [hq, Complex.normSq_apply] at this; nlinarith
  have hre1 : q.re ≤ 1 := by nlinarith [sq_nonneg q.im]
  have him : q.im ^ 2 ≤ A ^ 2 * q.re ^ 2 := by
    have := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    rw [← abs_mul, abs_mul_self] at this; nlinarith
  refine ⟨?_, hre1, h1.trans (by nlinarith)⟩
  -- `Re² (1 + A²) ≥ 1`
  have h2 : 1 ≤ q.re ^ 2 * (1 + A ^ 2) := by nlinarith
  by_contra hlt
  push Not at hlt
  rcases le_or_gt (1 - A ^ 2 / 2) 0 with hn | hp
  · linarith
  · have h3 : q.re ^ 2 < (1 - A ^ 2 / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (A ^ 2)]

/-! ### The orientation sign and the axis angle -/

/-- **One sign for all members.** There is `s = ±1` such that for every member cylinder `K` with centre `ϑ₁(y)`,
`y ∈ [14, 700]`, `q = e_K conj(s·rayDir)` has `Re q > 0` and `|Im q| ≤ |f(t₁, y)| Re q`. -/
theorem axis_sign (hγ : IsCDF I γ) (ht1 : B.t1 ∈ I) (hP : PathData S γ θ₀ B τ') :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y ∈ Icc yG0 700, ∀ {L X : ℝ} {K : Cyl},
      IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ y) L X K →
      0 < (K.e * conj ((s : ℂ) * S.rayDir)).re ∧
        |(K.e * conj ((s : ℂ) * S.rayDir)).im| ≤ |B.f B.τ₁ y| * (K.e * conj ((s : ℂ) * S.rayDir)).re := by
  have hl := pd_lam1 hP
  have hl' : ((B.lam1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hray := pd_ray hP
  have hd : ContDiff ℝ ∞ (fun θ' => γ (B.t1, θ')) := hγ.slice_contDiff ht1
  set Dv : ℝ → ℂ := fun y => deriv (fun θ' => γ (B.t1, θ')) (B.ϑ (B.τ₁, y)) with hDv
  have hG : ∀ y, HasDerivAt ((B.P B.τ₁).curve γ) (Dv y / (B.lam1 : ℂ)) (B.ϑ (B.τ₁, y)) := fun y =>
    (((hd.differentiable (by simp)) (B.ϑ (B.τ₁, y))).hasDerivAt.sub_const ((B.P B.τ₁).xi : ℂ)).div_const
      ((B.P B.τ₁).lam : ℂ)
  set R : ℝ → ℝ := fun y => S.rayY (Dv y / (B.lam1 : ℂ)) with hR
  have hRne : ∀ y ∈ Icc yG0 700, R y ≠ 0 := fun y hy =>
    (Glue.ray_conj_mul S (by norm_num [yG0] : yG0 < 700) hray hy (hG y) 1 1).2.2
  have hRc : ContinuousOn R (Icc yG0 700) := by
    have h1 : Continuous (deriv (fun θ' => γ (B.t1, θ'))) := hd.continuous_deriv (by simp)
    have h2 : ContinuousOn (fun y => B.ϑ (B.τ₁, y)) (Icc yG0 700) := hray.ϑ_contDiffOn.continuousOn
    have h3 : Continuous fun z : ℂ => S.rayY (z / (B.lam1 : ℂ)) := by
      unfold Shrinker.rayY; fun_prop
    exact h3.comp_continuousOn (h1.comp_continuousOn h2)
  have h300 : (300 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  set s : ℝ := if 0 < R 300 then 1 else -1 with hsdef
  have hs : s = 1 ∨ s = -1 := by rw [hsdef]; split_ifs <;> simp
  have hsR : ∀ y ∈ Icc yG0 700, 0 < s * R y := by
    have hs300 : 0 < s * R 300 := by
      rw [hsdef]; split_ifs with h
      · simpa using h
      · have := hRne 300 h300; push Not at h
        have : R 300 < 0 := lt_of_le_of_ne h this
        linarith
    intro y hy
    by_contra hneg
    push Not at hneg
    have hsub : uIcc 300 y ⊆ Icc yG0 700 := uIcc_subset_Icc h300 hy
    have hc : ContinuousOn (fun z => s * R z) (uIcc 300 y) := (continuousOn_const.mul hRc).mono hsub
    have h0 : (0 : ℝ) ∈ uIcc (s * R 300) (s * R y) := by
      rw [mem_uIcc]; right; exact ⟨hneg, hs300.le⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc h0
    have : R z = 0 := by
      rcases hs with h | h <;> rw [h] at hz0 <;> simp at hz0 <;> linarith
    exact hRne z (hsub hz) this
  refine ⟨s, hs, fun y hy L X K hK => ?_⟩
  have hDne : Dv y ≠ 0 := hγ.reg B.t1 ht1 _
  set k := B.lam1 / ‖Dv y‖ with hk
  have hk0 : 0 < k := div_pos hl (norm_pos_iff.2 hDne)
  have hCe : K.e = (k : ℂ) * (Dv y / (B.lam1 : ℂ)) := by
    rw [hK.2.1, hP.theta1 y hy, hk, Complex.ofReal_div, div_mul_div_comm, mul_comm ((B.lam1 : ℝ) : ℂ) (Dv y),
      mul_div_mul_right _ _ hl']
  obtain ⟨e1, e2, -⟩ := Glue.ray_conj_mul S (by norm_num [yG0] : yG0 < 700) hray hy (hG y) k s
  have hp : 0 < s * k * R y := by
    have := hsR y hy; nlinarith
  refine ⟨by rw [hCe, e1]; exact hp, ?_⟩
  rw [hCe, e2, e1, abs_mul, abs_of_pos hp, f_τ₁_eq hP]

/-! ### Chart points on member arcs at `t₁` -/

/-- **A chart point on the `t₁` arc of a member.** Member cylinder `K` with centre `ϑ₁(y_K)`, unit `Lrel λ₁`,
half-width `X`; axis `q = e_K conj(sD)` with `|Im q| ≤ A Re q`, `0 < Re q`; a graph arc of `K` through the
centre at `t₁`. If `|y − y_K|(1 + A/2) < X Lrel`, then `ϑ₁(y)` lies on the arc at `t₁`. -/
theorem chart_mem_arc (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1)
    {yK y Lrel X A : ℝ} (hyK : yK ∈ Icc yG0 700) (hy : y ∈ Icc yG0 700) (hA : 0 ≤ A)
    {K : Cyl} (hK : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yK) (Lrel * B.lam1) X K)
    (hq0 : 0 < (K.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(K.e * conj ((s : ℂ) * S.rayDir)).im| ≤ A * (K.e * conj ((s : ℂ) * S.rayDir)).re)
    {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ K ta tb um up) (ht : B.t1 ∈ Icc ta tb)
    (hθ : B.ϑ₁ yK ∈ Icc (um B.t1) (up B.t1)) (hnum : |y - yK| * (1 + A / 2) < X * Lrel) :
    B.ϑ₁ y ∈ Icc (um B.t1) (up B.t1) := by
  have hl := pd_lam1 hP
  have hray := pd_ray hP
  have hsub : uIcc yK y ⊆ Icc yG0 700 := uIcc_subset_Icc hyK hy
  set φ : ℝ → ℝ := fun y' => B.ϑ (B.τ₁, y') with hφ
  have hφK : φ yK = B.ϑ₁ yK := (hP.theta1 yK hyK).symm
  have hφy : φ y = B.ϑ₁ y := (hP.theta1 y hy).symm
  rw [← hφy]
  rw [← hφK] at hθ
  refine Glue.mem_arc_of_chart hJ ht (hray.ϑ_contDiffOn.continuousOn.mono hsub) ?_ hθ
  intro y' hy'
  have hy'I := hsub hy'
  -- unit q
  set q := K.e * conj ((s : ℂ) * S.rayDir) with hqdef
  have hqn : ‖q‖ = 1 := by rw [hqdef, norm_mul, Complex.norm_conj, K.norm_e, norm_sD hs, one_mul]
  obtain ⟨-, hre1, him⟩ := unit_bounds hqn hA hq0 hq
  -- the slope of `h` is `≤ ½`
  have hhd : DifferentiableOn ℝ (fun y => B.h (B.τ₁, y)) (Icc yG0 700) :=
    hray.h_contDiffOn.differentiableOn one_ne_zero
  have hmv : ‖B.h (B.τ₁, y') - B.h (B.τ₁, yK)‖ ≤ 1 / 2 * ‖y' - yK‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_derivWithin_le hhd
      (fun z hz => by rw [Real.norm_eq_abs]; exact pd_slope hP z hz) hyK hy'I
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hdy : |y' - yK| ≤ |y - yK| := by
    rcases le_total yK y with h | h
    · rw [uIcc_of_le h] at hy'
      rw [abs_of_nonneg (by linarith [hy'.1]), abs_of_nonneg (by linarith)]; linarith [hy'.2]
    · rw [uIcc_of_ge h] at hy'
      rw [abs_of_nonpos (by linarith [hy'.2]), abs_of_nonpos (by linarith)]; linarith [hy'.1]
  -- the axial coordinate
  have hz : γ (B.t1, φ y') - K.z0 =
      (B.lam1 : ℂ) * (S.rayDir * (((y' - yK : ℝ) : ℂ) +
        ((B.h (B.τ₁, y') - B.h (B.τ₁, yK) : ℝ) : ℂ) * Complex.I)) := by
    rw [hK.1]
    show γ (B.t1, φ y') - γ (B.t1, B.ϑ₁ yK) = _
    rw [← hφK]
    simp only [hφ]
    rw [← hP.theta1 y' hy'I, ← hP.theta1 yK hyK, chart_pt hP hy'I, chart_pt hP hyK]
    unfold Shrinker.rayPt; push_cast; ring
  have hxi : K.xi (γ (B.t1, φ y')) =
      B.lam1 * ((y' - yK) * (S.rayDir * conj K.e).re -
        (B.h (B.τ₁, y') - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im) := by
    unfold Cyl.xi
    rw [hz]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  -- `S.rayDir * conj K.e = s * conj q`
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> simp
  have hDe : S.rayDir * conj K.e = (s : ℂ) * conj q := by
    rw [hqdef, map_mul, Complex.conj_conj]
    linear_combination (-(S.rayDir * conj K.e)) * hs2
  have hDre : (S.rayDir * conj K.e).re = s * q.re := by
    rw [hDe]; simp [Complex.mul_re]
  have hDim : (S.rayDir * conj K.e).im = -(s * q.im) := by
    rw [hDe]; simp [Complex.mul_im]
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hre : |(S.rayDir * conj K.e).re| ≤ 1 := by
    rw [hDre, abs_mul, habs, one_mul, abs_of_pos hq0]; exact hre1
  have him' : |(S.rayDir * conj K.e).im| ≤ A := by
    rw [hDim, abs_neg, abs_mul, habs, one_mul]; exact him
  rw [hxi, hK.2.2.2, hK.2.2.1, abs_mul, abs_of_pos hl]
  have hb1 : |(y' - yK) * (S.rayDir * conj K.e).re| ≤ |y' - yK| := by
    rw [abs_mul]; nlinarith [abs_nonneg (y' - yK)]
  have hb2 : |(B.h (B.τ₁, y') - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im| ≤ 1 / 2 * |y' - yK| * A := by
    rw [abs_mul]; exact mul_le_mul (by linarith) him' (abs_nonneg _) (by positivity)
  have hb : |(y' - yK) * (S.rayDir * conj K.e).re -
      (B.h (B.τ₁, y') - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im| < X * Lrel := by
    calc _ ≤ |(y' - yK) * (S.rayDir * conj K.e).re| +
          |(B.h (B.τ₁, y') - B.h (B.τ₁, yK)) * (S.rayDir * conj K.e).im| := abs_sub _ _
      _ ≤ |y' - yK| + 1 / 2 * |y' - yK| * A := add_le_add hb1 hb2
      _ = |y' - yK| * (1 + A / 2) := by ring
      _ ≤ |y - yK| * (1 + A / 2) := mul_le_mul_of_nonneg_right hdy (by positivity)
      _ < X * Lrel := hnum
  calc B.lam1 * |_| < B.lam1 * (X * Lrel) := mul_lt_mul_of_pos_left hb hl
    _ = X * (Lrel * B.lam1) := by ring

end CWFlow.Hairclip.Zone3V2.Cone
