import CWFlow.Hairclip.Zone3V2.StatementsC
import CWFlow.Hairclip.Glue.Zone3CoverLate

/-!
# Z4 (v2c), step 1: arc identification on the cone members

Unit Z4P. For a cone member (centre `ϑ₁(y_c)`, `y_c ∈ [300, 380]`, cylinder `L = 50λ₁`, `X = 3`) and **every**
graph arc `J` over its cylinder on `[t₁, t(τ')]` through the centre, the whole arc `J(t(τ))` lies in the ray-chart
arc `ϑ(τ, [14, Ymax τ])`, for every `τ ∈ [τ₁, τ']`.

Route (the `Glue.cover_core` pattern with base offset `0`, plus an interval argument):
* `Φ(τ) = ϑ(τ, λ₁ y_c/λ(τ))` is continuous (`hϑc`), `Φ(τ₁) = θ_c ∈ J(t₁)`, and at points of the path already on
  `J` the axial coordinate is `≤ (10⁻⁵/0.9838 + 0.09308 · 37.6135) λ₁ < 150λ₁` (`xi_le_of_ray`, `eta_cone`), so
  `Φ(τ) ∈ J(t(τ))` (`mem_arc_of_preconnected'`);
* every point of `J(t)` has hand-off ray coordinate in `(112, 568)λ₁` (`|ξ_C| ≤ 150λ₁`, `|η_C| ≤ 37.6135λ₁`), while
  the ends `ϑ(τ, 14)`, `ϑ(τ, Ymax)` have hand-off ray coordinate `≤ 14.00001λ₁` resp. `≥ 699.99999λ₁`; so `J(t)`
  meets the chart arc and contains neither end, hence lies inside it (intermediate value theorem).
-/

open Set Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Curve CWFlow.Hairclip Step3 H6 Glue
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem lam1_pos (hP : PathData S γ θ₀ B τ') : 0 < B.lam1 := hP.lam_pos B.τ₁ ⟨le_rfl, hP.le⟩

theorem ymax_τ₁ (hP : PathData S γ θ₀ B τ') : B.Ymax B.τ₁ = 700 := by
  have h := (lam1_pos hP).ne'
  show 700 * B.lam1 / B.lam1 = 700
  field_simp

/-- `|rayY z| ≤ ‖z‖`. -/
theorem abs_rayY_le (S : Shrinker) (z : ℂ) : |S.rayY z| ≤ ‖z‖ := by
  unfold Shrinker.rayY
  calc |(conj S.rayDir * z).re| ≤ ‖conj S.rayDir * z‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, Complex.norm_conj, S.norm_rayDir, one_mul]

theorem rayY_add (S : Shrinker) (z w : ℂ) : S.rayY (z + w) = S.rayY z + S.rayY w := by
  unfold Shrinker.rayY; rw [mul_add, Complex.add_re]

/-- The ray coordinate of a scaled ray point. -/
theorem rayY_smul_rayPt (S : Shrinker) (l y h : ℝ) : S.rayY ((l : ℂ) * S.rayPt y h) = l * y := by
  have h1 : conj S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rayDir]; norm_num
  unfold Shrinker.rayY Shrinker.rayPt
  have e : conj S.rayDir * ((l : ℂ) * (S.rayDir * ((y : ℂ) + (h : ℂ) * Complex.I))) =
      (l : ℂ) * ((conj S.rayDir * S.rayDir) * ((y : ℂ) + (h : ℂ) * Complex.I)) := by ring
  rw [e, h1, one_mul]
  simp

/-- **The axis of a member at `τ₁`** (the `PathData` form of `Glue.axis_angle_handOff`): the axis `e` of a
member cylinder with centre `ϑ₁(y_c)` satisfies `e·conj(s·rayDir) = q`, `s = ±1`, `Re q > 0`,
`Im q = f(τ₁, y_c) Re q`. -/
theorem axis_τ₁ (hγ : IsCDF I γ) (ht1 : B.t1 ∈ I) (hP : PathData S γ θ₀ B τ') {yc : ℝ}
    (hyc : yc ∈ Icc yG0 700) {L X : ℝ} {C : Cyl}
    (hC : IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) L X C) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re ∧
      (C.e * conj ((s : ℂ) * S.rayDir)).im = B.f B.τ₁ yc * (C.e * conj ((s : ℂ) * S.rayDir)).re := by
  set Q := B.P B.τ₁
  have hY := ymax_τ₁ hP
  have hray := (hP.reg B.τ₁ ⟨le_rfl, hP.le⟩).2.1.ray
  have hyc' : yc ∈ Icc yG0 (B.Ymax B.τ₁) := by rw [hY]; exact hyc
  have hθ : B.ϑ₁ yc = B.ϑ (B.τ₁, yc) := hP.theta1 yc hyc
  have hd : Differentiable ℝ (fun θ' => γ (B.t1, θ')) := (hγ.slice_contDiff ht1).differentiable (by simp)
  set Dv := deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) with hDv
  have hDne : Dv ≠ 0 := hγ.reg B.t1 ht1 (B.ϑ₁ yc)
  have hl : 0 < Q.lam := lam1_pos hP
  have hl' : (Q.lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hG : HasDerivAt (Q.curve γ) (Dv / (Q.lam : ℂ)) (B.ϑ (B.τ₁, yc)) := by
    rw [← hθ]
    exact ((hd (B.ϑ₁ yc)).hasDerivAt.sub_const (Q.xi : ℂ)).div_const (Q.lam : ℂ)
  set k := Q.lam / ‖Dv‖ with hk
  have hk0 : 0 < k := div_pos hl (norm_pos_iff.2 hDne)
  have hCe : C.e = (k : ℂ) * (Dv / (Q.lam : ℂ)) := by
    rw [hC.2.1, hk, Complex.ofReal_div, div_mul_div_comm, mul_comm (Q.lam : ℂ) Dv,
      mul_div_mul_right _ _ hl']
  have hYlt : yG0 < B.Ymax B.τ₁ := by rw [hY]; norm_num [yG0]
  have key := ray_conj_mul S hYlt hray hyc' hG k
  set R := S.rayY (Dv / (Q.lam : ℂ)) with hR
  have hne : R ≠ 0 := (key 1).2.2
  have hfe : derivWithin (fun y => B.h (B.τ₁, y)) (Icc yG0 (B.Ymax B.τ₁)) yc = B.f B.τ₁ yc := rfl
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨e1, e2, -⟩ := key (-1)
    have hp : 0 < -1 * k * R := by nlinarith
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [hCe, e1]; exact hp
    · rw [hCe, e2, e1, hfe]
  · obtain ⟨e1, e2, -⟩ := key 1
    have hp : 0 < 1 * k * R := by nlinarith
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [hCe, e1]; exact hp
    · rw [hCe, e2, e1, hfe]

/-- Points of a graph arc have `|ξ_C| ≤ XL`. -/
theorem abs_xi_le_of_arc {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up) {s : ℝ}
    (hs : s ∈ Icc ta tb) {u : ℝ} (hu : u ∈ Icc (um s) (up s)) : |C.xi (γ (s, u))| ≤ C.X * C.L := by
  have h := hJ.image_eq hs
  have hm : (fun u => Gauge.xiOf C γ (s, u)) u ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [← h]; exact mem_image_of_mem _ hu
  exact abs_le.2 hm

/-- `‖z − z₀‖ ≤ |ξ_C(z)| + |η_C(z)|`. -/
theorem norm_sub_le_xi_eta (C : Cyl) (z : ℂ) : ‖z - C.z0‖ ≤ |C.xi z| + |C.eta z| := by
  have h : ‖(z - C.z0) * conj C.e‖ = ‖z - C.z0‖ := by rw [norm_mul, Complex.norm_conj, C.norm_e, mul_one]
  rw [← h]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- **Arc identification on a cone member.** -/
theorem arc_in_chart (hγ : IsCDF I γ) (hI : Icc B.t1 ((B.P τ').t) ⊆ I) (hP : PathData S γ θ₀ B τ')
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ' yG0 B.Ymax))
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hB4 : MemB4 γ B τ') (hax : AxisAngles (B.f B.τ₁))
    {yc : ℝ} (hyc : yc ∈ Icc (300 : ℝ) 380) {C : Cyl}
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    {um up : ℝ → ℝ} (hJ : GraphArc γ C B.t1 (B.P τ').t um up) (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1)) :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ u ∈ Icc (um (B.P τ).t) (up (B.P τ).t),
      ∃ y ∈ Icc yG0 (B.Ymax τ), B.ϑ (τ, y) = u := by
  have h1I : B.τ₁ ∈ Icc B.τ₁ τ' := ⟨le_rfl, hP.le⟩
  have hτ'I : τ' ∈ Icc B.τ₁ τ' := ⟨hP.le, le_rfl⟩
  obtain ⟨htm, hlle, hdrift, htime⟩ := frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have hl : 0 < B.lam1 := lam1_pos hP
  have htt : B.t1 ≤ (B.P τ').t := (htm τ' hτ'I).1
  have hY1 := ymax_τ₁ hP
  have hyc' : yc ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hyc.1], by linarith [hyc.2]⟩
  have ht1I : B.t1 ∈ I := hI ⟨le_rfl, htt⟩
  -- the member data and the B4 arc
  have hθc : B.ϑ₁ yc ∈ coneCentres B.ϑ₁ := ⟨yc, hyc, rfl⟩
  obtain ⟨ac, bc, hArc, hD⟩ := h5.1 _ hθc C hC
  obtain ⟨um', up', hJ', hθ', hA'⟩ := hB4.1 _ hθc C hC
  have heta' := eta_cone hγ hI htt hl htime hC hArc hD hJ' hθ' hA'
  obtain ⟨e1, e2⟩ := arcAt_unique (graphArc_slice hJ ⟨le_rfl, htt⟩) (graphArc_slice hJ' ⟨le_rfl, htt⟩) hθ hθ'
  have hsame := Gauge.arcUnique I γ C B.t1 (B.P τ').t um up um' up' hγ hI hJ hJ' e1 e2
  have heta : ∀ s ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (um s) (up s), |C.eta (γ (s, u))| ≤ 37.6135 * B.lam1 := by
    intro s hs u hu
    obtain ⟨f1, f2⟩ := hsame s hs
    exact heta' s hs u (by rw [← f1, ← f2]; exact hu)
  have hXL : C.X * C.L = 150 * B.lam1 := by rw [hC.2.2.2, hC.2.2.1]; norm_num [coneFam]; ring
  -- the centre point
  have hray1 := (hP.reg B.τ₁ h1I).2.1.ray
  have hyc1 : yc ∈ Icc yG0 (B.Ymax B.τ₁) := by rw [hY1]; exact hyc'
  have hθ1 : B.ϑ₁ yc = B.ϑ (B.τ₁, yc) := hP.theta1 yc hyc'
  have hz0 : C.z0 = ((B.P B.τ₁).lam : ℂ) * S.rayPt yc (B.h (B.τ₁, yc)) + ((B.P B.τ₁).xi : ℂ) := by
    rw [hC.1]
    show γ ((B.P B.τ₁).t, B.ϑ₁ yc) = _
    rw [hθ1, gamma_eq_curve (γ := γ) (B.P B.τ₁) hl.ne', hray1.graph yc hyc1]
  -- the path at fixed physical radius `λ₁ y_c`
  have hlc : ContinuousOn B.lam (Icc B.τ₁ τ') := fun τ hτ =>
    (hP.frame τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hTc : ContinuousOn (fun τ => (B.P τ).t) (Icc B.τ₁ τ') := fun τ hτ =>
    (hP.frame τ hτ).t_deriv.continuousAt.continuousWithinAt
  have hreg : ∀ τ ∈ Icc B.τ₁ τ', (τ, B.lam1 * yc / B.lam τ) ∈ U1P.regionV B.τ₁ τ' yG0 B.Ymax := by
    intro τ hτ
    have hlτ := hP.lam_pos τ hτ
    have hle := hlle τ hτ
    refine ⟨hτ, ?_, ?_⟩
    · show yG0 ≤ B.lam1 * yc / B.lam τ
      rw [le_div_iff₀ hlτ]; unfold yG0; nlinarith [hyc.1]
    · show B.lam1 * yc / B.lam τ ≤ 700 * B.lam1 / B.lam τ
      exact div_le_div_of_nonneg_right (by nlinarith [hyc.2]) hlτ.le
  have hΦc : ContinuousOn (fun τ => B.ϑ (τ, B.lam1 * yc / B.lam τ)) (Icc B.τ₁ τ') :=
    hϑc.comp (continuousOn_id.prodMk (continuousOn_const.div hlc fun τ hτ => (hP.lam_pos τ hτ).ne')) hreg
  have hb0 : B.ϑ (B.τ₁, B.lam1 * yc / B.lam B.τ₁) ∈ Icc (um (B.P B.τ₁).t) (up (B.P B.τ₁).t) := by
    have e : B.lam1 * yc / B.lam B.τ₁ = yc := by
      show B.lam1 * yc / B.lam1 = yc
      field_simp
    rw [e, ← hθ1]; exact hθ
  obtain ⟨s0, hs0, hq0, hqe⟩ := axis_τ₁ hγ ht1I hP hyc' hC
  have hf1 : |B.f B.τ₁ yc| ≤ AXcone := hax.2.1 yc hyc
  set q := C.e * conj ((s0 : ℂ) * S.rayDir) with hqdef
  have hqA : |q.im| ≤ AXcone * q.re := by
    rw [hqe, abs_mul, abs_of_pos hq0]; exact mul_le_mul_of_nonneg_right hf1 hq0.le
  have hq182 : |q.im| ≤ 0.182 * q.re := hqA.trans (mul_le_mul_of_nonneg_right (by norm_num [AXcone]) hq0.le)
  have hcge := re_ge_of_slope S.norm_rayDir C.norm_e hs0 hq0 hq182
  have hpath : ∀ τ ∈ Icc B.τ₁ τ', B.ϑ (τ, B.lam1 * yc / B.lam τ) ∈ Icc (um (B.P τ).t) (up (B.P τ).t) := by
    intro τ1 hτ1
    refine mem_arc_of_preconnected' hJ isPreconnected_Icc hTc htm hΦc ?_ h1I hτ1 hb0
    intro τ hτ hmem
    have hlτ := hP.lam_pos τ hτ
    have hyτ : B.lam1 * yc / B.lam τ ∈ Icc yG0 (B.Ymax τ) := (hreg τ hτ).2
    have hray := (hP.reg τ hτ).2.1.ray.graph _ hyτ
    have hz : γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) =
        ((B.P τ).lam : ℂ) * S.rayPt (B.lam1 * yc / B.lam τ) (B.h (τ, B.lam1 * yc / B.lam τ)) +
          ((B.P τ).xi : ℂ) := by
      rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
      exact congrArg (fun z => ((B.P τ).lam : ℂ) * z + ((B.P τ).xi : ℂ)) hray
    have ha : (B.P τ).lam * (B.lam1 * yc / B.lam τ) - (B.P B.τ₁).lam * yc = 0 := by
      have : (B.P τ).lam = B.lam τ := rfl
      have h2 : (B.P B.τ₁).lam = B.lam1 := rfl
      rw [this, h2]; field_simp; ring
    have hw : γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) - C.z0 =
        S.rayDir * (((0 : ℝ) : ℂ) +
          (((B.P τ).lam * B.h (τ, B.lam1 * yc / B.lam τ) - (B.P B.τ₁).lam * B.h (B.τ₁, yc) : ℝ) : ℂ) *
            Complex.I) +
        (((B.P τ).xi - (B.P B.τ₁).xi : ℝ) : ℂ) := by
      rw [hz, hz0, ← ha]
      unfold Shrinker.rayPt
      push_cast
      ring
    have hgeo := xi_le_of_ray S.norm_rayDir C.norm_e hs0 hq0 hqA hw
    have heta1 : |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) - C.z0) * conj C.e).im| ≤
        37.6135 * B.lam1 := heta _ (htm τ hτ) _ hmem
    have hd : ‖((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ)‖ ≤ 1 / 100000 * B.lam1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hdrift τ hτ
    have hxi : C.xi (γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ))) =
        ((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) - C.z0) * conj C.e).re := rfl
    rw [hxi, hXL]
    set Xi := |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) - C.z0) * conj C.e).re|
    set Et := |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * yc / B.lam τ)) - C.z0) * conj C.e).im|
    rw [abs_zero] at hgeo
    have hgeo' : q.re * Xi ≤ 1 / 100000 * B.lam1 + AXcone * q.re * Et := by
      have := hgeo; rw [zero_add] at this; linarith
    by_contra hge
    push Not at hge
    have h1 : q.re * (150 * B.lam1) ≤ q.re * Xi := mul_le_mul_of_nonneg_left hge hq0.le
    have hA : AXcone * q.re * Et ≤ AXcone * q.re * (37.6135 * B.lam1) :=
      mul_le_mul_of_nonneg_left heta1 (mul_nonneg (by norm_num [AXcone]) hq0.le)
    have h2 : q.re * (150 * B.lam1) ≤ 1 / 100000 * B.lam1 + AXcone * q.re * (37.6135 * B.lam1) := by
      linarith
    unfold AXcone at h2
    have h3 : q.re * B.lam1 * (150 - 9308e-5 * 37.6135) ≤ 1 / 100000 * B.lam1 := by linarith
    have h4 : 0.9838 * B.lam1 ≤ q.re * B.lam1 := mul_le_mul_of_nonneg_right hcge hl.le
    nlinarith
  -- the hand-off ray coordinate on `J(t)` and at the chart ends
  have hξ1 : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc yG0 (B.Ymax τ),
      S.rayY (γ ((B.P τ).t, B.ϑ (τ, y)) - ((B.P B.τ₁).xi : ℂ)) =
        B.lam τ * y + S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ) := by
    intro τ hτ y hy
    have hlτ := hP.lam_pos τ hτ
    have hray := (hP.reg τ hτ).2.1.ray.graph y hy
    rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne', hray]
    have e : ((B.P τ).lam : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) - ((B.P B.τ₁).xi : ℂ) =
        ((B.P τ).lam : ℂ) * S.rayPt y (B.h (τ, y)) + ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ) := by
      push_cast; ring
    rw [e, rayY_add, rayY_smul_rayPt]; rfl
  have hJray : ∀ s ∈ Icc B.t1 (B.P τ').t, ∀ u ∈ Icc (um s) (up s),
      112 * B.lam1 < S.rayY (γ (s, u) - ((B.P B.τ₁).xi : ℂ)) ∧
        S.rayY (γ (s, u) - ((B.P B.τ₁).xi : ℂ)) < 568 * B.lam1 := by
    intro s hs u hu
    have hx := abs_xi_le_of_arc hJ hs hu
    have he := heta s hs u hu
    have hn := norm_sub_le_xi_eta C (γ (s, u))
    have hr := abs_rayY_le S (γ (s, u) - C.z0)
    have e : γ (s, u) - ((B.P B.τ₁).xi : ℂ) = (γ (s, u) - C.z0) +
        ((B.P B.τ₁).lam : ℂ) * S.rayPt yc (B.h (B.τ₁, yc)) := by rw [hz0]; ring
    rw [e, rayY_add, rayY_smul_rayPt]
    have h2 : (B.P B.τ₁).lam = B.lam1 := rfl
    rw [h2, hXL] at *
    constructor <;> nlinarith [abs_le.1 hr, hyc.1, hyc.2]
  intro τ hτ u hu
  have hlτ := hP.lam_pos τ hτ
  have hle := hlle τ hτ
  have ht := htm τ hτ
  have hsI : (B.P τ).t ∈ Icc B.t1 (B.P τ').t := ht
  have hdr : |S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ)| ≤ 1 / 100000 * B.lam1 := by
    refine (abs_rayY_le S _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hdrift τ hτ
  have hYm : B.lam τ * B.Ymax τ = 700 * B.lam1 := by
    show B.lam τ * (700 * B.lam1 / B.lam τ) = _; field_simp
  have hY14 : yG0 ≤ B.Ymax τ := by
    show (14 : ℝ) ≤ 700 * B.lam1 / B.lam τ
    rw [le_div_iff₀ hlτ]; nlinarith
  have hray := (hP.reg τ hτ).2.1.ray
  set φ := fun y => B.ϑ (τ, y) with hφ
  have hc : ContinuousOn φ (Icc yG0 (B.Ymax τ)) := hray.ϑ_contDiffOn.continuousOn
  have h14m : yG0 ∈ Icc yG0 (B.Ymax τ) := ⟨le_rfl, hY14⟩
  have hYm' : B.Ymax τ ∈ Icc yG0 (B.Ymax τ) := ⟨hY14, le_rfl⟩
  -- the ends are not on `J(t)`
  have hn0 : φ yG0 ∉ Icc (um (B.P τ).t) (up (B.P τ).t) := by
    intro hm
    have h1 := (hJray _ hsI _ hm).1
    have h2 := hξ1 τ hτ yG0 h14m
    simp only [hφ] at h1
    rw [h2] at h1
    have : B.lam τ * yG0 ≤ B.lam1 * 14 := by unfold yG0; nlinarith
    linarith [abs_le.1 hdr]
  have hn1 : φ (B.Ymax τ) ∉ Icc (um (B.P τ).t) (up (B.P τ).t) := by
    intro hm
    have h1 := (hJray _ hsI _ hm).2
    have h2 := hξ1 τ hτ (B.Ymax τ) hYm'
    simp only [hφ] at h1
    rw [h2, hYm] at h1
    linarith [abs_le.1 hdr]
  have hΦ := hpath τ hτ
  have hyΦ : B.lam1 * yc / B.lam τ ∈ Icc yG0 (B.Ymax τ) := (hreg τ hτ).2
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hY14 hc hray.ϑ_injOn with hm | hm
  · have a1 : φ yG0 ≤ φ (B.lam1 * yc / B.lam τ) := hm.monotoneOn h14m hyΦ hyΦ.1
    have a2 : φ (B.lam1 * yc / B.lam τ) ≤ φ (B.Ymax τ) := hm.monotoneOn hyΦ hYm' hyΦ.2
    have b1 : φ yG0 < um (B.P τ).t := by
      by_contra hc'; push Not at hc'
      exact hn0 ⟨hc', a1.trans hΦ.2⟩
    have b2 : up (B.P τ).t < φ (B.Ymax τ) := by
      by_contra hc'; push Not at hc'
      exact hn1 ⟨hΦ.1.trans a2, hc'⟩
    obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc hY14 hc ⟨b1.le.trans hu.1, hu.2.trans b2.le⟩
    exact ⟨y, hy, hyu⟩
  · have a1 : φ (B.lam1 * yc / B.lam τ) ≤ φ yG0 := hm.antitoneOn h14m hyΦ hyΦ.1
    have a2 : φ (B.Ymax τ) ≤ φ (B.lam1 * yc / B.lam τ) := hm.antitoneOn hyΦ hYm' hyΦ.2
    have b1 : up (B.P τ).t < φ yG0 := by
      by_contra hc'; push Not at hc'
      exact hn0 ⟨hΦ.1.trans a1, hc'⟩
    have b2 : φ (B.Ymax τ) < um (B.P τ).t := by
      by_contra hc'; push Not at hc'
      exact hn1 ⟨hc', a2.trans hΦ.2⟩
    obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc' hY14 hc ⟨b2.le.trans hu.1, hu.2.trans b1.le⟩
    exact ⟨y, hy, hyu⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.arc_in_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arc_in_chart

end CWFlow.Hairclip.Zone3V2.Z4
