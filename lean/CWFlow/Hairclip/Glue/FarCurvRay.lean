import CWFlow.Hairclip.Far.RayGraphGeom
import CWFlow.Hairclip.BSMembers
import CWFlow.Hairclip.Glue.FarSym

/-!
# Far/energy M3: curvature of the rescaled curve on the ray chart

`SCOPE_FAR_ENERGY.md` §4, module M3 (planned name `FarEnergy/RayCurv.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §53.

* `curv_graph_inv` (generic, 1D): if `c` is smooth and `x ↦ c (φ x) = x + i k(x)` on an open set `O` with `φ`
  continuous and `Re c′(φ x) ≠ 0`, then `k` is twice differentiable there and `|κ_c(φ x)| ≤ |k″(x)|`
  (`κ = k″ (1 + k′²)^{-3/2}` up to sign). The proof is the 1D inverse function theorem
  (`HasDerivAt.of_local_left_inverse`) and the chain rule; **no regularity of `φ` beyond continuity is assumed**.
* `abs_curv_rayChart_le`: for a ray chart (`IsRayChart`, only `C¹` within `[Y₀, Y₁]`) of a smooth curve, at an
  interior point, `|κ(ϑ y)| ≤ |∂_y^{within} ∂_y^{within} h (y)|`.
* `abs_curv_ray_le_fD` (the M3 statement): for any bootstrap data `B` (e.g. `bsCanon …`) with the members at `τ` and
  `(B.P τ).t ∈ I`: `|curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ |B.fD τ y| / y` for `y ∈ Ioo yG0 (B.Ymax τ)`.
* `ray_disjunct_core`, `ray_disjunct_zone12`: the ray disjunct of `Zone3M1Hyp.far_cover` with `Cray = 0.52`
  (B2′.f1 on `[28, 60]`, B3U(b) on `{56 ≤ y, λ y < rChi λ₁}`); `mirror_disjunct`: the mirror disjunct at
  `2θ₀ − ϑ(y)` under `U1.SymAbout`.

**Regularity question of the scope (resolved).** The scope asked which lemma gives `C²` regularity of the ray chart at
`τ ≠ τ₁`. None is needed: `C²` (indeed `C^∞`) of `h(τ, ·)` on the open chart interval follows from the `C¹` chart
of member G (`IsRayChart`) and the smoothness of the flow slice (`IsCDF`), via the 1D inverse function theorem
(`curv_graph_inv`). The endpoints `y = 14`, `y = Ymax` are excluded (`Ioo`): there the within-derivatives are
one-sided and the statement is not needed by M8 (`y ≥ 43` there, and `y = Ymax` lies on a far arc, M6).
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.Glue.FarCurvRay

open CWFlow.Curve CWFlow.Hairclip Step3

/-! ### Generic 1D facts -/

theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u => (f u).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u => (f u).im) f'.im x := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

/-- **Curvature of a graph through an inverse parametrisation.** `c` smooth, `c (φ x) = x + i k(x)` on an open `O`,
`φ` continuous on `O`, `Re c′(φ x) ≠ 0`. Then `k′` is differentiable at `x₀ ∈ O` with derivative `D` and
`|κ_c(φ x₀)| ≤ |D|` (in fact `D = N/(Re c′)³`, `κ = N/|c′|³`). -/
theorem curv_graph_inv {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {φ k : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hφc : ∀ x ∈ O, ContinuousAt φ x) (hre : ∀ x ∈ O, (c (φ x)).re = x)
    (him : ∀ x ∈ O, (c (φ x)).im = k x) (hne : ∀ x ∈ O, (deriv c (φ x)).re ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ O) :
    ∃ D : ℝ, HasDerivAt (deriv k) D x₀ ∧ |curv c (φ x₀)| ≤ |D| := by
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hc1d : Differentiable ℝ (deriv c) :=
    (contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp)
  have hφ : ∀ x ∈ O, HasDerivAt φ ((deriv c (φ x)).re)⁻¹ x := fun x hx =>
    HasDerivAt.of_local_left_inverse (f := fun u => (c u).re) (hφc x hx)
      (hasDerivAt_re_comp (hcd (φ x)).hasDerivAt) (hne x hx)
      (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => hre y hy)
  have hk : ∀ x ∈ O, HasDerivAt k
      ((deriv c (φ x)).im * ((deriv c (φ x)).re)⁻¹) x := fun x hx => by
    have h1 := (hasDerivAt_im_comp (hcd (φ x)).hasDerivAt).comp x (hφ x hx)
    refine h1.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => (him y hy).symm
  have hdk : deriv k =ᶠ[𝓝 x₀]
      fun x => (deriv c (φ x)).im * ((deriv c (φ x)).re)⁻¹ :=
    Filter.eventually_of_mem (hO.mem_nhds hx₀) fun x hx => (hk x hx).deriv
  have hv : (deriv c (φ x₀)).re ≠ 0 := hne x₀ hx₀
  have hGd : HasDerivAt (fun u => (deriv c u).im * ((deriv c u).re)⁻¹)
      ((deriv (deriv c) (φ x₀)).im * ((deriv c (φ x₀)).re)⁻¹ +
        (deriv c (φ x₀)).im * (-(deriv (deriv c) (φ x₀)).re / (deriv c (φ x₀)).re ^ 2)) (φ x₀) :=
    (hasDerivAt_im_comp (hc1d (φ x₀)).hasDerivAt).mul
      ((hasDerivAt_re_comp (hc1d (φ x₀)).hasDerivAt).inv hv)
  have hD := (hGd.comp x₀ (hφ x₀ hx₀)).congr_of_eventuallyEq hdk
  refine ⟨_, hD, ?_⟩
  set v := deriv c (φ x₀) with hv_def
  set w := deriv (deriv c) (φ x₀) with hw_def
  have hD' : (w.im * (v.re)⁻¹ + v.im * (-w.re / v.re ^ 2)) * (v.re)⁻¹ =
      (w.im * v.re - v.im * w.re) / v.re ^ 3 := by
    field_simp
    ring
  have hcurv : curv c (φ x₀) = (w.im * v.re - v.im * w.re) / ‖v‖ ^ 3 := by
    unfold curv
    rw [← hv_def, ← hw_def]
    congr 1
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hD', hcurv, abs_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v‖ ^ 3), abs_pow]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (abs_pos.2 hv) 3)
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm v) 3)

/-- At an interior point the iterated within-derivative on `[a, b]` is the ordinary second derivative. -/
theorem derivWithin_derivWithin_eq {k : ℝ → ℝ} {a b x D : ℝ} (hx : x ∈ Ioo a b)
    (hD : HasDerivAt (deriv k) D x) :
    derivWithin (derivWithin k (Icc a b)) (Icc a b) x = D := by
  have he : derivWithin k (Icc a b) =ᶠ[𝓝 x] deriv k := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), he.deriv_eq, hD.deriv]

/-! ### The ray chart -/

/-- **Curvature on a ray chart** (only the `C¹` chart of `IsRayChart` and smoothness of `c`):
`|κ_c(ϑ y)| ≤ |h″(y)|` at interior points, `h″` the iterated within-derivative on `[Y₀, Y₁]`. -/
theorem abs_curv_rayChart_le {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Y₀ Y₁ : ℝ}
    {h ϑ : ℝ → ℝ} (hr : IsRayChart S c Y₀ Y₁ h ϑ) {y : ℝ} (hy : y ∈ Ioo Y₀ Y₁) :
    |curv c (ϑ y)| ≤ |derivWithin (derivWithin h (Icc Y₀ Y₁)) (Icc Y₀ Y₁) y| := by
  have hu : ‖(starRingEnd ℂ) S.rayDir‖ = 1 := by rw [Complex.norm_conj]; exact S.norm_rayDir
  have hu1 : (starRingEnd ℂ) S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rayDir]; norm_num
  set c' : ℝ → ℂ := fun θ => (starRingEnd ℂ) S.rayDir * c θ with hc'
  have hc'd : ContDiff ℝ ∞ c' := contDiff_const.mul hc
  have hcurv : curv c' = curv c := Far.curv_rot hu c
  have hgraph : ∀ z ∈ Icc Y₀ Y₁, c' (ϑ z) = (z : ℂ) + (h z : ℂ) * Complex.I := by
    intro z hz
    simp only [hc', hr.graph z hz, Shrinker.rayPt]
    rw [← mul_assoc, hu1, one_mul]
  have hre : ∀ z ∈ Ioo Y₀ Y₁, (c' (ϑ z)).re = z := fun z hz => by
    rw [hgraph z (Ioo_subset_Icc_self hz)]; simp
  have him : ∀ z ∈ Ioo Y₀ Y₁, (c' (ϑ z)).im = h z := fun z hz => by
    rw [hgraph z (Ioo_subset_Icc_self hz)]; simp
  have hϑd : ∀ z ∈ Ioo Y₀ Y₁, DifferentiableAt ℝ ϑ z := fun z hz =>
    (hr.ϑ_contDiffOn.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hz)).differentiableAt
      (Icc_mem_nhds hz.1 hz.2)
  have hφc : ∀ z ∈ Ioo Y₀ Y₁, ContinuousAt ϑ z := fun z hz => (hϑd z hz).continuousAt
  have hne : ∀ z ∈ Ioo Y₀ Y₁, (deriv c' (ϑ z)).re ≠ 0 := by
    intro z hz
    have h1 : HasDerivAt (fun x => (c' (ϑ x)).re) ((deriv c' (ϑ z)).re * deriv ϑ z) z :=
      (hasDerivAt_re_comp ((hc'd.differentiable (by simp)) (ϑ z)).hasDerivAt).comp z
        (hϑd z hz).hasDerivAt
    have h2 : HasDerivAt (fun x => (c' (ϑ x)).re) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
      exact hre x hx
    exact left_ne_zero_of_mul_eq_one (h1.unique h2)
  obtain ⟨D, hD, hle⟩ := curv_graph_inv hc'd isOpen_Ioo hφc hre him hne hy
  rw [hcurv] at hle
  rw [derivWithin_derivWithin_eq hy hD]
  exact hle

/-- The `y f_y` form: `|κ_c(ϑ y)| ≤ |slopeD Ymax h y| / y` on the open chart interval `(14, Ymax)`. -/
theorem abs_curv_le_slopeD {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Ymax : ℝ} {h ϑ : ℝ → ℝ}
    (hr : IsRayChart S c yG0 Ymax h ϑ) {y : ℝ} (hy : y ∈ Ioo yG0 Ymax) :
    |curv c (ϑ y)| ≤ |slopeD Ymax h y| / y := by
  have hy0 : 0 < y := lt_trans (by norm_num [yG0]) hy.1
  have e : slopeD Ymax h y = y * derivWithin (derivWithin h (Icc yG0 Ymax)) (Icc yG0 Ymax) y := rfl
  rw [e, abs_mul, abs_of_pos hy0, mul_div_cancel_left₀ _ hy0.ne']
  exact abs_curv_rayChart_le hc hr hy

/-- The flow curve in a frame with `t ∈ I` is smooth (same as `Glue.ChartReg.curve_contDiff`, restated to keep the
imports light). -/
theorem frame_curve_contDiff {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {P : FramePt} (ht : P.t ∈ I) :
    ContDiff ℝ ∞ (P.curve γ) := by
  show ContDiff ℝ ∞ (fun θ => (γ (P.t, θ) - (P.xi : ℂ)) / (P.lam : ℂ))
  exact ((hγ.slice_contDiff ht).sub contDiff_const).div_const _

/-! ### The bootstrap form -/

section Boot

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τ : ℝ}

/-- **M3 (`SCOPE_FAR_ENERGY.md`).** With the members at `τ` and `(B.P τ).t ∈ I`:
`|κ_Γ(ϑ(τ, y))| ≤ |y f_y(τ, y)| / y` on `y ∈ (14, Ymax(τ))`. -/
theorem abs_curv_ray_le_fD (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) {y : ℝ}
    (hy : y ∈ Ioo yG0 (B.Ymax τ)) :
    |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ |B.fD τ y| / y := by
  obtain ⟨⟨_, hG⟩, _⟩ := hM
  exact abs_curv_le_slopeD (frame_curve_contDiff hγ ht) hG.1.ray hy

/-- The ray disjunct of `far_cover` with a given bound `|y f_y| ≤ Cray` at `y`. -/
theorem ray_disjunct (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) {y Cray : ℝ}
    (hy : y ∈ Ioo yG0 (B.Ymax τ)) (hb : |B.fD τ y| ≤ Cray) :
    (B.P τ).curve γ (B.ϑ (τ, y)) = S.rayPt y (B.h (τ, y)) ∧
      |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ Cray / y := by
  have hy0 : 0 < y := lt_trans (by norm_num [yG0]) hy.1
  refine ⟨?_, (abs_curv_ray_le_fD hγ ht hM hy).trans (div_le_div_of_nonneg_right hb hy0.le)⟩
  obtain ⟨⟨_, hG⟩, _⟩ := hM
  exact hG.1.ray.graph y (Ioo_subset_Icc_self hy)

/-- **Ray disjunct, core** `y ∈ [28, 60]` (B2′.f1), `Cray = 0.52`. -/
theorem ray_disjunct_core (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) {y : ℝ}
    (hy : y ∈ Ioo yG0 (B.Ymax τ)) (hy' : y ∈ Icc (28 : ℝ) 60) :
    (B.P τ).curve γ (B.ϑ (τ, y)) = S.rayPt y (B.h (τ, y)) ∧
      |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ 0.52 / y := by
  have hb : |B.fD τ y| ≤ 0.52 := by
    obtain ⟨_, ⟨_, _, hB2, _⟩, _⟩ := hM
    exact hB2.f1 y hy'
  exact ray_disjunct hγ ht hM hy hb

/-- **Ray disjunct, zones I/II** `56 ≤ y`, `λ y < rChi λ₁` (B3U(b)), `Cray = 0.52`. -/
theorem ray_disjunct_zone12 (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) {y : ℝ}
    (hy : y ∈ Ioo yG0 (B.Ymax τ)) (h56 : 56 ≤ y) (hr : B.lam τ * y < rChi * B.lam1) :
    (B.P τ).curve γ (B.ϑ (τ, y)) = S.rayPt y (B.h (τ, y)) ∧
      |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ 0.52 / y := by
  have hb : |B.fD τ y| ≤ 0.52 := by
    obtain ⟨_, ⟨_, _, _, hB3, _⟩, _⟩ := hM
    exact (hB3 y h56 hr).2.1
  exact ray_disjunct hγ ht hM hy hb

/-- **The mirror disjunct** at `θ = 2θ₀ − ϑ(τ, y)` under `U1.SymAbout I γ θ₀`. -/
theorem mirror_disjunct (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (ht : (B.P τ).t ∈ I)
    (hM : Mem S D γ θ₀ B K τ) {y Cray : ℝ} (hy : y ∈ Ioo yG0 (B.Ymax τ)) (hb : |B.fD τ y| ≤ Cray) :
    conj ((B.P τ).curve γ (2 * θ₀ - B.ϑ (τ, y))) = S.rayPt y (B.h (τ, y)) ∧
      |curv ((B.P τ).curve γ) (2 * θ₀ - B.ϑ (τ, y))| ≤ Cray / y := by
  obtain ⟨h1, h2⟩ := ray_disjunct hγ ht hM hy hb
  have hsym := FarSym.curve_symm hs ht (B.ϑ (τ, y) - θ₀)
  have e1 : θ₀ - (B.ϑ (τ, y) - θ₀) = 2 * θ₀ - B.ϑ (τ, y) := by ring
  have e2 : θ₀ + (B.ϑ (τ, y) - θ₀) = B.ϑ (τ, y) := by ring
  have hcv := FarSym.curv_reflect (FarSym.curve_symm hs ht) (B.ϑ (τ, y) - θ₀)
  rw [e1, e2] at hsym hcv
  refine ⟨?_, ?_⟩
  · rw [hsym, Complex.conj_conj, h1]
  · rw [hcv]; exact h2

end Boot

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.curv_graph_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_graph_inv

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.abs_curv_rayChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_rayChart_le

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.abs_curv_ray_le_fD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_ray_le_fD

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.ray_disjunct_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_disjunct_core

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.ray_disjunct_zone12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_disjunct_zone12

/-- info: 'CWFlow.Hairclip.Glue.FarCurvRay.mirror_disjunct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mirror_disjunct

end CWFlow.Hairclip.Glue.FarCurvRay
