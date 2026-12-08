import CWFlow.Hairclip.Gauge.Reparam
import CWFlow.Hairclip.RescaledFrameStatement
import CWFlow.Hairclip.Shrinker
import CWFlow.Hairclip.LemmaO.Defs

/-!
# C-M1: geometry of the ray graph `c(y) = S.rayPt y (H y) = rayDir · (y + i H(y))`

* `rayCurve_eq`: `rayCurve S H = fun y => S.rayDir * graphCurve H y` (pure algebra).
* rotation invariance: for `‖u‖ = 1`, the curve `u · c` has the same `‖c′‖`, `curv`, `dS`, `kss`, and
  unit normal `u · ν` (`unitNormal c = I c′/|c′|`, the project convention of `RescaledFrameStatement`).
* `gA_eq_coefA`, `gB_eq_coefB`.
* `kss_rayCurve`: `‖c′‖ = J := √(1+H′²)`, `ν = rayDir (i − H′)/J` (so the orientation of the normal
  is `i·c′/|c′|`, derived from the definition), and `J · κ_ss = ∂_y (gOp H)`.

Deviation from the spec's sketch: only `ContDiffOn ℝ 3 H O` is needed (not 5), since the identity is an
equality of `deriv`s of functions that agree on the open set `O`; the unit-modulus hypothesis `‖rayDir‖ = 1`
is supplied by `Shrinker.norm_rayDir` (no extra hypothesis).
-/

namespace CWFlow.Hairclip.Far

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge
open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

/-- The ray-graph curve `y ↦ S.rayPt y (H y)`. -/
def rayCurve (S : Shrinker) (H : ℝ → ℝ) : ℝ → ℂ := fun y => S.rayPt y (H y)

theorem rayCurve_eq (S : Shrinker) (H : ℝ → ℝ) :
    rayCurve S H = fun y => S.rayDir * graphCurve H y := by
  funext y
  simp only [rayCurve, Shrinker.rayPt, graphCurve]
  ring

theorem gA_eq_coefA (p : ℝ) : gA p = LemmaO.coefA p := rfl

theorem gB_eq_coefB (p : ℝ) : gB p = LemmaO.coefB p := rfl

/-! ### Rotation invariance -/

section Rot

variable {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ → ℂ)

include hu in
theorem inner_rot (a b : ℂ) : ⟪u * a, Complex.I * (u * b)⟫ = ⟪a, Complex.I * b⟫ := by
  have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Complex.normSq_apply] at h; nlinarith
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (a.im * b.re - a.re * b.im) * h1

theorem deriv_rot : deriv (fun y => u * c y) = fun y => u * deriv c y := by
  exact deriv_const_mul_field' (𝕜 := ℝ) (v := c) u

theorem deriv_deriv_rot : deriv (deriv (fun y => u * c y)) = fun y => u * deriv (deriv c) y := by
  rw [deriv_rot]; exact deriv_rot _

include hu in
theorem norm_deriv_rot (y : ℝ) : ‖deriv (fun y => u * c y) y‖ = ‖deriv c y‖ := by
  rw [deriv_rot, norm_mul, hu, one_mul]

include hu in
theorem curv_rot : curv (fun y => u * c y) = curv c := by
  funext y
  unfold curv
  rw [norm_deriv_rot hu, deriv_deriv_rot, deriv_rot]
  simp only []
  rw [inner_rot hu]

include hu in
theorem dS_rot (f : ℝ → ℝ) : dS (fun y => u * c y) f = dS c f := by
  funext y
  unfold dS
  rw [norm_deriv_rot hu]

include hu in
theorem kss_rot : kss (fun y => u * c y) = kss c := by
  funext y
  unfold kss
  rw [dS_rot hu, dS_rot hu, curv_rot hu]

include hu in
theorem unitNormal_rot (y : ℝ) : unitNormal (fun y => u * c y) y = u * unitNormal c y := by
  unfold unitNormal
  rw [norm_deriv_rot hu, deriv_rot]
  simp only []
  ring

end Rot

/-! ### The ray graph -/

theorem norm_deriv_rayCurve (S : Shrinker) {H : ℝ → ℝ} {y : ℝ} (hH : DifferentiableAt ℝ H y) :
    ‖deriv (rayCurve S H) y‖ = √(1 + deriv H y ^ 2) := by
  rw [rayCurve_eq, norm_deriv_rot S.norm_rayDir, (hasDerivAt_graphCurve hH).deriv, norm_one_add_I_mul]

/-- Unit normal of the ray graph (convention `ν = i c′/|c′|`) and `J κ_ss = ∂_y (gOp H)`, `J = √(1+H′²)`. -/
theorem kss_rayCurve {S : Shrinker} {H : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hH : ContDiffOn ℝ 3 H O)
    {y : ℝ} (hy : y ∈ O) :
    unitNormal (rayCurve S H) y = S.rayDir * (Complex.I - ((deriv H y : ℝ) : ℂ)) / (√(1 + deriv H y ^ 2) : ℂ) ∧
    √(1 + deriv H y ^ 2) * kss (rayCurve S H) y = deriv (gOp H) y := by
  have hHd : DifferentiableAt ℝ H y :=
    (hH.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hJ := sqrt_one_add_sq_pos (deriv H y)
  constructor
  · rw [rayCurve_eq, unitNormal_rot S.norm_rayDir]
    unfold unitNormal
    rw [(hasDerivAt_graphCurve hHd).deriv, norm_one_add_I_mul]
    have : (√(1 + deriv H y ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  · rw [rayCurve_eq, kss_rot S.norm_rayDir]
    unfold kss
    rw [dS_graph hHd]
    have hev : dS (graphCurve H) (curv (graphCurve H)) =ᶠ[𝓝 y] gOp H :=
      Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => dS_curv_graph hO hH hz
    rw [hev.deriv_eq]
    field_simp

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Far.rayCurve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayCurve_eq

/-- info: 'CWFlow.Hairclip.Far.kss_rayCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kss_rayCurve

/-- info: 'CWFlow.Hairclip.Far.curv_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_rot

end

end CWFlow.Hairclip.Far
