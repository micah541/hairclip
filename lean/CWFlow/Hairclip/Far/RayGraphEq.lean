import CWFlow.Hairclip.Far.RayGraphGeom
import CWFlow.Hairclip.RescaledFrame
import CWFlow.Hairclip.GraphOpReparam
import CWFlow.Hairclip.SA.Defs

/-!
# C-M2: the far-field ray-graph equation and the slope equation (`SCOPE_REG_CONT_SLOPE.md` §3, C2–C4)

Setting. `γ` is a curve diffusion flow (`IsCDF I γ`, velocity `−κ_ss N`), `(t, λ, ξ)` a frame path solving the frame
ODE at `τ` (`t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λ b`, the hypotheses of `rescaledFrame_statement` and the fields of
`Step3.FrameLaw`), `Γ = frameCurve γ t λ ξ` the rescaled curve. A **ray-graph chart** at `(τ, y)`
(`RayGraphChartAt`) is an open `W ∋ (τ, y)` with `Θ, H` `C^∞` on `W` and `Γ(σ, Θ(σ, z)) = S.rayPt z (H(σ, z))` on `W`
(this is what `U1P.U1dVConcl` gives near interior points of `regionV`).

* `rayGraphEquation` (C2+C3): with `h = H(τ, ·)`, `u = S.rayDir = e^{iθ_∞}`,
  `H_τ = −∂_y(gOp h) − (¼ − a)(y h′ − h) − b (Re u · h′ + Im u)`.
  Proof: differentiate `γ(t(σ), Θ(σ, y)) = ξ(σ) + λ(σ) rayPt y (H(σ, y))` in `σ` (joint chain rule for `γ`), take the
  inner product with the unit normal `ν` of the ray graph `y ↦ rayPt y (h y)`: the `Θ_τ Γ_θ` term drops since
  `Γ_θ ∥ c′`; `κ_ss ν` is reparametrisation invariant (`kssNu_reparam`) and scales by `λ³`; `J κ_ss = ∂_y gOp h`,
  `ν = u(i − h′)/J` (`kss_rayCurve`).
* `slopeEqAt_of_rayGraph` (C4): for the slope `V(σ, s) = ∂_y H(σ, eˢ)`, the exact `SA.SlopeEqAt` with
  `cθ = −Re(rayDir)` (`|cθ| ≤ 1`, `abs_cθ_le`): `∂_y` of the previous identity (Schwarz, `pt_pθ`), then `y = eˢ`:
  `G(s) := slopeG V(τ,·)(s) = e^{2s}(gOp h)(eˢ)` and `G_ss − 5G_s + 6G = e^{4s}(gOp h)″(eˢ)`.
* `slopeEqAt_congr`: `SlopeEqAt` only depends on the germ of `V` at `(τ, s)` (for the transfer to `B.f`, C5).

Deviations from the spec sketch (`SCOPE_REG_CONT_SLOPE.md` C-M2): `RayGraphChartAt` is a `def` (an existential), not a
`structure … : Prop` with a `Set` field (not a legal `Prop` structure); the chart predicate takes the rescaled curve
`Γ` as a function (`frameCurve γ t lam xi`) exactly as the spec. The `b`-term comes out as
`−b (Re u · h′ + Im u)` (the spec's sketch had `− Im u`; computed here: `⟨e₁, ν⟩ = −(Re u h′ + Im u)/J`).
-/

namespace CWFlow.Hairclip.Far

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

/-- **Ray-graph chart at `(τ, y)`**: on an open `W ∋ (τ, y)`, `Θ` and `H` are `C^∞` and
`Γ(σ, Θ(σ, z)) = e^{iθ_∞}(z + i H(σ, z))`. -/
def RayGraphChartAt (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (Θ H : ℝ × ℝ → ℝ) (τ y : ℝ) : Prop :=
  ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (τ, y) ∈ W ∧ ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ H W ∧
    ∀ p ∈ W, Γ (p.1, Θ p) = S.rayPt p.2 (H p)

/-! ### Inner products with the ray-graph normal -/

section Inner

theorem re_sq_add_im_sq_of_norm {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  rw [Complex.normSq_apply] at h; nlinarith

theorem rayNormal_eq (u : ℂ) (p J : ℝ) (hJ : J ≠ 0) :
    u * (Complex.I - (p : ℂ)) / (J : ℂ) = u * (((-p / J : ℝ) : ℂ) + ((1 / J : ℝ) : ℂ) * Complex.I) := by
  have : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  push_cast
  field_simp
  ring_nf

theorem inner_rayNormal {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) (p J : ℝ) (hJ : J ≠ 0) :
    ⟪u * a, u * (Complex.I - (p : ℂ)) / (J : ℂ)⟫ = (a.im - p * a.re) * J⁻¹ := by
  have h1 := re_sq_add_im_sq_of_norm hu
  rw [rayNormal_eq u p J hJ]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
  linear_combination ((a.im - p * a.re) * J⁻¹) * h1

theorem inner_one_rayNormal (u : ℂ) (p J : ℝ) (hJ : J ≠ 0) :
    ⟪(1 : ℂ), u * (Complex.I - (p : ℂ)) / (J : ℂ)⟫ = -(u.re * p + u.im) * J⁻¹ := by
  rw [rayNormal_eq u p J hJ]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  ring

theorem inner_self_rayNormal {u : ℂ} (hu : ‖u‖ = 1) (p : ℝ) :
    ⟪u * (Complex.I - (p : ℂ)) / ((√(1 + p ^ 2) : ℝ) : ℂ), u * (Complex.I - (p : ℂ)) / ((√(1 + p ^ 2) : ℝ) : ℂ)⟫
      = 1 := by
  have hJ := sqrt_one_add_sq_pos p
  rw [real_inner_self_eq_norm_sq]
  have e : Complex.I - (p : ℂ) = Complex.I * (1 + Complex.I * (p : ℂ)) := by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [norm_div, norm_mul, hu, e, norm_mul, Complex.norm_I, norm_one_add_I_mul, Complex.norm_real,
    Real.norm_of_nonneg hJ.le]
  rw [one_mul, one_mul, div_self hJ.ne']
  norm_num

/-- `⟪r c′, ν⟫ = 0` for `ν = i c′/|c′|`. -/
theorem inner_deriv_unitNormal (c : ℝ → ℂ) (y r : ℝ) :
    ⟪(r : ℂ) * deriv c y, unitNormal c y⟫ = 0 := by
  unfold unitNormal
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  ring

end Inner

theorem abs_cθ_le (S : Shrinker) : |-(S.rayDir).re| ≤ 1 := by
  rw [abs_neg]
  exact (Complex.abs_re_le_norm _).trans S.norm_rayDir.le

/-! ### C2 + C3: the ray-graph equation -/

/-- **The rescaled ray-graph equation** (C2+C3). Along a curve diffusion flow, a frame path solving the frame ODE at
`τ`, and a ray-graph chart of the rescaled curve at `(τ, y)`:
`H_τ = −∂_y(gOp h) − (¼ − a)(y h′ − h) − b (Re u · h′ + Im u)`, `h = H(τ, ·)`, `u = S.rayDir`. -/
theorem rayGraphEquation {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ)
    {t lam xi a b : ℝ → ℝ} {Θ H : ℝ × ℝ → ℝ} {τ y : ℝ} (ht : t τ ∈ I) (hl : 0 < lam τ)
    (hT : HasDerivAt t (lam τ ^ 4) τ) (hL : HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ)
    (hX : HasDerivAt xi (-(lam τ * b τ)) τ) (hC : RayGraphChartAt S (frameCurve γ t lam xi) Θ H τ y) :
    HasDerivAt (fun σ => H (σ, y))
      (-(deriv (gOp fun z => H (τ, z)) y)
        - (1 / 4 - a τ) * (y * deriv (fun z => H (τ, z)) y - H (τ, y))
        - b τ * ((S.rayDir).re * deriv (fun z => H (τ, z)) y + (S.rayDir).im)) τ := by
  obtain ⟨W, hW, hmem, hΘ, hH, hg⟩ := hC
  have hu : ‖S.rayDir‖ = 1 := S.norm_rayDir
  have hl' : ((lam τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  -- the slice `O = {z | (τ, z) ∈ W}`
  have hO : IsOpen {z : ℝ | (τ, z) ∈ W} := hW.preimage (by fun_prop)
  have hyO : y ∈ {z : ℝ | (τ, z) ∈ W} := hmem
  have hmap : MapsTo (fun z : ℝ => ((τ, z) : ℝ × ℝ)) {z : ℝ | (τ, z) ∈ W} W := fun z hz => hz
  have hsl : ContDiff ℝ ∞ fun z : ℝ => ((τ, z) : ℝ × ℝ) := by fun_prop
  have hhs : ContDiffOn ℝ ∞ (fun z => H (τ, z)) {z : ℝ | (τ, z) ∈ W} := hH.comp hsl.contDiffOn hmap
  have hΘs : ContDiffOn ℝ ∞ (fun z => Θ (τ, z)) {z : ℝ | (τ, z) ∈ W} := hΘ.comp hsl.contDiffOn hmap
  have hΘd : DifferentiableAt ℝ Θ (τ, y) := hΘ.differentiableAt' hW hmem
  have hHd : DifferentiableAt ℝ H (τ, y) := hH.differentiableAt' hW hmem
  have hγd : DifferentiableAt ℝ γ (t τ, Θ (τ, y)) :=
    hγ.smooth.differentiableAt' (isOpen_U hγ.isOpen) ⟨ht, mem_univ _⟩
  -- partial derivatives of `γ` at `(t τ, Θ(τ, y))`
  have hv1 : fderiv ℝ γ (t τ, Θ (τ, y)) (1, 0) =
      -((kss (fun x => γ (t τ, x)) (Θ (τ, y)) : ℝ) : ℂ) * unitNormal (fun x => γ (t τ, x)) (Θ (τ, y)) :=
    (hasDerivAt_slice_t hγd).unique (hγ.vel (t τ) ht (Θ (τ, y)))
  have hv2 : fderiv ℝ γ (t τ, Θ (τ, y)) (0, 1) = deriv (fun x => γ (t τ, x)) (Θ (τ, y)) :=
    (hasDerivAt_slice_θ hγd).deriv.symm
  -- the σ-derivative of `γ(t σ, Θ(σ, y))`
  have hcurve : HasDerivAt (fun σ => ((t σ, Θ (σ, y)) : ℝ × ℝ))
      ((lam τ ^ 4, CWFlow.Curve.pt Θ (τ, y)) : ℝ × ℝ) τ := hT.prodMk (hasDerivAt_pt hΘd)
  have hP : HasDerivAt (fun σ => γ (t σ, Θ (σ, y)))
      (fderiv ℝ γ (t τ, Θ (τ, y)) (lam τ ^ 4, CWFlow.Curve.pt Θ (τ, y))) τ :=
    hγd.hasFDerivAt.comp_hasDerivAt τ hcurve
  have hsplit : fderiv ℝ γ (t τ, Θ (τ, y)) (lam τ ^ 4, CWFlow.Curve.pt Θ (τ, y)) =
      (lam τ ^ 4) • fderiv ℝ γ (t τ, Θ (τ, y)) (1, 0) +
        (CWFlow.Curve.pt Θ (τ, y)) • fderiv ℝ γ (t τ, Θ (τ, y)) (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  -- the other side: `ξ + λ · rayPt y (H(σ, y))`
  have hR : HasDerivAt (fun σ => S.rayPt y (H (σ, y)))
      (S.rayDir * (((CWFlow.Curve.pt H (τ, y) : ℝ) : ℂ) * Complex.I)) τ :=
    (((hasDerivAt_pt hHd).ofReal_comp.mul_const Complex.I).const_add (y : ℂ)).const_mul S.rayDir
  have hRHS := hX.ofReal_comp.add (hL.ofReal_comp.mul hR)
  have hev : ∀ᶠ σ in 𝓝 τ, (σ, y) ∈ W ∧ lam σ ∈ Ioi 0 := by
    have h1 : ∀ᶠ σ in 𝓝 τ, (σ, y) ∈ W :=
      ContinuousAt.preimage_mem_nhds (f := fun σ : ℝ => ((σ, y) : ℝ × ℝ)) (by fun_prop) (hW.mem_nhds hmem)
    have h2 : ∀ᶠ σ in 𝓝 τ, lam σ ∈ Ioi 0 := hL.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hl)
    exact h1.and h2
  have hEq := (hRHS.congr_of_eventuallyEq (by
    filter_upwards [hev] with σ hσ
    have e := hg (σ, y) hσ.1
    have hσl : ((lam σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hσ.2)
    simp only [frameCurve] at e
    rw [div_eq_iff hσl] at e
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination e)).unique hP
  rw [hsplit, hv1, hv2] at hEq
  -- the ray graph `rc = rayCurve S h`, its derivative and the chain rule along `Θ(τ, ·)`
  have hc0 : ContDiff ℝ ∞ (fun x => γ (t τ, x)) := hγ.slice_contDiff ht
  have hc0d : Differentiable ℝ (fun x => γ (t τ, x)) := hc0.differentiable (by simp)
  have hΘyd : HasDerivAt (fun z => Θ (τ, z)) (CWFlow.Curve.pθ Θ (τ, y)) y := hasDerivAt_pθ hΘd
  have hhy : HasDerivAt (fun z => H (τ, z)) (deriv (fun z => H (τ, z)) y) y :=
    (hasDerivAt_pθ hHd).differentiableAt.hasDerivAt
  have hray : HasDerivAt (rayCurve S fun z => H (τ, z))
      (S.rayDir * (1 + Complex.I * ((deriv (fun z => H (τ, z)) y : ℝ) : ℂ))) y := by
    rw [rayCurve_eq]; exact (hasDerivAt_graphCurve hhy.differentiableAt).const_mul _
  have hcomp : HasDerivAt (fun z => (γ (t τ, Θ (τ, z)) - (xi τ : ℂ)) / (lam τ : ℂ))
      ((CWFlow.Curve.pθ Θ (τ, y)) • deriv (fun x => γ (t τ, x)) (Θ (τ, y)) / (lam τ : ℂ)) y :=
    (((hc0d (Θ (τ, y))).hasDerivAt.scomp y hΘyd).sub_const _).div_const _
  have hevz : ∀ᶠ z in 𝓝 y, (τ, z) ∈ W := hO.mem_nhds hyO
  have hdd := (hcomp.congr_of_eventuallyEq (f₁ := rayCurve S fun z => H (τ, z)) (by
    filter_upwards [hevz] with z hz
    exact (hg (τ, z) hz).symm)).unique hray
  have hΘy : CWFlow.Curve.pθ Θ (τ, y) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_div] at hdd
    have hu0 : S.rayDir ≠ 0 := fun h => by simp [h] at hu
    have h1 : (1 + Complex.I * ((deriv (fun z => H (τ, z)) y : ℝ) : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact mul_ne_zero hu0 h1 hdd.symm
  have hc0' : deriv (fun x => γ (t τ, x)) (Θ (τ, y)) =
      ((lam τ / CWFlow.Curve.pθ Θ (τ, y) : ℝ) : ℂ) * deriv (rayCurve S fun z => H (τ, z)) y := by
    rw [hray.deriv, ← hdd, Complex.real_smul]
    have : ((CWFlow.Curve.pθ Θ (τ, y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΘy
    push_cast
    field_simp
  -- `κ_ss ν` of the ray graph vs. of the rescaled slice
  have hrep := GraphOp.kssNu_reparam (fun x => (γ (t τ, x) - (xi τ : ℂ)) / (lam τ : ℂ)) (fun z => Θ (τ, z))
    (rayCurve S fun z => H (τ, z)) {z | (τ, z) ∈ W} y (hc0.sub contDiff_const |>.div_const _)
    (by intro θ; rw [deriv_rescale]; exact div_ne_zero (hγ.reg (t τ) ht θ) hl') hO hyO
    (hΘs.of_le (WithTop.coe_le_coe.2 le_top)) hΘy (fun z hz => (hg (τ, z) hz).symm)
  rw [kss_rescale (fun x => γ (t τ, x)) (xi τ) hl, unitNormal_rescale (fun x => γ (t τ, x)) (xi τ) hl] at hrep
  -- the normal and `J κ_ss` of the ray graph
  obtain ⟨hν, hk⟩ := kss_rayCurve (S := S) hO (hhs.of_le (WithTop.coe_le_coe.2 le_top)) hyO
  set ν := unitNormal (rayCurve S fun z => H (τ, z)) y with hν_def
  set p := deriv (fun z => H (τ, z)) y with hp
  set J := √(1 + p ^ 2) with hJ
  have hJ0 : J ≠ 0 := (sqrt_one_add_sq_pos p).ne'
  set kr := kss (rayCurve S fun z => H (τ, z)) y with hkr
  set HT := CWFlow.Curve.pt H (τ, y) with hHT
  -- rewrite the identity as a real-linear combination
  have hL4 : (lam τ ^ 4) • (-((kss (fun x => γ (t τ, x)) (Θ (τ, y)) : ℝ) : ℂ) *
      unitNormal (fun x => γ (t τ, x)) (Θ (τ, y))) = (-(lam τ * kr)) • ν := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast at hrep ⊢
    linear_combination (lam τ : ℂ) * hrep
  rw [hL4, hc0'] at hEq
  have hEq2 : (((-(lam τ * b τ) : ℝ) : ℂ) + ((((-(1 / 4 - a τ) * lam τ) : ℝ) : ℂ) * S.rayPt y (H (τ, y)) +
      ((lam τ : ℝ) : ℂ) * (S.rayDir * ((HT : ℂ) * Complex.I)))) =
      (-(lam τ * b τ)) • (1 : ℂ) + (-(1 / 4 - a τ) * lam τ) • (S.rayDir * ((y : ℂ) + (H (τ, y) : ℂ) * Complex.I))
        + (lam τ) • (S.rayDir * ((HT : ℂ) * Complex.I)) := by
    simp only [Complex.real_smul, Shrinker.rayPt]; ring
  rw [hEq2] at hEq
  have hin := congrArg (fun w => ⟪w, ν⟫) hEq
  simp only [inner_add_left, real_inner_smul_left] at hin
  have h0 : ⟪((lam τ / CWFlow.Curve.pθ Θ (τ, y) : ℝ) : ℂ) * deriv (rayCurve S fun z => H (τ, z)) y, ν⟫ = 0 :=
    inner_deriv_unitNormal _ _ _
  rw [h0, hν, inner_self_rayNormal hu, inner_one_rayNormal _ _ _ hJ0,
    inner_rayNormal hu _ _ _ hJ0, inner_rayNormal hu _ _ _ hJ0] at hin
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hin
  have hJJ : J * J⁻¹ = 1 := mul_inv_cancel₀ hJ0
  have hℓℓ : lam τ * (lam τ)⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  refine (hasDerivAt_pt hHd).congr_deriv ?_
  rw [← hHT]
  linear_combination (J * (lam τ)⁻¹) * hin - hk
    - (HT - (1 / 4 - a τ) * (H (τ, y) - y * p) + b τ * (S.rayDir.re * p + S.rayDir.im) + J * kr) * hℓℓ
    - (HT - (1 / 4 - a τ) * (H (τ, y) - y * p) + b τ * (S.rayDir.re * p + S.rayDir.im)) * (lam τ * (lam τ)⁻¹) * hJJ

/-! ### C4: the slope equation in `s = log y` -/

theorem iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_eq_iterate]; rfl

/-- `SlopeEqAt` depends only on the germ of `V` at `(τ, s)`. -/
theorem slopeEqAt_congr {a b cθ : ℝ} {V V' : ℝ × ℝ → ℝ} {τ s : ℝ} (hV : V =ᶠ[𝓝 (τ, s)] V')
    (h : Step3.SA.SlopeEqAt a b cθ V τ s) : Step3.SA.SlopeEqAt a b cθ V' τ s := by
  have hσ : (fun σ => V (σ, s)) =ᶠ[𝓝 τ] fun σ => V' (σ, s) :=
    hV.comp_tendsto ((by fun_prop : Continuous fun σ : ℝ => ((σ, s) : ℝ × ℝ)).tendsto' τ (τ, s) rfl)
  have hs : (fun s' => V (τ, s')) =ᶠ[𝓝 s] fun s' => V' (τ, s') :=
    hV.comp_tendsto ((by fun_prop : Continuous fun s' : ℝ => ((τ, s') : ℝ × ℝ)).tendsto' s (τ, s) rfl)
  have h1 := hs.deriv
  have h2 := h1.deriv
  have hG : Step3.SA.slopeG (fun s' => V (τ, s')) =ᶠ[𝓝 s] Step3.SA.slopeG (fun s' => V' (τ, s')) := by
    filter_upwards [hs, h1, h2] with x e0 e1 e2
    simp only [Step3.SA.slopeG, iteratedDeriv_two_eq, e0, e1, e2]
  unfold Step3.SA.SlopeEqAt at h ⊢
  rw [iteratedDeriv_two_eq, hG.deriv.deriv_eq, hG.deriv_eq, hG.eq_of_nhds, hs.deriv_eq] at h
  rw [iteratedDeriv_two_eq]
  exact h.congr_of_eventuallyEq hσ.symm

theorem contDiff_gA : ContDiff ℝ ∞ gA := by
  show ContDiff ℝ ∞ fun p : ℝ => ((1 + p ^ 2) ^ 2)⁻¹
  exact ((contDiff_const.add (contDiff_id.pow 2)).pow 2).inv fun p => by positivity

theorem contDiff_gB : ContDiff ℝ ∞ gB := by
  show ContDiff ℝ ∞ fun p : ℝ => -3 * p * ((1 + p ^ 2) ^ 3)⁻¹
  exact (contDiff_const.mul contDiff_id).mul
    (((contDiff_const.add (contDiff_id.pow 2)).pow 3).inv fun p => by positivity)

/-- **The far-field slope equation** (C4) in the exact `SA.SlopeEqAt` form, for the slope
`V(σ, s) = ∂_y H(σ, eˢ)` of a ray-graph chart at `(τ, eˢ)`, with `cθ = −Re(rayDir)` (`|cθ| ≤ 1`: `abs_cθ_le`). -/
theorem slopeEqAt_of_rayGraph {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ)
    {t lam xi a b : ℝ → ℝ} {Θ H : ℝ × ℝ → ℝ} {τ s : ℝ} (ht : t τ ∈ I) (hl : 0 < lam τ)
    (hT : HasDerivAt t (lam τ ^ 4) τ) (hL : HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ)
    (hX : HasDerivAt xi (-(lam τ * b τ)) τ)
    (hC : RayGraphChartAt S (frameCurve γ t lam xi) Θ H τ (Real.exp s)) :
    Step3.SA.SlopeEqAt (a τ) (b τ) (-(S.rayDir).re)
      (fun q : ℝ × ℝ => deriv (fun z => H (q.1, z)) (Real.exp q.2)) τ s := by
  obtain ⟨W, hW, hmem, hΘ, hH, hg⟩ := hC
  set O : Set ℝ := {z : ℝ | (τ, z) ∈ W} with hO_def
  have hO : IsOpen O := hW.preimage (by fun_prop)
  have hyO : Real.exp s ∈ O := hmem
  have hmap : MapsTo (fun z : ℝ => ((τ, z) : ℝ × ℝ)) O W := fun z hz => hz
  have hsl : ContDiff ℝ ∞ fun z : ℝ => ((τ, z) : ℝ × ℝ) := by fun_prop
  set h : ℝ → ℝ := fun z => H (τ, z) with hh_def
  have hhs : ContDiffOn ℝ ∞ h O := hH.comp hsl.contDiffOn hmap
  have cd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ (deriv f) O :=
    fun hf => hf.deriv_of_isOpen hO (by simp)
  have dA : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f O → ∀ z ∈ O, HasDerivAt f (deriv f z) z :=
    fun hf z hz => ((hf.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)).hasDerivAt
  have h1 := cd hhs
  have h2 := cd h1
  have h3 := cd h2
  set g : ℝ → ℝ := gOp h with hg_def
  have hgs : ContDiffOn ℝ ∞ g O := by
    show ContDiffOn ℝ ∞ (fun z => gA (deriv h z) * deriv (deriv (deriv h)) z +
      gB (deriv h z) * deriv (deriv h) z ^ 2) O
    exact ((contDiff_gA.comp_contDiffOn h1).mul h3).add ((contDiff_gB.comp_contDiffOn h1).mul (h2.pow 2))
  have g1 := cd hgs
  -- the ray-graph equation at every `(τ, z)`, `z ∈ O`
  set c : ℝ := 1 / 4 - a τ with hc
  set R : ℝ → ℝ := fun z => -deriv g z - c * (z * deriv h z - h z) -
    b τ * ((S.rayDir).re * deriv h z + (S.rayDir).im) with hR_def
  have hRz : ∀ z ∈ O, CWFlow.Curve.pt H (τ, z) = R z := fun z hz =>
    (rayGraphEquation hγ ht hl hT hL hX ⟨W, hW, hz, hΘ, hH, hg⟩).deriv
  set y0 := Real.exp s with hy0
  have hRd : HasDerivAt R (-deriv (deriv g) y0 - c * (y0 * deriv (deriv h) y0) -
      b τ * ((S.rayDir).re * deriv (deriv h) y0)) y0 := by
    have := ((dA g1 y0 hyO).neg.sub ((((hasDerivAt_id' y0).mul (dA h1 y0 hyO)).sub
      (dA hhs y0 hyO)).const_mul c)).sub
      (((dA h1 y0 hyO).const_mul (S.rayDir).re).add_const (S.rayDir).im |>.const_mul (b τ))
    exact this.congr_deriv (by ring)
  -- σ-derivative of the slope (Schwarz)
  have hpθ : ContDiffOn ℝ ∞ (CWFlow.Curve.pθ H) W := contDiffOn_pθ hW hH
  have hσ : HasDerivAt (fun σ => CWFlow.Curve.pθ H (σ, y0))
      (CWFlow.Curve.pt (CWFlow.Curve.pθ H) (τ, y0)) τ :=
    hasDerivAt_pt (hpθ.differentiableAt' hW hmem)
  have hmix : CWFlow.Curve.pt (CWFlow.Curve.pθ H) (τ, y0) = deriv R y0 := by
    rw [pt_pθ hW hH hmem]
    show deriv (fun z => CWFlow.Curve.pt H (τ, z)) y0 = deriv R y0
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hO.mem_nhds hyO) hRz)
  rw [hmix, hRd.deriv] at hσ
  -- the `s`-side
  set P : Set ℝ := Real.exp ⁻¹' O with hP_def
  have hPo : IsOpen P := hO.preimage Real.continuous_exp
  have hsP : s ∈ P := hyO
  set Vs : ℝ → ℝ := fun s' => deriv h (Real.exp s') with hVs
  set V1 : ℝ → ℝ := fun s' => deriv (deriv h) (Real.exp s') * Real.exp s' with hV1
  have hV1d : ∀ s' ∈ P, HasDerivAt Vs (V1 s') s' := fun s' hs' =>
    (dA h1 _ hs').comp s' (Real.hasDerivAt_exp s')
  have hV2d : ∀ s' ∈ P, HasDerivAt V1 (deriv (deriv (deriv h)) (Real.exp s') * Real.exp s' * Real.exp s' +
      deriv (deriv h) (Real.exp s') * Real.exp s') s' := fun s' hs' =>
    ((dA h2 _ hs').comp s' (Real.hasDerivAt_exp s')).mul (Real.hasDerivAt_exp s')
  have hdVs : ∀ s' ∈ P, deriv Vs s' = V1 s' := fun s' hs' => (hV1d s' hs').deriv
  have hddVs : ∀ s' ∈ P, deriv (deriv Vs) s' = deriv (deriv (deriv h)) (Real.exp s') * Real.exp s' *
      Real.exp s' + deriv (deriv h) (Real.exp s') * Real.exp s' := fun s' hs' => by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hPo.mem_nhds hs') hdVs)]
    exact (hV2d s' hs').deriv
  set Gt : ℝ → ℝ := fun s' => Real.exp s' * Real.exp s' * g (Real.exp s') with hGt
  set G1 : ℝ → ℝ := fun s' => (Real.exp s' * Real.exp s' + Real.exp s' * Real.exp s') * g (Real.exp s') +
    Real.exp s' * Real.exp s' * (deriv g (Real.exp s') * Real.exp s') with hG1
  have hGtd : ∀ s' ∈ P, HasDerivAt Gt (G1 s') s' := fun s' hs' =>
    ((Real.hasDerivAt_exp s').mul (Real.hasDerivAt_exp s')).mul
      ((dA hgs _ hs').comp s' (Real.hasDerivAt_exp s'))
  have hE := Real.hasDerivAt_exp s
  have hG1d : HasDerivAt G1 _ s := (((hE.mul hE).add (hE.mul hE)).mul ((dA hgs _ hsP).comp s hE)).add
      ((hE.mul hE).mul (((dA g1 _ hsP).comp s hE).mul hE))
  have hslope : ∀ s' ∈ P, Step3.SA.slopeG Vs s' = Gt s' := fun s' hs' => by
    simp only [Step3.SA.slopeG, iteratedDeriv_two_eq, hdVs s' hs', hddVs s' hs']
    simp only [hVs, hV1, hGt, hg_def, gOp, gA_eq_coefA, gB_eq_coefB]
    ring
  have hslopeEv : Step3.SA.slopeG Vs =ᶠ[𝓝 s] Gt := Filter.eventually_of_mem (hPo.mem_nhds hsP) hslope
  have hdG : deriv (Step3.SA.slopeG Vs) s = G1 s := by rw [hslopeEv.deriv_eq]; exact (hGtd s hsP).deriv
  have hddG : deriv (deriv (Step3.SA.slopeG Vs)) s = deriv G1 s := by
    rw [hslopeEv.deriv.deriv_eq]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hPo.mem_nhds hsP) fun s' hs' => (hGtd s' hs').deriv)
  rw [hG1d.deriv] at hddG
  -- assemble
  unfold Step3.SA.SlopeEqAt
  show HasDerivAt (fun σ => deriv (fun z => H (σ, z)) (Real.exp s))
    (-((1 / 4 - a τ - b τ * -(S.rayDir).re * Real.exp (-s)) * deriv Vs s) -
      Real.exp (-(4 * s)) * (iteratedDeriv 2 (Step3.SA.slopeG Vs) s - 5 * deriv (Step3.SA.slopeG Vs) s +
        6 * Step3.SA.slopeG Vs s)) τ
  rw [iteratedDeriv_two_eq, hddG, hdG, hslope s hsP, hdVs s hsP]
  refine hσ.congr_deriv ?_
  have hEi : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (-(4 * s)) = Real.exp (-s) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e4]
  simp only [hV1, hGt, hG1, hy0, hc, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  linear_combination (-1 : ℝ) * (-(b τ * (S.rayDir).re * deriv (deriv h) (Real.exp s)) -
    deriv (deriv g) (Real.exp s) * (Real.exp (-s) * Real.exp s + 1) *
      ((Real.exp (-s) * Real.exp s) ^ 2 + 1)) * hEi

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Far.rayGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayGraphEquation

/-- info: 'CWFlow.Hairclip.Far.slopeEqAt_of_rayGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeEqAt_of_rayGraph

/-- info: 'CWFlow.Hairclip.Far.slopeEqAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeEqAt_congr

end

end CWFlow.Hairclip.Far
