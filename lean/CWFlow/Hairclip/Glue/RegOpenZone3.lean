import CWFlow.Hairclip.Glue.RegOpenArc

/-!
# The bootstrap field `reg_open`: the zone-III strict slope (layer A7c)

**STATUS: see PROGRESS_LOG §37.** Layers (1) and (3) of A7c are here; layer (2) (coverage) is OPEN and enters
layer (3) as its only layer premise `Zone3Cover`.

`NOTE_ZONE3_SLOPE.md` (the plan); `PROGRESS_LOG.md` §35 (`slope_strict_of_parts`, whose premise `hA7c` is the
target), §36 (`axis_slope_compose`, the list of what A7c needs).

## Layer (1): the axis angle at `t₁` (`axis_angle_handOff`, `axis_angle_τ₁`)
A member cylinder `C` with centre parameter `θc = ϑ₁(y_c)` has axis `e = c′(θc)/|c′(θc)|`, `c = γ(t₁, ·)`
(`IsMemberCyl`). The hand-off frame curve is `Γ₁ = (c − ξ₁)/λ₁`, `λ₁ > 0` real, so `Γ₁′ = c′/λ₁` has the direction of
`e`. Differentiating the hand-off ray chart (`ray_vec`) gives `rayH(Γ₁′) = f(τ₁, y_c) rayY(Γ₁′)`, `rayY(Γ₁′) ≠ 0`. So
with `d = ±rayDir` (sign of `rayY(Γ₁′)`): `0 < Re(e d̄)`, `|Im(e d̄)| = |f(τ₁, y_c)| Re(e d̄)`. Then
`|f(τ₁, y_c)| ≤ 0.02 + |U(α₁, y_c)|` (`sup_v_τ₁`) and `|U(α, y)| ≤ 0.1618` for `|α| ≤ 1.5·10⁻⁴`, `y ≤ 700`
(`abs_Uprof_le_sharp`: `y^{0.0246} ≤ 700^{1/40} ≤ 1.18`, since `1.18⁴⁰ ≥ 700`). Hence `κ₁ = 0.182 < 2/9`, for every
centre `y_c ∈ [14, 700]` (cone centres `[300, 380]`; far centres **restricted** to `y_c ≤ 700`).
The sign `d = ±rayDir` is harmless: the ray slope `f = rayH(v)/rayY(v)` is invariant under `d ↦ −d`.

## Layer (3): `hA7c` given coverage (`zone3_slope_of_cover`, `zone3_slope_bsOfMod`, `zone3_slope_bsCanon`)
At a zone-III point `y` covered by the arc of a member (premise `Zone3Cover`): B4 at `σ` gives the tangent `v` of
`γ(t(σ), ·)` at `ϑ(σ, y)` within slope `¼` of `e` (`arc_ratio_of_hypA`, the computation of `Gauge.arcPersist` /
`pos_of_slope` on the end slice); layer (1) gives `e` within slope `0.182` of `d`; `axis_slope_compose` gives
`(4 − 0.182)|Im(v d̄)| ≤ (4·0.182 + 1) Re(v d̄)`; the ray chart at `σ` (member G) gives `Im(v d̄) = f(σ, y) Re(v d̄)`
(`ray_conj_mul`). So `|f(σ, y)| ≤ 1.728/3.818 ≤ 0.453 = κc < ½`.

## Premises (no `…Hyp` structure)
* `hγ : IsCDF I γ` — flow fact (G6a); `P₁.t ∈ I` — flow side of the hand-off (G6a).
* `H : HandOffWith …` — the Cert4-side hand-off at `t₁` (fields used: `lam_pos`, `charts.ray`, `h1_alpha`, `h2`,
  `h2f`).
* `B.P B.τ₁ = P₁`, `B.ϑ₁ = ϑ` — the hand-off identification (G6b; for `bsOfMod … ϑ …` with `ϑ₁ := ϑ`, hence
  `bsOfHandOff`, `bsCanon`, from `toFP (P τ₁) = P₁`, the `modulation_bc` initial condition).
* `hτm`, `hsol` — the `modulation_bc` solution clause (G4/G5), as in `rayTube_bsOfMod`.
* `hBS : BS σ` — the premise of `reg_open_statement` (used: `MemG` at `σ` (the ray chart), `MemB4` at `σ`, `MemF2`
  on `[τ₁, σ]` (for `Ymax(σ) ≥ 700`, i.e. `λ(σ) ≤ λ₁`)).
* `hcov : Zone3Cover γ B σ` — **the conclusion of layer (2), OPEN** (see its docstring and PROGRESS_LOG §37).
-/

open Set Filter Topology Metric Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

/-! ### B4 on the end slice: the tangent is within slope `¼` of the axis -/

section arcs

open CWFlow.Curve CWFlow.Hairclip.Step3 CWFlow.Hairclip.Chart CWFlow.Hairclip.Gauge CWFlow.Hairclip.LemmaO

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

/-- **Slope bound ⇒ tangent ratio, at one time slice.** Under the hypotheses of `pos_of_slope`: on `J(s)`,
`w = γ_u ē` satisfies `0 < Re w` and `|Im w| ≤ Re w / 4`. -/
theorem ratio_of_slope (hγ : IsCDF I γ) {C : Cyl} {ta s tb : ℝ} (hsub : Icc ta tb ⊆ I) (hab : ta < tb)
    (hs : s ∈ Icc ta tb) {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up)
    (hsl : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C ta um up) 1 ((s - ta) / C.L ^ 4) x| ≤ 1 / 4) :
    ∀ u ∈ Icc (um s) (up s), 0 < (pθ γ (s, u) * conj C.e).re ∧
      |(pθ γ (s, u) * conj C.e).im| ≤ (pθ γ (s, u) * conj C.e).re / 4 := by
  intro u hu
  set F := xiOf C γ with hFdef
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  set τ := (s - ta) / C.L ^ 4 with hτdef
  have hτs : ta + C.L ^ 4 * τ = s := by rw [hτdef]; field_simp; ring
  have hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith [hs.1]) hL4.le, div_le_div_of_nonneg_right (by linarith [hs.2]) hL4.le⟩
  set x := C.xi (γ (s, u)) / C.L with hxdef
  have hFu : F (s, u) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [← MonoArc.image_eq hJ hs]
    exact ⟨u, hu, rfl⟩
  have hx : x ∈ Icc (-C.X) C.X := by
    obtain ⟨h1, h2⟩ := hFu
    constructor
    · have h1' : -(C.X * C.L) ≤ C.xi (γ (s, u)) := h1
      rw [hxdef, le_div_iff₀ hL]; linarith
    · have h2' : C.xi (γ (s, u)) ≤ C.X * C.L := h2
      rw [hxdef, div_le_iff₀ hL]; linarith
  have hM := monoArc_std C hJ
  have hpar : stdParam γ C ta um up (τ, x) = u := by
    symm
    apply hM.eq_invCoord hτ hx
    · show u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ))
      rw [hτs]; exact hu
    · rw [congrFun (stdXi_slice C τ) u, hτs]
      rfl
  have hslope := hsl x hx
  rw [dx_one_graphFn hγ hsub hab hJ hτ hx, hpar, pθ_stdCurve hγ (by rw [hτs]; exact hsub hs), hτs]
    at hslope
  set w := pθ γ (s, u) * (starRingEnd ℂ) C.e with hw
  have hwF : w.re = pθ F (s, u) := (Gauge.pθ_xiOf hγ (hsub hs) u).symm
  have hwpos : 0 < w.re := by rw [hwF]; exact hJ.pos s hs u hu
  have hratio : (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).im /
      (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).re = w.im / w.re := by
    rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re, ← hw]
    field_simp
  rw [hratio, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at hslope
  exact ⟨hwpos, by linarith⟩

/-- **B4 on the end slice gives the tangent ratio on the whole arc.** If `J` is a graph arc on `[t₁, t₀]` whose
graph function satisfies (A) of Lemma O up to cylinder time `(t₀ − t₁)/L⁴` (`HypA`, as in `OApriori`), then at
every parameter `u ∈ J(t₀)`: `0 < Re(γ_u ē)` and `|Im(γ_u ē)| ≤ Re(γ_u ē)/4`. Covers `t₀ = t₁` (the arc is first
extended pointwise by `Gauge.arcExtend`, only to evaluate `∂ₓh` by `dx_one_graphFn`, as in `oGraph_open_uniform`).
Premise `hγ` — flow (G6a); `hA` — B4 at `t₀` (member of `BS σ` for `t₀ = t(σ)`). -/
theorem arc_ratio_of_hypA (hγ : IsCDF I γ) {C : Cyl} {t₁ t₀ : ℝ} (ht : t₁ ≤ t₀) (hsub : Icc t₁ t₀ ⊆ I)
    {um up : ℝ → ℝ} (hJ : GraphArc γ C t₁ t₀ um up) {K₂ K₃ : ℝ}
    (hA : HypA C.X ((t₀ - t₁) / C.L ^ 4) K₂ K₃ (graphFn γ C t₁ um up)) :
    ∀ u ∈ Icc (um t₀) (up t₀), 0 < (pθ γ (t₀, u) * conj C.e).re ∧
      |(pθ γ (t₀, u) * conj C.e).im| ≤ (pθ γ (t₀, u) * conj C.e).re / 4 := by
  have ht0I : t₀ ∈ I := hsub ⟨ht, le_rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hγ.isOpen t₀ ht0I
  have ht0b : t₀ < t₀ + r / 2 := by linarith
  have hsubb : Icc t₁ (t₀ + r / 2) ⊆ I := by
    intro t htt
    rcases le_or_gt t t₀ with h | h
    · exact hsub ⟨htt.1, h⟩
    · apply hball
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [htt.2]
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have ht0J : t₀ ∈ Icc t₁ t₀ := ⟨ht, le_rfl⟩
  obtain ⟨s', hs', um', up', hJ', hag⟩ :=
    Gauge.arcExtend I γ C t₁ t₀ (t₀ + r / 2) um up hγ hsubb ht ht0b hJ
  have hsub' : Icc t₁ s' ⊆ I := fun t htt => hsubb ⟨htt.1, htt.2.trans hs'.2⟩
  have hag0 := hag t₀ ht0J
  have hT : t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4) = t₀ := by
    rw [mul_comm, div_mul_cancel₀ _ hL4.ne']; ring
  have hsl : ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ um' up') 1 ((t₀ - t₁) / C.L ^ 4) x| ≤ 1 / 4 := by
    intro x hx
    have hsl' : (fun y => graphFn γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y)) =
        fun y => graphFn γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y) := by
      funext y
      have e1 : um' (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) =
          um (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) := by rw [hT]; exact hag0.1
      have e2 : up' (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) =
          up (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) := by rw [hT]; exact hag0.2
      have hpar : stdParam γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y) =
          stdParam γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y) :=
        invCoord_congr (F := stdXi γ C t₁) e1 e2
      show (stdCurve γ C t₁ ((t₀ - t₁) / C.L ^ 4, stdParam γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y))).im =
        (stdCurve γ C t₁ ((t₀ - t₁) / C.L ^ 4, stdParam γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y))).im
      rw [hpar]
    have hdx : dx C.X (graphFn γ C t₁ um' up') 1 ((t₀ - t₁) / C.L ^ 4) =
        dx C.X (graphFn γ C t₁ um up) 1 ((t₀ - t₁) / C.L ^ 4) := by
      funext z; unfold dx; rw [hsl']
    rw [hdx]
    exact hA.slope _ ⟨div_nonneg (by linarith) hL4.le, le_rfl⟩ x hx
  have hr' := ratio_of_slope hγ hsub' (by linarith [hs'.1]) ⟨ht, hs'.1.le⟩ hJ' hsl
  intro u hu
  rw [← hag0.1, ← hag0.2] at hu
  exact hr' u hu

end arcs

/-! ### Ray charts in complex form, the sharpened `U` bound, layer (1) -/

section axis

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **A ray chart in complex form.** Along a ray chart `(h, ϑ)` of `c`, with `c′ = c′(ϑ(y))`, for real `k, s`:
`Re(k c′ · conj(s·rayDir)) = s k rayY(c′)`, `Im(…) = f(y) · s k rayY(c′)` (`f = h′`), and `rayY(c′) ≠ 0`
(from `ray_vec`). -/
theorem ray_conj_mul (S : Shrinker) {c : ℝ → ℂ} {Y₀ Y₁ : ℝ} (hY : Y₀ < Y₁) {h ϑ : ℝ → ℝ}
    (hr : IsRayChart S c Y₀ Y₁ h ϑ) {y : ℝ} (hy : y ∈ Icc Y₀ Y₁) {c' : ℂ} (hc : HasDerivAt c c' (ϑ y))
    (k s : ℝ) :
    ((k : ℂ) * c' * conj ((s : ℂ) * S.rayDir)).re = s * k * S.rayY c' ∧
    ((k : ℂ) * c' * conj ((s : ℂ) * S.rayDir)).im =
      derivWithin h (Icc Y₀ Y₁) y * (s * k * S.rayY c') ∧
    S.rayY c' ≠ 0 := by
  obtain ⟨a1, a2, -⟩ := ray_vec S hY (hr.h_contDiffOn.differentiableOn one_ne_zero)
    (hr.ϑ_contDiffOn.differentiableOn one_ne_zero) hr.graph hy hc
  set a := derivWithin ϑ (Icc Y₀ Y₁) y
  set f := derivWithin h (Icc Y₀ Y₁) y
  have hH : S.rayH c' = f * S.rayY c' := by
    calc S.rayH c' = S.rayH c' * (a * S.rayY c') := by rw [a1, mul_one]
      _ = (a * S.rayH c') * S.rayY c' := by ring
      _ = f * S.rayY c' := by rw [a2]
  have he : (k : ℂ) * c' * conj ((s : ℂ) * S.rayDir) = ((s * k : ℝ) : ℂ) * (conj S.rayDir * c') := by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hY' : S.rayY c' = (conj S.rayDir * c').re := rfl
  have hH' : S.rayH c' = (conj S.rayDir * c').im := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [he, Complex.re_ofReal_mul, ← hY']
  · rw [he, Complex.im_ofReal_mul, ← hH', hH]; ring
  · intro h0; rw [h0, mul_zero] at a1; exact zero_ne_one a1

/-- **Sharpened profile bound**: `|U(α, y)| ≤ 0.1618` for `|α| ≤ α₁ = 1.5·10⁻⁴`, `0 < y ≤ 700`
(`y^{p−1} = y^{0.0246} ≤ 700^{1/40} ≤ 1.18` since `1.18⁴⁰ ≥ 700`; `1.18 · 1.3056 · 1.5·10⁻⁴ · 700 = 0.161764`).
Fixed numbers only (`NOTE_ZONE3_SLOPE.md` §3, step 3). -/
theorem abs_Uprof_le_sharp {α y : ℝ} (hα : |α| ≤ alpha1) (hy0 : 0 < y) (hy : y ≤ 700) :
    |Uprof α y| ≤ 0.1618 := by
  have hp : y ^ pExp ≤ y * (59 / 50) := by
    have e : y ^ pExp = y * y ^ (123 / 5000 : ℝ) := by
      rw [show pExp = 1 + 123 / 5000 by norm_num [pExp], Real.rpow_add hy0, Real.rpow_one]
    have h1 : y ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ (123 / 5000 : ℝ) :=
      Real.rpow_le_rpow hy0.le hy (by norm_num)
    have h3 : (700 : ℝ) ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ ≤ (((59 : ℝ) / 50) ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h4
    have h5 : y ^ (123 / 5000 : ℝ) ≤ 59 / 50 := by linarith
    rw [e]; exact mul_le_mul_of_nonneg_left h5 hy0.le
  have hpos : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
  have hc : (0 : ℝ) < cU := by norm_num [cU]
  have ha0 : (0 : ℝ) ≤ alpha1 := by unfold alpha1; norm_num
  have h6 : |α| * y ^ pExp ≤ alpha1 * (700 * (59 / 50)) :=
    mul_le_mul hα (hp.trans (by linarith)) hpos ha0
  calc |Uprof α y| = cU * (|α| * y ^ pExp) := by
        unfold Uprof; rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hpos]; ring
    _ ≤ cU * (alpha1 * (700 * (59 / 50))) := mul_le_mul_of_nonneg_left h6 hc.le
    _ ≤ 0.1618 := by norm_num [cU, alpha1]

/-- **Layer (1), hand-off form: the axis angle at `t₁`.** For a member cylinder `C` whose centre parameter is
`ϑ(y_c)`, `y_c ∈ [14, 700]` (any unit `L`, half-width `X`; in particular every cone member and every far member
with centre `y_c ≤ 700`): with `d = s·rayDir`, `s = ±1`, `0 < Re(e d̄)` and
`|Im(e d̄)| ≤ (0.02 + |U(α₁, y_c)|) Re(e d̄)` (in fact `= |f(τ₁, y_c)| Re(e d̄)`).
Premises: `hγ`, `ht` — flow (G6a); `H` — hand-off (fields `lam_pos`, `charts.ray`, `h2`, `h2f` via `sup_v_τ₁`). -/
theorem axis_angle_handOff {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {yc : ℝ} (hyc : yc ∈ Icc yG0 700) {L X : ℝ}
    {C : Gauge.Cyl} (hC : IsMemberCyl (fun θ' => γ (P₁.t, θ')) (ϑ yc) L X C) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re ∧
      |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤
        (0.02 + |Uprof P₁.alpha yc|) * (C.e * conj ((s : ℂ) * S.rayDir)).re := by
  have hd : Differentiable ℝ (fun θ' => γ (P₁.t, θ')) := (hγ.slice_contDiff ht).differentiable (by simp)
  set Dv := deriv (fun θ' => γ (P₁.t, θ')) (ϑ yc) with hDv
  have hDne : Dv ≠ 0 := hγ.reg P₁.t ht (ϑ yc)
  have hl := H.lam_pos
  have hl' : (P₁.lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hG : HasDerivAt (P₁.curve γ) (Dv / (P₁.lam : ℂ)) (ϑ yc) :=
    ((hd (ϑ yc)).hasDerivAt.sub_const (P₁.xi : ℂ)).div_const (P₁.lam : ℂ)
  set k := P₁.lam / ‖Dv‖ with hk
  have hk0 : 0 < k := div_pos hl (norm_pos_iff.2 hDne)
  have hCe : C.e = (k : ℂ) * (Dv / (P₁.lam : ℂ)) := by
    rw [hC.2.1, hk, Complex.ofReal_div, div_mul_div_comm, mul_comm (P₁.lam : ℂ) Dv,
      mul_div_mul_right _ _ hl']
  have key := ray_conj_mul S (by norm_num [yG0] : yG0 < 700) H.charts.ray hyc hG k
  set R := S.rayY (Dv / (P₁.lam : ℂ)) with hR
  have hne : R ≠ 0 := (key 1).2.2
  have hf : |derivWithin h (Icc yG0 700) yc| ≤ 0.02 + |Uprof P₁.alpha yc| := by
    have h1 : |slopeOf 700 h yc - Uprof P₁.alpha yc| ≤ 0.02 := sup_v_τ₁ hγ ht H yc hyc
    have h2 := abs_add_le (slopeOf 700 h yc - Uprof P₁.alpha yc) (Uprof P₁.alpha yc)
    rw [sub_add_cancel] at h2
    show |slopeOf 700 h yc| ≤ _
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨e1, e2, -⟩ := key (-1)
    have hp : 0 < -1 * k * R := by nlinarith
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [hCe, e1]; exact hp
    · rw [hCe, e2, e1, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right hf hp.le
  · obtain ⟨e1, e2, -⟩ := key 1
    have hp : 0 < 1 * k * R := by nlinarith
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [hCe, e1]; exact hp
    · rw [hCe, e2, e1, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right hf hp.le

/-- **Layer (1) for the members of `B`: `κ₁ = 0.182 < 2/9`.** For bootstrap data identified with the hand-off at
`τ₁` (`B.P B.τ₁ = P₁`, `B.ϑ₁ = ϑ`), every member cylinder with centre `B.ϑ₁ y_c`, `y_c ∈ [14, 700]` (cone members;
far members **with centre `y_c ≤ 700`**), unit `L`, half-width `X`, satisfies the hypotheses `hq`, `hqs` of
`axis_slope_compose` with `κ₁ = 0.182` and `d = s·rayDir`, `s = ±1`.
Premises: `hγ`, `ht` — flow (G6a); `hP1`, `hϑ1` — hand-off identification (G6b); `H` — hand-off. -/
theorem axis_angle_τ₁ {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hP1 : B.P B.τ₁ = P₁)
    (hϑ1 : B.ϑ₁ = ϑ) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {yc : ℝ} (hyc : yc ∈ Icc yG0 700)
    {L X : ℝ} {C : Gauge.Cyl} (hC : IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) L X C) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re ∧
      |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ 0.182 * (C.e * conj ((s : ℂ) * S.rayDir)).re := by
  have e1 : B.t1 = P₁.t := by unfold BSData.t1; rw [hP1]
  rw [e1, hϑ1] at hC
  obtain ⟨s, hs, h1, h2⟩ := axis_angle_handOff hγ ht H hyc hC
  have hy0 : (0 : ℝ) < yc := lt_of_lt_of_le (by norm_num [yG0]) hyc.1
  have hU := abs_Uprof_le_sharp H.h1_alpha hy0 hyc.2
  exact ⟨s, hs, h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) h1.le)⟩

end axis

/-! ### Layer (2), as a statement: coverage of zone III by member arcs (OPEN) -/

section cover

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Coverage of zone III at `σ` (the conclusion of layer (2) of A7c; OPEN, not proved here).** Every zone-III
point `y` (`14 ≤ y ≤ Ymax(σ)`, `r_χ λ₁ ≤ λ(σ) y`) of the ray chart at `σ` lies, **as a parameter**, on the arc at
time `t(σ)` of a member with controlled axis: a cone member, or a far member with centre `y_c ≤ 700` (centre
parameter `B.ϑ₁ y_c`, `y_c ∈ [14, 700]`). The arc is quantified universally (every graph arc over that member's
cylinder on `[t₁, t(σ)]` through the centre contains `ϑ(σ, y)` at time `t(σ)`); the member cylinder is unique
(`IsMemberCyl` fixes all four fields). This is a statement about parameters, not about slopes; it is not
equivalent to the conclusion of `zone3_slope_of_cover`. -/
def Zone3Cover (γ : ℝ × ℝ → ℂ) (B : BSData) (σ : ℝ) : Prop :=
  ∀ y ∈ Icc yG0 (B.Ymax σ), rChi * B.lam1 ≤ B.lam σ * y →
    ∃ yc ∈ Icc yG0 700, ∃ Fm : OFamily,
      ((Fm = coneFam ∧ B.ϑ₁ yc ∈ coneCentres B.ϑ₁) ∨ (Fm = farFam ∧ B.ϑ₁ yc ∈ farCentres B.ϑ₁ B.θend)) ∧
      ∀ C : Gauge.Cyl, IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (Fm.Lrel * B.lam1) Fm.X C →
      ∀ um up : ℝ → ℝ, Gauge.GraphArc γ C B.t1 (B.P σ).t um up → B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) →
        B.ϑ (σ, y) ∈ Icc (um (B.P σ).t) (up (B.P σ).t)

end cover

/-! ### Layer (3): `hA7c` with `κc = 0.453`, given coverage -/

section slope

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Layer (3), generic: the zone-III strict slope `|f(σ)| ≤ 0.453 < ½` given coverage.** This is exactly the
premise `hA7c` of `slope_strict_of_parts` with `κc = 0.453`.
Premises: `hγ`, `ht1` — flow (G6a); `hP1`, `hϑ1` — hand-off identification (G6b); `H` — hand-off;
`hwin` (`t₁ ≤ t(σ)`, `[t₁, t(σ)] ⊆ I`), `hlam` (`λ(σ) > 0`), `hY` (`14 < Ymax(σ)`) — path facts (for
`bsOfMod`: `tWindow_bsOfMod`, `OMod`, F2 via `lam_le_of_path`); `hM` — the members at `σ` (used: `MemG` (the ray
chart) and `MemB4`); `hcov` — the conclusion of layer (2) (OPEN). -/
theorem zone3_slope_of_cover {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {σ : ℝ} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hγ : IsCDF I γ) (ht1 : P₁.t ∈ I) (hP1 : B.P B.τ₁ = P₁) (hϑ1 : B.ϑ₁ = ϑ)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hwin : B.t1 ≤ (B.P σ).t ∧ Icc B.t1 (B.P σ).t ⊆ I) (hlam : 0 < B.lam σ) (hY : yG0 < B.Ymax σ)
    (hM : Step3.Mem S D γ θ₀ B K σ) (hcov : Zone3Cover γ B σ) :
    ∀ y ∈ Icc yG0 (B.Ymax σ), rChi * B.lam1 ≤ B.lam σ * y → |B.f σ y| ≤ 0.453 := by
  intro y hy hz
  obtain ⟨yc, hyc, Fm, hFm, hcv⟩ := hcov y hy hz
  have e1 : B.t1 = P₁.t := by unfold BSData.t1; rw [hP1]
  have ht1' : B.t1 ∈ I := e1 ▸ ht1
  have hlam1 : 0 < B.lam1 := by unfold BSData.lam1; rw [hP1]; exact H.lam_pos
  set Dv := deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) with hDv
  have hDne : Dv ≠ 0 := hγ.reg B.t1 ht1' (B.ϑ₁ yc)
  have hFp : 0 < Fm.Lrel ∧ 0 < Fm.X := by
    rcases hFm with ⟨hF, -⟩ | ⟨hF, -⟩ <;> rw [hF] <;> norm_num [coneFam, farFam]
  -- the member cylinder through the centre
  obtain ⟨C, hCm⟩ : ∃ C : Gauge.Cyl,
      IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (Fm.Lrel * B.lam1) Fm.X C :=
    ⟨⟨γ (B.t1, B.ϑ₁ yc), Dv / (‖Dv‖ : ℂ), Fm.Lrel * B.lam1, Fm.X, by simp [hDne],
      mul_pos hFp.1 hlam1, hFp.2⟩, rfl, rfl, rfl, rfl⟩
  -- its B4 arc at `t(σ)`
  have hB4 : MemB4 γ B σ := hM.2.1.2.2.2.2
  obtain ⟨um, up, hJ, hθ, hA⟩ : ∃ um up : ℝ → ℝ, Gauge.GraphArc γ C B.t1 (B.P σ).t um up ∧
      B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) ∧
      LemmaO.HypA C.X (((B.P σ).t - B.t1) / C.L ^ 4) Fm.K Fm.K (Gauge.graphFn γ C B.t1 um up) := by
    rcases hFm with ⟨hF, hc⟩ | ⟨hF, hc⟩
    · subst hF; exact hB4.1 _ hc C hCm
    · subst hF; exact hB4.2 _ hc C hCm
  -- coverage, B4 ratio, axis angle, composition
  have hmem := hcv C hCm um up hJ hθ
  have hrat := arc_ratio_of_hypA hγ hwin.1 hwin.2 hJ hA _ hmem
  obtain ⟨s, -, hq, hqs⟩ := axis_angle_τ₁ hγ ht1 hP1 hϑ1 H hyc hCm
  have hcomp := axis_slope_compose C.norm_e (by norm_num : (0 : ℝ) ≤ 0.182) (by norm_num) hrat.1 hrat.2
    hq hqs
  -- the ray chart at `σ` (member G)
  have htσ : (B.P σ).t ∈ I := hwin.2 ⟨hwin.1, le_rfl⟩
  have hdσ : Differentiable ℝ (fun θ' => γ ((B.P σ).t, θ')) :=
    (hγ.slice_contDiff htσ).differentiable (by simp)
  set v := pθ γ ((B.P σ).t, B.ϑ (σ, y)) with hv
  have hGσ : HasDerivAt ((B.P σ).curve γ) (v / ((B.P σ).lam : ℂ)) (B.ϑ (σ, y)) :=
    ((hdσ (B.ϑ (σ, y))).hasDerivAt.sub_const ((B.P σ).xi : ℂ)).div_const ((B.P σ).lam : ℂ)
  have hr := hM.1.2.1.ray
  obtain ⟨e1', e2', -⟩ := ray_conj_mul S hY hr hy hGσ (B.lam σ) s
  have hlσ : ((B.P σ).lam : ℂ) ≠ 0 := by
    have : (B.P σ).lam ≠ 0 := hlam.ne'
    exact_mod_cast this
  have hvk : v = ((B.lam σ : ℝ) : ℂ) * (v / ((B.P σ).lam : ℂ)) := (mul_div_cancel₀ v hlσ).symm
  rw [hvk, e1', e2'] at hcomp
  obtain ⟨hre, hle⟩ := hcomp
  set R' := s * B.lam σ * S.rayY (v / ((B.P σ).lam : ℂ)) with hR'
  have hf : B.f σ y = derivWithin (fun y => B.h (σ, y)) (Icc yG0 (B.Ymax σ)) y := rfl
  rw [hf]
  set f := derivWithin (fun y => B.h (σ, y)) (Icc yG0 (B.Ymax σ)) y
  rw [abs_mul, abs_of_pos hre] at hle
  have h3 : (4 - 0.182) * |f| * R' ≤ (4 * 0.182 + 1) * R' := by linarith
  have h4 : (4 - 0.182) * |f| ≤ 4 * 0.182 + 1 := le_of_mul_le_mul_right h3 hre
  linarith

end slope

/-! ### Layer (3) along the modulation path (`bsOfMod` with `ϑ₁ := ϑ` of the hand-off; `bsCanon`) -/

section field

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift M1

/-- **Layer (3) for `bsOfMod` (hand-off centre data `ϑ₁ := ϑh`), given coverage**: `hA7c` of
`slope_strict_of_parts` with `κc = 0.453`.
Premises: `hγ` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause (G4/G5); `hP` — `modulation_bc`
initial condition `P τ₁ = Q₁` with `toFP Q₁ = P₁`; `H` — hand-off (its ray parametrisation `ϑh` is the centre
data of `B`); `σ`, `hσ`, `hστ`, `hBS` — premises of `reg_open_statement` (used: `MemG`, `MemB4` at `σ`, `MemF2` on
`[τ₁, σ]`); `hcov` — conclusion of layer (2) (OPEN). -/
theorem zone3_slope_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑh : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} {u₁ θ₁ h₁ : ℝ → ℝ} {θend₁ : ℝ} (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u₁ θ₁ h₁ ϑh θend₁)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend) K σ)
    (hcov : Zone3Cover γ (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend) σ) :
    ∀ y ∈ Icc yG0 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend).Ymax σ),
      rChi * (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend).lam1 ≤
        (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend).lam σ * y →
      |(bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend).f σ y| ≤ 0.453 := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend with hB
  have hw := hsol_window hτm hsol hστ
  have hσI : σ ∈ Icc τ₁ σ := ⟨hσ, le_rfl⟩
  have h1I : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ⟩
  have hBP : ∀ τ ∈ Icc τ₁ σ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hP1 : B.P B.τ₁ = P₁ := (hBP τ₁ h1I).trans hP
  have ht1 : P₁.t ∈ I := by rw [← hP]; exact (hw τ₁ h1I).1.1.1
  -- the time window `[t₁, t(σ)] ⊆ I`
  have hwin : B.t1 ≤ (B.P σ).t ∧ Icc B.t1 (B.P σ).t ⊆ I := by
    rcases hσ.lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := tWindow_bsOfMod S D I γ θtip τ₁ σ P u θ hy ϑ ϑh θend hlt hw
      exact ⟨h1.le, h2⟩
    · subst heq
      have hI1 : (B.P τ₁).t ∈ I := by
        rw [hB, bsOfMod_P_of_le le_rfl]; exact (hw τ₁ hσI).1.1.1
      refine ⟨le_rfl, fun t ht => ?_⟩
      have : t = (B.P τ₁).t := le_antisymm ht.2 ht.1
      rw [this]; exact hI1
  have hlam : 0 < B.lam σ := by
    show 0 < (B.P σ).lam
    rw [hBP σ hσI]; exact (hw σ hσI).1.1.2.1
  -- `Ymax(σ) ≥ 700` (from (F2) on `[τ₁, σ]`: `a ≤ ¼`, so `λ(σ) ≤ λ₁`)
  have hY700 : 700 ≤ B.Ymax σ := by
    have hd : ∀ τ ∈ Icc τ₁ σ, HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ := by
      intro τ hτ
      have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
        (hw τ hτ).2.mono fun z hz => hz.1
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hpos : ∀ τ ∈ Icc τ₁ σ, 0 < (P τ).2.1 := fun τ hτ => (hw τ hτ).1.1.2.1
    have hA : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := by
      intro τ hτ
      have hF2 : MemF2 B τ := (hBS τ hτ).2.1.2.1
      have := a_le_quarter_of_F2 hF2
      change AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 ≤ 1 / 4 at this
      rwa [extPath_of_le hτ.1] at this
    have hl := lam_le_of_path hd hpos hA σ hσI
    refine ymax_ge_of_lam_le hlam ?_
    have e1 : B.lam σ = (P σ).2.1 := by show (B.P σ).lam = _; rw [hBP σ hσI]; rfl
    have e2 : B.lam1 = (P τ₁).2.1 := by show (B.P τ₁).lam = _; rw [hBP τ₁ h1I]; rfl
    rw [e1, e2]; exact hl
  have hY : yG0 < B.Ymax σ := by unfold yG0; linarith
  exact zone3_slope_of_cover hγ ht1 hP1 rfl H hwin hlam hY (hBS σ hσI) hcov

/-- **Layer (3) for `bsCanon`, given coverage** (`bsCanon` is `bsOfMod` with `ϑ₁ := ϑ`, the hand-off ray
parametrisation). Same premises as `zone3_slope_bsOfMod`, with the hand-off witnesses `u θ h ϑ θend` of `bsCanon`. -/
theorem zone3_slope_bsCanon (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hcov : Zone3Cover γ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    ∀ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ),
      rChi * (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam σ * y →
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f σ y| ≤ 0.453 :=
  zone3_slope_bsOfMod S D I γ θtip hγ τ₁ τm P _ _ _ _ ϑ θend K hτm hsol hP H σ hσ hστ hBS hcov

end field

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.arc_ratio_of_hypA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arc_ratio_of_hypA

/-- info: 'CWFlow.Hairclip.Glue.ray_conj_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_conj_mul

/-- info: 'CWFlow.Hairclip.Glue.abs_Uprof_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_Uprof_le_sharp

/-- info: 'CWFlow.Hairclip.Glue.axis_angle_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_angle_handOff

/-- info: 'CWFlow.Hairclip.Glue.axis_angle_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_angle_τ₁

/-- info: 'CWFlow.Hairclip.Glue.zone3_slope_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_slope_of_cover

/-- info: 'CWFlow.Hairclip.Glue.zone3_slope_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_slope_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.zone3_slope_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_slope_bsCanon

end CWFlow.Hairclip.Glue
