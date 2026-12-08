import CWFlow.Hairclip.Zone3.Assemble
import CWFlow.Hairclip.Glue.FarSym

/-!
# Far/energy M7: parameter bookkeeping for `far_cover`

`SCOPE_FAR_ENERGY.md` §4, module M7 (planned name `FarEnergy/ParamCover.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §56.

**STATUS: COMPILED 2026-12-08** (`lake build CWFlow.Hairclip.Glue.FarParam`, LEAN_NUM_THREADS=1; axiom guards below).

Every parameter `θ'` of the rescaled slice `Γ = (B.P τ).curve γ` with `|Γ(θ')| ≥ 130` is reduced to a parameter `φ`
on ONE arm, on which `Γ`, `κ_Γ` and the physical curvature are the same up to conjugation of `Γ`, and `φ` is either
a ray-chart parameter `ϑ(τ, y)` with `y ∈ [43, Ymax τ]`, or lies on the far arm `uIcc (ϑ(τ, Ymax τ)) θend`.

* `period_reduce` / `reduce_curve`: `2π`-periodicity (`IsCDF.periodic`) and the reflection `U1.SymAbout` about `θ₀`
  reduce any `θ'` to `φ ∈ uIcc θ₀ θend` when `θend = θ₀ ± π` (`[θ₀ − π, θ₀ + π)` is a period, and its two halves are
  exchanged by `φ ↦ 2θ₀ − φ`).
* `cover_uIcc` (pure topology, no monotonicity or orientation fact needed): the tip arc `θ([0, X])` (contains
  `θ(0) = θ₀`), the ray arc `ϑ([Y₀, Y₁])` (contains `ϑ(Y₀) = θ(x₀)`, the chart link) and the far arm
  `uIcc (ϑ Y₁) θend` are preconnected and chained by common points, so their union is an interval containing `θ₀`
  and `θend`, hence `uIcc θ₀ θend`.
* `psi_norm_le_65`: on a GS-2 tip chart, `|Ψ(x, u(x))| ≤ 65` for `|x| ≤ 60` (generalised `Zone3.anchor_le_65`), so
  points with `|Γ| ≥ 130` are not on the tip arc.
* `far_param_split` (the M7 statement): with the members at `τ`, GS-2 at `τ` (`regOpenGS2_bsCanon`), `14 ≤ Ymax τ`,
  `θend = θ₀ ± π`: the split above, with `y ≥ 43` on the ray chart from `|Γ| ≤ 1.5 y + 58`
  (anchor `|h(14)| ≤ 65` + slope `|f| ≤ ½` of member G).

No new hypothesis, no certificate, no `def … : Prop`.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.FarParam

open CWFlow.Curve CWFlow.Hairclip Step3

/-! ### 1. Pure parameter facts -/

/-- **Tip arc ∪ ray arc ∪ far arm ⊇ `uIcc θ₀ θend`.** -/
theorem cover_uIcc {θ ϑ : ℝ → ℝ} {θ₀ θend X Y₀ Y₁ : ℝ} (hX : 0 ≤ X) (hθc : ContinuousOn θ (Icc 0 X))
    (h0 : θ 0 = θ₀) (hY : Y₀ ≤ Y₁) (hϑc : ContinuousOn ϑ (Icc Y₀ Y₁))
    (hlink : ∃ x₀ ∈ Icc (0 : ℝ) X, ϑ Y₀ = θ x₀) :
    ∀ φ ∈ uIcc θ₀ θend, (∃ x ∈ Icc (0 : ℝ) X, φ = θ x) ∨ (∃ y ∈ Icc Y₀ Y₁, φ = ϑ y) ∨
      φ ∈ uIcc (ϑ Y₁) θend := by
  obtain ⟨x₀, hx₀, hl⟩ := hlink
  have hA : IsPreconnected (θ '' Icc 0 X) := isPreconnected_Icc.image θ hθc
  have hB : IsPreconnected (ϑ '' Icc Y₀ Y₁) := isPreconnected_Icc.image ϑ hϑc
  have hAB : IsPreconnected (θ '' Icc 0 X ∪ ϑ '' Icc Y₀ Y₁) :=
    IsPreconnected.union (θ x₀) (mem_image_of_mem θ hx₀) ⟨Y₀, ⟨le_rfl, hY⟩, hl⟩ hA hB
  have hU : IsPreconnected ((θ '' Icc 0 X ∪ ϑ '' Icc Y₀ Y₁) ∪ uIcc (ϑ Y₁) θend) :=
    IsPreconnected.union (ϑ Y₁) (Or.inr ⟨Y₁, ⟨hY, le_rfl⟩, rfl⟩) left_mem_uIcc hAB isPreconnected_uIcc
  have h1 : θ₀ ∈ (θ '' Icc 0 X ∪ ϑ '' Icc Y₀ Y₁) ∪ uIcc (ϑ Y₁) θend :=
    Or.inl (Or.inl ⟨0, ⟨le_rfl, hX⟩, h0⟩)
  have h2 : θend ∈ (θ '' Icc 0 X ∪ ϑ '' Icc Y₀ Y₁) ∪ uIcc (ϑ Y₁) θend := Or.inr right_mem_uIcc
  intro φ hφ
  rcases hU.ordConnected.uIcc_subset h1 h2 hφ with (⟨x, hx, hxe⟩ | ⟨y, hy, hye⟩) | hC
  · exact Or.inl ⟨x, hx, hxe.symm⟩
  · exact Or.inr (Or.inl ⟨y, hy, hye.symm⟩)
  · exact Or.inr (Or.inr hC)

/-- **One period, folded.** If `θend = θ₀ ± π`, every `θ'` is, modulo `2π`, in `uIcc θ₀ θend` or its mirror. -/
theorem period_reduce {θ₀ θend : ℝ} (he : θend = θ₀ + π ∨ θend = θ₀ - π) (θ' : ℝ) :
    ∃ n : ℤ, θ' - n • (2 * π) ∈ uIcc θ₀ θend ∨ 2 * θ₀ - (θ' - n • (2 * π)) ∈ uIcc θ₀ θend := by
  have hp : (0 : ℝ) < 2 * π := two_pi_pos
  refine ⟨toIcoDiv hp (θ₀ - π) θ', ?_⟩
  have hm := toIcoMod_mem_Ico hp (θ₀ - π) θ'
  rw [← self_sub_toIcoDiv_zsmul] at hm
  obtain ⟨h1, h2⟩ := hm
  have hpi := pi_pos
  rcases he with rfl | rfl
  · rw [uIcc_of_le (by linarith)]
    by_cases hz : θ₀ ≤ θ' - toIcoDiv hp (θ₀ - π) θ' • (2 * π)
    · exact Or.inl ⟨hz, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rw [uIcc_of_ge (by linarith)]
    by_cases hz : θ' - toIcoDiv hp (θ₀ - π) θ' • (2 * π) ≤ θ₀
    · exact Or.inl ⟨by linarith, hz⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

theorem periodic_sub_zsmul {α : Type*} {f : ℝ → α} (hf : ∀ θ, f (θ + 2 * π) = f θ) (n : ℤ) (θ : ℝ) :
    f (θ - n • (2 * π)) = f θ :=
  (show Function.Periodic f (2 * π) from hf).sub_zsmul_eq n

/-- **Reduction of a parameter to one arm**, for two `2π`-periodic curves `c` (rescaled) and `d` (physical), both
reflection-symmetric about `θ₀`: `c`, `κ_c`, `κ_d` at `θ'` equal those at some `φ ∈ uIcc θ₀ θend`, up to conjugation
of `c`. -/
theorem reduce_curve {c d : ℝ → ℂ} {θ₀ θend : ℝ} (he : θend = θ₀ + π ∨ θend = θ₀ - π)
    (hcp : ∀ θ, c (θ + 2 * π) = c θ) (hdp : ∀ θ, d (θ + 2 * π) = d θ)
    (hcs : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (hds : ∀ θ, d (θ₀ - θ) = conj (d (θ₀ + θ))) (θ' : ℝ) :
    ∃ φ ∈ uIcc θ₀ θend, (c θ' = c φ ∨ conj (c θ') = c φ) ∧ curv c θ' = curv c φ ∧
      curv d θ' = curv d φ := by
  obtain ⟨n, hn⟩ := period_reduce he θ'
  set z := θ' - n • (2 * π) with hz
  have hc1 : c θ' = c z := (periodic_sub_zsmul hcp n θ').symm
  have hk1 : curv c θ' = curv c z :=
    (periodic_sub_zsmul (fun θ => M1.periodic_curv (show Function.Periodic c (2 * π) from hcp) θ) n θ').symm
  have hk2 : curv d θ' = curv d z :=
    (periodic_sub_zsmul (fun θ => M1.periodic_curv (show Function.Periodic d (2 * π) from hdp) θ) n θ').symm
  rcases hn with hn | hn
  · exact ⟨z, hn, Or.inl hc1, hk1, hk2⟩
  · refine ⟨2 * θ₀ - z, hn, Or.inr ?_, ?_, ?_⟩
    · have h := hcs (2 * θ₀ - z - θ₀)
      rw [show θ₀ - (2 * θ₀ - z - θ₀) = z by ring, show θ₀ + (2 * θ₀ - z - θ₀) = 2 * θ₀ - z by ring] at h
      rw [hc1, h, Complex.conj_conj]
    · have h := FarSym.curv_reflect hcs (2 * θ₀ - z - θ₀)
      rw [show θ₀ - (2 * θ₀ - z - θ₀) = z by ring, show θ₀ + (2 * θ₀ - z - θ₀) = 2 * θ₀ - z by ring] at h
      rw [hk1, h]
    · have h := FarSym.curv_reflect hds (2 * θ₀ - z - θ₀)
      rw [show θ₀ - (2 * θ₀ - z - θ₀) = z by ring, show θ₀ + (2 * θ₀ - z - θ₀) = 2 * θ₀ - z by ring] at h
      rw [hk2, h]

/-! ### 2. The tip arc is inside `|Γ| ≤ 65` -/

/-- **`|Ψ(x, u(x))| ≤ 65` on a GS-2 tip chart**, `|x| ≤ 60` (the computation of `Zone3.anchor_le_65`, for every
`x`): `|S₁(x)| ≤ D + |x|`, `|u(x)| ≤ 5.40·10⁻⁴/k(0) + 0.0410 |x|`. -/
theorem psi_norm_le_65 {S : Shrinker} (hN : Hairclip.Num.TipS S) {c : ℝ → ℂ} {u₂ θ₂ : ℝ → ℝ}
    (htip₂ : IsTipChart S c XS u₂ θ₂) (hk₂ : ∀ x ∈ Icc (-XS) XS, |S.k x * u₂ x| ≤ 5.40e-4)
    (hdu₂ : ∀ x ∈ Icc (-XS) XS, |derivWithin u₂ (Icc (-XS) XS) x| ≤ 0.0410) {x : ℝ}
    (hx : x ∈ Icc (-XS) XS) : ‖S.Psi x (u₂ x)‖ ≤ 65 := by
  have h0_Icc : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  have hxa : |x| ≤ 60 := abs_le.2 ⟨by have := hx.1; norm_num [XS] at this; linarith,
    by have := hx.2; norm_num [XS] at this; linarith⟩
  have hk0_pos : 0 < S.k 0 := lt_of_lt_of_le (by norm_num) hN.k0_ge
  have hu0_bound : |u₂ 0| ≤ 5.40e-4 / 1.5398 := by
    have hmul : |S.k 0| * |u₂ 0| ≤ 5.40e-4 := by
      rw [← abs_mul]
      exact hk₂ 0 h0_Icc
    rw [abs_of_pos hk0_pos] at hmul
    have hdiv : |u₂ 0| ≤ 5.40e-4 / S.k 0 := (le_div_iff₀ hk0_pos).2 (by linarith)
    exact hdiv.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN.k0_ge)
  have humvt := (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
    (htip₂.u_contDiffOn.differentiableOn one_ne_zero)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hdu₂ z hz) h0_Icc hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at humvt
  have hu_bound : |u₂ x| ≤ 5.40e-4 / 1.5398 + 0.0410 * 60 := by
    have htri := abs_sub_abs_le_abs_sub (u₂ x) (u₂ 0)
    nlinarith [humvt, hu0_bound, hxa]
  have hGmvt := convex_univ.norm_image_sub_le_of_norm_derivWithin_le
    S.differentiable_Γ.differentiableOn
    (fun z _ => by rw [derivWithin_univ, S.unit z]) (mem_univ 0) (mem_univ x)
  rw [Real.norm_eq_abs, sub_zero, one_mul] at hGmvt
  have hG_bound : ‖S.Γ x‖ ≤ 2.5009 + 60 := by
    have hD : ‖S.Γ 0‖ ≤ 2.5009 := hN.D_le
    have htri : ‖S.Γ x‖ ≤ ‖S.Γ 0‖ + ‖S.Γ x - S.Γ 0‖ := by
      have := norm_add_le (S.Γ 0) (S.Γ x - S.Γ 0)
      simpa using this
    linarith
  have hnum : (2.5009 : ℝ) + 60 + (5.40e-4 / 1.5398 + 0.0410 * 60) ≤ 65 := by norm_num
  calc ‖S.Psi x (u₂ x)‖
      = ‖S.Γ x + (u₂ x : ℂ) * S.nu x‖ := rfl
    _ ≤ ‖S.Γ x‖ + ‖(u₂ x : ℂ) * S.nu x‖ := norm_add_le _ _
    _ = ‖S.Γ x‖ + |u₂ x| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, S.norm_nu, mul_one]
    _ ≤ (2.5009 + 60) + (5.40e-4 / 1.5398 + 0.0410 * 60) := add_le_add hG_bound hu_bound
    _ ≤ 65 := hnum

/-! ### 3. The split at a bootstrap time -/

section Boot

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τ : ℝ}

/-- **M7 (`SCOPE_FAR_ENERGY.md`).** At a bootstrap time `τ` (members, GS-2, `14 ≤ Ymax τ`, `θend = θ₀ ± π`), every
`θ'` with `|Γ(θ')| ≥ 130` has a representative `φ` with the same `Γ` up to conjugation and the same curvatures
(rescaled and physical), and `φ = ϑ(τ, y)` with `43 ≤ y ≤ Ymax τ`, or `φ` on the far arm
`uIcc (ϑ(τ, Ymax τ)) θend`. -/
theorem far_param_split (hN : Hairclip.Num.TipS S) (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀)
    (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ)
    (hGS2 : GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410) (hY : yG0 ≤ B.Ymax τ)
    (he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π) (θ' : ℝ) (hR : 130 ≤ ‖(B.P τ).curve γ θ'‖) :
    ∃ φ : ℝ,
      ((B.P τ).curve γ θ' = (B.P τ).curve γ φ ∨ conj ((B.P τ).curve γ θ') = (B.P τ).curve γ φ) ∧
      curv ((B.P τ).curve γ) θ' = curv ((B.P τ).curve γ) φ ∧
      curv (fun θ'' => γ ((B.P τ).t, θ'')) θ' = curv (fun θ'' => γ ((B.P τ).t, θ'')) φ ∧
      ((∃ y ∈ Icc (43 : ℝ) (B.Ymax τ), φ = B.ϑ (τ, y)) ∨ φ ∈ uIcc (B.ϑ (τ, B.Ymax τ)) B.θend) := by
  set c := (B.P τ).curve γ with hc
  have hcp : ∀ θ, c (θ + 2 * π) = c θ := fun θ => by
    simp only [hc, FramePt.curve, hγ.periodic]
  have hdp : ∀ θ, (fun θ'' => γ ((B.P τ).t, θ'')) (θ + 2 * π) = (fun θ'' => γ ((B.P τ).t, θ'')) θ :=
    fun θ => hγ.periodic _ θ
  have hcs : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ)) := FarSym.curve_symm hs ht
  have hds : ∀ θ, (fun θ'' => γ ((B.P τ).t, θ'')) (θ₀ - θ) =
      conj ((fun θ'' => γ ((B.P τ).t, θ'')) (θ₀ + θ)) := hs _ ht
  obtain ⟨φ, hφ, hcφ, hκc, hκd⟩ :=
    reduce_curve (c := c) (d := fun θ'' => γ ((B.P τ).t, θ'')) he hcp hdp hcs hds θ'
  have hnorm : 130 ≤ ‖c φ‖ := by
    rcases hcφ with h | h
    · rw [← h]; exact hR
    · rw [← h, Complex.norm_conj]; exact hR
  refine ⟨φ, hcφ, hκc, hκd, ?_⟩
  obtain ⟨⟨hGS, hG⟩, -⟩ := hM
  have hch := hG.1
  have hθc : ContinuousOn (fun x => B.θ (τ, x)) (Icc 0 XS) :=
    hch.tip.θ_contDiffOn.continuousOn.mono (Icc_subset_Icc (by norm_num [XS]) le_rfl)
  have hϑc : ContinuousOn (fun y => B.ϑ (τ, y)) (Icc yG0 (B.Ymax τ)) :=
    hch.ray.ϑ_contDiffOn.continuousOn
  rcases cover_uIcc (θend := B.θend) (by norm_num [XS]) hθc hch.tip0 hY hϑc hch.link φ hφ with
    ⟨x, hx, hxe⟩ | ⟨y, hy, hye⟩ | hfar
  · -- the tip arc: `|Γ| ≤ 65 < 130`
    exfalso
    obtain ⟨u₂, θ₂, htip₂, h0₂, hk₂, hdu₂⟩ := hGS2
    have hxI : x ∈ Icc (-XS) XS := ⟨le_trans (by norm_num [XS]) hx.1, hx.2⟩
    have huniq := tipChart_unique S c XS (B.uAt τ) (fun x => B.θ (τ, x)) u₂ θ₂
      hGS.1 htip₂ (hGS.2.1.trans h0₂.symm) (fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num))
    have hφx : φ = θ₂ x := hxe.trans (huniq x hxI).1
    have h1 : c φ = S.Psi x (u₂ x) := by rw [hφx]; exact htip₂.graph x hxI
    have h2 := psi_norm_le_65 hN htip₂ hk₂ hdu₂ hxI
    rw [h1] at hnorm
    linarith
  · -- the ray chart: `|Γ| ≤ 1.5 y + 58`, so `y ≥ 43`
    refine Or.inl ⟨y, ⟨?_, hy.2⟩, hye⟩
    have hanch : |B.h (τ, yG0)| ≤ 65 := Zone3.anchor_le_65 hN hY hGS hG hGS2
    have hray : c φ = S.rayPt y (B.h (τ, y)) := by rw [hye]; exact hch.ray.graph y hy
    have hslope : ∀ z ∈ Icc yG0 (B.Ymax τ),
        |derivWithin (fun y => B.h (τ, y)) (Icc yG0 (B.Ymax τ)) z| ≤ 1 / 2 := hG.2.1
    have hmvt := (convex_Icc yG0 (B.Ymax τ)).norm_image_sub_le_of_norm_derivWithin_le
      (hch.ray.h_contDiffOn.differentiableOn one_ne_zero)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hslope z hz) ⟨le_rfl, hY⟩ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)] at hmvt
    have hmvt' : |B.h (τ, y) - B.h (τ, yG0)| ≤ 1 / 2 * (y - yG0) := hmvt
    have h1 : |B.h (τ, y)| ≤ 65 + 1 / 2 * (y - yG0) := by
      have := abs_sub_abs_le_abs_sub (B.h (τ, y)) (B.h (τ, yG0)); linarith
    have hy0 : 0 ≤ y := le_trans (by norm_num [yG0]) hy.1
    have hn : ‖S.rayPt y (B.h (τ, y))‖ ≤ y + |B.h (τ, y)| := by
      rw [Shrinker.rayPt, norm_mul, S.norm_rayDir, one_mul]
      calc ‖(y : ℂ) + (B.h (τ, y) : ℂ) * Complex.I‖
          ≤ ‖(y : ℂ)‖ + ‖(B.h (τ, y) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |y| + |B.h (τ, y)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ = y + |B.h (τ, y)| := by rw [abs_of_nonneg hy0]
    rw [hray] at hnorm
    unfold yG0 at h1
    linarith
  · exact Or.inr hfar

end Boot

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarParam.cover_uIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_uIcc

/-- info: 'CWFlow.Hairclip.Glue.FarParam.period_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms period_reduce

/-- info: 'CWFlow.Hairclip.Glue.FarParam.reduce_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduce_curve

/-- info: 'CWFlow.Hairclip.Glue.FarParam.psi_norm_le_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psi_norm_le_65

/-- info: 'CWFlow.Hairclip.Glue.FarParam.far_param_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_param_split

end CWFlow.Hairclip.Glue.FarParam
