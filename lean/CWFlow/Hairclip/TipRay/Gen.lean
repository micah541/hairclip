import CWFlow.Hairclip.Glue.TipRayCompare
import CWFlow.Hairclip.U1P.U1DBridge

/-!
# TipRay A1 (`DESIGN1.md` §2.2): the matched ray point for any `Ymax ≥ 700`

Wrappers of the compiled `Ymax = 700` lemmas of `Glue/TipRayCompare.lean` through `isCharts_restrict`
(`U1P/U1DBridge.lean`).

* `slopeOf_restrict`: on `[14, 700]` the slope within `[14, Ymax]` equals the slope within `[14, 700]`.
* `tip_ray_first_gen` (core, `x ∈ [34.25, 60]`, `ArmCoreS`): the matched ray coordinate
  `Y(x) = rayY(Ψ(x, u(x)))` lies in `[31, 58]`, `|Y(x) − (x − yShift)| ≤ 1.1·10⁻³`, and the level-1 identity
  `f(Y)·(α_g r_Y − u′ r_H) = α_g r_H + u′ r_Y` holds with `f = slopeOf Ymax h`.
* `tip_ray_first_ramp` (ramp, `x ∈ [15, 60]`, `ArmRampS`, (GS) bounds): wherever `14 < Y(x)`, `Y(x) ∈ [14, 700]` and
  the same level-1 identity holds. Route: `x ↦ Y(x)` is nondecreasing on `[15, 60]`
  (`Y′ = α_g r_Y − u′ r_H ≥ ½·0.99 − 0.1 > 0` from `|ku| ≤ ½`, `|u′| ≤ 1`, `ArmRampS`), so the link abscissa
  `x₀` (`Y(x₀) = 14`) satisfies `x₀ ≤ x`; then the IVT step of `tip_to_ray` (`tip_to_ray_of_link_le`).
  DESIGN1 asks this for `x ∈ [16, 34.25]`; it is proved here on `[15, 60]`.

Provenance: `DESIGN1.md` §2.2 (A1); records `writeup/lean_wp/TAKEOVER/W1A/`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift Glue

/-- Restriction does not change the slope at points of `[14, 700]`. -/
theorem slopeOf_restrict {Ymax : ℝ} {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Icc yG0 Ymax)) (hY : 700 ≤ Ymax)
    {y : ℝ} (hy : y ∈ Icc yG0 700) : slopeOf 700 h y = slopeOf Ymax h y :=
  derivWithin_Icc_restrict hh (by norm_num [yG0]) hY hy

/-- **Core matched point, any `Ymax ≥ 700`.** -/
theorem tip_ray_first_gen (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) {θ₀ Ymax : ℝ} {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ Ymax u θ h ϑ)
    (hY : 700 ≤ Ymax) (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61) :
    ∀ x ∈ Icc (34.25 : ℝ) 60,
      S.rayY (S.Psi x (u x)) ∈ Icc (31 : ℝ) 58 ∧ |S.rayY (S.Psi x (u x)) - (x - yShift)| ≤ 1.1e-3 ∧
      slopeOf Ymax h (S.rayY (S.Psi x (u x))) *
          (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) - derivWithin u (Icc (-XS) XS) x * S.rayH (S.T x)) =
        GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + derivWithin u (Icc (-XS) XS) x * S.rayY (S.T x) := by
  have hch7 : IsCharts S c θ₀ 700 u θ h ϑ := isCharts_restrict hch (by norm_num [yG0]) hY
  have hL1 := tip_ray_first S hN hC hc hch7 hu61
  intro x hx
  have hxI : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; exact hx.2⟩
  have hYb : |S.rayY (S.Psi x (u x)) - (x - yShift)| ≤ 1.1e-3 := by
    obtain ⟨-, -, hrH, hrY⟩ := hC x ⟨by linarith [hx.1], hx.2⟩
    have h1 : |u x * S.rayH (S.T x)| ≤ 61 * 1e-6 := trc_abs_mul_le (hu61 x hxI) hrH
    rw [rayY_Psi, show S.rayY (S.Γ x) - u x * S.rayH (S.T x) - (x - yShift) =
      (S.rayY (S.Γ x) - (x - yShift)) - u x * S.rayH (S.T x) by ring]
    exact (trc_abs_sub_le hrY h1).trans (by norm_num)
  have hys1 : yShift ≤ 2.25 := by norm_num [yShift]
  have hys2 : 2.249 ≤ yShift := by norm_num [yShift]
  have hYI : S.rayY (S.Psi x (u x)) ∈ Icc (31 : ℝ) 58 := by
    have := abs_le.1 hYb
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hYI, hYb, ?_⟩
  rw [← slopeOf_restrict (hch.ray.h_contDiffOn.differentiableOn (by norm_num)) hY
    ⟨by unfold yG0; linarith [hYI.1], by linarith [hYI.2]⟩]
  exact hL1 x hx

/-- **The IVT step of `tip_to_ray`, with the link condition as a premise.** For charts on `[14, 700]` with
`|u| ≤ 61`: if every link abscissa `x₀` (`ϑ(14) = θ(x₀)`) satisfies `x₀ ≤ x`, then `θ(x) = ϑ(z)` for some
`z ∈ [14, 700]`. (Copy of the second half of `tip_to_ray`, `Glue/TipRayCompare.lean:305`.) -/
theorem tip_to_ray_of_link_le (S : Shrinker) (hN : Hairclip.Num.TipS S) {c : ℝ → ℂ} {θ₀ : ℝ}
    {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ 700 u θ h ϑ) (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61)
    {x : ℝ} (hxX : x ∈ Icc (0 : ℝ) XS) (hlink : ∀ x₀ ∈ Icc (0 : ℝ) XS, ϑ yG0 = θ x₀ → x₀ ≤ x) :
    ∃ z ∈ Icc yG0 700, ϑ z = θ x := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have hY14 : yG0 < 700 := by norm_num [yG0]
  have h14I : yG0 ∈ Icc yG0 700 := ⟨le_rfl, hY14.le⟩
  have hYI : (700 : ℝ) ∈ Icc yG0 700 := ⟨hY14.le, le_rfl⟩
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
  have hθc : ContinuousOn θ (Icc 0 XS) := hch.tip.θ_contDiffOn.continuousOn.mono hsub
  have hmono := hθc.strictMonoOn_of_injOn_Icc' hXS.le (hch.tip.θ_injOn.mono hsub)
  have hϑc : ContinuousOn ϑ (Icc yG0 700) := hch.ray.ϑ_contDiffOn.continuousOn
  have hmono' := hϑc.strictMonoOn_of_injOn_Icc' hY14.le hch.ray.ϑ_injOn
  have hmem0 : (0 : ℝ) ∈ Icc 0 XS := ⟨le_rfl, hXS.le⟩
  have hmemX : XS ∈ Icc 0 XS := ⟨hXS.le, le_rfl⟩
  have hx0x : x0 ≤ x := hlink x0 hx0 hx0e
  have hθcx : ContinuousOn θ (Icc x0 x) := hθc.mono (Icc_subset_Icc hx0.1 hxX.2)
  rcases hmono with hm | ha
  · have hϑm : StrictMonoOn ϑ (Icc yG0 700) := by
      rcases hmono' with h' | h'
      · exact h'
      · exfalso
        have q1 := h' h14I hYI hY14
        have q2 : 0 < θ XS - θ 0 := by linarith [hm hmem0 hmemX hXS]
        linarith [mul_neg_of_pos_of_neg q2 (by linarith : ϑ 700 - ϑ yG0 < 0), hch.dir]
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
        linarith [mul_neg_of_neg_of_pos q2 (by linarith : 0 < ϑ 700 - ϑ yG0), hch.dir]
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

/-- The ray coordinate of the tip point, `Y(x) = rayY(S₁(x)) − u(x)·rayH(S₁′(x))`, is nondecreasing on
`[15, 60]` for a (GS) chart (`|ku| ≤ ½`, `|u′| ≤ 1`) under `ArmRampS` (`Y′ ≥ ½·0.99 − 0.1`). -/
theorem tipY_monotoneOn (S : Shrinker) (hR : ArmRampS S) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (-XS) XS)) (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1) :
    MonotoneOn (fun z => S.rayY (S.Γ z) - u z * S.rayH (S.T z)) (Icc (15 : ℝ) 60) := by
  have hsub : Icc (15 : ℝ) 60 ⊆ Icc (-XS) XS := fun z hz =>
    ⟨by unfold XS; linarith [hz.1], by unfold XS; exact hz.2⟩
  have hcY : Continuous (fun z => S.rayY (S.Γ z)) := continuous_iff_continuousAt.2 fun z =>
    (trc_hasDerivAt_rayY S (GraphOp.Fr.hasDerivAt_Γ S z)).continuousAt
  have hcH : Continuous (fun z => S.rayH (S.T z)) := continuous_iff_continuousAt.2 fun z =>
    (trc_hasDerivAt_rayH S (GraphOp.Fr.hasDerivAt_T S z)).continuousAt
  -- derivative at interior points
  have hgd : ∀ z ∈ Ioo (15 : ℝ) 60, HasDerivAt (fun z => S.rayY (S.Γ z) - u z * S.rayH (S.T z))
      (S.rayY (S.T z) - (derivWithin u (Icc (-XS) XS) z * S.rayH (S.T z) +
        u z * (S.k z * S.rayY (S.T z)))) z := by
    intro z hz
    have hzX : z ∈ Icc (-XS) XS := hsub ⟨hz.1.le, hz.2.le⟩
    have hun : Icc (-XS) XS ∈ 𝓝 z :=
      Icc_mem_nhds (by unfold XS; linarith [hz.1]) (by unfold XS; linarith [hz.2])
    have hud : HasDerivAt u (derivWithin u (Icc (-XS) XS) z) z := by
      have h1 := ((hu.differentiableOn (by norm_num) z hzX).differentiableAt hun).hasDerivAt
      rwa [← h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num [XS]) z hzX)] at h1
    have h1 := trc_hasDerivAt_rayY S (GraphOp.Fr.hasDerivAt_Γ S z)
    have h2 := trc_hasDerivAt_rayH S (GraphOp.Fr.hasDerivAt_T S z)
    rw [(trc_rayY_knu S z).2] at h2
    exact h1.sub (hud.mul h2)
  apply monotoneOn_of_deriv_nonneg (convex_Icc (15 : ℝ) 60)
  · exact hcY.continuousOn.sub ((hu.continuousOn.mono hsub).mul hcH.continuousOn)
  · rw [interior_Icc]
    exact fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro z hz
    rw [(hgd z hz).deriv]
    have hzX : z ∈ Icc (-XS) XS := hsub ⟨hz.1.le, hz.2.le⟩
    obtain ⟨hrY, hrH⟩ := hR.2 z ⟨hz.1.le, hz.2.le⟩
    have hku := abs_le.1 (hk z hzX)
    have h1 : (1 / 2 : ℝ) * 0.99 ≤ (1 - S.k z * u z) * S.rayY (S.T z) :=
      mul_le_mul (by linarith [hku.2]) hrY (by norm_num) (by linarith [hku.2])
    have h2 : |derivWithin u (Icc (-XS) XS) z * S.rayH (S.T z)| ≤ 1 * 0.1 := trc_abs_mul_le (hd z hzX) hrH
    have e : S.rayY (S.T z) - (derivWithin u (Icc (-XS) XS) z * S.rayH (S.T z) +
        u z * (S.k z * S.rayY (S.T z))) =
        (1 - S.k z * u z) * S.rayY (S.T z) - derivWithin u (Icc (-XS) XS) z * S.rayH (S.T z) := by ring
    rw [e]
    linarith [le_abs_self (derivWithin u (Icc (-XS) XS) z * S.rayH (S.T z))]

/-- **Ramp matched point, any `Ymax ≥ 700`.** For `x ∈ [15, 60]` with `14 < Y(x)`, `Y(x) = rayY(Ψ(x, u(x)))`:
`Y(x) ∈ [14, 700]` and the level-1 identity holds with `f = slopeOf Ymax h`. Premises: shrinker numbers
`Num.TipS`, `ArmRampS`; (GS) bounds `|ku| ≤ ½`, `|u′| ≤ 1`. -/
theorem tip_ray_first_ramp (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) {θ₀ Ymax : ℝ} {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ Ymax u θ h ϑ)
    (hY : 700 ≤ Ymax) (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1) :
    ∀ x ∈ Icc (15 : ℝ) 60, 14 < S.rayY (S.Psi x (u x)) →
      S.rayY (S.Psi x (u x)) ∈ Icc yG0 700 ∧
      slopeOf Ymax h (S.rayY (S.Psi x (u x))) *
          (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) - derivWithin u (Icc (-XS) XS) x * S.rayH (S.T x)) =
        GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + derivWithin u (Icc (-XS) XS) x * S.rayY (S.T x) := by
  intro x hx hx14
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have hY14 : yG0 < 700 := by norm_num [yG0]
  have hch7 : IsCharts S c θ₀ 700 u θ h ϑ := isCharts_restrict hch hY14 hY
  have hu61 := abs_le_61_of_gs S hN hch.tip.u_contDiffOn hk hd
  have hxX0 : x ∈ Icc (0 : ℝ) XS := ⟨by linarith [hx.1], by unfold XS; exact hx.2⟩
  have hxX : x ∈ Icc (-XS) XS := hsub hxX0
  have hmono := tipY_monotoneOn S hR hch.tip.u_contDiffOn hk hd
  have hlink : ∀ x₀ ∈ Icc (0 : ℝ) XS, ϑ yG0 = θ x₀ → x₀ ≤ x := by
    intro x₀ hx₀ he
    by_contra hcon
    have hlt : x < x₀ := not_le.mp hcon
    have h14 : S.rayY (c (θ x₀)) = yG0 := by
      rw [← he]; exact rayY_eq_of_ray hch7.ray yG0 ⟨le_rfl, hY14.le⟩
    rw [hch.tip.graph x₀ (hsub hx₀), rayY_Psi] at h14
    have hx60 : x₀ ≤ 60 := by have := hx₀.2; unfold XS at this; exact this
    have hm := hmono ⟨hx.1, hx.2⟩ ⟨by linarith [hx.1], hx60⟩ hlt.le
    simp only at hm
    rw [rayY_Psi] at hx14
    rw [h14] at hm
    unfold yG0 at hm
    linarith
  obtain ⟨z, hz, hzx⟩ := tip_to_ray_of_link_le S hN hch7 hu61 hxX0 hlink
  obtain ⟨hzY, hkey⟩ := tip_ray_key S hc hch7 hxX hz hzx
  refine ⟨by rw [← hzY]; exact hz, ?_⟩
  rw [← hzY, ← slopeOf_restrict (hch.ray.h_contDiffOn.differentiableOn (by norm_num)) hY hz]
  exact hkey

/-- info: 'CWFlow.Hairclip.TipRay.tip_ray_first_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ray_first_gen

/-- info: 'CWFlow.Hairclip.TipRay.tip_ray_first_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ray_first_ramp

end CWFlow.Hairclip.TipRay
