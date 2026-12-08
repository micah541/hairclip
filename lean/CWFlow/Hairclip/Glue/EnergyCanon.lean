import CWFlow.Hairclip.Glue.TipEnergy
import CWFlow.Hairclip.Glue.FarCoverCanon
import CWFlow.Hairclip.Glue.FlowLength

/-!
# Far/energy M11: producer of `Zone3M1Hyp.energy` for `bsCanon`

`SCOPE_FAR_ENERGY.md` §4, module M11 (planned name `FarEnergy/EnergyProd.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §58.

**STATUS: compiled 2026-12-08** (`lake build CWFlow.Hairclip.Glue.EnergyCanon`, after proof-level repairs; see
`PROGRESS_LOG.md` §58).

`M1.EnergyRegions c0 λ Etip Crest Kfar L₁` (`M1Regions.lean:163`) asks, for the physical slice `c0 = γ(t(τ), ·)`:
an arc `[a, b]`, `b ≤ a + 2π`, with `∫_a^b κ² |c0′| ≤ Etip/λ`; `|κ| ≤ Crest/λ + Kfar` on the rest `[b, a + 2π]`;
and `∫_0^{2π} |c0′| ≤ L₁`.

* **Split point.** `tip_to_ray31`: the tip point `θ(31)` is the ray point `ϑ(z)` with `z = rayY(Ψ(31, u(31)))
  ∈ [28, 60]` (`ArmCoreS`: `|rayY(S₁(31)) − (31 − yShift)| ≤ 10⁻³`, `|u·rayH| ≤ 61·10⁻⁶`; the argument of
  `tip_to_ray` with a general `Ymax > 124`).
* **Tip arc** `uIcc θ₀ θ(31)` and its mirror: M10 (`TipEnergy.tip_energy`) gives `|∫ κ_Γ²|Γ′|| ≤ E₀` there; the
  rescaling `Γ = (c0 − ξ)/λ` gives `∫ κ² |c0′| = λ⁻¹ ∫ κ_Γ² |Γ′|`.
* **Rest** `uIcc (ϑ z) θend` (`rest_bound`): ray chart `y ∈ [z, Ymax)`: B2′ (`y ≤ 60`), B3U(b) (`λy < r_χλ₁`):
  `|κ_Γ| ≤ 0.52/y ≤ 0.52/28`; zone III and `y = Ymax`: `Kfar`; far arm `uIcc (ϑ Ymax) θend`: `Kfar` (M5).
  Hence `|κ_phys| ≤ (0.52/28)/λ + Kfar`, i.e. `Crest = 0.52/28`.
* **One period** (`energy_split`): with `θend = θ₀ ± π`, the evenness of `κ`, `|c0′|` about `θ₀` (`SymAbout`) and
  `2π`-periodicity, the arc `[a, b]` is the tip arc clipped to `[θ₀ − π, θ₀ + π]` together with its mirror, so
  `Etip = 2E₀`. No orientation fact is needed (the clipping handles every position of `θ(31)`).
* **Length**: `FlowLength.flowLength_antitone` on `[t₁, t(τ)] ⊆ I` with `L₁ = ∫_0^{2π} |∂_θγ(t₁, ·)|`.

No new hypothesis beyond those of `far_cover_bsCanon` plus the existing shrinker certificate `ArmCoreS`
(already a premise of `endgame_handOff`). No certificate, no `def … : Prop`.
-/

open Set Filter Topology Real MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.EnergyCanon

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge Step3 U1P

/-! ### 1. The split point `θ(31) = ϑ(z)`, `z ∈ [28, 60]` -/

/-- **The tip point `θ(31)` is a ray point `ϑ(z)` with `28 ≤ z ≤ 60`** (charts with any `Ymax > 124`, `|u| ≤ 61`). -/
theorem tip_to_ray31 (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ} {θ₀ Ymax : ℝ}
    {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hYm : 124 < Ymax)
    (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61) :
    ∃ z ∈ Icc (28 : ℝ) 60, ϑ z = θ 31 := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have hY14 : yG0 < Ymax := by unfold yG0; linarith
  have h14I : yG0 ∈ Icc yG0 Ymax := ⟨le_rfl, hY14.le⟩
  have hYI : Ymax ∈ Icc yG0 Ymax := ⟨hY14.le, le_rfl⟩
  have hys : yShift ≤ 2.25 := by norm_num [yShift]
  have hys' : 2.24 ≤ yShift := by norm_num [yShift]
  -- the ray coordinate of a tip point on `[28, 60]`
  have hrY : ∀ x ∈ Icc (28 : ℝ) 60, |S.rayY (c (θ x)) - (x - yShift)| ≤ 1e-3 + 61e-6 := by
    intro x hx
    have hxX : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; exact hx.2⟩
    obtain ⟨-, -, hrH, hrY⟩ := hC x hx
    rw [hch.tip.graph x hxX, rayY_Psi]
    have h1 : |u x * S.rayH (S.T x)| ≤ 61 * 1e-6 := trc_abs_mul_le (hu61 x hxX) hrH
    have := abs_sub (S.rayY (S.Γ x) - (x - yShift)) (u x * S.rayH (S.T x))
    rw [show S.rayY (S.Γ x) - (x - yShift) - u x * S.rayH (S.T x) =
      S.rayY (S.Γ x) - u x * S.rayH (S.T x) - (x - yShift) by ring] at this
    linarith
  have hfar : ∀ x ∈ Icc (28 : ℝ) 60, 14 < S.rayY (c (θ x)) := by
    intro x hx
    have := hrY x hx
    linarith [(abs_le.1 this).1, hx.1]
  have hnear : ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (c (θ x)) < Ymax := by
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
  have hϑc : ContinuousOn ϑ (Icc yG0 Ymax) := hch.ray.ϑ_contDiffOn.continuousOn
  have hmono' := hϑc.strictMonoOn_of_injOn_Icc' hY14.le hch.ray.ϑ_injOn
  have hmem0 : (0 : ℝ) ∈ Icc 0 XS := ⟨le_rfl, hXS.le⟩
  have hmemX : XS ∈ Icc 0 XS := ⟨hXS.le, le_rfl⟩
  have hdir := hch.dir
  have hx31 : (31 : ℝ) ∈ Icc (0 : ℝ) XS := ⟨by norm_num, by norm_num [XS]⟩
  have hx0x : x0 ≤ 31 := by
    by_contra hcon
    have hlt : (31 : ℝ) < x0 := not_le.mp hcon
    have hx060 : x0 ≤ 60 := by have := hx0.2; unfold XS at this; exact this
    have h1 := hfar x0 ⟨by linarith, hx060⟩
    rw [hx0f] at h1
    exact absurd h1 (by norm_num [yG0])
  have hθcx : ContinuousOn θ (Icc x0 31) := hθc.mono (Icc_subset_Icc hx0.1 hx31.2)
  -- `θ(31) ∈ ϑ([14, Ymax])`
  have hex : ∃ z ∈ Icc yG0 Ymax, ϑ z = θ 31 := by
    rcases hmono with hm | ha
    · have hϑm : StrictMonoOn ϑ (Icc yG0 Ymax) := by
        rcases hmono' with h' | h'
        · exact h'
        · exfalso
          have q1 := h' h14I hYI hY14
          have q2 : 0 < θ XS - θ 0 := by linarith [hm hmem0 hmemX hXS]
          linarith [mul_neg_of_pos_of_neg q2 (by linarith : ϑ Ymax - ϑ yG0 < 0)]
      have a1 : θ x0 ≤ θ 31 := hm.monotoneOn hx0 hx31 hx0x
      have a2 : ϑ yG0 ≤ ϑ Ymax := hϑm.monotoneOn h14I hYI hY14.le
      by_cases hle : θ 31 ≤ ϑ Ymax
      · obtain ⟨z, hz, hze⟩ := intermediate_value_Icc hY14.le hϑc
          (show θ 31 ∈ Icc (ϑ yG0) (ϑ Ymax) from ⟨by rw [hx0e]; exact a1, hle⟩)
        exact ⟨z, hz, hze⟩
      · exfalso
        have hle' : ϑ Ymax < θ 31 := not_le.mp hle
        obtain ⟨x', hx', hx'e⟩ := intermediate_value_Icc hx0x hθcx
          (show ϑ Ymax ∈ Icc (θ x0) (θ 31) from ⟨by rw [← hx0e]; exact a2, hle'.le⟩)
        have h1 := rayY_eq_of_ray hch.ray Ymax hYI
        rw [← hx'e] at h1
        have h2 := hnear x' ⟨hx0.1.trans hx'.1, hx'.2.trans hx31.2⟩
        linarith
    · have hϑa : StrictAntiOn ϑ (Icc yG0 Ymax) := by
        rcases hmono' with h' | h'
        · exfalso
          have q1 := h' h14I hYI hY14
          have q2 : θ XS - θ 0 < 0 := by linarith [ha hmem0 hmemX hXS]
          linarith [mul_neg_of_neg_of_pos q2 (by linarith : 0 < ϑ Ymax - ϑ yG0)]
        · exact h'
      have a1 : θ 31 ≤ θ x0 := ha.antitoneOn hx0 hx31 hx0x
      have a2 : ϑ Ymax ≤ ϑ yG0 := hϑa.antitoneOn h14I hYI hY14.le
      by_cases hle : ϑ Ymax ≤ θ 31
      · obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hY14.le hϑc
          (show θ 31 ∈ Icc (ϑ Ymax) (ϑ yG0) from ⟨hle, by rw [hx0e]; exact a1⟩)
        exact ⟨z, hz, hze⟩
      · exfalso
        have hle' : θ 31 < ϑ Ymax := not_le.mp hle
        obtain ⟨x', hx', hx'e⟩ := intermediate_value_Icc' hx0x hθcx
          (show ϑ Ymax ∈ Icc (θ 31) (θ x0) from ⟨hle'.le, by rw [← hx0e]; exact a2⟩)
        have h1 := rayY_eq_of_ray hch.ray Ymax hYI
        rw [← hx'e] at h1
        have h2 := hnear x' ⟨hx0.1.trans hx'.1, hx'.2.trans hx31.2⟩
        linarith
  obtain ⟨z, hz, hze⟩ := hex
  refine ⟨z, ?_, hze⟩
  have hzY : S.rayY (c (θ 31)) = z := by rw [← hze]; exact rayY_eq_of_ray hch.ray z hz
  have := hrY 31 ⟨by norm_num, by norm_num⟩
  rw [hzY] at this
  constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]

/-! ### 2. One period from a tip arc and a good rest -/

section Split

variable {c : ℝ → ℂ} {θ₀ : ℝ}

theorem eq_reflect' (hs : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (x : ℝ) :
    curv c (2 * θ₀ - x) = curv c x ∧ ‖deriv c (2 * θ₀ - x)‖ = ‖deriv c x‖ := by
  have h1 := FarSym.curv_reflect hs (x - θ₀)
  have h2 := FarSym.norm_deriv_reflect hs (x - θ₀)
  rw [show θ₀ - (x - θ₀) = 2 * θ₀ - x by ring, show θ₀ + (x - θ₀) = x by ring] at h1 h2
  exact ⟨h1, h2⟩

/-- Reflection of the energy integral: `∫_{θ₀}^{2θ₀ − b} F = ∫_b^{θ₀} F`. -/
theorem integral_reflect (hs : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (b : ℝ) :
    (∫ x in θ₀..(2 * θ₀ - b), curv c x ^ 2 * ‖deriv c x‖) = ∫ x in b..θ₀, curv c x ^ 2 * ‖deriv c x‖ := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => curv c x ^ 2 * ‖deriv c x‖) (a := b) (b := θ₀)
    (2 * θ₀)
  rw [show 2 * θ₀ - θ₀ = θ₀ by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [(eq_reflect' hs x).1, (eq_reflect' hs x).2]

/-- **One period** (pure): `θend = θ₀ ± π`, `c` `2π`-periodic and reflection-symmetric about `θ₀`, a bound `M` on
`|κ|` on `uIcc p θend`, and `|∫_{θ₀}^p κ²|c′|| ≤ E` give the arc `[a, b]` of `EnergyRegions` with `2E`. -/
theorem energy_split (hc : ContDiff ℝ ∞ c) (hreg : ∀ φ, deriv c φ ≠ 0) (hper : ∀ θ, c (θ + 2 * π) = c θ)
    (hs : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) {θend p M E : ℝ}
    (he : θend = θ₀ + π ∨ θend = θ₀ - π) (hgood : ∀ φ ∈ uIcc p θend, |curv c φ| ≤ M)
    (htip : |∫ x in θ₀..p, curv c x ^ 2 * ‖deriv c x‖| ≤ E) :
    ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * π ∧ (∫ x in a..b, curv c x ^ 2 * ‖deriv c x‖) ≤ 2 * E ∧
      ∀ φ ∈ Icc b (a + 2 * π), |curv c φ| ≤ M := by
  set F : ℝ → ℝ := fun x => curv c x ^ 2 * ‖deriv c x‖ with hF
  have hFc : Continuous F :=
    ((CWFlow.Curve.contDiff_curv hc hreg).continuous.pow 2).mul (hc.continuous_deriv (by simp)).norm
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have hkp : ∀ x, curv c (x - 2 * π) = curv c x := fun x => by
    have := M1.periodic_curv (show Function.Periodic c (2 * π) from hper) (x - 2 * π)
    rw [sub_add_cancel] at this; exact this.symm
  have hpi := pi_pos
  rcases he with rfl | rfl
  · -- `θend = θ₀ + π`
    set b := max θ₀ (min p (θ₀ + π)) with hb
    have hb0 : θ₀ ≤ b := le_max_left _ _
    have hbπ : b ≤ θ₀ + π := max_le (by linarith) (min_le_right _ _)
    have hbm : min p (θ₀ + π) ≤ b := le_max_right _ _
    have hrest : ∀ y ∈ Icc b (θ₀ + π), y ∈ uIcc p (θ₀ + π) := by
      intro y hy
      rw [mem_uIcc]
      rcases le_total p (θ₀ + π) with hp | hp
      · rw [min_eq_left hp] at hbm; exact Or.inl ⟨hbm.trans hy.1, hy.2⟩
      · rw [min_eq_right hp] at hbm; exact Or.inr ⟨hbm.trans hy.1, hy.2.trans hp⟩
    have hhalf : (∫ x in θ₀..b, F x) ≤ E := by
      rcases le_or_gt p θ₀ with hp | hp
      · have : b = θ₀ := by rw [hb, min_eq_left (by linarith : p ≤ θ₀ + π), max_eq_left hp]
        rw [this, intervalIntegral.integral_same]; exact (abs_nonneg _).trans htip
      · have hbp : b ≤ p := max_le hp.le (min_le_left _ _)
        exact (intervalIntegral.integral_mono_interval le_rfl hb0 hbp
          (Eventually.of_forall fun x => hF0 x) (hFi _ _)).trans ((le_abs_self _).trans htip)
    refine ⟨2 * θ₀ - b, b, by linarith, by linarith, ?_, ?_⟩
    · have e1 := intervalIntegral.integral_add_adjacent_intervals (hFi (2 * θ₀ - b) θ₀) (hFi θ₀ b)
      have e2 : (∫ x in (2 * θ₀ - b)..θ₀, F x) = ∫ x in θ₀..b, F x := by
        rw [intervalIntegral.integral_symm, integral_reflect hs b, ← intervalIntegral.integral_symm]
      rw [← e1, e2]; linarith
    · intro φ hφ
      rcases le_or_gt φ (θ₀ + π) with h1 | h1
      · exact hgood φ (hrest φ ⟨hφ.1, h1⟩)
      · have hx : 2 * θ₀ - (φ - 2 * π) ∈ Icc b (θ₀ + π) := ⟨by linarith [hφ.2], by linarith⟩
        rw [← hkp φ, ← (eq_reflect' hs (φ - 2 * π)).1]
        exact hgood _ (hrest _ hx)
  · -- `θend = θ₀ − π`
    set b := min θ₀ (max p (θ₀ - π)) with hb
    have hb0 : b ≤ θ₀ := min_le_left _ _
    have hbπ : θ₀ - π ≤ b := le_min (by linarith) (le_max_right _ _)
    have hbm : b ≤ max p (θ₀ - π) := min_le_right _ _
    have hrest : ∀ y ∈ Icc (θ₀ - π) b, y ∈ uIcc p (θ₀ - π) := by
      intro y hy
      rw [mem_uIcc]
      rcases le_total (θ₀ - π) p with hp | hp
      · rw [max_eq_left hp] at hbm; exact Or.inr ⟨hy.1, hy.2.trans hbm⟩
      · rw [max_eq_right hp] at hbm; exact Or.inl ⟨hp.trans hy.1, hy.2.trans hbm⟩
    have hhalf : (∫ x in b..θ₀, F x) ≤ E := by
      rcases le_or_gt θ₀ p with hp | hp
      · have : b = θ₀ := by rw [hb, max_eq_left (by linarith : θ₀ - π ≤ p), min_eq_left hp]
        rw [this, intervalIntegral.integral_same]; exact (abs_nonneg _).trans htip
      · have hpb : p ≤ b := le_min hp.le (le_max_left _ _)
        have h1 := intervalIntegral.integral_mono_interval hpb hb0 le_rfl
          (Eventually.of_forall fun x => hF0 x) (hFi p θ₀)
        have e := intervalIntegral.integral_symm (f := F) (μ := volume) θ₀ p
        linarith [neg_le_abs (intervalIntegral F θ₀ p volume)]
    refine ⟨b, 2 * θ₀ - b, by linarith, by linarith, ?_, ?_⟩
    · have e1 := intervalIntegral.integral_add_adjacent_intervals (hFi b θ₀) (hFi θ₀ (2 * θ₀ - b))
      rw [← e1, integral_reflect hs b]; linarith
    · intro φ hφ
      rcases le_or_gt φ (θ₀ + π) with h1 | h1
      · have hx : 2 * θ₀ - φ ∈ Icc (θ₀ - π) b := ⟨by linarith, by linarith [hφ.1]⟩
        rw [← (eq_reflect' hs φ).1]
        exact hgood _ (hrest _ hx)
      · have hx : φ - 2 * π ∈ Icc (θ₀ - π) b := ⟨by linarith, by linarith [hφ.2]⟩
        rw [← hkp φ]
        exact hgood _ (hrest _ hx)

end Split

/-! ### 3. Energy at one bootstrap time (generic `B`) -/

section Generic

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τ : ℝ}

/-- **The rest of the arm** `uIcc (ϑ(τ, z)) θend`, `z ∈ [28, 60]`: `|κ_phys| ≤ (0.52/28)/λ + Kfar`. Inputs as in
`FarCoverCanon.far_cover_at` (members, the three `Kfar` facts). -/
theorem rest_bound (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) (hl : 0 < B.lam τ)
    {Kfar : ℝ} (hKf : 0 ≤ Kfar)
    (hZ3 : ∀ y ∈ Icc yG0 (B.Ymax τ), rChi * B.lam1 ≤ B.lam τ * y →
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, y))| ≤ Kfar)
    (hend : |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, B.Ymax τ))| ≤ Kfar)
    (hfar : ∀ x ∈ uIcc (B.ϑ (τ, B.Ymax τ)) B.θend, |curv (fun θ'' => γ ((B.P τ).t, θ'')) x| ≤ Kfar)
    {z : ℝ} (hz : z ∈ Icc (28 : ℝ) 60) (hzY : z < B.Ymax τ) :
    ∀ φ ∈ uIcc (B.ϑ (τ, z)) B.θend,
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) φ| ≤ (0.52 / 28) / B.lam τ + Kfar := by
  have hC0 : 0 ≤ (0.52 / 28) / B.lam τ := by positivity
  -- rescaled curvature bound ⇒ physical
  have hconv : ∀ φ, |curv ((B.P τ).curve γ) φ| ≤ 0.52 / 28 →
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) φ| ≤ (0.52 / 28) / B.lam τ + Kfar := by
    intro φ h
    have hl' : 0 < (B.P τ).lam := hl
    have hR : curv ((B.P τ).curve γ) = fun θ => (B.P τ).lam * curv (fun θ'' => γ ((B.P τ).t, θ'')) θ :=
      curv_rescale (fun θ => γ ((B.P τ).t, θ)) (B.P τ).xi hl'
    rw [hR] at h
    simp only at h
    rw [abs_mul, abs_of_pos hl'] at h
    have : |curv (fun θ'' => γ ((B.P τ).t, θ'')) φ| ≤ (0.52 / 28) / B.lam τ := by
      rw [le_div_iff₀ hl, mul_comm]; exact h
    linarith
  have hϑc : ContinuousOn (fun y => B.ϑ (τ, y)) (Icc yG0 (B.Ymax τ)) := hM.1.2.1.ray.ϑ_contDiffOn.continuousOn
  intro φ hφ
  rcases uIcc_subset_uIcc_union_uIcc (b := B.ϑ (τ, B.Ymax τ)) hφ with h1 | h1
  · have hsubI : uIcc z (B.Ymax τ) ⊆ Icc yG0 (B.Ymax τ) := by
      rw [uIcc_of_le hzY.le]; exact Icc_subset_Icc (by unfold yG0; linarith [hz.1]) le_rfl
    obtain ⟨y, hy, rfl⟩ := intermediate_value_uIcc (hϑc.mono hsubI) h1
    beta_reduce
    rw [uIcc_of_le hzY.le] at hy
    have hy14 : y ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1, hy.1], hy.2⟩
    rcases hy.2.lt_or_eq with hlt | heq
    · have hyI : y ∈ Ioo yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1, hy.1], hlt⟩
      have hy28 : (28 : ℝ) ≤ y := hz.1.trans hy.1
      have hb : |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ 0.52 / y → |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤
          0.52 / 28 := fun h => h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy28)
      by_cases h60 : y ≤ 60
      · exact hconv _ (hb (FarCurvRay.ray_disjunct_core hγ ht hM hyI ⟨hy28, h60⟩).2)
      · by_cases hr : B.lam τ * y < rChi * B.lam1
        · exact hconv _ (hb (FarCurvRay.ray_disjunct_zone12 hγ ht hM hyI (by linarith) hr).2)
        · have := hZ3 y hy14 (not_lt.1 hr); linarith
    · rw [heq]; linarith
  · have := hfar φ h1; linarith

/-- **`EnergyRegions` at one time `τ`, generic `B`.** Premises: members at `τ`; flow and symmetry; `Num.TipS`,
`ArmCoreS`; `124 < Ymax τ`; `θend = θ₀ ± π`; the M10 tip bound `htip` for the rescaled slice; the three `Kfar` facts;
the length bound `hL`. Constants: `Etip = 2E₀`, `Crest = 0.52/28`. -/
theorem energy_at (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀)
    (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ) (hl : 0 < B.lam τ) (hYm : 124 < B.Ymax τ)
    (he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π) {E₀ Kfar L₁ : ℝ} (hKf : 0 ≤ Kfar)
    (htip : |∫ φ in θ₀..B.θ (τ, 31), curv ((B.P τ).curve γ) φ ^ 2 * ‖deriv ((B.P τ).curve γ) φ‖| ≤ E₀)
    (hZ3 : ∀ y ∈ Icc yG0 (B.Ymax τ), rChi * B.lam1 ≤ B.lam τ * y →
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, y))| ≤ Kfar)
    (hend : |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, B.Ymax τ))| ≤ Kfar)
    (hfar : ∀ x ∈ uIcc (B.ϑ (τ, B.Ymax τ)) B.θend, |curv (fun θ'' => γ ((B.P τ).t, θ'')) x| ≤ Kfar)
    (hL : (∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun θ'' => γ ((B.P τ).t, θ'')) θ‖) ≤ L₁) :
    M1.EnergyRegions (fun θ'' => γ ((B.P τ).t, θ'')) (B.lam τ) (2 * E₀) (0.52 / 28) Kfar L₁ := by
  have hGS := hM.1.1
  have hch := hM.1.2.1
  have h61 := abs_le_61_of_gs S hN hGS.1.u_contDiffOn hGS.2.2.1 hGS.2.2.2
  obtain ⟨z, hz, hze⟩ := tip_to_ray31 S hN hC hch hYm h61
  have hze' : B.ϑ (τ, z) = B.θ (τ, 31) := hze
  have hc : ContDiff ℝ ∞ (fun θ'' => γ ((B.P τ).t, θ'')) := hγ.slice_contDiff ht
  have hreg : ∀ φ, deriv (fun θ'' => γ ((B.P τ).t, θ'')) φ ≠ 0 := hγ.reg _ ht
  have hper : ∀ θ, (fun θ'' => γ ((B.P τ).t, θ'')) (θ + 2 * π) = (fun θ'' => γ ((B.P τ).t, θ'')) θ :=
    fun θ => hγ.periodic _ θ
  have hsc : ∀ θ, (fun θ'' => γ ((B.P τ).t, θ'')) (θ₀ - θ) =
      conj ((fun θ'' => γ ((B.P τ).t, θ'')) (θ₀ + θ)) := hs _ ht
  have hgood := rest_bound hγ ht hM hl hKf hZ3 hend hfar hz (lt_of_le_of_lt hz.2 (by linarith))
  rw [hze'] at hgood
  -- the tip bound in physical variables: `∫ κ_Γ² |Γ′| = λ ∫ κ² |c0′|`
  have hl' : 0 < (B.P τ).lam := hl
  have hR : curv ((B.P τ).curve γ) = fun θ => (B.P τ).lam * curv (fun θ'' => γ ((B.P τ).t, θ'')) θ :=
    curv_rescale (fun θ => γ ((B.P τ).t, θ)) (B.P τ).xi hl'
  have hNr : ∀ x, ‖deriv ((B.P τ).curve γ) x‖ = ‖deriv (fun θ'' => γ ((B.P τ).t, θ'')) x‖ / (B.P τ).lam :=
    fun x => norm_deriv_rescale (fun θ => γ ((B.P τ).t, θ)) (B.P τ).xi hl' x
  have hpt : ∀ x, curv ((B.P τ).curve γ) x ^ 2 * ‖deriv ((B.P τ).curve γ) x‖ =
      B.lam τ * (curv (fun θ'' => γ ((B.P τ).t, θ'')) x ^ 2 *
        ‖deriv (fun θ'' => γ ((B.P τ).t, θ'')) x‖) := by
    intro x
    rw [hR, hNr]
    show ((B.P τ).lam * _) ^ 2 * (_ / (B.P τ).lam) = (B.P τ).lam * _
    field_simp
  simp only [hpt, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hl] at htip
  have htip' : |∫ x in θ₀..B.θ (τ, 31), curv (fun θ'' => γ ((B.P τ).t, θ'')) x ^ 2 *
      ‖deriv (fun θ'' => γ ((B.P τ).t, θ'')) x‖| ≤ E₀ / B.lam τ := by
    rw [le_div_iff₀ hl, mul_comm]; exact htip
  obtain ⟨a, b, hab, hb, hint, hrest⟩ := energy_split hc hreg hper hsc he hgood htip'
  refine ⟨a, b, hab, hb, ?_, hrest, hL⟩
  rw [mul_div_assoc]; exact hint

end Generic

/-! ### 4. The producer for `bsCanon` -/

section Canon

open U1 M1 EIS E02S

/-- **M11: `Zone3M1Hyp.energy` for `bsCanon`.** There is `Etip ≥ 0` depending only on `S` and `D` such that, under
the premises of `far_cover_bsCanon` (flow, symmetry, modulation solution, hand-off, members on
`modDom τ₁ (durOf τ₁ τm)`, `LbarPeakK K τ₁`, GS-2 numerics) and `Kfar ≥ 0.0036/λ₁`, the `energy` antecedent of
`endgame_handOff` holds with `Crest = 0.52/28` and `L₁ = ∫_0^{2π} |∂_θ γ(t₁, ·)|`. Extra fixed-number premise:
`ArmCoreS S` (already a premise of `endgame_handOff`). -/
theorem energy_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hNE : NumEIW S eiC) (D : SlowData6)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (htip : SigmaTipBox S)
    (hC : ArmCoreS S) :
    ∃ Etip : ℝ, 0 ≤ Etip ∧ ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ), IsCDF I γ → SymAbout I γ θtip →
      ∀ (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts),
      LbarPeakK K τ₁ → (τ₁ : EReal) < τm →
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData I γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) →
      ∀ {P₁ : FramePt}, toFP (P τ₁) = P₁ → HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend →
      (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ) →
      ∀ {Kfar : ℝ}, 0.0036 / (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤ Kfar →
      ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        EnergyRegions (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t, θ'))
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ) Etip (0.52 / 28) Kfar
          (∫ θ' in (0 : ℝ)..2 * π,
            ‖deriv (fun x => γ ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1, x)) θ'‖) := by
  obtain ⟨hlo, hhi⟩ := htip
  obtain ⟨E₀, hE₀, hE⟩ := TipEnergy.tip_energy S D.toSlowData hN hlo hhi (Λbar := (5.3085e-8 : ℝ) ^ 2)
    (by positivity)
  refine ⟨2 * E₀, by positivity, ?_⟩
  intro I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K hKL hτm hsol P₁ hP H hMem Kfar hK σ hσm
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hDm := durOf_pos hτm
  obtain ⟨hσ, hστ⟩ := (mem_modDom_durOf_iff_withTop hτm σ).1 hσm
  have hBS : Step3.BS S D.toSlowData γ θtip B K σ := fun s hs => hMem s (Icc_sub_modDom hDm hσm hs)
  have hZ := zone3Cover_bsCanon S hN D I γ θtip hγ hsym ⟨hlo, hhi⟩ τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ hστ
    hBS
  have hw := hsol_window hτm hsol hστ
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hσ, le_rfl⟩
  have h1I : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ⟩
  have hPτ : ∀ τ ∈ Icc τ₁ σ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hw τ hτ).2
  have hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ := fun τ hτ => by
    show 0 < (B.P τ).lam
    rw [hPτ τ hτ]; exact (hw τ hτ).1.1.2.1
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, hlle, -, -⟩ := frame_bounds hσ hFL hlam hF2
  have htI : (B.P σ).t ∈ I := by rw [hPτ σ hσI]; exact (hw σ hσI).1.1.1
  have ht1I : B.t1 ∈ I := by
    show (B.P τ₁).t ∈ I
    rw [hPτ τ₁ h1I]; exact (hw τ₁ h1I).1.1.1
  have hid : HandOffId B P₁ u θ h ϑ θend := handOffId_bsCanon hP
  have hl : 0 < B.lam1 := lam1_pos_of_handOff hid H
  have hlσ := hlam σ hσI
  have hYm : 124 < B.Ymax σ := by
    have hle := hlle σ hσI
    show 124 < 700 * B.lam1 / B.lam σ
    rw [lt_div_iff₀ hlσ]; nlinarith
  have he : B.θend = θtip + π ∨ B.θend = θtip - π := by rw [hid.2.2.2.2.2.2]; exact H.far_end.1
  have hKf : 0 ≤ Kfar := le_trans (by positivity) hK
  have hZ3 : ∀ y ∈ Icc yG0 (B.Ymax σ), rChi * B.lam1 ≤ B.lam σ * y →
      |curv (fun θ'' => γ ((B.P σ).t, θ'')) (B.ϑ (σ, y))| ≤ Kfar := fun y hy hr =>
    FarCoverCanon.zone3_kfar hγ hZ (hBS σ hσI) hl (htm σ hσI).1 ht1I htI hK hy hr
  have hend := (FarRayEnd.rayEnd_kfar_bsCanon S hN D I γ θtip hγ hsym ⟨hlo, hhi⟩ τ₁ τm P u θ h ϑ θend K hτm hsol
    hP H σ hσ hστ hBS hK).1
  have hfar : ∀ x ∈ uIcc (B.ϑ (σ, B.Ymax σ)) B.θend,
      |curv (fun θ'' => γ ((B.P σ).t, θ'')) x| ≤ Kfar := fun x hx =>
    (FarChain.farArm_kfar_bsCanon S hN D I γ θtip hγ hsym ⟨hlo, hhi⟩ τ₁ τm P u θ h ϑ θend K hτm hsol hP H
      σ hσ hστ hBS hK x hx).1
  -- the length: `[t₁, t(σ)] ⊆ I`
  have hwin : Icc B.t1 (B.P σ).t ⊆ I := by
    rcases hσ.lt_or_eq with hlt | heq
    · exact (tWindow_bsOfMod S D I γ θtip τ₁ σ P B.u B.θ B.h B.ϑ B.ϑ₁ B.θend hlt hw).2
    · intro s hs
      have e1 : (B.P σ).t = B.t1 := by rw [← heq]; rfl
      have e : s = B.t1 := le_antisymm (hs.2.trans e1.le) hs.1
      rw [e]; exact ht1I
  have hLen := FlowLength.flowLength_antitone hγ hwin (htm σ hσI).1
  -- the tip bound (M10) at `σ`
  have hM := hBS σ hσI
  have hGS := hM.1.1
  have hQ : tlx (P σ) ∈ OGS S I γ θtip := (hw σ hσI).1.1
  obtain ⟨ub, hub, hgs, -⟩ := tipChartExt S hγ hsym hQ
  have hGSo : GSoAt S γ θtip (B.P σ) :=
    ⟨_, _, hGS.1, hGS.2.1, fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hGS.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hGS.1 hGS.2.1
  have heq : EqOn ub (B.uAt σ) (Icc (-XS) XS) := fun x hx => by
    rw [hgs hx, ← hPτ σ hσI]; exact (hU x hx).symm
  have hα : |B.alpha σ| ≤ 1 := hM.2.1.1.alpha.trans (by norm_num)
  have hLam : Lam S (wOf D.toSlowData (B.alpha σ) (B.uAt σ)) ≤ (5.3085e-8 : ℝ) ^ 2 :=
    (hM.2.2.2.2 : LamOf S D.toSlowData (B.alpha σ) (B.uAt σ) ≤ K.Lbar σ + K.twoC).trans (hKL σ hσ)
  have hc : ContDiff ℝ ∞ ((B.P σ).curve γ) := FarCurvRay.frame_curve_contDiff hγ htI
  have hreg : ∀ φ, deriv ((B.P σ).curve γ) φ ≠ 0 := by
    intro φ
    have hd : deriv ((B.P σ).curve γ) = fun θ => deriv (fun θ'' => γ ((B.P σ).t, θ'')) θ / (((B.P σ).lam : ℝ) : ℂ) :=
      deriv_rescale (fun θ => γ ((B.P σ).t, θ)) (B.P σ).xi (B.P σ).lam
    rw [hd]
    exact div_ne_zero (hγ.reg _ htI φ) (by exact_mod_cast hlσ.ne')
  have htip0 := hE hc hreg hGS.1 hGS.2.2.1 hGS.2.2.2 hub heq hα hLam
  have h0 : B.θ (σ, 0) = θtip := hGS.2.1
  beta_reduce at htip0
  rw [h0] at htip0
  exact energy_at hN hC hγ hsym htI hM hlσ hYm he hKf htip0 hZ3 hend hfar hLen

end Canon

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.EnergyCanon.tip_to_ray31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_to_ray31

/-- info: 'CWFlow.Hairclip.Glue.EnergyCanon.energy_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_split

/-- info: 'CWFlow.Hairclip.Glue.EnergyCanon.rest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_bound

/-- info: 'CWFlow.Hairclip.Glue.EnergyCanon.energy_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_at

/-- info: 'CWFlow.Hairclip.Glue.EnergyCanon.energy_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_bsCanon

end CWFlow.Hairclip.Glue.EnergyCanon
