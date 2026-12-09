import CWFlow.Hairclip.LemmaU.WindowSob

/-!
# Z4 (v2c), step 2: regularity of the ray graph from `v ∘ exp ∈ C³`

Unit Z4P. A ray chart `h` on `[Y₀, Y₁]` with slope `f = derivWithin h [Y₀, Y₁]` and `f(y) = v(y) + K y^p`
(`v = f − U₁`, `U₁(y) = K y^p`): if `s ↦ v(eˢ)` is `C³` at `s₀ = ln y₀`, `y₀ ∈ (Y₀, Y₁)`, then `h` is `C³` at `y₀`
and, with `z_j = ∂_s^j v` at `s₀` and `U = K y₀^p`,
`h′(y₀) = v(y₀) + U`, `y₀ h″(y₀) = z₁ + pU`, `y₀² h‴(y₀) = z₂ − z₁ + (p² − p)U`.
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Hairclip Step3

theorem iD_two' (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

theorem iD_three' (g : ℝ → ℝ) : iteratedDeriv 3 g = deriv (deriv (deriv g)) := by
  rw [iteratedDeriv_succ, iD_two']

/-- **Regularity and jets of the ray graph at an interior point.** -/
theorem ray_jets {h v : ℝ → ℝ} {Y0 Y1 K y0 : ℝ} (hY0 : 0 < Y0) (hh : ContDiffOn ℝ 1 h (Icc Y0 Y1))
    (hfv : ∀ y ∈ Ioo Y0 Y1, derivWithin h (Icc Y0 Y1) y = v y + K * Real.exp (pExp * Real.log y))
    (hy : y0 ∈ Ioo Y0 Y1) (hv : ContDiffAt ℝ 3 (fun s => v (Real.exp s)) (Real.log y0)) :
    ContDiffAt ℝ 3 h y0 ∧
      deriv h y0 = v y0 + K * Real.exp (pExp * Real.log y0) ∧
      y0 * iteratedDeriv 2 h y0 = sDer 1 v (Real.log y0) + pExp * (K * Real.exp (pExp * Real.log y0)) ∧
      y0 ^ 2 * iteratedDeriv 3 h y0 = sDer 2 v (Real.log y0) - sDer 1 v (Real.log y0) +
        (pExp ^ 2 - pExp) * (K * Real.exp (pExp * Real.log y0)) := by
  have hy0 : 0 < y0 := hY0.trans hy.1
  set s0 := Real.log y0 with hs0
  set V : ℝ → ℝ := fun s => v (Real.exp s) with hV
  set G : ℝ → ℝ := fun s => V s + K * Real.exp (pExp * s) with hG
  set G1 : ℝ → ℝ := fun s => deriv V s + pExp * (K * Real.exp (pExp * s)) with hG1
  have hEexp : ∀ s, HasDerivAt (fun s => K * Real.exp (pExp * s)) (pExp * (K * Real.exp (pExp * s))) s := by
    intro s
    refine (((hasDerivAt_id s).const_mul pExp).exp.const_mul K).congr_deriv ?_
    simp only [id, mul_one]; ring
  -- eventually `V` is `C³`
  have hevV : ∀ᶠ s in 𝓝 s0, ContDiffAt ℝ 3 V s := hv.eventually (by simp)
  have hdV : ∀ᶠ s in 𝓝 s0, HasDerivAt V (deriv V s) s :=
    hevV.mono fun s hs => (hs.differentiableAt (by norm_num)).hasDerivAt
  have hGd : ∀ᶠ s in 𝓝 s0, HasDerivAt G (G1 s) s := hdV.mono fun s hs => hs.add (hEexp s)
  -- `G1` is differentiable at `s0`
  have hV2 : ContDiffAt ℝ 2 (deriv V) s0 := hv.derivWithin (m := 2) (by norm_num) |>.congr_of_eventuallyEq
    (by simp)
  have hG1d : HasDerivAt G1 (deriv (deriv V) s0 + pExp * (pExp * (K * Real.exp (pExp * s0)))) s0 :=
    ((hV2.differentiableAt (by norm_num)).hasDerivAt).add ((hEexp s0).const_mul pExp)
  -- the composite with `log`
  have hlog : Tendsto Real.log (𝓝 y0) (𝓝 s0) := (Real.continuousAt_log hy0.ne').tendsto
  have hev : ∀ᶠ y in 𝓝 y0, y ∈ Ioo Y0 Y1 ∧ 0 < y ∧ ContDiffAt ℝ 3 V (Real.log y) ∧
      HasDerivAt G (G1 (Real.log y)) (Real.log y) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2, Ioi_mem_nhds hy0, hlog.eventually hevV, hlog.eventually hGd]
      with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set Φ : ℝ → ℝ := fun y => G (Real.log y) with hΦ
  have hΦd : ∀ᶠ y in 𝓝 y0, HasDerivAt Φ (G1 (Real.log y) * y⁻¹) y := hev.mono fun y hy =>
    hy.2.2.2.comp y (Real.hasDerivAt_log hy.2.1.ne')
  have hΦc : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ 3 Φ y := hev.mono fun y hy =>
    (show ContDiffAt ℝ 3 G (Real.log y) from hy.2.2.1.add (by fun_prop)).comp y
      (Real.contDiffAt_log.2 hy.2.1.ne')
  have hhΦ : deriv h =ᶠ[𝓝 y0] Φ := hev.mono fun y hy => by
    have hdiff : DifferentiableAt ℝ h y :=
      ((hh.differentiableOn one_ne_zero) y (Ioo_subset_Icc_self hy.1)).differentiableAt
        (Icc_mem_nhds hy.1.1 hy.1.2)
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1.1 hy.1.2), hfv y hy.1]
    simp only [hΦ, hG, hV, Real.exp_log hy.2.1]
  -- `h` is `C³` at `y0`
  obtain ⟨U, hUo, hy0U, hU⟩ : ∃ U, IsOpen U ∧ y0 ∈ U ∧ ∀ y ∈ U, y ∈ Ioo Y0 Y1 ∧ ContDiffAt ℝ 3 Φ y ∧
      deriv h y = Φ y := by
    have := (hev.and (hΦc.and hhΦ))
    obtain ⟨U, hU, hUo, hy0U⟩ := mem_nhds_iff.1 this
    exact ⟨U, hUo, hy0U, fun y hy => ⟨(hU hy).1.1, (hU hy).2.1, (hU hy).2.2⟩⟩
  have hCh : ContDiffOn ℝ 3 h U := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hUo]
    refine ⟨fun y hy => ?_, by simp, ?_⟩
    · have hy' := (hU y hy).1
      exact (((hh.differentiableOn one_ne_zero) y (Ioo_subset_Icc_self hy')).differentiableAt
        (Icc_mem_nhds hy'.1 hy'.2)).differentiableWithinAt
    · refine (fun y hy => ((hU y hy).2.1.of_le (by norm_num)).contDiffWithinAt.congr
        (fun z hz => (hU z hz).2.2) (hU y hy).2.2)
  have hC3 : ContDiffAt ℝ 3 h y0 := hCh.contDiffAt (hUo.mem_nhds hy0U)
  -- jets
  have e1 : deriv h y0 = v y0 + K * Real.exp (pExp * s0) := by
    rw [Filter.Eventually.self_of_nhds hhΦ]; simp [hΦ, hG, hV, Real.exp_log hy0, hs0]
  have hd2 : deriv (deriv h) y0 = G1 s0 * y0⁻¹ := by
    rw [Filter.EventuallyEq.deriv_eq hhΦ]; exact (Filter.Eventually.self_of_nhds hΦd).deriv
  set Ψ : ℝ → ℝ := fun y => G1 (Real.log y) * y⁻¹ with hΨ
  have hddΦ : deriv (deriv h) =ᶠ[𝓝 y0] Ψ := (Filter.EventuallyEq.deriv hhΦ).trans (hΦd.mono fun y hy => hy.deriv)
  have hΨd : HasDerivAt Ψ ((deriv (deriv V) s0 + pExp * (pExp * (K * Real.exp (pExp * s0)))) * y0⁻¹ * y0⁻¹ +
      G1 s0 * (-(y0 ^ 2)⁻¹)) y0 := by
    have h1 := hG1d.comp y0 (Real.hasDerivAt_log hy0.ne')
    have h2 := hasDerivAt_inv hy0.ne'
    exact h1.mul h2
  have hd3 : deriv (deriv (deriv h)) y0 = (deriv (deriv V) s0 + pExp * (pExp * (K * Real.exp (pExp * s0)))) *
      y0⁻¹ * y0⁻¹ + G1 s0 * (-(y0 ^ 2)⁻¹) := by
    rw [hddΦ.deriv_eq]; exact hΨd.deriv
  have hs1 : sDer 1 v s0 = deriv V s0 := by simp [sDer, iteratedDeriv_one, hV]
  have hs2 : sDer 2 v s0 = deriv (deriv V) s0 := by simp [sDer, iD_two', hV]
  refine ⟨hC3, e1, ?_, ?_⟩
  · rw [iD_two', hd2, hs1]; simp only [hG1]; field_simp
  · rw [iD_three', hd3, hs1, hs2]; simp only [hG1]; field_simp; ring

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.ray_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_jets

end CWFlow.Hairclip.Zone3V2.Z4
