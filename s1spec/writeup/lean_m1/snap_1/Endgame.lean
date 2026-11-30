import CWFlow.Curve.MaxShift
import CWFlow.Curve.EndgameScale
import CWFlow.Curve.EndgameTurn

/-!
# Endgame (M1): a trapped maximal curve diffusion flow blows up at one point, at the self-similar rate

Statement document: `writeup/lean_m1/M1_STATEMENT.md`. Texts: `continuation_v44.tex` §5 (scale, finite time,
rate; single singular point), `author_items.tex` Theorem 9 (a), (b), (d), `main_v3_v44.tex` Main Theorem (i)–(iii).

Time is absolute (the flow starts at `Φ 0`, the hand-off is at `t₁ > 0`). `Trapped` collects what step 3 provides on
the frame interval `[t₁, Tmax)` (`frameDom`): the frame law for the scale `λ` and the centre `p` (integrated form;
`FrameLaw` is the derivative form and implies it), the energy bound where `λ` is bounded below, the turning tip arc,
and the far-field curvature bound. `endgame` derives: `Tmax = T < ∞` with `T − t₁ ≤ λ(t₁)⁴/(1−4ā)`, the two-sided
self-similar scale `λ⁴/(1+4ā) ≤ T − t ≤ λ⁴/(1−4ā)`, `λ → 0`, curvature `≥ c (T−t)^{−1/4}` at points within
`(ρ_tip + C_p) λ` of the limit centre `p⋆` (on the axis), and boundedness of the curvature off every disc about `p⋆`.
The blow-up criterion used is `cdf_maximal_shift` (from T1, `cdf_exists_maximal`).
-/

open Set Function Filter
open scoped Manifold Topology ContDiff ENNReal

noncomputable section

namespace CWFlow.Curve

open CWFlow

/-! ### Definitions -/

/-- `Φ` is the maximal curve diffusion flow from `Φ 0`, with maximal time `Tmax`: clauses (2), (3) of
`cdf_exists_maximal` (T1). -/
structure IsMaximalCDF (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) : Prop where
  flow : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ
  maximal : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
    ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t

/-- T1 in the form `IsMaximalCDF`. -/
theorem cdf_exists_maximalCDF {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → Circle → ℂ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ := by
  obtain ⟨Tmax, hpos, Φ, h0, h1, h2, -⟩ := cdf_exists_maximal hF₀
  exact ⟨Tmax, hpos, Φ, h0, h1, fun T Ψ hT hΨ hΨ0 => h2 T Ψ hT hΨ (hΨ0.trans h0)⟩

/-- The constants of the endgame (values in the paper, `author_items.tex` Theorem 9 and `continuation_v44.tex`). -/
structure EndgameConsts where
  /-- `ā = sup |a|`; certified `≤ 2.14039·10⁻⁷` (`modsups_fin13v4c`). -/
  abar : ℝ
  /-- drift of the centre per unit decrease of `λ`: `C b̄/(¼ − ā)` (finite, not certified). -/
  Cp : ℝ
  /-- turning of the tip arc: `6.782`. -/
  Θ : ℝ
  /-- length of the tip arc in units of `λ`: `20.53`. -/
  ℓ : ℝ
  /-- the tip arc lies within `ρtip · λ` of `p`: `13.2`. -/
  ρtip : ℝ
  /-- far-field threshold, in units of `λ` (finite). -/
  R : ℝ
  /-- far-field curvature constant `C_far` (finite, not certified). -/
  Cfar : ℝ
  /-- Lemma O curvature bound `0.3/(50 λ₁)`. -/
  Kfar : ℝ

/-- The hypotheses of the endgame that do not involve the frame law: hand-off time, constants, axis, energy, tip arc,
far field. `D = [t₁, Tmax)`, `c t = lift (Φ t)`. -/
structure TrappedCore (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) : Prop where
  /-- the hand-off time is positive (Main Theorem (i): `t₁ ≈ 4.598`). -/
  t₁_pos : 0 < t₁
  /-- the flow exists at the hand-off time. -/
  t₁_lt : ENNReal.ofReal t₁ < Tmax
  abar_nonneg : 0 ≤ k.abar
  abar_lt : 4 * k.abar < 1
  Θ_pos : 0 < k.Θ
  ℓ_pos : 0 < k.ℓ
  /-- the centre is on the symmetry axis `ℝ ⊂ ℂ`. -/
  axis : ∀ t ∈ frameDom t₁ Tmax, (p t).im = 0
  /-- (ii) energy bound depending only on the scale (proof of Prop. "global existence", `continuation_v44.tex`). -/
  energy : ∀ δ > 0, ∃ K : ℝ, ∀ t ∈ frameDom t₁ Tmax, δ ≤ lam t → bendingEnergy (lift (Φ t)) ≤ K
  /-- (iii) the tip arc: length `≤ ℓ λ`, turning `≥ Θ`, within `ρtip λ` of `p` (Theorem 9(b)). -/
  tip : ∀ t ∈ frameDom t₁ Tmax, ∃ a b : ℝ, a ≤ b ∧
    (∫ θ in a..b, ‖deriv (lift (Φ t)) θ‖) ≤ k.ℓ * lam t ∧
    k.Θ ≤ |∫ θ in a..b, curv (lift (Φ t)) θ * ‖deriv (lift (Φ t)) θ‖| ∧
    ∀ θ ∈ Icc a b, ‖lift (Φ t) θ - p t‖ ≤ k.ρtip * lam t
  /-- (v) far field: at distance `r ≥ R λ` from `p`, `|κ| ≤ C_far/r + K_far` (Theorem 9(c), (d), inputs (S4), (S5)). -/
  far : ∀ t ∈ frameDom t₁ Tmax, ∀ θ : ℝ, k.R * lam t ≤ ‖lift (Φ t) θ - p t‖ →
    |curv (lift (Φ t)) θ| ≤ k.Cfar / ‖lift (Φ t) θ - p t‖ + k.Kfar

/-- **The hypotheses of the endgame**: `TrappedCore` and the frame law in integrated form,
(i) `(1−4ā)(t−s) ≤ λ(s)⁴ − λ(t)⁴ ≤ (1+4ā)(t−s)` and (iv) `‖p(t) − p(s)‖ ≤ C_p (λ(s) − λ(t))`. -/
structure Trapped (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) : Prop extends TrappedCore Tmax Φ t₁ lam p k where
  lam_pos : ∀ t ∈ frameDom t₁ Tmax, 0 < lam t
  scale : ∀ s ∈ frameDom t₁ Tmax, ∀ t ∈ frameDom t₁ Tmax, s ≤ t →
    (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s)
  centre : ∀ s ∈ frameDom t₁ Tmax, ∀ t ∈ frameDom t₁ Tmax, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t)

/-- **The conclusions of the endgame.** -/
structure EndgameConclusion (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) (T : ℝ) (pstar : ℂ) : Prop where
  /-- the maximal time is finite. -/
  T_eq : Tmax = ENNReal.ofReal T
  t₁_lt_T : t₁ < T
  /-- Main Theorem (i). -/
  T_le : T - t₁ ≤ lam t₁ ^ 4 / (1 - 4 * k.abar)
  /-- self-similar scale, Main Theorem (iii). -/
  scale_bounds : ∀ t ∈ Ico t₁ T, lam t ^ 4 / (1 + 4 * k.abar) ≤ T - t ∧ T - t ≤ lam t ^ 4 / (1 - 4 * k.abar)
  lam_tendsto : Tendsto lam (𝓝[<] T) (𝓝 0)
  /-- `T` is the maximal time: no flow from `Φ 0` lives on `[0, T']` with `T' ≥ T`. -/
  not_extendable : ∀ (T' : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T' → IsFlow E1 Jc T' Ψ → Ψ 0 = Φ 0 → T' < T
  /-- the limit point is on the axis. -/
  pstar_axis : pstar.im = 0
  centre_bound : ∀ t ∈ Ico t₁ T, ‖p t - pstar‖ ≤ k.Cp * lam t
  centre_tendsto : Tendsto p (𝓝[<] T) (𝓝 pstar)
  /-- rate, Theorem 9(b): a point within `(ρtip + C_p) λ` of `p⋆` with `|κ| ≥ c (T − t)^{−1/4}`. -/
  rate : ∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t ∧
    k.Θ / (k.ℓ * (1 + 4 * k.abar) ^ (1 / 4 : ℝ)) * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (lift (Φ t)) θ|
  /-- Theorem 9(b): `∫ κ² ds ≥ Θ²/(ℓ λ)` on an arc within `(ρtip + C_p) λ` of `p⋆`. -/
  tip_energy : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧
    (∀ θ ∈ Icc a b, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t) ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤ ∫ θ in a..b, curv (lift (Φ t)) θ ^ 2 * ‖deriv (lift (Φ t)) θ‖
  /-- Theorem 9(d), first half: the curvature is bounded off every disc about `p⋆`. -/
  bdd_off : ∀ r₀ > 0, ∃ C : ℝ, ∀ t ∈ Ico t₁ T, ∀ θ : ℝ, r₀ ≤ ‖lift (Φ t) θ - pstar‖ →
    |curv (lift (Φ t)) θ| ≤ C
  /-- Theorem 9(d), second half: the curvature is unbounded in every disc about `p⋆` as `t ↑ T`. -/
  unbdd_near : ∀ r₀ > 0, ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, ∃ θ : ℝ,
    ‖lift (Φ t) θ - pstar‖ < r₀ ∧ K < |curv (lift (Φ t)) θ|

/-! ### The main theorem -/

/-- **Endgame (M1).** A maximal curve diffusion flow that is trapped in the self-similar frame on `[t₁, Tmax)`
blows up at time `T = Tmax < ∞`, at the rate `(T − t)^{−1/4}`, and only at the limit `p⋆` of the centre. -/
theorem endgame {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ} {k : EndgameConsts}
    (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Φ t₁ lam p k T pstar := by
  obtain ⟨T, hTeq, ht₁T, hTle, hD⟩ := frameDom_eq_Ico h.t₁_lt h.abar_lt h.lam_pos h.scale
  have hmem : ∀ {t : ℝ}, t ∈ Ico t₁ T → t ∈ frameDom t₁ Tmax := fun ht => by rw [hD]; exact ht
  have hT0 : 0 < T := h.t₁_pos.trans ht₁T
  have hpos : ∀ t ∈ Ico t₁ T, 0 < lam t := fun t ht => h.lam_pos t (hmem ht)
  have hsc : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t →
      (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧
        lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s) :=
    fun s hs t ht hst => h.scale s (hmem hs) t (hmem ht) hst
  have hcen : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t) :=
    fun s hs t ht hst => h.centre s (hmem hs) t (hmem ht) hst
  have hofReal : ∀ {s : ℝ}, s < T → ENNReal.ofReal s < Tmax := fun hs => by
    rw [hTeq]; exact (ENNReal.ofReal_lt_ofReal_iff hT0).2 hs
  -- each time slice on `[t₁, T)` is a smooth regular closed curve
  have hslice : ∀ t ∈ Ico t₁ T, ContDiff ℝ ∞ (lift (Φ t)) ∧ ∀ θ, deriv (lift (Φ t)) θ ≠ 0 := by
    intro t ht
    have hflow := hΦ.flow ((t + T) / 2) (by linarith [h.t₁_pos, ht.1, ht.2]) (hofReal (by linarith [ht.2]))
    have hcdf := IsFlow.lift_isCDF hflow
    have htI : t ∈ Ioo (0 : ℝ) ((t + T) / 2) := ⟨by linarith [h.t₁_pos, ht.1], by linarith [ht.2]⟩
    exact ⟨hcdf.slice_contDiff htI, hcdf.reg t htI⟩
  -- the blow-up criterion on `[t₁, T)`
  have hunb : ∀ K, ∃ t ∈ Ico t₁ T, K < bendingEnergy (lift (Φ t)) := by
    intro K
    obtain ⟨-, -, -, hcrit⟩ := cdf_maximal_shift hΦ.flow hΦ.maximal h.t₁_pos.le h.t₁_lt
    have e : Tmax - ENNReal.ofReal t₁ = ENNReal.ofReal (T - t₁) := by
      rw [hTeq, ENNReal.ofReal_sub _ h.t₁_pos.le]
    have hne : Tmax - ENNReal.ofReal t₁ ≠ ⊤ := by rw [e]; exact ENNReal.ofReal_ne_top
    obtain ⟨s, hs, hK⟩ := hcrit hne K
    rw [e, ENNReal.toReal_ofReal (by linarith)] at hs
    exact ⟨t₁ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hK⟩
  have hE : ∀ δ > 0, ∃ K, ∀ t ∈ Ico t₁ T, δ ≤ lam t → bendingEnergy (lift (Φ t)) ≤ K := by
    intro δ hδ
    obtain ⟨K, hK⟩ := h.energy δ hδ
    exact ⟨K, fun t ht => hK t (hmem ht)⟩
  -- the scale
  have hup : ∀ t ∈ Ico t₁ T, lam t ^ 4 ≤ (1 + 4 * k.abar) * (T - t) := fun t ht =>
    scale_upper_of_unbounded hpos h.abar_nonneg h.abar_lt hsc hE hunb ht
  have hlow : ∀ t ∈ Ico t₁ T, (1 - 4 * k.abar) * (T - t) ≤ lam t ^ 4 := fun t ht =>
    scale_lower hpos h.abar_lt hsc ht
  have hsmall : ∀ ε > 0, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, lam t ≤ ε := fun ε hε =>
    lam_small hpos h.abar_nonneg hup ht₁T hε
  -- the centre
  obtain ⟨pstar, hptend, hpbound⟩ := exists_centre_limit hpos h.abar_lt hsc hsmall hcen
  have haxis : pstar.im = 0 := by
    have h1 : Tendsto (fun t => (p t).im) (𝓝[<] T) (𝓝 pstar.im) :=
      (Complex.continuous_im.tendsto _).comp hptend
    have h2 : Tendsto (fun t => (p t).im) (𝓝[<] T) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT ht₁T] with t ht
      exact (h.axis t (hmem ht)).symm
    exact tendsto_nhds_unique h1 h2
  -- the tip arc, read from `p⋆`
  have htip : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧
      (∫ θ in a..b, ‖deriv (lift (Φ t)) θ‖) ≤ k.ℓ * lam t ∧
      k.Θ ≤ |∫ θ in a..b, curv (lift (Φ t)) θ * ‖deriv (lift (Φ t)) θ‖| ∧
      ∀ θ ∈ Icc a b, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t := by
    intro t ht
    obtain ⟨a, b, hab, hlen, hturn, hloc⟩ := h.tip t (hmem ht)
    refine ⟨a, b, hab, hlen, hturn, fun θ hθ => ?_⟩
    calc ‖lift (Φ t) θ - pstar‖ ≤ ‖lift (Φ t) θ - p t‖ + ‖p t - pstar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ k.ρtip * lam t + k.Cp * lam t := add_le_add (hloc θ hθ) (hpbound t ht)
      _ = (k.ρtip + k.Cp) * lam t := by ring
  -- curvature at early times (`λ` bounded below): from the energy bound and T5
  have hearly : ∀ b, t₁ < b → b < T → ∃ C, ∀ t ∈ Ico t₁ b, ∀ θ, |curv (lift (Φ t)) θ| ≤ C := by
    intro b hb hbT
    have hflows : ∀ T' ∈ Ioo 0 b, IsFlow E1 Jc T' Φ := fun T' hT' =>
      hΦ.flow T' hT'.1 (hofReal (hT'.2.trans hbT))
    have hcdf := isCDF_of_forall_isFlow hflows
    have hbD : b ∈ Ico t₁ T := ⟨hb.le, hbT⟩
    obtain ⟨K, hK⟩ := hE (lam b) (hpos b hbD)
    obtain ⟨C, hC⟩ := hcdf.curv_sq_le (t₀ := t₁) (K := K) ⟨h.t₁_pos, hb⟩ fun t ht =>
      hK t ⟨ht.1, ht.2.trans hbT⟩ (lam_antitone hpos h.abar_lt hsc ⟨ht.1, ht.2.trans hbT⟩ hbD ht.2.le)
    exact ⟨√C, fun t ht θ => Real.abs_le_sqrt (hC t ht θ)⟩
  refine ⟨T, pstar, ?_⟩
  exact
  { T_eq := hTeq
    t₁_lt_T := ht₁T
    T_le := hTle
    scale_bounds := fun t ht => by
      have h1 := hup t ht
      have h2 := hlow t ht
      have hd1 : 0 < 1 + 4 * k.abar := by linarith [h.abar_nonneg]
      have hd2 : 0 < 1 - 4 * k.abar := by linarith [h.abar_lt]
      constructor
      · rw [div_le_iff₀ hd1]; linarith
      · rw [le_div_iff₀ hd2]; linarith
    lam_tendsto := lam_tendsto hpos hsmall
    not_extendable := fun T' Ψ hT' hΨ hΨ0 => by
      have := (hΦ.maximal T' Ψ hT' hΨ hΨ0).1
      rw [hTeq] at this
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    pstar_axis := haxis
    centre_bound := hpbound
    centre_tendsto := hptend
    rate := fun t ht => by
      obtain ⟨a, b, hab, hlen, hturn, hloc⟩ := htip t ht
      obtain ⟨hcd, hreg⟩ := hslice t ht
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht)
      obtain ⟨θ, hθ, hκ⟩ := exists_abs_curv_ge_of_turning hcd hreg hab hL hlen hturn
      refine ⟨θ, hloc θ hθ, ?_⟩
      have hs : 0 < T - t := by linarith [ht.2]
      have hA : 0 < (1 + 4 * k.abar) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by linarith [h.abar_nonneg]) _
      have hle := le_mul_rpow_quarter (hpos t ht).le (by linarith [h.abar_nonneg]) hs.le (hup t ht)
      exact (rate_of_le h.Θ_pos.le h.ℓ_pos (hpos t ht) hA hs hle).trans hκ
    tip_energy := fun t ht => by
      obtain ⟨a, b, hab, hlen, hturn, hloc⟩ := htip t ht
      obtain ⟨hcd, hreg⟩ := hslice t ht
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos (hpos t ht)
      exact ⟨a, b, hab, hloc,
        integral_curv_sq_ge_of_turning hcd hreg hab hL h.Θ_pos.le hlen hturn⟩
    bdd_off := fun r₀ hr₀ => by
      set M := max k.Cp 0 + max k.R 0 + 1 with hM
      have hM0 : 0 < M := by
        have := le_max_right k.Cp 0; have := le_max_right k.R 0; linarith
      set ε := r₀ / (2 * M) with hε_def
      have hε : 0 < ε := by rw [hε_def]; exact div_pos hr₀ (by linarith)
      have hMε : M * ε = r₀ / 2 := by
        rw [hε_def]
        field_simp [hM0.ne']
        try ring
      obtain ⟨t₀, ht₀, hsm⟩ := hsmall ε hε
      obtain ⟨C₁, hC₁⟩ := hearly ((t₀ + T) / 2) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])
      refine ⟨max C₁ (2 * max k.Cfar 0 / r₀ + k.Kfar), fun t ht θ hθ => ?_⟩
      by_cases htt : t < (t₀ + T) / 2
      · exact (hC₁ t ⟨ht.1, htt⟩ θ).trans (le_max_left _ _)
      push_neg at htt
      have ht' : t ∈ Ico t₀ T := ⟨by linarith [ht₀.2], ht.2⟩
      have hl := hsm t ht'
      have hlp := hpos t ht
      have hpc : ‖p t - pstar‖ ≤ r₀ / 2 := by
        calc ‖p t - pstar‖ ≤ k.Cp * lam t := hpbound t ht
          _ ≤ max k.Cp 0 * lam t := mul_le_mul_of_nonneg_right (le_max_left _ _) hlp.le
          _ ≤ max k.Cp 0 * ε := mul_le_mul_of_nonneg_left hl (le_max_right _ _)
          _ ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith [le_max_right k.R 0]) hε.le
          _ = r₀ / 2 := hMε
      have hd : r₀ / 2 ≤ ‖lift (Φ t) θ - p t‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (lift (Φ t) θ) (p t) pstar
        linarith
      have hR : k.R * lam t ≤ ‖lift (Φ t) θ - p t‖ := by
        calc k.R * lam t ≤ max k.R 0 * lam t := mul_le_mul_of_nonneg_right (le_max_left _ _) hlp.le
          _ ≤ max k.R 0 * ε := mul_le_mul_of_nonneg_left hl (le_max_right _ _)
          _ ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith [le_max_right k.Cp 0]) hε.le
          _ = r₀ / 2 := hMε
          _ ≤ _ := hd
      have hfar := h.far t (hmem ht) θ hR
      have hdpos : 0 < ‖lift (Φ t) θ - p t‖ := by linarith
      have h1 : k.Cfar / ‖lift (Φ t) θ - p t‖ ≤ 2 * max k.Cfar 0 / r₀ := by
        calc k.Cfar / ‖lift (Φ t) θ - p t‖ ≤ max k.Cfar 0 / ‖lift (Φ t) θ - p t‖ :=
              div_le_div_of_nonneg_right (le_max_left _ _) hdpos.le
          _ ≤ max k.Cfar 0 / (r₀ / 2) :=
              div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) hd
          _ = 2 * max k.Cfar 0 / r₀ := by rw [div_div_eq_mul_div]; ring
      have h2 : k.Cfar / ‖lift (Φ t) θ - p t‖ + k.Kfar ≤ 2 * max k.Cfar 0 / r₀ + k.Kfar := by linarith
      exact hfar.trans (h2.trans (le_max_right _ _))
    unbdd_near := fun r₀ hr₀ K => by
      set N := |k.ρtip| + |k.Cp| + 1 with hN
      have hN0 : 0 < N := by rw [hN]; positivity
      have hΘℓ : 0 < k.Θ / (k.ℓ * (|K| + 1)) := div_pos h.Θ_pos (mul_pos h.ℓ_pos (by positivity))
      set ε := min (r₀ / (2 * N)) (k.Θ / (k.ℓ * (|K| + 1))) with hε_def
      have hε : 0 < ε := lt_min (div_pos hr₀ (by linarith)) hΘℓ
      obtain ⟨t₀, ht₀, hsm⟩ := hsmall ε hε
      refine ⟨t₀, ht₀, fun t ht => ?_⟩
      have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
      obtain ⟨a, b, hab, hlen, hturn, hloc⟩ := htip t ht'
      obtain ⟨hcd, hreg⟩ := hslice t ht'
      have hlp := hpos t ht'
      have hL : 0 < k.ℓ * lam t := mul_pos h.ℓ_pos hlp
      obtain ⟨θ, hθ, hκ⟩ := exists_abs_curv_ge_of_turning hcd hreg hab hL hlen hturn
      have hl := hsm t ht
      refine ⟨θ, ?_, ?_⟩
      · have hNl : (k.ρtip + k.Cp) * lam t ≤ N * lam t :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self k.ρtip, le_abs_self k.Cp]) hlp.le
        calc ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t := hloc θ hθ
          _ ≤ N * lam t := hNl
          _ ≤ N * (r₀ / (2 * N)) := mul_le_mul_of_nonneg_left (hl.trans (min_le_left _ _)) hN0.le
          _ = r₀ / 2 := by
            field_simp [hN0.ne']
            try ring
          _ < r₀ := by linarith
      · have hl2 : lam t ≤ k.Θ / (k.ℓ * (|K| + 1)) := hl.trans (min_le_right _ _)
        have hK1 : |K| + 1 ≤ k.Θ / (k.ℓ * lam t) := by
          rw [le_div_iff₀ hL]
          rw [le_div_iff₀ (mul_pos h.ℓ_pos (by positivity))] at hl2
          nlinarith
        exact lt_of_lt_of_le (by linarith [le_abs_self K]) (hK1.trans hκ) }

/-! ### Corollaries -/

/-- **From an immersed initial curve.** The maximal flow exists (T1); if it is trapped on `[t₁, Tmax)`, it blows up
as in `endgame`. -/
theorem endgame_of_immersion {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → Circle → ℂ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ ∧
      ∀ (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (k : EndgameConsts), Trapped Tmax Φ t₁ lam p k →
        ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Φ t₁ lam p k T pstar := by
  obtain ⟨Tmax, hpos, Φ, h0, hmax⟩ := cdf_exists_maximalCDF hF₀
  exact ⟨Tmax, hpos, Φ, h0, hmax, fun _ _ _ _ h => endgame hmax h⟩

/-- **The frame law in the paper's (derivative) form** gives `Trapped`, with `C_p = C_b/(¼ − ā)`. -/
theorem TrappedCore.trapped_of_frameLaw {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ}
    {p : ℝ → ℂ} {k : EndgameConsts} {Cb : ℝ} (hc : TrappedCore Tmax Φ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tmax) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    Trapped Tmax Φ t₁ lam p k where
  toTrappedCore := hc
  lam_pos := hF.pos
  scale := hF.scale (frameDom_ordConnected t₁ Tmax)
  centre := by rw [hk]; exact hF.centre (frameDom_ordConnected t₁ Tmax) hc.abar_lt

/-- `endgame` with the frame law in derivative form. -/
theorem endgame_of_frameLaw {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} {Cb : ℝ} (hΦ : IsMaximalCDF Tmax Φ) (hc : TrappedCore Tmax Φ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tmax) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Φ t₁ lam p k T pstar :=
  endgame hΦ (hc.trapped_of_frameLaw hF hk)

/-- **The paper's numbers.** With `Θ = 6.782`, `ℓ = 20.53` (Theorem 9(b)), `ā ≤ 2.15·10⁻⁷` and `λ₁ ≤ 6.75·10⁻⁵`
(Main Theorem (i)): `T − t₁ ≤ 2.1·10⁻¹⁷` and `|κ| ≥ 0.33 (T − t)^{−1/4}` at a point within `(ρtip + C_p) λ` of `p⋆`. -/
theorem endgame_hairclip {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Φ t₁ lam p k)
    (hΘ : k.Θ = 6.782) (hℓ : k.ℓ = 20.53) (ha : k.abar ≤ 2.15e-7) (hl : lam t₁ ≤ 6.75e-5) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Φ t₁ lam p k T pstar ∧ T - t₁ ≤ 2.1e-17 ∧
      ∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (lift (Φ t)) θ| := by
  obtain ⟨T, pstar, hC⟩ := endgame hΦ h
  have hl0 : 0 ≤ lam t₁ := (h.lam_pos t₁ ⟨le_rfl, h.t₁_lt⟩).le
  refine ⟨T, pstar, hC, hC.T_le.trans (hairclip_time_const h.abar_nonneg ha hl0 hl), fun t ht => ?_⟩
  obtain ⟨θ, hloc, hκ⟩ := hC.rate t ht
  refine ⟨θ, hloc, le_trans ?_ hκ⟩
  have hc := hairclip_rate_const h.abar_nonneg ha
  rw [← hΘ, ← hℓ] at hc
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith [ht.2]) _)

/-! ## Axiom audit -/

/-- info: 'CWFlow.Curve.endgame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame
/-- info: 'CWFlow.Curve.endgame_of_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_immersion
/-- info: 'CWFlow.Curve.endgame_of_frameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_frameLaw
/-- info: 'CWFlow.Curve.endgame_hairclip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_hairclip
/-- info: 'CWFlow.Curve.FrameLaw.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrameLaw.scale
/-- info: 'CWFlow.Curve.FrameLaw.centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrameLaw.centre
/-- info: 'CWFlow.Curve.exists_abs_curv_ge_of_turning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_abs_curv_ge_of_turning
/-- info: 'CWFlow.Curve.integral_curv_sq_ge_of_turning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_curv_sq_ge_of_turning

end CWFlow.Curve
