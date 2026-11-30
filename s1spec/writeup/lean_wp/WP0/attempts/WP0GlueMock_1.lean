import CWFlow.Hairclip.EndgameCore

-- WP-0 MOCK (scratch, to be deleted): light stand-ins for the heavy names used by HairclipGlue/OfFlow.lean.
open Set Function Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CWFlow.Curve
def Jc : ℕ := 0
opaque IsFlow (E : Type) (J : ℕ) (T : ℝ) (Φ : ℝ → Circle → ℂ) : Prop
variable {T : ℝ} {Φ : ℝ → Circle → ℂ}
theorem isCDF_of_forall_isFlow (hΦ : ∀ T' ∈ Ioo 0 T, IsFlow E1 Jc T' Φ) :
    IsCDF (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) := sorry

theorem cdf_maximal_shift {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ}
    (h1 : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ)
    (h2 : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
      ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : ENNReal.ofReal t₁ < Tmax) :
    0 < Tmax - ENNReal.ofReal t₁ ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax - ENNReal.ofReal t₁ →
        IsFlow E1 Jc T (fun t => Φ (t₁ + t))) ∧
      (∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ t₁ →
        ENNReal.ofReal T < Tmax - ENNReal.ofReal t₁ ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ (t₁ + t)) ∧
      (Tmax - ENNReal.ofReal t₁ ≠ ⊤ → ∀ K : ℝ, ∃ t ∈ Ico (0 : ℝ) (Tmax - ENNReal.ofReal t₁).toReal,
        K < bendingEnergy (lift (Φ (t₁ + t)))) := sorry

/-- `Φ` is the maximal curve diffusion flow from `Φ 0`, with maximal time `Tmax`: clauses (2), (3) of
`cdf_exists_maximal` (T1). -/
structure IsMaximalCDF (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) : Prop where
  flow : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ
  maximal : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
    ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t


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

/-- The hypotheses of the endgame that do not involve the frame law: hand-off time, end of the frame, constants,
axis, energy, tip arc, far field. `D = [t₁, T_f)` (the frame interval), `T_f ≤ Tmax`, `c t = lift (Φ t)`. -/
structure TrappedCore (Tmax Tf : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) : Prop where
  /-- the hand-off time is positive (Main Theorem (i): `t₁ ≈ 4.598`). -/
  t₁_pos : 0 < t₁
  /-- the frame (and so the flow) exists at the hand-off time. -/
  t₁_lt : ENNReal.ofReal t₁ < Tf
  /-- the frame lives inside the maximal interval of the flow: `T_f = t₁ + ∫_{τ₁}^{τ_mod} λ⁴ dτ ≤ Tmax`. -/
  Tf_le : Tf ≤ Tmax
  /-- **end of the frame**, (P2′)(c) (`U1_regularity_v44.tex` Prop. (P2′); `bootstrap_v44.tex` Prop. "closure"):
  either the frame reaches the maximal time (`τ_mod < ∞` ⇒ `t(τ) ↑ t₁ + T_max`), or `λ` is not bounded below on
  the frame (`τ_mod = ∞`, `λ_τ = −(¼ − a) λ`). -/
  frame_end : Tf = Tmax ∨ ∀ ε > 0, ∃ t ∈ frameDom t₁ Tf, lam t ≤ ε
  abar_nonneg : 0 ≤ k.abar
  abar_lt : 4 * k.abar < 1
  Θ_pos : 0 < k.Θ
  ℓ_pos : 0 < k.ℓ
  /-- the centre is on the symmetry axis `ℝ ⊂ ℂ`. -/
  axis : ∀ t ∈ frameDom t₁ Tf, (p t).im = 0
  /-- (ii) energy bound depending only on the scale (proof of Prop. "global existence", `continuation_v44.tex`). -/
  energy : ∀ δ > 0, ∃ K : ℝ, ∀ t ∈ frameDom t₁ Tf, δ ≤ lam t → bendingEnergy (lift (Φ t)) ≤ K
  /-- (iii) the tip arc: a parameter interval of length `≤ 2π` (one pass, no wrapping; the arc `|x| ≤ X₀` of the
  embedded-graph tip region is a proper sub-arc of the closed curve), length `≤ ℓ λ`, turning `≥ Θ`, within `ρtip λ`
  of `p` (Theorem 9(b)). -/
  tip : ∀ t ∈ frameDom t₁ Tf, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    (∫ θ in a..b, ‖deriv (lift (Φ t)) θ‖) ≤ k.ℓ * lam t ∧
    k.Θ ≤ |∫ θ in a..b, curv (lift (Φ t)) θ * ‖deriv (lift (Φ t)) θ‖| ∧
    ∀ θ ∈ Icc a b, ‖lift (Φ t) θ - p t‖ ≤ k.ρtip * lam t
  /-- (v) far field: at distance `r ≥ R λ` from `p`, `|κ| ≤ C_far/r + K_far` (Theorem 9(c), (d), inputs (S4), (S5)). -/
  far : ∀ t ∈ frameDom t₁ Tf, ∀ θ : ℝ, k.R * lam t ≤ ‖lift (Φ t) θ - p t‖ →
    |curv (lift (Φ t)) θ| ≤ k.Cfar / ‖lift (Φ t) θ - p t‖ + k.Kfar

/-- **The hypotheses of the endgame**: `TrappedCore` and the frame law in integrated form,
(i) `(1−4ā)(t−s) ≤ λ(s)⁴ − λ(t)⁴ ≤ (1+4ā)(t−s)` and (iv) `‖p(t) − p(s)‖ ≤ C_p (λ(s) − λ(t))`. -/
structure Trapped (Tmax Tf : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) : Prop extends TrappedCore Tmax Tf Φ t₁ lam p k where
  lam_pos : ∀ t ∈ frameDom t₁ Tf, 0 < lam t
  scale : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t →
    (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s)
  centre : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t)

/-- **The conclusions of the endgame.** -/
structure EndgameConclusion (Tmax Tf : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) (T : ℝ) (pstar : ℂ) : Prop where
  /-- the maximal time is finite. -/
  T_eq : Tmax = ENNReal.ofReal T
  /-- the frame reaches the maximal time (`T_∞ = T_max`). -/
  Tf_eq : Tf = Tmax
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
  /-- Theorem 9(b): `∫ κ² ds ≥ Θ²/(ℓ λ)` on an arc (parameter length `≤ 2π`) within `(ρtip + C_p) λ` of `p⋆`,
  and so on the whole curve. -/
  tip_energy : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    (∀ θ ∈ Icc a b, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t) ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤ ∫ θ in a..b, curv (lift (Φ t)) θ ^ 2 * ‖deriv (lift (Φ t)) θ‖ ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤ bendingEnergy (lift (Φ t))
  /-- Theorem 9(b), last sentence: `∫ κ² ds → ∞` as `t ↑ T`. -/
  energy_tendsto : ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, K < bendingEnergy (lift (Φ t))
  /-- Theorem 9(d), first half: the curvature is bounded off every disc about `p⋆`. -/
  bdd_off : ∀ r₀ > 0, ∃ C : ℝ, ∀ t ∈ Ico t₁ T, ∀ θ : ℝ, r₀ ≤ ‖lift (Φ t) θ - pstar‖ →
    |curv (lift (Φ t)) θ| ≤ C
  /-- Theorem 9(d), second half: the curvature is unbounded in every disc about `p⋆` as `t ↑ T`. -/
  unbdd_near : ∀ r₀ > 0, ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, ∃ θ : ℝ,
    ‖lift (Φ t) θ - pstar‖ < r₀ ∧ K < |curv (lift (Φ t)) θ|
theorem endgame {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar := sorry
end CWFlow.Curve
namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve

/-- **The maximal flow is a light maximal CDF.** -/
theorem maxCDF_of_isMaximalCDF {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (h : IsMaximalCDF Tmax Φ) :
    Hairclip.MaxCDF Tmax (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) where
  cdf T hT hle := isCDF_of_forall_isFlow fun T' hT' =>
    h.flow T' hT'.1 (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).2 hT'.2) hle)
  crit t₀ ht₀ hlt htop K := by
    obtain ⟨-, -, -, hcrit⟩ := cdf_maximal_shift h.flow h.maximal ht₀ hlt
    have hne : Tmax - ENNReal.ofReal t₀ ≠ ⊤ := ne_top_of_le_ne_top htop tsub_le_self
    obtain ⟨s, hs, hK⟩ := hcrit hne K
    have e : (Tmax - ENNReal.ofReal t₀).toReal = Tmax.toReal - t₀ := by
      rw [ENNReal.toReal_sub_of_le hlt.le htop, ENNReal.toReal_ofReal ht₀]
    rw [e] at hs
    exact ⟨t₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hK⟩

/-- The constants, field by field. -/
def constsL (k : EndgameConsts) : Hairclip.EndgameConstsL :=
  ⟨k.abar, k.Cp, k.Θ, k.ℓ, k.ρtip, k.R, k.Cfar, k.Kfar⟩

/-- `Trapped` for `Φ` is `TrappedL` for its lift, field by field. -/
theorem trappedL_of_trapped {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (h : Trapped Tmax Tf Φ t₁ lam p k) :
    Hairclip.TrappedL Tmax Tf (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) t₁ lam p (constsL k) where
  t₁_pos := h.t₁_pos
  t₁_lt := h.t₁_lt
  Tf_le := h.Tf_le
  frame_end := h.frame_end
  abar_nonneg := h.abar_nonneg
  abar_lt := h.abar_lt
  Θ_pos := h.Θ_pos
  ℓ_pos := h.ℓ_pos
  axis := h.axis
  energy := h.energy
  tip := h.tip
  far := h.far
  lam_pos := h.lam_pos
  scale := h.scale
  centre := h.centre

/-- **`CWFlow.Curve.endgame`, re-proved through the light core** (statement unchanged). -/
theorem endgame_via_core {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar := by
  obtain ⟨T, pstar, hC⟩ := Hairclip.endgame_core (maxCDF_of_isMaximalCDF hΦ) (trappedL_of_trapped h)
  exact ⟨T, pstar,
  { T_eq := hC.T_eq
    Tf_eq := hC.Tf_eq
    t₁_lt_T := hC.t₁_lt_T
    T_le := hC.T_le
    scale_bounds := hC.scale_bounds
    lam_tendsto := hC.lam_tendsto
    not_extendable := fun T' Ψ hT' hΨ hΨ0 => by
      have := (hΦ.maximal T' Ψ hT' hΨ hΨ0).1
      rw [hC.T_eq] at this
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    pstar_axis := hC.pstar_axis
    centre_bound := hC.centre_bound
    centre_tendsto := hC.centre_tendsto
    rate := hC.rate
    tip_energy := hC.tip_energy
    energy_tendsto := hC.energy_tendsto
    bdd_off := hC.bdd_off
    unbdd_near := hC.unbdd_near }⟩

/-! ### Acceptance (PLAN §1, WP-0): the statement of commit 7dd55a8, unchanged -/

/-- The old statement, written out verbatim (`Endgame.lean:175–177`), proved by the new proof. -/
example : ∀ {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts}, IsMaximalCDF Tmax Φ → Trapped Tmax Tf Φ t₁ lam p k →
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar :=
  @endgame_via_core

/-- The type of the committed theorem itself, proved by the new proof. -/
example : type_of% @CWFlow.Curve.endgame := @endgame_via_core

/-! ## Axiom audit -/

/-- info: 'CWFlow.HairclipGlue.maxCDF_of_isMaximalCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxCDF_of_isMaximalCDF
/-- info: 'CWFlow.HairclipGlue.trappedL_of_trapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trappedL_of_trapped
/-- info: 'CWFlow.HairclipGlue.endgame_via_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_via_core

end CWFlow.HairclipGlue

