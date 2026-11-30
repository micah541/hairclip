# M1 "endgame": Lean statements, version 2 (= `snap_2/`)

Date: 2026-11-24. This document is generated from `snap_2/*.lean` (declarations copied verbatim, proofs omitted),
so it matches the compiled code exactly. Version 1 (written before implementation, superseded) is `M1_STATEMENT_v1.md`.
Changes v1 → v2 and their reasons: `M1_REPORT_v2.md`. Context: section variables of `EndgameTurn.lean` are
`{c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0)` (included in its three theorems); those of the
`Scale` section of `EndgameScale.lean` are `{t₁ T abar : ℝ} {lam : ℝ → ℝ} (hpos : ∀ t ∈ Ico t₁ T, 0 < lam t)
(ha0 : 0 ≤ abar) (ha : 4 * abar < 1) (hsc : …integrated frame law on Ico t₁ T…)`; `scale_upper_of_small` uses
`hpos ha0 ha hsc`. Namespace `CWFlow.Curve`; `π` = `Real.pi`.

Axioms: `#guard_msgs` checks in `Endgame.lean` (12) assert `[propext, Classical.choice, Quot.sound]` for `endgame`,
`endgame_of_immersion`, `endgame_of_frameLaw`, `endgame_hairclip`, `FrameLaw.scale`, `FrameLaw.centre`,
`exists_abs_curv_ge_of_turning`, `integral_curv_sq_ge_of_turning`, `integral_le_bendingEnergy`, `curv_bdd_of_isFlow`,
`scale_upper_of_small`, `TrappedCore.trapped_of_frameLaw`.

## `frameDom` (EndgameScale.lean)

```lean
/-- The frame interval `[t₁, Tmax)`: the times at which the frame and the step-3 bounds are asserted. -/
def frameDom (t₁ : ℝ) (Tmax : ℝ≥0∞) : Set ℝ := {t | t₁ ≤ t ∧ ENNReal.ofReal t < Tmax}
```

## `FrameLaw` (EndgameScale.lean)

```lean
/-- **Frame law, derivative form** (physical time `t`): `λ' = −(¼ − a) λ⁻³` with `|a| ≤ ā`, and `‖p'‖ ≤ C_b λ⁻³`,
one-sided at the left end of `D`. This is the paper's `λ_τ = −(¼ − a) λ`, `|p_τ| ≤ C b̄ λ` (`dτ = λ⁻⁴ dt`;
`continuation_v44.tex` §5.1, gap item 6; `author_items.tex` (S1)), with `C_b = C b̄`. -/
structure FrameLaw (D : Set ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (abar Cb : ℝ) : Prop where
  pos : ∀ t ∈ D, 0 < lam t
  rate : ∃ a : ℝ → ℝ, ∀ t ∈ D, |a t| ≤ abar ∧ HasDerivWithinAt lam (-(1 / 4 - a t) / lam t ^ 3) D t
  drift : ∃ p' : ℝ → ℂ, ∀ t ∈ D, HasDerivWithinAt p (p' t) D t ∧ ‖p' t‖ ≤ Cb / lam t ^ 3
```

## `IsMaximalCDF` (Endgame.lean)

```lean
/-- `Φ` is the maximal curve diffusion flow from `Φ 0`, with maximal time `Tmax`: clauses (2), (3) of
`cdf_exists_maximal` (T1). -/
structure IsMaximalCDF (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) : Prop where
  flow : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ
  maximal : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
    ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t
```

## `EndgameConsts` (Endgame.lean)

```lean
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
```

## `TrappedCore` (Endgame.lean)

```lean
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
```

## `Trapped` (Endgame.lean)

```lean
/-- **The hypotheses of the endgame**: `TrappedCore` and the frame law in integrated form,
(i) `(1−4ā)(t−s) ≤ λ(s)⁴ − λ(t)⁴ ≤ (1+4ā)(t−s)` and (iv) `‖p(t) − p(s)‖ ≤ C_p (λ(s) − λ(t))`. -/
structure Trapped (Tmax Tf : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConsts) : Prop extends TrappedCore Tmax Tf Φ t₁ lam p k where
  lam_pos : ∀ t ∈ frameDom t₁ Tf, 0 < lam t
  scale : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t →
    (1 - 4 * k.abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * k.abar) * (t - s)
  centre : ∀ s ∈ frameDom t₁ Tf, ∀ t ∈ frameDom t₁ Tf, s ≤ t → ‖p t - p s‖ ≤ k.Cp * (lam s - lam t)
```

## `EndgameConclusion` (Endgame.lean)

```lean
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
```

## `cdf_exists_maximalCDF` (Endgame.lean)

```lean
/-- T1 in the form `IsMaximalCDF`. -/
theorem cdf_exists_maximalCDF {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → Circle → ℂ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ
```

## `curv_bdd_of_isFlow` (Endgame.lean)

```lean
/-- If the flow lives on `[0, T']`, the curvature is bounded on `[t₁, T] × S¹` for `0 < t₁`, `T < T'`
(joint smoothness of the lift on `(0, T') × ℝ`, compactness, `2π`-periodicity). -/
theorem curv_bdd_of_isFlow {T' t₁ T : ℝ} {Φ : ℝ → Circle → ℂ} (hΦ : IsFlow E1 Jc T' Φ) (ht₁ : 0 < t₁)
    (hT : T < T') : ∃ C : ℝ, ∀ t ∈ Icc t₁ T, ∀ θ : ℝ, |curv (lift (Φ t)) θ| ≤ C
```

## `endgame` (Endgame.lean)

```lean
/-- **Endgame (M1).** A maximal curve diffusion flow that is trapped in the self-similar frame on `[t₁, T_f)`,
where the frame ends either at `Tmax` or with `λ` not bounded below, has `T_f = Tmax = T < ∞`, blows up at `T` at
the rate `(T − t)^{−1/4}`, and only at the limit `p⋆` of the centre. -/
theorem endgame {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar
```

## `endgame_of_immersion` (Endgame.lean)

```lean
/-- **From an immersed initial curve.** The maximal flow exists (T1); if it is trapped on a frame interval
`[t₁, T_f)` as in `Trapped`, it blows up as in `endgame`. -/
theorem endgame_of_immersion {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → Circle → ℂ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ ∧
      ∀ (Tf : ℝ≥0∞) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (k : EndgameConsts), Trapped Tmax Tf Φ t₁ lam p k →
        ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar
```

## `TrappedCore.trapped_of_frameLaw` (Endgame.lean)

```lean
/-- **The frame law in the paper's (derivative) form** gives `Trapped`, with `C_p = C_b/(¼ − ā)`. -/
theorem TrappedCore.trapped_of_frameLaw {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ}
    {p : ℝ → ℂ} {k : EndgameConsts} {Cb : ℝ} (hc : TrappedCore Tmax Tf Φ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tf) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    Trapped Tmax Tf Φ t₁ lam p k
```

## `endgame_of_frameLaw` (Endgame.lean)

```lean
/-- `endgame` with the frame law in derivative form. -/
theorem endgame_of_frameLaw {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} {Cb : ℝ} (hΦ : IsMaximalCDF Tmax Φ) (hc : TrappedCore Tmax Tf Φ t₁ lam p k)
    (hF : FrameLaw (frameDom t₁ Tf) lam p k.abar Cb) (hk : k.Cp = Cb / (1 / 4 - k.abar)) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar
```

## `endgame_hairclip` (Endgame.lean)

```lean
/-- **The paper's numbers.** With `Θ = 6.782`, `ℓ = 20.53`, `ρtip = 13.2` (Theorem 9(b)), `ā ≤ 10⁻⁶` (typed bound
of the flux lemma; certified `2.14039·10⁻⁷`) and `λ₁ ≤ 6.75·10⁻⁵` (Main Theorem (i)): `T − t₁ ≤ 2.1·10⁻¹⁷`,
`|κ| ≥ 0.33 (T − t)^{−1/4}` at a point within `(13.2 + C_p) λ` of `p⋆`, and `∫ κ² ds ≥ 2.24/λ` on an arc within
`(13.2 + C_p) λ` of `p⋆`, hence on the whole curve. All conditional on `Trapped` (nothing here shows that the hair
clip flow is trapped). -/
theorem endgame_hairclip {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k)
    (hΘ : k.Θ = 6.782) (hℓ : k.ℓ = 20.53) (hρ : k.ρtip = 13.2) (ha : k.abar ≤ 1e-6)
    (hl : lam t₁ ≤ 6.75e-5) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar ∧ T - t₁ ≤ 2.1e-17 ∧
      (∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖lift (Φ t) θ - pstar‖ ≤ (13.2 + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (lift (Φ t)) θ|) ∧
      ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
        (∀ θ ∈ Icc a b, ‖lift (Φ t) θ - pstar‖ ≤ (13.2 + k.Cp) * lam t) ∧
        2.24 / lam t ≤ ∫ θ in a..b, curv (lift (Φ t)) θ ^ 2 * ‖deriv (lift (Φ t)) θ‖ ∧
        2.24 / lam t ≤ bendingEnergy (lift (Φ t))
```

## `FrameLaw.scale` (EndgameScale.lean)

```lean
/-- **(i) from the derivative form.** -/
theorem FrameLaw.scale (h : FrameLaw D lam p abar Cb) (hD : D.OrdConnected) :
    ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      (1 - 4 * abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * abar) * (t - s)
```

## `FrameLaw.centre` (EndgameScale.lean)

```lean
/-- **(iv) from the derivative form**, with `C_p = C_b/(¼ − ā)`. -/
theorem FrameLaw.centre (h : FrameLaw D lam p abar Cb) (hD : D.OrdConnected) (ha4 : 4 * abar < 1) :
    ∀ s ∈ D, ∀ t ∈ D, s ≤ t → ‖p t - p s‖ ≤ Cb / (1 / 4 - abar) * (lam s - lam t)
```

## `scale_upper_of_small` (EndgameScale.lean)

```lean
/-- `λ(t)⁴ ≤ (1+4ā)(T − t)`, provided `λ` is not bounded below on `[t₁, T)` (the frame lasts for infinite rescaled
time, `τ_mod = ∞`). No blow-up criterion is used. -/
theorem scale_upper_of_small (hsm : ∀ ε > 0, ∃ s ∈ Ico t₁ T, lam s ≤ ε) {t : ℝ} (ht : t ∈ Ico t₁ T) :
    lam t ^ 4 ≤ (1 + 4 * abar) * (T - t)
```

## `hairclip_rate_const` (EndgameScale.lean)

```lean
/-- The rate constant of Theorem 9(b): with `ā ≤ 10⁻⁶` (the typed bound of the flux lemma; certified
`ā ≤ 2.14039·10⁻⁷`), `Θ = 6.782`, `ℓ = 20.53`: `Θ/(ℓ (1+4ā)^{1/4}) ≥ 0.33`. -/
theorem hairclip_rate_const {abar : ℝ} (h0 : 0 ≤ abar) (h1 : abar ≤ 1e-6) :
    (0.33 : ℝ) ≤ 6.782 / (20.53 * (1 + 4 * abar) ^ (1 / 4 : ℝ))
```

## `hairclip_energy_const` (EndgameScale.lean)

```lean
/-- The tip-energy constant of Theorem 9(b): `Θ²/ℓ ≥ 2.24`. -/
theorem hairclip_energy_const : (2.24 : ℝ) ≤ 6.782 ^ 2 / 20.53
```

## `hairclip_time_const` (EndgameScale.lean)

```lean
/-- Main Theorem (i): `λ₁⁴/(1 − 4ā) ≤ 2.1·10⁻¹⁷` for `λ₁ ≤ 6.75·10⁻⁵`, `ā ≤ 10⁻⁶`. -/
theorem hairclip_time_const {abar lam1 : ℝ} (_h0 : 0 ≤ abar) (h1 : abar ≤ 1e-6) (hl0 : 0 ≤ lam1)
    (hl : lam1 ≤ 6.75e-5) : lam1 ^ 4 / (1 - 4 * abar) ≤ 2.1e-17
```

## `exists_abs_curv_ge_of_turning` (EndgameTurn.lean)

```lean
/-- An arc of length `≤ L` turning by at least `Θ` has a point with `|κ| ≥ Θ/L`. -/
theorem exists_abs_curv_ge_of_turning {a b L Θ : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hlen : ∫ θ in a..b, ‖deriv c θ‖ ≤ L) (hturn : Θ ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖|) :
    ∃ θ ∈ Icc a b, Θ / L ≤ |curv c θ|
```

## `integral_curv_sq_ge_of_turning` (EndgameTurn.lean)

```lean
/-- The same arc carries `∫ κ² ds ≥ Θ²/L` (Cauchy–Schwarz). -/
theorem integral_curv_sq_ge_of_turning {a b L Θ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hΘ : 0 ≤ Θ)
    (hlen : ∫ θ in a..b, ‖deriv c θ‖ ≤ L) (hturn : Θ ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖|) :
    Θ ^ 2 / L ≤ ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖
```

## `integral_le_bendingEnergy` (EndgameTurn.lean)

```lean
/-- For a `2π`-periodic curve, an arc of parameter length `b − a ≤ 2π` carries at most the whole bending energy. -/
theorem integral_le_bendingEnergy (hcp : Function.Periodic c (2 * π)) {a b : ℝ} (hab : a ≤ b)
    (hba : b - a ≤ 2 * π) :
    ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖ ≤ bendingEnergy c
```
