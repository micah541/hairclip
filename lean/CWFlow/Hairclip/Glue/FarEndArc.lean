import CWFlow.Hairclip.Glue.Zone3CoverLate
import CWFlow.Hairclip.Glue.FarCurvArc

/-!
# Far/energy M4: the far end `θend` lies in its own far-family arc

`SCOPE_FAR_ENERGY.md` §4, module M4 (planned name `FarEnergy/EndArc.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §54.

* `exists_memberCyl`: a member cylinder exists at every centre (regular curve, `L, X > 0`).
* `xi_farEnd`: for the member cylinder centred at `θend = θ₀ ± π` at time `t₁`, the axis coordinate of the far-end
  point vanishes at every time `s ∈ I`: `ξ_C(γ(s, θend)) = 0`. (`γ(s, θend)` and `γ(t₁, θend)` are real and the axis
  `e = γ_θ(t₁, θend)/|γ_θ|` is purely imaginary, `FarSym.farEnd_real`.)
* `farEnd_mem_arc` (generic): any graph arc over that cylinder on `[t₁, t] ⊆ I` that contains `θend` at `t₁` contains
  it at every `s ∈ [t₁, t]` (`mem_arc_of_preconnected'` along the time path with `Φ ≡ θend`; `|ξ| = 0 < XL`).
* `farEnd_mem_farArc` (**the M4 statement**, bootstrap form): with the members at `τ`, the window
  `[t₁, t(τ)] ⊆ I` and `θend = θ₀ ± π`: `θend` is a far centre and, for its member cylinder, the B4 arc contains
  `θend` at every time of `[t₁, t(τ)]`, carrying `|κ| ≤ Kfar` (any `Kfar ≥ 0.0036/λ₁`) at `t(τ)`.
* `farEnd_kfar`: hence the `Kfar` disjunct of `Zone3M1Hyp.far_cover` at `θ = θend`.
* `farEnd_mem_farArc_of_handOff`: the same with `θend = θ₀ ± π` taken from the hand-off (`HandOffWith.far_end`).

Premises: flow (`IsCDF`, `U1.SymAbout`), members (`Step3.Mem`), the time window (modulation path), `0 < λ₁`,
`t₁ ≤ t(τ)`. No new hypothesis, no certificate.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.FarEndArc

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge Step3

/-- **A member cylinder exists** at a regular point (`L, X > 0`). -/
theorem exists_memberCyl {c : ℝ → ℂ} {θc L X : ℝ} (hd : deriv c θc ≠ 0) (hL : 0 < L) (hX : 0 < X) :
    ∃ C : Cyl, IsMemberCyl c θc L X C := by
  have hn : ‖deriv c θc‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have he : ‖deriv c θc / (‖deriv c θc‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
  exact ⟨⟨c θc, deriv c θc / (‖deriv c θc‖ : ℂ), L, X, he, hL, hX⟩, rfl, rfl, rfl, rfl⟩

section Flow

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}

/-- **The far-end point stays on the normal line of its member cylinder**: `ξ_C(γ(s, θend)) = 0`. -/
theorem xi_farEnd (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) {t₁ s θend : ℝ} (ht₁ : t₁ ∈ I) (hsI : s ∈ I)
    (he : θend = θ₀ + π ∨ θend = θ₀ - π) {L X : ℝ} {C : Cyl}
    (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θend L X C) : C.xi (γ (s, θend)) = 0 := by
  obtain ⟨hz, hd⟩ := FarSym.farEnd_real hγ hs ht₁ he
  have hz' := (FarSym.farEnd_real hγ hs hsI he).1
  have hre : C.e.re = 0 := by
    rw [hC.2.1, Complex.div_ofReal_re, hd, zero_div]
  have hz0 : C.z0 = γ (t₁, θend) := hC.1
  have him : (γ (s, θend) - C.z0).im = 0 := by
    rw [hz0, Complex.sub_im, hz', hz, sub_zero]
  show ((γ (s, θend) - C.z0) * (starRingEnd ℂ) C.e).re = 0
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
  ring

/-- **Generic M4**: a graph arc over the member cylinder of `θend` that contains `θend` at `t₁` contains it on the
whole time interval. -/
theorem farEnd_mem_arc (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) {t₁ t θend : ℝ}
    (hsub : Icc t₁ t ⊆ I) (he : θend = θ₀ + π ∨ θend = θ₀ - π) {L X : ℝ} {C : Cyl}
    (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θend L X C) {um up : ℝ → ℝ}
    (hJ : GraphArc γ C t₁ t um up) (hθ : θend ∈ Icc (um t₁) (up t₁)) :
    ∀ s ∈ Icc t₁ t, θend ∈ Icc (um s) (up s) := by
  intro s hs'
  have h1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, hs'.1.trans hs'.2⟩
  have hXL : 0 < C.X * C.L := mul_pos C.X_pos C.L_pos
  exact mem_arc_of_preconnected' (T := fun s => s) (Φ := fun _ => θend) hJ isPreconnected_Icc
    continuousOn_id (fun p hp => hp) continuousOn_const
    (fun p hp _ => by
      show |C.xi (γ (p, θend))| < C.X * C.L
      rw [xi_farEnd hγ hs (hsub h1) (hsub hp) he hC, abs_zero]
      exact hXL)
    h1 hs' hθ

end Flow

section Boot

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τ : ℝ}

theorem farFam_bound {lam1 Kfar : ℝ} (hl : 0 < lam1) (hK : 0.0036 / lam1 ≤ Kfar) :
    farFam.K / (farFam.Lrel * lam1) ≤ Kfar := by
  rw [← div_div]
  exact (div_le_div_of_nonneg_right (by norm_num [farFam]) hl.le).trans hK

/-- **M4 (`SCOPE_FAR_ENERGY.md`): `θend` lies in its own far arc at every time of `[t₁, t(τ)]`.** -/
theorem farEnd_mem_farArc (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (hM : Mem S D γ θ₀ B K τ)
    (hwin : Icc B.t1 (B.P τ).t ⊆ I) (he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π) {Kfar : ℝ}
    (hl : 0 < B.lam1) (ht : B.t1 ≤ (B.P τ).t) (hK : 0.0036 / B.lam1 ≤ Kfar) :
    B.θend ∈ farCentres B.ϑ₁ B.θend ∧
    ∀ C : Cyl, IsMemberCyl (fun θ => γ (B.t1, θ)) B.θend (farFam.Lrel * B.lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P τ).t um up ∧
        LemmaO.HypA C.X (((B.P τ).t - B.t1) / C.L ^ 4) farFam.K farFam.K (graphFn γ C B.t1 um up) ∧
        (∀ s ∈ Icc B.t1 (B.P τ).t, B.θend ∈ Icc (um s) (up s)) ∧
        ∀ u ∈ Icc (um (B.P τ).t) (up (B.P τ).t), |curv (fun θ' => γ ((B.P τ).t, θ')) u| ≤ Kfar := by
  have hmem : B.θend ∈ farCentres B.ϑ₁ B.θend := right_mem_uIcc
  refine ⟨hmem, fun C hC => ?_⟩
  obtain ⟨_, ⟨_, _, _, _, hB4⟩, _⟩ := hM
  obtain ⟨um, up, hJ, hc, hA⟩ := hB4.2 _ hmem C hC
  have htI : (B.P τ).t ∈ I := hwin ⟨ht, le_rfl⟩
  refine ⟨um, up, hJ, hA, farEnd_mem_arc hγ hs hwin he hC hJ hc, fun u hu => ?_⟩
  have h1 := FarCurvArc.abs_curv_le_of_arc hγ ht htI hJ hA u hu
  rw [hC.2.2.1] at h1
  exact h1.trans (farFam_bound hl hK)

/-- **The `Kfar` disjunct of `far_cover` at `θ = θend`** (at `t(τ)`). -/
theorem farEnd_kfar (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (hM : Mem S D γ θ₀ B K τ)
    (hwin : Icc B.t1 (B.P τ).t ⊆ I) (he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π) {Kfar : ℝ}
    (hl : 0 < B.lam1) (ht : B.t1 ≤ (B.P τ).t) (hK : 0.0036 / B.lam1 ≤ Kfar) :
    |curv (fun θ' => γ ((B.P τ).t, θ')) B.θend| ≤ Kfar := by
  have ht1 : B.t1 ∈ I := hwin ⟨le_rfl, ht⟩
  obtain ⟨C, hC⟩ := exists_memberCyl (c := fun θ => γ (B.t1, θ)) (θc := B.θend)
    (L := farFam.Lrel * B.lam1) (X := farFam.X)
    (hγ.reg B.t1 ht1 B.θend) (mul_pos (by norm_num [farFam]) hl) (by norm_num [farFam])
  obtain ⟨um, up, -, -, hmem, hb⟩ := (farEnd_mem_farArc hγ hs hM hwin he hl ht hK).2 C hC
  exact hb _ (hmem _ ⟨ht, le_rfl⟩)

/-- **M4 with `θend = θ₀ ± π` from the hand-off** (`HandOffWith.far_end`, identification `HandOffId`). -/
theorem farEnd_mem_farArc_of_handOff {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hM : Mem S D γ θ₀ B K τ)
    (hwin : Icc B.t1 (B.P τ).t ⊆ I) (ht : B.t1 ≤ (B.P τ).t) {Kfar : ℝ} (hK : 0.0036 / B.lam1 ≤ Kfar) :
    B.θend ∈ farCentres B.ϑ₁ B.θend ∧
    (∀ C : Cyl, IsMemberCyl (fun θ => γ (B.t1, θ)) B.θend (farFam.Lrel * B.lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P τ).t um up ∧
        LemmaO.HypA C.X (((B.P τ).t - B.t1) / C.L ^ 4) farFam.K farFam.K (graphFn γ C B.t1 um up) ∧
        (∀ s ∈ Icc B.t1 (B.P τ).t, B.θend ∈ Icc (um s) (up s)) ∧
        ∀ u ∈ Icc (um (B.P τ).t) (up (B.P τ).t), |curv (fun θ' => γ ((B.P τ).t, θ')) u| ≤ Kfar) ∧
    |curv (fun θ' => γ ((B.P τ).t, θ')) B.θend| ≤ Kfar := by
  have he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π := by rw [hid.2.2.2.2.2.2]; exact H.far_end.1
  have hl : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  obtain ⟨h1, h2⟩ := farEnd_mem_farArc hγ hs hM hwin he hl ht hK
  exact ⟨h1, h2, farEnd_kfar hγ hs hM hwin he hl ht hK⟩

end Boot

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.exists_memberCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_memberCyl

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.xi_farEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xi_farEnd

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.farEnd_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farEnd_mem_arc

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.farEnd_mem_farArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farEnd_mem_farArc

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.farEnd_kfar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farEnd_kfar

/-- info: 'CWFlow.Hairclip.Glue.FarEndArc.farEnd_mem_farArc_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farEnd_mem_farArc_of_handOff

end CWFlow.Hairclip.Glue.FarEndArc
