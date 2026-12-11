import CWFlow.Hairclip.Zone3V2.ZGlue

/-!
# ZG (part 2): B4 open at `bsCanon`, and the decomposition of `late_open_statement`

* `UFineObl`: U-fine (`Step3.UFine B Bf σ`, Lemma U, OPEN) for `bsCanon` at every `σ ∈ [τ₁, τ_mod)` with `BS(σ)`.
* `b4Open_bsCanon`: under the standard global premises, the hand-off, the far-order hypothesis `HandOffFar ϑ θend`
  and `UFineObl`, the B4 part of `late_open_statement`: `∀ᶠ τ in 𝓝[≥] σ, MemB4 γ B τ`. Proof:
  `b4Open_v2c_of_far Cone.h6GeomFar_v2_holds` with `PathData` (`pathData_bsCanon`), `hϑc` (`hϑc_bsCanon`),
  `StripReg` (`stripReg_bsCanon`), FrameLaw/λ > 0 on `[σ, ρ]` (solution clause), the window `[t₁, t(ρ)] ⊆ I`
  (`tWindow_bsOfMod`), `|α₁| ≤ α₁*`, (H5), `θend = θ₀ ± π` (hand-off), B4 at `σ` (member), `AxisAngles` (`axisAngles_τ₁`).
* `F1OpenObl`, `B3UaOpenObl`: the (F1) and B3U(a) parts of `late_open_statement`, verbatim in its premise form.
* `late_open_bsCanon_of_parts`: `late_open_statement` at `bsCanon` from `F1OpenObl`, `B3UaOpenObl`, `UFineObl`
  (+ `HandOffFar` and the standard premises).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.ZG

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Glue Real

/-- **U-fine obligation (Lemma U, OPEN)** for `bsCanon`: `UFine B Bf σ` at every `σ ∈ [τ₁, τ_mod)` with `BS(σ)`. -/
def UFineObl (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal) (P : ℝ → P4)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) : Prop :=
  ∀ σ : ℝ, τ₁ ≤ σ → (σ : WithTop ℝ) < toWithTop τm →
    Step3.BS S D γ θtip (bsCanon S D γ θtip τ₁ P u θ h ϑ θend) K σ →
    UFine (bsCanon S D γ θtip τ₁ P u θ h ϑ θend) Bf σ

/-- **(F1) open**, the first component of `late_open_statement`, in its premise form (OPEN). -/
def F1OpenObl (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : Prop :=
  ∀ σ ρ : ℝ, B.τ₁ ≤ σ → σ < ρ → (ρ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    (∀ τ ∈ Icc B.τ₁ ρ, MemReg S γ θ₀ B τ) → ∀ᶠ τ in 𝓝[≥] σ, MemF1 B K τ

/-- **B3U(a) open**, the second component of `late_open_statement`, in its premise form (OPEN). -/
def B3UaOpenObl (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : Prop :=
  ∀ σ ρ : ℝ, B.τ₁ ≤ σ → σ < ρ → (ρ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    (∀ τ ∈ Icc B.τ₁ ρ, MemReg S γ θ₀ B τ) → ∀ᶠ τ in 𝓝[≥] σ, MemB3Ua B K τ

/-- **B4 open at `bsCanon`** (the B4 component of `late_open_statement`). Premises: standard global ones (`hN`,
`htip` shrinker numerics; `hγ`, `hsym` flow; `H`, `hP`, `ht` hand-off; `hτm`, `hsol` modulation solution clause),
the far-order hand-off hypothesis `hF : HandOffFar ϑ θend`, and U-fine at `σ` (`hU`, Lemma U, OPEN). -/
theorem b4Open_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (htip : SigmaTipBox S) (D : SlowData6)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hF : HandOffFar ϑ θend)
    {σ ρ : ℝ} (hle : τ₁ ≤ σ) (hσρ : σ < ρ) (hρ : (ρ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hR : ∀ τ ∈ Icc τ₁ ρ, MemReg S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ)
    (hU : UFine (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) Bf σ) :
    ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hI : HandOffId B P₁ u θ h ϑ θend := handOffId_bsCanon hP
  have hσ : (σ : WithTop ℝ) < toWithTop τm := lt_trans (WithTop.coe_lt_coe.2 hσρ) hρ
  have hswρ := hsol_window (D := D) hτm hsol hρ
  have hwin : Icc B.t1 ((B.P ρ).t) ⊆ I :=
    (tWindow_bsOfMod S D I γ θtip τ₁ ρ P _ _ _ _ _ _ (hle.trans_lt hσρ) hswρ).2
  have hPD : PathData S γ θtip B σ := pathData_bsCanon hτm hsol hle hσ hBS
  have hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax) :=
    hϑc_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol σ hle hσ hBS
  have hpath : ∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θtip B τ := fun τ hτ =>
    ⟨A3.lam_pos_win hτm hsol hρ ⟨hle.trans hτ.1, hτ.2⟩,
      frameLaw_bsOfMod_of (hle.trans hτ.1) (hswρ τ ⟨hle.trans hτ.1, hτ.2⟩).2,
      hR τ ⟨hle.trans hτ.1, hτ.2⟩⟩
  have hα : |B.alpha B.τ₁| ≤ alpha1 := by rw [hI.alpha_eq]; exact H.h1_alpha
  have h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend := h5_of_handOff hI H
  have hend : B.θend = θtip + π ∨ B.θend = θtip - π := by rw [hI.2.2.2.2.2.2]; exact H.far_end.1
  have hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend := by
    rw [hI.2.2.2.2.2.1, hI.2.2.2.2.2.2]; exact hF.mem
  have hB4 : MemB4 γ B σ := (hBS σ ⟨hle, le_rfl⟩).2.1.2.2.2.2
  have hax : AxisAngles (B.f B.τ₁) := axisAngles_τ₁ hI H hγ ht
  have hSR : StripReg B σ := stripReg_bsCanon hN hγ hsym htip hτm hsol hle hσ hBS
  exact b4Open_v2c_of_far Cone.h6GeomFar_v2_holds S I γ θtip B σ ρ hσρ hγ hsym hwin hPD hϑc hpath hα h5 hend
    hfar hB4 hax hSR hU

/-- **`late_open_statement` at `bsCanon` from its three parts.** B4 is `b4Open_bsCanon` (premises: standard global
ones, `HandOffFar`, `UFineObl`); (F1) open and B3U(a) open are the named premises `hF1`, `hB3`. -/
theorem late_open_bsCanon_of_parts (S : Shrinker) (hN : Hairclip.Num.TipS S) (htip : SigmaTipBox S)
    (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ)
    (θend : ℝ) (K : BSConsts) {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hF : HandOffFar ϑ θend)
    (hUF : UFineObl S D.toSlowData γ θtip τ₁ τm P u θ h ϑ θend K)
    (hF1 : F1OpenObl S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K (toWithTop τm))
    (hB3 : B3UaOpenObl S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm)) :
    late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) := by
  intro σ ρ hle hσρ hρ hBS hR
  have hσ : (σ : WithTop ℝ) < toWithTop τm := lt_trans (WithTop.coe_lt_coe.2 hσρ) hρ
  have h4 := b4Open_bsCanon S hN htip D I γ θtip τ₁ τm P u θ h ϑ θend K hγ hsym H hP ht hτm hsol hF hle hσρ hρ
    hBS hR (hUF σ hle hσ hBS)
  filter_upwards [hF1 σ ρ hle hσρ hρ hBS hR, hB3 σ ρ hle hσρ hρ hBS hR, h4] with τ a b c
  exact ⟨a, b, c⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.ZG.b4Open_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b4Open_bsCanon

/-- info: 'CWFlow.Hairclip.Zone3V2.ZG.late_open_bsCanon_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_open_bsCanon_of_parts

end CWFlow.Hairclip.Zone3V2.ZG
