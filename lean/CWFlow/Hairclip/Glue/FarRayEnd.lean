import CWFlow.Hairclip.Glue.FarEndArc

/-!
# Far/energy M6: the end of the ray chart lies on a member arc

`SCOPE_FAR_ENERGY.md` §4, module M6 (planned name `FarEnergy/RayToFar.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §54.

M3 (`FarCurvRay.abs_curv_ray_le_fD`) bounds the curvature on the ray chart only for `y` strictly inside
`(14, Ymax(σ))`. At the end `y = Ymax(σ)` (physical radius `700 λ₁`), the point `ϑ(σ, Ymax σ)` lies on a member arc
of B4, so the bound there is the `Kfar` bound of M2 (`FarCurvArc.kfar_of_mem`).

* `rayEnd_on_memberArc`: from `Zone3Cover γ B σ` (public; it quantifies over the CLOSED range
  `y ∈ [14, Ymax σ]`, so `y = Ymax σ` is included) and the members at `σ`: `ϑ(σ, Ymax σ)` lies on the B4 arc of a
  cone or far member, on which `|κ| ≤ Kfar` at `t(σ)`.
* `rayEnd_kfar`: hence the `Kfar` disjunct of `Zone3M1Hyp.far_cover` at `θ = ϑ(σ, Ymax σ)` and at its mirror
  `2θ₀ − ϑ(σ, Ymax σ)` (the form M8 consumes).
* `rayEnd_kfar_bsCanon`: the same for `B = bsCanon …`, all premises discharged from those of `zone3Cover_bsCanon`.
* `rayEnd_farArc_of`: the far-specific form (centre `ϑ₁(490)`): `ϑ(σ, Ymax σ)` lies on the B4 arc of the FAR member
  with centre `ϑ₁(490)`, which is what the far-arc chain (M5) starts from. Premises = those of
  `zone3Cover_late_of`.

**Scope question "can the far-490 case be pulled out of `zone3Cover_late_of` without re-proving it?" — yes.** The
far case of that proof is a call to the public lemmas `cover_core` (yc = 490, here y₁ = 700), `eta_far`,
`h5_of_handOff`, `frame_bounds`; `rayEnd_farArc_of` repeats those calls (≈ 30 lines, numerics `hbase`, `hnum` as there:
`1.033124·210 < 226`, `(210 + 10⁻⁵)/0.9838 + 0.182·56.606 < 226`). For the curvature bound alone the far case is
not needed at all: `Zone3Cover`'s existential (cone or far) suffices (`rayEnd_on_memberArc`).

No new hypothesis, no certificate.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.FarRayEnd

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge Step3 U1P

section Generic

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {σ : ℝ}

/-- **M6, existential form.** `ϑ(σ, Ymax σ)` lies on the B4 arc of a cone or far member, with `|κ| ≤ Kfar` there.
Premises: `Zone3Cover` at `σ` (`zone3Cover_bsCanon`), the members at `σ`, `0 < λ(σ) ≤ λ₁` and `t₁ ≤ t(σ)`
(modulation path, `frame_bounds`), `t₁, t(σ) ∈ I`. -/
theorem rayEnd_on_memberArc (hγ : IsCDF I γ) (hZ : Zone3Cover γ B σ) (hM : Mem S D γ θ₀ B K σ)
    (hl : 0 < B.lam1) (hlσ : 0 < B.lam σ) (hlle : B.lam σ ≤ B.lam1) (ht : B.t1 ≤ (B.P σ).t)
    (ht1I : B.t1 ∈ I) (htI : (B.P σ).t ∈ I) {Kfar : ℝ} (hK : 0.0036 / B.lam1 ≤ Kfar) :
    ∃ yc ∈ Icc yG0 700, ∃ Fm : OFamily,
      ((Fm = coneFam ∧ B.ϑ₁ yc ∈ coneCentres B.ϑ₁) ∨ (Fm = farFam ∧ B.ϑ₁ yc ∈ farCentres B.ϑ₁ B.θend)) ∧
      ∃ C : Cyl, IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (Fm.Lrel * B.lam1) Fm.X C ∧
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P σ).t um up ∧ B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) ∧
        B.ϑ (σ, B.Ymax σ) ∈ Icc (um (B.P σ).t) (up (B.P σ).t) ∧
        ∀ v ∈ Icc (um (B.P σ).t) (up (B.P σ).t), |curv (fun θ' => γ ((B.P σ).t, θ')) v| ≤ Kfar := by
  have hY : 700 ≤ B.Ymax σ := by
    show 700 ≤ 700 * B.lam1 / B.lam σ
    rw [le_div_iff₀ hlσ]; nlinarith
  have hy : B.Ymax σ ∈ Icc yG0 (B.Ymax σ) := ⟨by unfold yG0; linarith, le_rfl⟩
  have hr : rChi * B.lam1 ≤ B.lam σ * B.Ymax σ := by
    have e : B.lam σ * B.Ymax σ = 700 * B.lam1 := by
      show B.lam σ * (700 * B.lam1 / B.lam σ) = 700 * B.lam1
      field_simp
    rw [e]; unfold rChi; nlinarith
  obtain ⟨yc, hyc, Fm, hfam, hcov⟩ := hZ _ hy hr
  have hkf := FarCurvArc.kfar_of_mem hγ hM hl ht htI hK
  have hd := hγ.reg B.t1 ht1I (B.ϑ₁ yc)
  rcases hfam with ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩
  · obtain ⟨C, hC⟩ := FarEndArc.exists_memberCyl (c := fun θ' => γ (B.t1, θ')) (θc := B.ϑ₁ yc)
      (L := coneFam.Lrel * B.lam1) (X := coneFam.X) hd (mul_pos (by norm_num [coneFam]) hl)
      (by norm_num [coneFam])
    obtain ⟨um, up, hJ, hc, hb⟩ := hkf.1 _ hmem C hC
    exact ⟨yc, hyc, coneFam, Or.inl ⟨rfl, hmem⟩, C, hC, um, up, hJ, hc, hcov C hC um up hJ hc, hb⟩
  · obtain ⟨C, hC⟩ := FarEndArc.exists_memberCyl (c := fun θ' => γ (B.t1, θ')) (θc := B.ϑ₁ yc)
      (L := farFam.Lrel * B.lam1) (X := farFam.X) hd (mul_pos (by norm_num [farFam]) hl)
      (by norm_num [farFam])
    obtain ⟨um, up, hJ, hc, hb⟩ := hkf.2 _ hmem C hC
    exact ⟨yc, hyc, farFam, Or.inr ⟨rfl, hmem⟩, C, hC, um, up, hJ, hc, hcov C hC um up hJ hc, hb⟩

/-- **M6, the bound M8 consumes**: the `Kfar` disjunct of `Zone3M1Hyp.far_cover` at the end of the ray chart
`θ = ϑ(σ, Ymax σ)` and at its mirror `2θ₀ − ϑ(σ, Ymax σ)`, at the time `t(σ)`. -/
theorem rayEnd_kfar (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (hZ : Zone3Cover γ B σ)
    (hM : Mem S D γ θ₀ B K σ) (hl : 0 < B.lam1) (hlσ : 0 < B.lam σ) (hlle : B.lam σ ≤ B.lam1)
    (ht : B.t1 ≤ (B.P σ).t) (ht1I : B.t1 ∈ I) (htI : (B.P σ).t ∈ I) {Kfar : ℝ}
    (hK : 0.0036 / B.lam1 ≤ Kfar) :
    |curv (fun θ' => γ ((B.P σ).t, θ')) (B.ϑ (σ, B.Ymax σ))| ≤ Kfar ∧
      |curv (fun θ' => γ ((B.P σ).t, θ')) (2 * θ₀ - B.ϑ (σ, B.Ymax σ))| ≤ Kfar := by
  obtain ⟨_, _, _, _, _, _, um, up, _, _, hmem, hb⟩ :=
    rayEnd_on_memberArc hγ hZ hM hl hlσ hlle ht ht1I htI hK
  have h1 := hb _ hmem
  refine ⟨h1, ?_⟩
  have hr := (FarSym.abs_curv_reflect hs htI (B.ϑ (σ, B.Ymax σ) - θ₀)).1
  rw [show θ₀ - (B.ϑ (σ, B.Ymax σ) - θ₀) = 2 * θ₀ - B.ϑ (σ, B.Ymax σ) by ring,
    show θ₀ + (B.ϑ (σ, B.Ymax σ) - θ₀) = B.ϑ (σ, B.Ymax σ) by ring] at hr
  rw [hr]; exact h1

/-- **M6, far form** (centre `ϑ₁(490)`): `ϑ(σ, Ymax σ)` lies on the B4 arc of the far member with centre
`ϑ₁(490)` — the start of the far-arc chain (M5). Premises: those of `zone3Cover_late_of`, and `Kfar ≥ 0.0036/λ₁`. -/
theorem rayEnd_farArc_of {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwin : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax)) {Kfar : ℝ}
    (hK : 0.0036 / B.lam1 ≤ Kfar) :
    B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend ∧
    ∀ C : Cyl, IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ 490) (farFam.Lrel * B.lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P σ).t um up ∧ B.ϑ₁ 490 ∈ Icc (um B.t1) (up B.t1) ∧
        LemmaO.HypA C.X (((B.P σ).t - B.t1) / C.L ^ 4) farFam.K farFam.K (graphFn γ C B.t1 um up) ∧
        B.ϑ (σ, B.Ymax σ) ∈ Icc (um (B.P σ).t) (up (B.P σ).t) ∧
        ∀ v ∈ Icc (um (B.P σ).t) (up (B.P σ).t), |curv (fun θ' => γ ((B.P σ).t, θ')) v| ≤ Kfar := by
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hστ, le_rfl⟩
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, -, -, hhor⟩ := frame_bounds hστ hFL hlam hF2
  have hl : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have htt : B.t1 ≤ (B.P σ).t := (htm σ hσI).1
  have h5 := h5_of_handOff hid H
  have hB4 : MemB4 γ B σ := (hBS σ hσI).2.1.2.2.2.2
  have hmem : B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend := by
    show B.ϑ₁ farR0 ∈ uIcc (B.ϑ₁ farR0) B.θend
    exact left_mem_uIcc
  refine ⟨hmem, fun C hC => ?_⟩
  obtain ⟨um, up, hJ, hθ, hA⟩ := hB4.2 _ hmem C hC
  obtain ⟨a, b, hArc, hD⟩ := h5.2 _ hmem C hC
  have heta := eta_far hγ hwin htt hl hhor hC hArc hD hJ hθ hA
  have hcore := cover_core (E := 56.606) (Fm := farFam) (yc := 490) (y₁ := 700) hγ ht hid H hστ hFL hlam
    hBS hϑc ⟨by norm_num [yG0], by norm_num⟩ ⟨by norm_num, le_rfl⟩ hC hJ hθ heta ?_ ?_
  · have e : B.lam1 * 700 / B.lam σ = B.Ymax σ := by
      show B.lam1 * 700 / B.lam σ = 700 * B.lam1 / B.lam σ
      ring
    rw [e] at hcore
    refine ⟨um, up, hJ, hθ, hA, hcore, fun v hv => ?_⟩
    have h1 := FarCurvArc.abs_curv_le_of_arc hγ htt (hwin ⟨htt, le_rfl⟩) hJ hA v hv
    rw [hC.2.2.1] at h1
    exact h1.trans (FarEndArc.farFam_bound hl hK)
  · intro y' hy'
    rw [uIcc_of_le (by norm_num)] at hy'
    have h1 : |y' - 490| ≤ 210 := abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have : (1 + 0.182 * 0.182) * |y' - 490| ≤ (1 + 0.182 * 0.182) * 210 :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    norm_num [farFam] at this ⊢
    linarith
  · norm_num [farFam]

end Generic

/-! ### The canonical bootstrap data -/

section Canon

open U1 M1

/-- **M6 for `bsCanon`** at every `σ ≥ τ₁` of the solution window: the `Kfar` disjunct of `far_cover` at
`ϑ(σ, Ymax σ)` and at its mirror. Premises: those of `zone3Cover_bsCanon` and `Kfar ≥ 0.0036/λ₁`. -/
theorem rayEnd_kfar_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {Kfar : ℝ} (hK : 0.0036 / (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤ Kfar) :
    |curv (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t, θ'))
        ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ
          (σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ))| ≤ Kfar ∧
      |curv (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t, θ'))
        (2 * θtip - (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ
          (σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ))| ≤ Kfar := by
  have hZ := zone3Cover_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ hστ hBS
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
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
  have hl : 0 < B.lam1 := lam1_pos_of_handOff (handOffId_bsCanon hP) H
  exact rayEnd_kfar hγ hsym hZ (hBS σ hσI) hl (hlam σ hσI) (hlle σ hσI) (htm σ hσI).1 ht1I htI hK

end Canon

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarRayEnd.rayEnd_on_memberArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayEnd_on_memberArc

/-- info: 'CWFlow.Hairclip.Glue.FarRayEnd.rayEnd_kfar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayEnd_kfar

/-- info: 'CWFlow.Hairclip.Glue.FarRayEnd.rayEnd_farArc_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayEnd_farArc_of

/-- info: 'CWFlow.Hairclip.Glue.FarRayEnd.rayEnd_kfar_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayEnd_kfar_bsCanon

end CWFlow.Hairclip.Glue.FarRayEnd
