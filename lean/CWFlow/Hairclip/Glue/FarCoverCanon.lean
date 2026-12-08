import CWFlow.Hairclip.Glue.FarParam
import CWFlow.Hairclip.Glue.FarChain
import CWFlow.Hairclip.Glue.EndgameCanon

/-!
# Far/energy M8: producer of `Zone3M1Hyp.far_cover` for `bsCanon`

`SCOPE_FAR_ENERGY.md` §4, module M8 (planned name `FarEnergy/FarCoverProd.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §56.

**STATUS: COMPILED 2026-12-08** (`lake build CWFlow.Hairclip.Glue.FarCoverCanon`, LEAN_NUM_THREADS=1; axiom guards
below).

* `zone3_kfar` (generic `B`): a zone-III ray point `ϑ(σ, y)` (`r_χ λ₁ ≤ λ(σ) y`) lies on the B4 arc of a cone or far
  member (`Zone3Cover`), hence `|κ_phys| ≤ Kfar` there (`FarCurvArc.kfar_of_mem`). The proof is that of
  `FarRayEnd.rayEnd_on_memberArc` with a general `y` in place of `Ymax σ`.
* `far_cover_at` (generic `B`, one time `τ`): the three-disjunct `far_cover` statement from the M7 split
  (`FarParam.far_param_split`) and the curvature facts on its pieces: M3 on the ray chart (`y ∈ [43, 60]`: B2′;
  `y ≥ 56`, `λy < r_χ λ₁`: B3U(b); otherwise the `Kfar` bound of zone III), M6 at `y = Ymax`, M5 on the far arm.
* `far_cover_bsCanon` (**the M8 statement**): exactly the `far_cover` antecedent of `endgame_handOff` (= the field
  `Zone3.Zone3M1Hyp.far_cover` for `B = bsCanon …`, `Dm = durOf τ₁ τm`), for any `Cray ≥ 0.52` and any
  `Kfar ≥ 0.0036/λ₁`. Premises: those of `zone3Cover_bsCanon`; the members on `modDom τ₁ (durOf τ₁ τm)`; the
  fixed-number facts of `regOpenGS2_bsCanon` (`NumEIW`, `GS2Cells`, `GS2Sups`, `LbarPeakK K τ₁`) for GS-2 at `τ`.

No new hypothesis, no certificate, no `def … : Prop`.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.FarCoverCanon

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge Step3 U1P

/-! ### 1. Zone III of the ray chart -/

section Generic

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}

/-- **Zone III**: `|κ_phys(ϑ(σ, y))| ≤ Kfar` for `y ∈ [14, Ymax σ]` with `r_χ λ₁ ≤ λ(σ) y`. -/
theorem zone3_kfar {σ : ℝ} (hγ : IsCDF I γ) (hZ : Zone3Cover γ B σ) (hM : Mem S D γ θ₀ B K σ)
    (hl : 0 < B.lam1) (ht : B.t1 ≤ (B.P σ).t) (ht1I : B.t1 ∈ I) (htI : (B.P σ).t ∈ I) {Kfar : ℝ}
    (hK : 0.0036 / B.lam1 ≤ Kfar) {y : ℝ} (hy : y ∈ Icc yG0 (B.Ymax σ))
    (hr : rChi * B.lam1 ≤ B.lam σ * y) :
    |curv (fun θ' => γ ((B.P σ).t, θ')) (B.ϑ (σ, y))| ≤ Kfar := by
  obtain ⟨yc, -, Fm, hfam, hcov⟩ := hZ y hy hr
  have hkf := FarCurvArc.kfar_of_mem hγ hM hl ht htI hK
  have hd := hγ.reg B.t1 ht1I (B.ϑ₁ yc)
  rcases hfam with ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩
  · obtain ⟨C, hC⟩ := FarEndArc.exists_memberCyl (c := fun θ' => γ (B.t1, θ')) (θc := B.ϑ₁ yc)
      (L := coneFam.Lrel * B.lam1) (X := coneFam.X) hd (mul_pos (by norm_num [coneFam]) hl)
      (by norm_num [coneFam])
    obtain ⟨um, up, hJ, hc, hb⟩ := hkf.1 _ hmem C hC
    exact hb _ (hcov C hC um up hJ hc)
  · obtain ⟨C, hC⟩ := FarEndArc.exists_memberCyl (c := fun θ' => γ (B.t1, θ')) (θc := B.ϑ₁ yc)
      (L := farFam.Lrel * B.lam1) (X := farFam.X) hd (mul_pos (by norm_num [farFam]) hl)
      (by norm_num [farFam])
    obtain ⟨um, up, hJ, hc, hb⟩ := hkf.2 _ hmem C hC
    exact hb _ (hcov C hC um up hJ hc)

variable {τ : ℝ}

/-- **`far_cover` at one time `τ`, generic `B`.** Inputs: the M7 premises (members, GS-2, `14 ≤ Ymax τ`,
`θend = θ₀ ± π`), and the three `Kfar` facts — zone III of the ray chart (`zone3_kfar`), the chart end `y = Ymax τ`
(M6, `rayEnd_kfar`) and the far arm (M5, `farArm_kfar_of`). -/
theorem far_cover_at (hN : Hairclip.Num.TipS S) (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀)
    (ht : (B.P τ).t ∈ I) (hM : Mem S D γ θ₀ B K τ)
    (hGS2 : GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410) (hY : yG0 ≤ B.Ymax τ)
    (he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π) {Cray Kfar : ℝ} (hCray : 0.52 ≤ Cray)
    (hZ3 : ∀ y ∈ Icc yG0 (B.Ymax τ), rChi * B.lam1 ≤ B.lam τ * y →
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, y))| ≤ Kfar)
    (hend : |curv (fun θ'' => γ ((B.P τ).t, θ'')) (B.ϑ (τ, B.Ymax τ))| ≤ Kfar)
    (hfar : ∀ x ∈ uIcc (B.ϑ (τ, B.Ymax τ)) B.θend, |curv (fun θ'' => γ ((B.P τ).t, θ'')) x| ≤ Kfar) :
    ∀ θ' : ℝ, 130 ≤ ‖(B.P τ).curve γ θ'‖ →
      (∃ y ∈ Icc yG0 (B.Ymax τ),
        (B.P τ).curve γ θ' = S.rayPt y (B.h (τ, y)) ∧ |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
      (∃ y ∈ Icc yG0 (B.Ymax τ),
        (starRingEnd ℂ) ((B.P τ).curve γ θ') = S.rayPt y (B.h (τ, y)) ∧
          |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) θ'| ≤ Kfar := by
  intro θ' hR
  obtain ⟨φ, hcφ, hκc, hκd, hcase⟩ := FarParam.far_param_split hN hγ hs ht hM hGS2 hY he θ' hR
  have hKd : |curv (fun θ'' => γ ((B.P τ).t, θ'')) φ| ≤ Kfar →
      (∃ y ∈ Icc yG0 (B.Ymax τ),
        (B.P τ).curve γ θ' = S.rayPt y (B.h (τ, y)) ∧ |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
      (∃ y ∈ Icc yG0 (B.Ymax τ),
        (starRingEnd ℂ) ((B.P τ).curve γ θ') = S.rayPt y (B.h (τ, y)) ∧
          |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
      |curv (fun θ'' => γ ((B.P τ).t, θ'')) θ'| ≤ Kfar := fun hk =>
    Or.inr (Or.inr (by rw [hκd]; exact hk))
  rcases hcase with ⟨y, hy, rfl⟩ | hx
  · have hy14 : y ∈ Icc yG0 (B.Ymax τ) := ⟨le_trans (by norm_num [yG0]) hy.1, hy.2⟩
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hray : (B.P τ).curve γ (B.ϑ (τ, y)) = S.rayPt y (B.h (τ, y)) ∧
        |curv ((B.P τ).curve γ) (B.ϑ (τ, y))| ≤ 0.52 / y →
        (∃ y ∈ Icc yG0 (B.Ymax τ),
          (B.P τ).curve γ θ' = S.rayPt y (B.h (τ, y)) ∧ |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
        (∃ y ∈ Icc yG0 (B.Ymax τ),
          (starRingEnd ℂ) ((B.P τ).curve γ θ') = S.rayPt y (B.h (τ, y)) ∧
            |curv ((B.P τ).curve γ) θ'| ≤ Cray / y) ∨
        |curv (fun θ'' => γ ((B.P τ).t, θ'')) θ'| ≤ Kfar := by
      rintro ⟨hpt, hb⟩
      have hb' : |curv ((B.P τ).curve γ) θ'| ≤ Cray / y := by
        rw [hκc]; exact hb.trans (div_le_div_of_nonneg_right hCray hy0.le)
      rcases hcφ with h | h
      · exact Or.inl ⟨y, hy14, h.trans hpt, hb'⟩
      · exact Or.inr (Or.inl ⟨y, hy14, h.trans hpt, hb'⟩)
    rcases hy.2.lt_or_eq with hlt | heq
    · have hyI : y ∈ Ioo yG0 (B.Ymax τ) := ⟨lt_of_lt_of_le (by norm_num [yG0]) hy.1, hlt⟩
      by_cases h60 : y ≤ 60
      · exact hray (FarCurvRay.ray_disjunct_core hγ ht hM hyI ⟨le_trans (by norm_num) hy.1, h60⟩)
      · by_cases hr : B.lam τ * y < rChi * B.lam1
        · exact hray (FarCurvRay.ray_disjunct_zone12 hγ ht hM hyI (by linarith) hr)
        · exact hKd (hZ3 y hy14 (not_lt.1 hr))
    · exact hKd (by rw [heq]; exact hend)
  · exact hKd (hfar φ hx)

end Generic

/-! ### 2. The producer for `bsCanon` -/

section Canon

open U1 M1 EIS E02S

/-- **M8: `Zone3M1Hyp.far_cover` for `bsCanon`** — exactly the `far_cover` antecedent of `endgame_handOff`
(`B = bsCanon …`, `Dm = durOf τ₁ τm`), for every `Cray ≥ 0.52` and `Kfar ≥ 0.0036/λ₁`.
Premises: those of `zone3Cover_bsCanon` (flow, symmetry, `Num.TipS`, `SigmaTipBox`, modulation solution, hand-off);
the fixed-number facts of `regOpenGS2_bsCanon` (`NumEIW`, `GS2Cells`, `GS2Sups`, `LbarPeakK K τ₁`), used for GS-2 at
`τ`; and the bootstrap members on `modDom τ₁ (durOf τ₁ τm)` (as produced by `endgameInputs_handOff`). -/
theorem far_cover_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hNE : NumEIW S eiC) (D : SlowData6)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hKL : LbarPeakK K τ₁) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hMem : ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
      Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    {Cray Kfar : ℝ} (hCray : 0.52 ≤ Cray)
    (hK : 0.0036 / (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤ Kfar) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), ∀ θ' : ℝ,
      130 ≤ ‖((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ'‖ →
      (∃ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ),
        ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ' =
            S.rayPt y ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).h (τ, y)) ∧
          |curv (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ) θ'| ≤ Cray / y) ∨
      (∃ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ),
        (starRingEnd ℂ) (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ') =
            S.rayPt y ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).h (τ, y)) ∧
          |curv (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ) θ'| ≤ Cray / y) ∨
      |curv (fun θ'' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t, θ'')) θ'| ≤
        Kfar := by
  intro σ hσm
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hDm := durOf_pos hτm
  obtain ⟨hσ, hστ⟩ := (mem_modDom_durOf_iff_withTop hτm σ).1 hσm
  have hBS : Step3.BS S D.toSlowData γ θtip B K σ := fun s hs => hMem s (Icc_sub_modDom hDm hσm hs)
  have hGS2 : GSWith S ((B.P σ).curve γ) θtip XS 5.40e-4 0.0410 :=
    regOpenGS2_bsCanon S hNE htip D hGC hGP I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K hKL hτm hsol σ hσ hστ hBS
  have hZ := zone3Cover_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ hστ hBS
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
  have hY : yG0 ≤ B.Ymax σ := by
    have hlσ := hlam σ hσI
    have hle := hlle σ hσI
    show yG0 ≤ 700 * B.lam1 / B.lam σ
    rw [le_div_iff₀ hlσ]; unfold yG0; linarith
  have he : B.θend = θtip + π ∨ B.θend = θtip - π := by rw [hid.2.2.2.2.2.2]; exact H.far_end.1
  have hZ3 : ∀ y ∈ Icc yG0 (B.Ymax σ), rChi * B.lam1 ≤ B.lam σ * y →
      |curv (fun θ'' => γ ((B.P σ).t, θ'')) (B.ϑ (σ, y))| ≤ Kfar := fun y hy hr =>
    zone3_kfar hγ hZ (hBS σ hσI) hl (htm σ hσI).1 ht1I htI hK hy hr
  have hend := (FarRayEnd.rayEnd_kfar_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H
    σ hσ hστ hBS hK).1
  have hfar : ∀ x ∈ uIcc (B.ϑ (σ, B.Ymax σ)) B.θend,
      |curv (fun θ'' => γ ((B.P σ).t, θ'')) x| ≤ Kfar := fun x hx =>
    (FarChain.farArm_kfar_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H
      σ hσ hστ hBS hK x hx).1
  exact far_cover_at hN hγ hsym htI (hBS σ hσI) hGS2 hY he hCray hZ3 hend hfar

end Canon

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarCoverCanon.zone3_kfar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_kfar

/-- info: 'CWFlow.Hairclip.Glue.FarCoverCanon.far_cover_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_cover_at

/-- info: 'CWFlow.Hairclip.Glue.FarCoverCanon.far_cover_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_cover_bsCanon

end CWFlow.Hairclip.Glue.FarCoverCanon
