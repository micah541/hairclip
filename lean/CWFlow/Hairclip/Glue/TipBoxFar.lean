import CWFlow.Hairclip.Glue.TipRayCompare
import CWFlow.Hairclip.Glue.TipBoxLam
import CWFlow.Hairclip.Glue.InitF2

/-!
# M6 `TipBoxFar` of `SCOPE_TIP_BOX.md`: the `[34.25, 60]` rows of B1(c), `hs1`, and `init_gap` for `bsCanon`

For `B = bsCanon …` at `τ₁` (remainder `w = B.w D τ₁ = wOf D α₁ u`, `bsCanon` splices the hand-off charts at `τ₁`):

* `tipFar_τ₁_bsCanon` (M5 `tipRay_handOff` transported to `bsCanon`): on `x ∈ [34.25, 60]`, `|w′| ≤ 1.1·10⁻³`,
  `|w(x) − w(34.25)| ≤ 0.0284`, `y|w″| ≤ 0.13`;
* `memB1c_τ₁_bsCanon` — **`hB1c`**: `MemB1c S D (bsCanon …) τ₁`: the `[0, 34.25]` rows from M4
  (`b1c_τ₁_bsCanon_partial`), `d1` on `[34.25, 60]` (`1.1·10⁻³ ≤ 0.02`), `w60` (`|w| ≤ 0.02 + 0.0284 ≤ ½`), `alpha`
  (`|α₁| ≤ 1.5·10⁻⁴ ≤ 2.5·10⁻⁴`);
* `hs1_τ₁_bsCanon` — **`hs1`**: `y|w″| ≤ 0.13 ≤ 0.6` on `[34.25, 60]`;
* `initGap_bsCanon` — **`init_gap_statement`** for `bsCanon` (with `K = any BSConsts` satisfying the (K6) numbers):
  `MemB1c` (above), `MemF2` (M7 `memF2_τ₁_bsCanon`), `MemB2` (`memB2_core_far_τ₁` for `s0, f0, f1`, `hs1` above,
  `memB2_energy_τ₁_flow` for the energies), `MemB3Ubc` (`memB3Ubc_τ₁_of_handOff`).

Premises (no trajectory hypothesis beyond the hand-off; no new `…Hyp`): shrinker numerics `Num.TipS`, `ArmRampS`,
`SigmaTipBox`, `ArmCoreS` (NEW, `Glue/TipRayCompare.lean`, OPEN certificate item); Sobolev constants
`EIS.NumEIW S eiC`; modulation numbers `ModM.ModNum S D (BU1 S)`; `d` tables `SA.DProfFacts D`; (K6) numbers
`hK6`; flow `IsCDF`, `SymAbout`; hand-off `HandOffWith`, identification `toFP (P τ₁) = P₁`, `t₁ ∈ I`.
`D : SlowData5` (for `bootstrapHyp_bsCanon`'s `D : SlowData6`, instantiate with `D.toSlowData5`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-- **M5 for `bsCanon` at `τ₁`.** -/
theorem tipFar_τ₁_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (D : SlowData) (hDP : SA.DProfFacts D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I) :
    (∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁) x| ≤ 1.1e-3) ∧
      (∀ x ∈ Icc (34.25 : ℝ) 60, |(bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁ x -
        (bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁ 34.25| ≤ 0.0284) ∧
      (∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁) x| ≤ 0.13) := by
  have hI := handOffId_bsCanon (S := S) (D := D) (γ := γ) (θ₀ := θtip) (u := u) (θ := θ) (h := h)
    (ϑ := ϑ) (θend := θend) hP
  have e2 : (bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁ = wOf D P₁.alpha u := by
    have e1 : (bsCanon S D γ θtip τ₁ P u θ h ϑ θend).alpha τ₁ = P₁.alpha := hI.alpha_eq
    unfold BSData.w
    rw [e1]
    congr 1
    funext x
    exact hI.2.1 x
  rw [e2]
  subst hP
  exact tipRay_handOff S hN hR hC D hDP hγ hsym H ht

/-- **`hB1c`: the full B1(c) member at `τ₁` for `bsCanon`.** -/
theorem memB1c_τ₁_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData5) (hDP : SA.DProfFacts D.toSlowData)
    {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I) :
    MemB1c S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁ := by
  obtain ⟨hV, -, ir, d1, w34, tip, ⟨d2a, hα3⟩⟩ := b1c_τ₁_bsCanon_partial S D hγ hsym H hP ht hNE htip
  obtain ⟨f1, f2, -⟩ := tipFar_τ₁_bsCanon S hN hR hC D.toSlowData hDP hγ hsym H hP ht
  have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (u := u) (θ := θ) (h := h)
    (ϑ := ϑ) (θend := θend) hP
  have hα : |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁| ≤ 2.5e-4 := by
    have e1 : (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁ = P₁.alpha := hI.alpha_eq
    rw [e1]; exact H.h1_alpha'
  unfold MemB1c
  refine ⟨hα, ir, fun x hx => ?_, w34, fun x hx => ?_, tip, ⟨d2a, hα3⟩, hV⟩
  · rcases le_or_gt x 34.25 with hle | hlt
    · exact d1 x ⟨hx.1, hle⟩
    · exact (f1 x ⟨hlt.le, hx.2⟩).trans (by norm_num)
  · have h0 := w34 34.25 ⟨by norm_num, le_rfl⟩
    have h1 := f2 x hx
    have := abs_sub_abs_le_abs_sub ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁ x)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁ 34.25)
    linarith

/-- **`hs1` at `τ₁` for `bsCanon`**: `sup_{x ∈ [34.25, 60]} y|w″(τ₁)| ≤ 0.13 ≤ 0.6`. -/
theorem hs1_τ₁_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (D : SlowData) (hDP : SA.DProfFacts D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).w D τ₁) x| ≤ 0.6 :=
  fun x hx => ((tipFar_τ₁_bsCanon S hN hR hC D hDP hγ hsym H hP ht).2.2 x hx).trans (by norm_num)

/-- **`init_gap` for `bsCanon`** (all seven scalar indices at `τ₁`). -/
theorem initGap_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData5) (hDP : SA.DProfFacts D.toSlowData)
    (hM : ModM.ModNum S D.toSlowData (BU1 S)) {K : BSConsts}
    (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j)
    {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I) :
    init_gap_statement S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K := by
  have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (u := u) (θ := θ) (h := h)
    (ϑ := ϑ) (θend := θend) hP
  obtain ⟨h0, f0, f1⟩ := memB2_core_far_τ₁ (Ds := D.toSlowData) hI H hγ ht hDP
  unfold init_gap_statement
  exact ⟨memB1c_τ₁_bsCanon S hN hR hC hNE htip D hDP hγ hsym H hP ht,
    memF2_τ₁_bsCanon S D hγ hsym hM hNE H hP ht,
    ⟨h0, hs1_τ₁_bsCanon S hN hR hC D.toSlowData hDP hγ hsym H hP ht, f0, f1,
      memB2_energy_τ₁_flow hI H hγ ht hK6⟩,
    memB3Ubc_τ₁_of_handOff hI H hγ ht⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.tipFar_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipFar_τ₁_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.memB1c_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB1c_τ₁_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.hs1_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hs1_τ₁_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.initGap_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initGap_bsCanon

end CWFlow.Hairclip.Glue
