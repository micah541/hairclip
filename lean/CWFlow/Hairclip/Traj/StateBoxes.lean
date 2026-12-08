import CWFlow.Hairclip.Traj.JetInduction
import CWFlow.Hairclip.Traj.PairingsD2a

/-!
# Traj T4: the pointwise boxes at the true state from `MemOthers` + `Jet810`

Inputs of `Traj.pairings_le_totS_d2a` / `Traj.modHyp_of_E02_d2a` that are pointwise boxes on the remainder,
produced at a **regular representative** `wb` (`EIReg`, `C⁴` on `(−1, 61)`) of `w(τ) = B.w D τ` (`wb = w(τ)` on
`[−60, 60]`; for `bsCanon`, `hrep_bsCanon`). Source rows: `B1cBox` (member B1(c), part of `MemScalar`), `Jet810`
(the `[8, 10.25]` jet row, antecedent of `TrajObligationJ`) and `MemB2.s1`.

| box | rows used |
|---|---|
| `EIBox` | `alpha` (B-a), `ir` (B-b), `d1` (B-c; at `x = 60` through `wb` differentiable there), `w34`+`w60` (B-d), `valid` (B-f) |
| `E0Box` | `alpha`, `w34` |
| `E2Box` | `alpha`, `tip` |
| `JetBox16` | `tip`, `Jet810`, `ir` (`jetBox16_of_B1c`) |
| `d2a` (`deriv` form) | `d2a` (`d2a_deriv`) |
| `EBox` | `ebox_of_d2a` (`JetBox16`, `d2a`, `E0Box`) |
| `BeBox`, second half (`\|y w″\| ≤ S^V_1 = 0.6` on `[34.25, 60]`) | `MemB2.s1` |

**Not given by `MemOthers` + `Jet810` (pointwise):** the first half of `BeBox` (`|w′| ≤ S^V_0 = 0.0153` on
`[34.25, 60]`). `B1cBox.d1` gives only `0.02`; `MemB2.s0` bounds `v_A` and `d` in ray variables, and turning it into
`|w′|` needs the level-1 chart identity on the core (scope T3 `BeBox.lean`, not written). Everything else above is
proved here. (Not pointwise boxes, so not in this module: `Constraints`, `ModEq`, `ModBounds`, `E02Tip`/`EIReg`, the
latter two come with `wb` from `hrep_bsCanon`.)

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### `wD1`, `wD2` of `w` are the derivatives of the regular representative -/

section rep

variable {D : SlowData} {Bf : Finset ℝ} {w wb : ℝ → ℝ}

theorem deriv_eq_wD1_rep (hR : EIReg D Bf wb) (hEq : EqOn wb w (Icc (-XS) XS)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 60) : deriv wb x = wD1 w x := by
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← ModM.wD1_congr_XS hEq hxs]
  have hd : DifferentiableAt ℝ wb x :=
    (hR.w4.contDiffAt (isOpen_Ioo.mem_nhds hx')).differentiableAt (by norm_num)
  unfold wD1
  exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by unfold XS; norm_num) x hxs)).symm

theorem iteratedDeriv2_eq_wD2_rep (hR : EIReg D Bf wb) (hEq : EqOn wb w (Icc (-XS) XS)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 60) : iteratedDeriv 2 wb x = wD2 w x := by
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← ModM.wD2_congr_XS hEq hxs]
  have hc : ContDiffAt ℝ 4 wb x := hR.w4.contDiffAt (isOpen_Ioo.mem_nhds hx')
  unfold wD2
  exact (iteratedDerivWithin_eq_iteratedDeriv (n := 2) (uniqueDiffOn_Icc (by unfold XS; norm_num))
    (hc.of_le (by norm_num)) hxs).symm

end rep

/-! ### The boxes -/

/-- The pointwise boxes at the state: `EIBox`, `E0Box`, `E2Box`, `JetBox16`, the `d2a` row (`deriv` form, with
`|α| ≤ 10⁻³`), the `w″` half of `BeBox eiC`, and `EBox`. -/
def StateBoxes (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop :=
  EIBox S α w ∧ E0Box α w ∧ E2Box α w ∧ JetBox16 w ∧
    ((∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3) ∧
    (∀ x ∈ Icc (34.25 : ℝ) xOR1, |yOf x * iteratedDeriv 2 w x| ≤ eiC.S1V) ∧ ModM.EBox S α w

/-- **The boxes from B1(c) + `Jet810` + `MemB2.s1`** at a regular representative `wb` of `w`. -/
theorem stateBoxes_of_B1c {S : Shrinker} {D : SlowData} {Bf : Finset ℝ} {α : ℝ} {w wb : ℝ → ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hb : B1cBox S α w) (hj : Jet810 w) (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 w x| ≤ 0.6)
    (hR : EIReg D Bf wb) (hEq : EqOn wb w (Icc (-XS) XS)) : StateBoxes S α wb := by
  have hv : ∀ x ∈ Icc (0 : ℝ) 60, wb x = w x := fun x hx =>
    hEq ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have hd : ∀ x ∈ Icc (0 : ℝ) 60, deriv wb x = wD1 w x := fun x hx => deriv_eq_wD1_rep hR hEq hx
  -- EIBox
  have hEI : EIBox S α wb :=
    { Ba := hb.alpha
      Bb := fun x hx => by
        have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xIR1 at hx; linarith [hx.2]⟩
        have h' := hb.ir x ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xIR1 at hx; linarith [hx.2]⟩
        rw [hv x hx0, hd x hx0]
        exact h'
      Bc := fun x hx => by
        have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR1 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
        rw [hd x hx0]
        exact hb.d1 x ⟨by unfold xIR1 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
      Bd := ⟨fun x hx => by
          have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR1 at hx; linarith [hx.1], by linarith [hx.2]⟩
          rw [hv x hx0]
          exact hb.w34 x ⟨by unfold xIR1 at hx; linarith [hx.1], by linarith [hx.2]⟩,
        fun x hx => by
          have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
          rw [hv x hx0]
          rcases le_total x 34.25 with h34 | h34
          · exact (hb.w34 x ⟨by linarith [hx.1], h34⟩).trans (by norm_num)
          · exact hb.w60 x ⟨h34, by unfold xOR1 at hx; linarith [hx.2]⟩⟩
      Bf := ModM.validityBox_congr_XS hlo hhi hEq hb.valid }
  -- E0, E2
  have hE0 : E0Box α wb := ModM.e0Box_congr_XS hEq ⟨hb.alpha, hb.w34⟩
  have hE2 : E2Box α wb := ⟨hb.alpha, fun x hx => by
    have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨hx.1, by linarith [hx.2]⟩
    rw [hv x hx0, hd x hx0]
    exact hb.tip x hx⟩
  -- JetBox16, d2a
  have hJ : JetBox16 wb := ModM.jetBox16_congr_XS hEq (jetBox16_of_B1c hb hj)
  have hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |wb x| ≤ 0.01 ∧ |deriv wb x| ≤ 0.01) ∧ |α| ≤ 1e-3 :=
    ⟨fun x hx => by
      have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hv x hx0, hd x hx0]
      exact hb.d2a.1 x hx, hb.d2a.2⟩
  -- BeBox, `w″` half
  have hBe2 : ∀ x ∈ Icc (34.25 : ℝ) xOR1, |yOf x * iteratedDeriv 2 wb x| ≤ eiC.S1V := by
    intro x hx
    have hx60 : x ≤ 60 := by unfold xOR1 at hx; linarith [hx.2]
    have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by linarith [hx.1], hx60⟩
    have hy : 0 ≤ yOf x := by unfold yOf yShift; linarith [hx.1]
    have hS : eiC.S1V = 0.6 := rfl
    rw [hS, abs_mul, abs_of_nonneg hy, iteratedDeriv2_eq_wD2_rep hR hEq hx0]
    exact hs1 x ⟨hx.1, hx60⟩
  exact ⟨hEI, hE0, hE2, hJ, hd2a, hBe2, ebox_of_d2a hlo hhi hE0 hd2a hJ⟩

/-- **The boxes from `MemOthers` + `Jet810`** at a regular representative `wb` of `B.w D τ`. -/
theorem stateBoxes_of_mem {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τ : ℝ} {Bf : Finset ℝ} {wb : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hM : Cells.MemOthers S D γ θ₀ B K τ) (hj : Jet810 (B.w D τ))
    (hR : EIReg D Bf wb) (hEq : EqOn wb (B.w D τ) (Icc (-XS) XS)) :
    StateBoxes S (B.alpha τ) wb :=
  stateBoxes_of_B1c hlo hhi hM.2.1.1 hj hM.2.1.2.2.1.s1 hR hEq

/-! ### `bsCanon`: the representative and the boxes together -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`bsCanon`**: at a time with the modulation solution clause, `MemOthers` and `Jet810`, there is a regular
representative `wb` of `w(τ)` (`EIReg`, `E02Tip`, `wb = w(τ)` on `[−60, 60]`) carrying all the boxes. -/
theorem stateBoxes_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {K : BSConsts} {τ : ℝ} (hτ : τ₁ ≤ τ)
    (hO : P τ ∈ OMod S D.toSlowData I γ θtip) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    ∃ (Bf : Finset ℝ) (wb : ℝ → ℝ), EIReg D.toSlowData Bf wb ∧ E02Tip wb ∧
      EqOn wb ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (Icc (-XS) XS) ∧
      StateBoxes S ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ) wb := by
  obtain ⟨Bf, wb, hR, hT, hEq⟩ := hrep_bsCanon hγ hsym hτ hO hM.1.1
  exact ⟨Bf, wb, hR, hT, hEq, stateBoxes_of_mem hlo hhi hM hj hR hEq⟩

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.deriv_eq_wD1_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deriv_eq_wD1_rep

/-- info: 'CWFlow.Hairclip.Traj.iteratedDeriv2_eq_wD2_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDeriv2_eq_wD2_rep

/-- info: 'CWFlow.Hairclip.Traj.stateBoxes_of_B1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stateBoxes_of_B1c

/-- info: 'CWFlow.Hairclip.Traj.stateBoxes_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stateBoxes_of_mem

/-- info: 'CWFlow.Hairclip.Traj.stateBoxes_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stateBoxes_bsCanon

end CWFlow.Hairclip.Traj
