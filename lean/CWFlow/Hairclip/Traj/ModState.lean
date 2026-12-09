import CWFlow.Hairclip.Traj.RepSlice
import CWFlow.Hairclip.ModM.ContSetComplete
import CWFlow.Hairclip.ModM.Exports2

/-!
# Traj (iii): `Constraints`, `ModEq`, `ModHyp2`, `ModBounds` at the slice

`TAKEOVER/DESIGN1/DESIGN1.md` §3.2 (iii). On a window `[τ₁, σ]` with the U-1 chart `uC` of `pathChart_bsCanon`
(identifications `hu`, `hα`), at every `τ ∈ [τ₁, σ]` the slice `wSl D α uC τ` (`α τ = (P τ).2.2.2`) satisfies:

* `cMod_zero_path`: `c_j(P τ) = 0` (`cMod_const_of_sol` + `cMod_handOff`; the modulation path starts at the hand-off
  frame); `constraints_wSl`: `Constraints` at the slice (`c_j = 0` unfolded at `wAt (P τ)`, then
  `constraints_congr_XS` through `wSl_eqOn_wAt`);
* `modEq_wSl`: `ModEq` at `(α, a, b, β) = (α τ, 𝒜₀(P τ), −𝒜₁(P τ), 𝒜₂(P τ))` (`bridgeM_holds`, then
  `modEq_congr_XS`; the graph equation's `b` is `−b_frame`);
* `modHyp2_wSl`: `ModM.ModHyp2` at the slice (field list of `modHyp2_of_E02_d2a`; the boxes from
  `stateBoxes_of_mem`, i.e. `MemOthers` + `Jet810`; no `ModBounds` among the premises);
* `modBounds_wSl`, `modBoundsR2_wSl`: `ModM.modBounds2_holds`, `ModM.modBoundsR2_2_holds` at the slice
  (`SupHyp` = `EI.derivedSups_statement_proof`, `|α| ≤ 2.5e-4` = `B1cBox.alpha`).

This unit also discharges the state part of Lemma U's input P-d.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`c_j(P τ) = 0` along the modulation path started at the hand-off frame.** -/
theorem cMod_zero_path (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {τ : ℝ} (hτ : τ₁ ≤ τ) (hτm' : (τ : EReal) < τm) :
    ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0 := by
  subst hP
  intro j
  have hw : ∀ s ∈ Icc τ₁ τ, P s ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P s)) (Ici τ₁) s := fun s hs =>
    hsol s hs.1 (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hs.2) hτm')
  rw [cMod_const_of_sol S D.toSlowData hγ hsym htip D.f3_cont hτ hw j]
  exact cMod_handOff htip H j

/-- `c_j = 0` at a frame point is `Constraints` at `wAt`. -/
theorem constraints_wAt_of_cMod {D' : SlowData} {Q : P4} (hc : ∀ j : Fin 3, cMod S D' γ θtip j Q = 0) :
    Step3.Constraints S D' (ModM.wAt S D' γ θtip Q) :=
  ⟨hc 0, hc 1, hc 2⟩

/-- **The slice is `wAt (P τ)` on `[−60, 60]`** (`U1Concl.u_gsU`). -/
theorem wSl_eqOn_wAt {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ} {σ : ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    EqOn (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) (ModM.wAt S D.toSlowData γ θtip (P τ))
      (Icc (-XS) XS) := by
  intro x hx
  have hg := hU.u_gsU τ hτ x hx
  show uC (τ, x) - (P τ).2.2.2 * D.psi3 x - (P τ).2.2.2 ^ 2 * D.h2 x
    = gsU S γ θtip (toFP (P τ)) x - (P τ).2.2.2 * D.psi3 x - (P τ).2.2.2 ^ 2 * D.h2 x
  rw [← hg]
  rfl

/-- **`Constraints` at the slice.** -/
theorem constraints_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    Step3.Constraints S D.toSlowData (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
  have hσ' : (σ : EReal) < τm := (coe_lt_toWithTop_iff hτm σ).1 hσ
  have hτm' : (τ : EReal) < τm := lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hτ.2) hσ'
  have hc := cMod_zero_path hγ hsym htip hsol hP H hτ.1 hτm'
  exact ModM.constraints_congr_XS htip.1 htip.2 (wSl_eqOn_wAt hU hτ) (constraints_wAt_of_cMod hc)

/-- **`ModEq` at the slice**, with the graph-equation parameters `(a, b, β) = (𝒜₀, −𝒜₁, 𝒜₂)(P τ)`. -/
theorem modEq_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    ModEq S D.toSlowData (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0)
      (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
      (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
  have hO := (hsol_window (D := D) hτm hsol hσ τ hτ).1
  have hEq := wSl_eqOn_wAt hU hτ
  have hm := ModM.bridgeM_holds S D.toSlowData I γ θtip (BU1 S) (P τ) hγ hsym htip D.f3_cont hO
    ⟨U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ, eiReg_of_U1ConclX hU hτ, hEq⟩
  exact ModM.modEq_congr_XS htip.1 htip.2 hEq hm

/-- **`ModHyp2` at the slice** (without `E02Common`; no `ModBounds` in the premises). Fixed-number premises
`hE02`, `hSpec`, `hMH`; state premises `MemOthers` (any constants `K`) and `Jet810` at `τ`. -/
theorem modHyp2_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts} {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    ModM.ModHyp2 S D.toSlowData ModM.modC eiC e02C (BU1 S) Bf (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0)
      (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
      (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
  have hR := eiReg_of_U1ConclX hU hτ
  have hSB := stateBoxes_of_mem htip.1 htip.2 hM hj hR (wSl_eqOn hu hα hτ)
  rw [hα τ hτ] at hSB
  obtain ⟨hEI, h0, -, hJ, -, -, hEB⟩ := hSB
  exact
    { arith := ModM.modArith_hair, num := hMH.num, spec := hSpec, e0t := hE02.t, e0n := hE02.n,
      nl0 := hMH.nl0, f3r := hMH.f3r, tipLo := htip.1, tipHi := htip.2, reg := hR,
      tip := e02Tip_wSl hU hτ, f3c := hMH.f3c,
      cons := constraints_wSl hγ hsym htip hτm hsol hP H hσ hU hτ,
      modEq := modEq_wSl hγ hsym htip hτm hsol hσ hU hτ, valid := hEI.Bf, e0box := h0, jet16 := hJ,
      agmin := e02Arith_hair.2.2.2.2.2.2.1, ebox := hEB, numT := hMH.numT,
      d1core := fun x hx => hEI.Bc x ⟨by unfold xIR1; linarith [hx.1],
        hx.2.trans ((ModM.xChi0_le htip.1).trans (by unfold xOR1; norm_num))⟩ }

/-- **`ModBounds` at the slice** (export 1 of unit M; `SupHyp` from `EI.derivedSups_statement_proof`). -/
theorem modBounds_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts} {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    ModBounds eiC (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0) (-(AMod S D.toSlowData γ θtip (P τ) 1))
      (AMod S D.toSlowData γ θtip (P τ) 2)
      (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))
      (supsV eiC (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))) := by
  have hMH2 := modHyp2_wSl hγ hsym htip hτm hsol hE02 hSpec hMH hP H hσ hU hu hα hτ hM hj
  have hSup := EI.derivedSups_statement_proof S D.toSlowData (BU1 S) eiC _ hNE hMH2.reg htip.1 htip.2
  have hR := eiReg_of_U1ConclX hU hτ
  have hSB := stateBoxes_of_mem htip.1 htip.2 hM hj hR (wSl_eqOn hu hα hτ)
  rw [hα τ hτ] at hSB
  obtain ⟨hEI, -⟩ := hSB
  exact ModM.modBounds2_holds S D.toSlowData (BU1 S) Bf _ _ _ _ _ _ hMH2 hSup hEI.Ba

/-- **The closure-form modulation bounds at the slice** (export 2 of unit M, `modBoundsR2_2_statement`); input of
`AlphaODE` (`ModM.beta_cells`). -/
theorem modBoundsR2_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts} {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    |AMod S D.toSlowData γ θtip (P τ) 2| ≤
        (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |(P τ).2.2.2|) *
            (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)).A
          + eiC.QB * EIS.Qs (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))
          + eiC.BETAF * EIS.Fn eiC |(P τ).2.2.2| + ModM.modC.stripBR2 ∧
      Real.sqrt (AMod S D.toSlowData γ θtip (P τ) 0 ^ 2 + (-(AMod S D.toSlowData γ θtip (P τ) 1)) ^ 2) ≤
        (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |(P τ).2.2.2|) *
            (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)).A
          + eiC.QAB * EIS.Qs (normsOf S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))
          + eiC.PHIAB * EIS.Fn eiC |(P τ).2.2.2| + ModM.modC.stripABR2 := by
  have hMH2 := modHyp2_wSl hγ hsym htip hτm hsol hE02 hSpec hMH hP H hσ hU hu hα hτ hM hj
  have hR := eiReg_of_U1ConclX hU hτ
  have hSB := stateBoxes_of_mem htip.1 htip.2 hM hj hR (wSl_eqOn hu hα hτ)
  rw [hα τ hτ] at hSB
  obtain ⟨hEI, -⟩ := hSB
  exact ModM.modBoundsR2_2_holds S D.toSlowData (BU1 S) Bf _ _ _ _ _ hMH2 hEI.Ba

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.cMod_zero_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cMod_zero_path

/-- info: 'CWFlow.Hairclip.Traj.constraints_wAt_of_cMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constraints_wAt_of_cMod

/-- info: 'CWFlow.Hairclip.Traj.wSl_eqOn_wAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wSl_eqOn_wAt

/-- info: 'CWFlow.Hairclip.Traj.constraints_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constraints_wSl

/-- info: 'CWFlow.Hairclip.Traj.modEq_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modEq_wSl

/-- info: 'CWFlow.Hairclip.Traj.modHyp2_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp2_wSl

/-- info: 'CWFlow.Hairclip.Traj.modBounds_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBounds_wSl

/-- info: 'CWFlow.Hairclip.Traj.modBoundsR2_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBoundsR2_wSl

end CWFlow.Hairclip.Traj
