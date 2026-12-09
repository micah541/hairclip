import CWFlow.Hairclip.Traj.StateBoxes
import CWFlow.Hairclip.Traj.JoinE02
import CWFlow.Hairclip.U1P.U1CStatement

/-!
# Traj (ii): the window chart and the congruence `wSl ↔ B.w`

`TAKEOVER/DESIGN1/DESIGN1.md` §3.2 (ii), decision D2 (**one window chart**). On a window `[τ₁, σ]`, `τ₁ < σ`, take
the U-1 chart `uC` of `U1X_holds` once (`pathChart_bsCanon`) and use the slice `wSl D α uC τ` as the regular
representative of `w(τ) = B.w D τ` everywhere (joins, boxes, modulation, flux).

* `pathChart_bsOfMod`, `pathChart_bsCanon`: the window chart (`U1ConclX`) and the identifications
  `B.u = uC` on the rectangle, `B.alpha = α`, `(B.a, B.b) = (𝒜₀, 𝒜₁)(P)` on the window. The U-1 call is the one of
  `Traj.contOn_jetQ_bsOfMod` with `U1X_holds` in place of `U1_holds`.
* `wSl_eqOn`: the slice is a representative of `w(τ)` on `[−60, 60]`; `e02Tip_wSl`: the slice is even near `0`.
* `normsOf_congr_XS`, `lamOf_eq_Lam_wSl`: the state norms and `Λ` read `w` only on `[−60, 60]`.
  (`VSq_congr_XS` of the design is the existing `Glue.VSq_congr_XS`, `Glue/TipBoxLam.lean:40`; not restated here.)

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### The window chart -/

/-- **The window chart for modulation-built data** (template: `contOn_jetQ_bsOfMod`). On `[τ₁, σ]`, `τ₁ < σ`, with
the modulation solution clause and member GS, U-1 (stronger form) gives an open `W` and a chart `uC` with
`U1ConclX`, and the data of `bsOfMod` are identified with the U-1 objects on the window. -/
theorem pathChart_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ),
      U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
          (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
          (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC ∧
        (∀ p ∈ U1.rect τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).u p = uC p) ∧
        (∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).alpha τ = (P τ).2.2.2) ∧
        (∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ =
            AMod S D.toSlowData γ θtip (P τ) 0 ∧
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).b τ = AMod S D.toSlowData γ θtip (P τ) 1) := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hGS : ∀ τ ∈ Icc τ₁ σ, GSoAt S γ θtip ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := by
    intro τ hτ
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact ⟨_, _, hg.1, hg.2.1, fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hg.2.2.2 x hx).trans_lt (by norm_num)⟩
  obtain ⟨W, uC, hU⟩ := U1X_holds S D.toSlowData5 I γ θtip hγ hsym htip (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ hlt hpath hGS
  refine ⟨W, uC, hU, ?_, ?_, ?_⟩
  · rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact hU.u_chart τ hτ (B.uAt τ) (fun x => B.θ (τ, x)) hg.1 hg.2.1
      (fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num)) x hx
  · intro τ hτ
    show (B.P τ).alpha = _; rw [hP τ hτ]
  · intro τ hτ
    constructor
    · show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 = _
      rw [extPath_of_le hτ.1]
    · show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 1 = _
      rw [extPath_of_le hτ.1]

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The window chart for `bsCanon`** (DESIGN1 (ii), `pathChart_bsCanon`). Standing context: flow (`hγ`, `hsym`),
`htip`, the global modulation solution clause (`hτm`, `hsol`); on the window `[τ₁, σ]`, `τ₁ < σ < τ_mod`, member GS. -/
theorem pathChart_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hGS : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ) :
    ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ),
      U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
          (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
          (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC ∧
        (∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p) ∧
        (∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2) ∧
        (∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ =
            AMod S D.toSlowData γ θtip (P τ) 0 ∧
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ = AMod S D.toSlowData γ θtip (P τ) 1) :=
  pathChart_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P hlt (hsol_window (D := D) hτm hsol hσ) hGS

end canon

/-! ### The slice is a representative of `w(τ)` -/

/-- **The slice is a representative of `w(τ)`** on `[−60, 60]` (any `BSData` identified with the chart). -/
theorem wSl_eqOn {D : SlowData} {B : BSData} {α : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} {τ₁ σ : ℝ}
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) {τ : ℝ}
    (hτ : τ ∈ Icc τ₁ σ) : EqOn (U1P.wSl D α uC τ) (B.w D τ) (Icc (-XS) XS) := by
  intro x hx
  simp only [U1P.wSl, BSData.w, BSData.uAt, wOf, wFun, hu (τ, x) ⟨hτ, hx⟩, hα τ hτ]

/-- **The slice is even near `0`** (`E02Tip`), from `U1Concl.u_even` and the evenness of `ψ̂₃`, `ĥ₂`. -/
theorem e02Tip_wSl {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
    {t lam xi α : ℝ → ℝ} {τ₁ σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    E02Tip (U1P.wSl D.toSlowData α uC τ) := by
  intro x hx
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  show uC (τ, -x) - α τ * D.psi3 (-x) - α τ ^ 2 * D.h2 (-x) = uC (τ, x) - α τ * D.psi3 x - α τ ^ 2 * D.h2 x
  rw [hU.u_even (τ, x) ⟨hτ, hxs⟩, D.psi3_even, D.h2_even]

/-! ### Norms and `Λ` read `w` only on `[−60, 60]` -/

/-- **The state norms only see `w` on `[−60, 60]`.** -/
theorem normsOf_congr_XS {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {w₁ w₂ : ℝ → ℝ}
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) : EIS.normsOf S w₁ = EIS.normsOf S w₂ := by
  simp only [EIS.normsOf, ModM.shapeRhoSq_congr_XS hlo hhi h, Glue.VSq_congr_XS h]

/-- **`Λ` of the data is `Λ` of the slice** on the window. -/
theorem lamOf_eq_Lam_wSl {S : Shrinker} {D : SlowData} {B : BSData} {α : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} {τ₁ σ : ℝ}
    (htip : SigmaTipBox S) (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) : LamOf S D (B.alpha τ) (B.uAt τ) = Lam S (U1P.wSl D α uC τ) := by
  show Lam S (B.w D τ) = _
  exact (Lam_congr_XS htip.1 htip.2 (wSl_eqOn hu hα hτ)).symm

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.pathChart_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pathChart_bsOfMod

/-- info: 'CWFlow.Hairclip.Traj.pathChart_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pathChart_bsCanon

/-- info: 'CWFlow.Hairclip.Traj.wSl_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wSl_eqOn

/-- info: 'CWFlow.Hairclip.Traj.e02Tip_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e02Tip_wSl

/-- info: 'CWFlow.Hairclip.Traj.normsOf_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normsOf_congr_XS

/-- info: 'CWFlow.Hairclip.Traj.lamOf_eq_Lam_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lamOf_eq_Lam_wSl

end CWFlow.Hairclip.Traj
