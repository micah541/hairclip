import CWFlow.Hairclip.Traj.ModState
import CWFlow.Hairclip.Cells.E02SLink

/-!
# Traj (vi-a): the `α`-equation along the window (`TrajHyp.alpha_ode`)

`TAKEOVER/DESIGN1/DESIGN1.md` §3.2 (vi-a), `AlphaODE`. On a window `[τ₁, σ]` with the U-1 chart (`pathChart_bsCanon`,
identifications `hu`, `hα`) and `MemOthers` + `Jet810` on the window, at every `τ ∈ [τ₁, σ)` with `α(τ) ≠ 0`:
`|α|` has a right derivative `d ≤ −|λ̃|·|α| + β_cells(|α|, Λ)` (`Cells.AEq` constants).

* the `α`-component of the modulation solution clause: `α′ = λ̃α + 𝒜₂(P)` within `Ici τ₁`, restricted to `Ici τ`;
* `λ̃ ≤ −lamtAbs`: `NumSpectral.lamt` (`λ̃ = −LAMTabs`) and `Cells.neg_LAMTabs_le`;
* `|𝒜₂(P)| ≤ β_cells(|α|, Λ)`: `ModM.beta_cells` from `modBoundsR2_wSl`, with `A ≤ √Λ` (definition of `Λ`) and
  `(A + W₁ + B)² ≤ qblSup·Λ` (`ModM.qbl_le`, interpolation `W₁² ≤ A(B + c₁A)` = `EI.interp_statement_proof`);
* `Cells.alpha_ode_of_modulation`.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### `|β| ≤ β_cells(|α|, Λ)` from the closure-form bound (one state) -/

/-- `A ≤ √Λ` and `(A + W₁ + B)² ≤ qblSup·Λ` for a regular state, then `ModM.beta_cells`. -/
theorem beta_le_cells_of_R2 {S : Shrinker} {D : SlowData} {Bf : Finset ℝ} {w : ℝ → ℝ} {al β : ℝ}
    (hNE : NumEIW S eiC) (hreg : EIReg D Bf w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hal : 0 ≤ al)
    (hβ : |β| ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * (normsOf S w).A
        + eiC.QB * EIS.Qs (normsOf S w) + eiC.BETAF * EIS.Fn eiC al + ModM.modC.stripBR2) :
    |β| ≤ Cells.AEq.ac.beta al (Lam S w) := by
  have hA0 : 0 ≤ shapeRhoSq S w 0 := EIMod.shapeRhoSq_nonneg' hhi 0
  have hB0 : 0 ≤ shapeRhoSq S w 2 := EIMod.shapeRhoSq_nonneg' hhi 2
  have hEI : 0 ≤ energyEI w := energyEI_nonneg w
  have hLam : Lam S w = shapeRhoSq S w 0 + epsE * shapeRhoSq S w 2 + muL * energyEI w := rfl
  have hA : (normsOf S w).A = Real.sqrt (shapeRhoSq S w 0) := rfl
  have hB : (normsOf S w).B = Real.sqrt (shapeRhoSq S w 2) := rfl
  have hAn : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hBn : 0 ≤ (normsOf S w).B := Real.sqrt_nonneg _
  have hWn : 0 ≤ (normsOf S w).W1 := Real.sqrt_nonneg _
  have hmu : 0 ≤ muL * energyEI w := mul_nonneg (by norm_num [muL]) hEI
  have hepsB : 0 ≤ epsE * shapeRhoSq S w 2 := mul_nonneg (by norm_num [epsE]) hB0
  have hAL : (normsOf S w).A ≤ Real.sqrt (Lam S w) := by
    rw [hA]; exact Real.sqrt_le_sqrt (by rw [hLam]; linarith)
  have hc1 : 0 ≤ eiC.c1 := ModM.modArith_hair.CE_c1_nn
  have hX : 0 ≤ (normsOf S w).A * ((normsOf S w).B + eiC.c1 * (normsOf S w).A) :=
    mul_nonneg hAn (add_nonneg hBn (mul_nonneg hc1 hAn))
  have hint : (normsOf S w).W1 ^ 2 ≤ (normsOf S w).A * ((normsOf S w).B + eiC.c1 * (normsOf S w).A) := by
    have h1 := (EI.interp_statement_proof S D Bf eiC w hNE hreg hlo hhi).1
    have h2 := pow_le_pow_left₀ hWn h1 2
    rwa [Real.sq_sqrt hX] at h2
  have hΛ : (normsOf S w).A ^ 2 + 1 / 100000 * (normsOf S w).B ^ 2 ≤ Lam S w := by
    rw [hA, hB, Real.sq_sqrt hA0, Real.sq_sqrt hB0, hLam]
    have : epsE = 1 / 100000 := rfl
    rw [this] at hepsB ⊢
    linarith
  have hQ := ModM.qbl_le ModM.modArith_hair hAn hWn hBn hint hΛ
  exact ModM.beta_cells hβ hal hAn hAL hQ (sq_nonneg _)

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The `α`-equation along the window** (DESIGN1 (vi-a), `alphaODE_wSl`; the field `alpha_ode` of `Cells.TrajHyp`
for `trajOf … (bsCanon …)` at the table constants `Cells.AEq`). -/
theorem alphaODE_wSl (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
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
    {K : BSConsts}
    (hMJ : ∀ τ ∈ Icc τ₁ σ,
      Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ ∧
        Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    ∀ τ ∈ Ico τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ ≠ 0 → ∃ d : ℝ,
      HasDerivWithinAt (fun t => |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha t|) d (Ici τ) τ ∧
        d ≤ -(Cells.AEq.lamtAbs : ℝ) * |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ|
          + Cells.AEq.ac.beta |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ|
              (LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
                ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ)) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  intro τ hτo h0
  have hτ : τ ∈ Icc τ₁ σ := Ico_subset_Icc_self hτo
  obtain ⟨hM, hj⟩ := hMJ τ hτ
  -- the `α`-component of the modulation ODE, as a derivative of `B.alpha` within `Ici τ`
  have hd := (hsol_window (D := D) hτm hsol hσ τ hτ).2
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd
  have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
  have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
  have e4' : HasDerivWithinAt (fun s => (P s).2.2.2)
      (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Ici τ₁) τ := e4
  have hBa : ∀ s, τ₁ ≤ s → B.alpha s = (P s).2.2.2 := fun s hs => by
    have hBP : B.P s = toFP (P s) := bsOfMod_P_of_le hs
    show (B.P s).alpha = _
    rw [hBP]; rfl
  have hατ : B.alpha τ = (P τ).2.2.2 := hBa τ hτ.1
  have hdα : HasDerivWithinAt B.alpha
      (D.toSlowData.lamt * B.alpha τ + AMod S D.toSlowData γ θtip (P τ) 2) (Ici τ) τ := by
    rw [hατ]
    exact (e4'.mono fun z hz => hτ.1.trans hz).congr (fun s hs => hBa s (hτ.1.trans hs)) hατ
  -- `λ̃ ≤ −lamtAbs`
  have hlink : D.toSlowData.lamt ≤ -(Cells.AEq.lamtAbs : ℝ) := by
    rw [hSpec.lamt]; exact Cells.neg_LAMTabs_le
  -- `|𝒜₂(P τ)| ≤ β_cells(|α|, Λ)`
  have hR2 := (modBoundsR2_wSl hγ hsym htip hτm hsol hE02 hSpec hMH hP H hσ hU hu hα hτ hM hj).1
  have hreg : EIReg D.toSlowData (BU1 S) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) :=
    eiReg_of_U1ConclX hU hτ
  have hb := beta_le_cells_of_R2 hNE hreg htip.1 htip.2 (abs_nonneg _) hR2
  rw [← lamOf_eq_Lam_wSl htip hu hα hτ, ← hατ] at hb
  exact Cells.alpha_ode_of_modulation hlink hdα h0 hb

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.beta_le_cells_of_R2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_le_cells_of_R2

/-- info: 'CWFlow.Hairclip.Traj.alphaODE_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaODE_wSl

end CWFlow.Hairclip.Traj
