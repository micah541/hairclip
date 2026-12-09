import CWFlow.Hairclip.Traj.ModState

/-!
# Traj (iv): the pointwise rate `Λ′ ≤ 2(totS + μ(K₀^OR + ε_I K₂^OR))`

`TAKEOVER/DESIGN1/DESIGN1.md` §3.2 (iv). On a window `[τ₁, σ]`, `τ₁ < σ`, with the U-1 chart `uC`
(`pathChart_bsCanon`, identifications `hu`, `hα`), at every `τ ∈ [τ₁, σ]` with `MemOthers`, `Jet810` and the BeBox row
`|w′| ≤ S^V_0 = 0.0153` on `[34.25, 60]`:

* `Λ(τ) = LamOf … (B.alpha τ) (B.uAt τ)` has a derivative within `[τ₁, σ]` (`lam_deriv_pairings` at the slice,
  transported by `lamOf_eq_Lam_wSl`);
* it is bounded by `2·(totS |α| x(τ) + μ(K₀^OR + ε_I K₂^OR)(slice))` (`pairings_le_totS_d2a` at the slice with
  `Constraints`, `ModEq`, `ModBounds` of (iii) and the boxes of `stateBoxes_of_mem`; `normsOf_congr_XS`).

The BeBox row is stated in unfolded form, `∀ x ∈ Icc 34.25 60, |wD1 (B.w D τ) x| ≤ 0.0153`; this is by definition
DESIGN1 §3.1's `Be0 (B.w D τ)` (`Be0` itself belongs to the BeBox unit (i), another file).

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The pointwise rate** (DESIGN1 (iv), `lamRate_le`). Premises: standing context (`hγ`, `hsym`, `htip`, `hτm`,
`hsol`), fixed-number premises (`hNE`, `hNT`, `hE02`, `hSpec`, `hMH`), the hand-off start (`hP`, `H`), the window
chart (`hlt`, `hσ`, `hU`, `hu`, `hα`), and at `τ`: `MemOthers` (any constants `K`), `Jet810`, the BeBox row. -/
theorem lamRate_le (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts} {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    (hbe : ∀ x ∈ Icc (34.25 : ℝ) 60,
      |wD1 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) x| ≤ 0.0153) :
    ∃ L' : ℝ,
      HasDerivWithinAt (fun s => LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha s)
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt s)) L' (Icc τ₁ σ) τ ∧
        L' ≤ 2 * (Cells.totS |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ|
            (Cells.stateOf (EIS.normsOf S ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)))
          + muL * (EIS.K0OR S D.toSlowData (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0)
                (-(AMod S D.toSlowData γ θtip (P τ) 1)) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)
              + epsI * EIS.K2OR S D.toSlowData (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0)
                (-(AMod S D.toSlowData γ θtip (P τ) 1)) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set wb := U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ with hwb
  set al := (P τ).2.2.2 with hal
  set a := AMod S D.toSlowData γ θtip (P τ) 0 with ha
  set b := -(AMod S D.toSlowData γ θtip (P τ) 1) with hb
  set β := AMod S D.toSlowData γ θtip (P τ) 2 with hβ
  have hR : EIReg D.toSlowData (BU1 S) wb := eiReg_of_U1ConclX hU hτ
  have hEq : EqOn wb (B.w D.toSlowData τ) (Icc (-XS) XS) := wSl_eqOn hu hα hτ
  -- the derivative of `Λ` along the slice, then along the data
  have hd0 := lam_deriv_pairings hU.toU1Concl hlt htip.1 htip.2 hτ hR (fun _ _ => rfl)
  have hd : HasDerivWithinAt (fun s => Lam S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC s))
      (2 * (pairE0 S D.toSlowData al a b β wb + epsE * pairE2 S D.toSlowData al a b β wb
        + muL * (EIS.pair0 S D.toSlowData al a b β wb + epsI * EIS.pair2 S D.toSlowData al a b β wb)))
      (Icc τ₁ σ) τ := hd0
  have hdB : HasDerivWithinAt (fun s => LamOf S D.toSlowData (B.alpha s) (B.uAt s))
      (2 * (pairE0 S D.toSlowData al a b β wb + epsE * pairE2 S D.toSlowData al a b β wb
        + muL * (EIS.pair0 S D.toSlowData al a b β wb + epsI * EIS.pair2 S D.toSlowData al a b β wb)))
      (Icc τ₁ σ) τ :=
    hd.congr_of_mem (fun s hs => lamOf_eq_Lam_wSl htip hu hα hs) hτ
  refine ⟨_, hdB, ?_⟩
  -- the inputs of `pairings_le_totS_d2a` at the slice
  have hSB := stateBoxes_of_mem htip.1 htip.2 hM hj hR hEq
  rw [hα τ hτ] at hSB
  obtain ⟨hEI, h0, h2, hJ, hd2a, hBe2, -⟩ := hSB
  have hcons := constraints_wSl hγ hsym htip hτm hsol hP H hσ hU hτ
  have hmodEq := modEq_wSl hγ hsym htip hτm hsol hσ hU hτ
  have hmodB := modBounds_wSl hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hσ hU hu hα hτ hM hj
  have hBe : BeBox eiC wb := by
    intro x hx
    have hx60 : x ≤ 60 := by unfold xOR1 at hx; linarith [hx.2]
    have hS0 : eiC.S0V = 0.0153 := rfl
    refine ⟨?_, hBe2 x hx⟩
    rw [hS0, deriv_eq_wD1_rep hR hEq ⟨by linarith [hx.1], hx60⟩]
    exact hbe x ⟨hx.1, hx60⟩
  have hmain := pairings_le_totS_d2a S D.toSlowData (BU1 S) Bf al a b β wb hNE hNT hE02 hSpec hMH htip.1 htip.2
    hR (e02Tip_wSl hU hτ) hcons hmodEq hmodB hEI hBe h0 hd2a h2 hJ
  have hN : EIS.normsOf S wb = EIS.normsOf S (B.w D.toSlowData τ) := normsOf_congr_XS htip.1 htip.2 hEq
  have hA : |B.alpha τ| = |al| := by rw [hα τ hτ]
  rw [hN] at hmain
  rw [hA]
  exact mul_le_mul_of_nonneg_left hmain (by norm_num)

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.lamRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lamRate_le

end CWFlow.Hairclip.Traj
