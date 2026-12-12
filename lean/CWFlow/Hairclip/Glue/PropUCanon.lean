import CWFlow.Hairclip.LemmaU.PropU
import CWFlow.Hairclip.LemmaU.PUBridge
import CWFlow.Hairclip.Zone3V2.LOMain
import CWFlow.Hairclip.Glue.A4Wire

/-!
# M11 (part 1): Prop. U at `bsCanon` with the production constants

Unit M11 (`TAKEOVER/LU_M11/`). The Lemma U premises of the endgame chain, discharged from `LemmaU/PropU.lean`
at the certificate premise `NumUCanonOC`:

* `hairKEq_bsConsts`: `HairKEq (bsConsts T τ₁ hairK)` (all four fields by `rfl`).
* `uCrude_bsCanonC`: `uCrude_statement NumUCanonOC … (bsCanon …) (bsConsts A15 τ₁ hairK)` (`uCrude_holdsC`).
* `launch_bsCanonC`: `launch_statement NumUCanonOC (bsCanon …) (bsConsts A15 τ₁ hairK)` (`launch_of_canonO`
  through `numUCanonO_of_C`).
* `BhFine_eq_Bf`: the two copies of `B̂^fine` (`LemmaU.BhFine`, `Zone3V2.Bf`) are equal.
* `uFineObl_bsCanon`: `ZG.UFineObl … (bsConsts A15 τ₁ hairK)` from `uFine_holdsC`, with `UInputs` at every `σ`
  from `A3.uInputs_bsCanon` (its `SAHypT` from `A4.saHypT_bsCanon_wired`), given the zone-III inputs
  `zoneIIIBox_input`, `rampNorms_input` and the premises of `saHypT_bsCanon_wired` (`hJB`, `hD5`, `hO`, certificates).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue.M11

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3 Glue.A4

/-- `bsConsts T τ₁ hairK` carries `hairK`'s `Ê, B̂, C0, C1`. -/
theorem hairKEq_bsConsts (T : Cells.Table) (τ₁ : ℝ) : LemmaU.PU.HairKEq (Cells.bsConsts T τ₁ hairK) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Prop. U (U-crude)** at the production constants, certificate premise `NumUCanonOC`. -/
theorem uCrude_bsCanonC (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ₁ : ℝ) :
    LemmaU.uCrude_statement LemmaU.PU.NumUCanonOC S Ds γ θ₀ B (Cells.bsConsts Cells.A15.table τ₁ hairK) :=
  LemmaU.PU.M9.uCrude_holdsC S Ds γ θ₀ B _ (hairKEq_bsConsts _ τ₁)

/-- **Lemma launch** at the production constants, certificate premise `NumUCanonOC`. -/
theorem launch_bsCanonC (B : BSData) (τ₁ : ℝ) :
    LemmaU.launch_statement LemmaU.PU.NumUCanonOC B (Cells.bsConsts Cells.A15.table τ₁ hairK) :=
  fun h => LemmaU.PU.launch_of_canonO B (hairKEq_bsConsts _ τ₁) (LemmaU.PU.numUCanonO_of_C h)

/-- The two copies of the certified `B̂^fine` agree. -/
theorem BhFine_eq_Bf : LemmaU.BhFine = Zone3V2.Bf := by
  funext j
  rcases j with _ | _ | j <;> rfl

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The U-fine obligation `ZG.UFineObl` at `bsCanon`** (production constants) from Prop. U-fine
(`uFine_holdsC`, certificate premise `NumUCanonOC`). `UInputs` at `σ` by `A3.uInputs_bsCanon` with `SAHypT` from
`A4.saHypT_bsCanon_wired`; the zone-III inputs `hZ3`, `hRN` are premises. -/
theorem uFineObl_bsCanon (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) hairK
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2)
    (hZ3 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      LemmaU.zoneIIIBox_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hRN : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      LemmaU.rampNorms_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hNum : LemmaU.PU.NumUCanonOC) :
    Zone3V2.ZG.UFineObl S D.toSlowData γ θtip τ₁ τm P u θ h ϑ θend (Cells.bsConsts Cells.A15.table τ₁ hairK) := by
  intro σ hle hσ hBS
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set K := Cells.bsConsts Cells.A15.table τ₁ hairK with hKdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hLP : LbarPeakK K τ₁ := lbarPeakK_bsConsts lbarPeak_A15 τ₁ hairK
  have hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1 := fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ
  have hK0 : 1.1328e-6 ≤ K.C0 0 ∧ 1.6626e-4 ≤ K.C0 1 ∧ 1.5226e-9 ≤ K.C1 0 ∧ 5.52694e-8 ≤ K.C1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hH := saHypT_bsCanon_wired hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H
    hC hairK_Eh_eq hJB hD5 hO σ hσ hle hBS
  have hIn := uInputs_bsCanon hτm hsol hγ hsym hN htip hW hE02 hSpec hMH hP H hND1 hND2 hLP hAB
    (fun j => (hairK_Eh_eq j).ge) hK0 hle hσ hBS hH (hZ3 σ hσ hle hBS) (hRN σ hσ hle hBS)
  have hU := LemmaU.PU.M9.uFine_holdsC S D.toSlowData γ θtip B K (hairKEq_bsConsts _ τ₁) hNum σ hBS hIn
  rw [BhFine_eq_Bf] at hU
  exact hU

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.M11.hairKEq_bsConsts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairKEq_bsConsts
/-- info: 'CWFlow.Hairclip.Glue.M11.uCrude_bsCanonC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uCrude_bsCanonC
/-- info: 'CWFlow.Hairclip.Glue.M11.launch_bsCanonC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_bsCanonC
/-- info: 'CWFlow.Hairclip.Glue.M11.BhFine_eq_Bf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BhFine_eq_Bf
/-- info: 'CWFlow.Hairclip.Glue.M11.uFineObl_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uFineObl_bsCanon

end CWFlow.Hairclip.Glue.M11
