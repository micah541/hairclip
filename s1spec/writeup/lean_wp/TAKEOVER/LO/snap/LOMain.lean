import CWFlow.Hairclip.Zone3V2.LOB3

/-!
# LO (part 4): `late_open_statement` at `bsCanon`, production constants

`late_open_bsCanon`: `late_open_statement S D γ θtip (bsCanon …) (bsConsts A15 τ₁ hairK) (toWithTop τm)` by
`ZG.late_open_bsCanon_of_parts` with (F1) open from `LO.f1Open_bsCanon` and B3U(a) open from `LO.b3UaOpen_bsCanon`.
The `hairK` numerics (`Eh = Ê^disp`, the `C0`/`C1` leaf numbers, `B̂ > 0`) are discharged here.

Remaining premises, named plainly:
* **Lemma U (OPEN):** `hUF : ZG.UFineObl …` (U-fine at every `σ` with `BS σ`); `hUc : uCrude_statement NumU …`
  with `hNum : NumU` (Prop. U);
* **D5a (OPEN):** `hD5 : SAGapsD5a`, `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` (each at every `σ ≥ τ₁` with
  `BS σ`);
* **Lemma N (OPEN):** `hO : OuterAt … N2supR2`;
* **trajectory:** `hJB : TrajObligationJB … hairK … A15 totS`;
* **hand-off:** `hF : HandOffFar ϑ θend` (author decision), `H`, `hP`, `ht`;
* **certificates:** `Num.TipS`, `ArmRampS`, `ArmCoreS`, `TipEncl`, `NumEIW`, `ChartNum`, `DProfFactsC (−σ_tip)`,
  `DProfFacts`, `NumD1`, `NumD1L2`, `E02Num`, `NumSpectral`, `ModHairNum2`, `HJWCert`;
* **standard:** `hγ : IsCDF`, `hsym : SymAbout`, `hτm`, `hsol` (modulation solution clause).
`SigmaTipBox` is derived from `TipEncl`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.LO

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3 Glue.A4

/-- **`late_open_statement` at `bsCanon`** with the production constants `bsConsts A15 τ₁ hairK`. -/
theorem late_open_bsCanon (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal)
    (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf) (hC : HJW.HJWCert)
    {P₁ : FramePt} (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁)
    (ht : P₁.t ∈ I)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hF : HandOffFar ϑ θend)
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
    {NumU : Prop}
    (hUc : LemmaU.uCrude_statement NumU S D.toSlowData γ θtip
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ hairK)) (hNum : NumU)
    (hUF : ZG.UFineObl S D.toSlowData γ θtip τ₁ τm P u θ h ϑ θend (Cells.bsConsts Cells.A15.table τ₁ hairK)) :
    late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) := by
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hKF : 1.6626e-4 ≤ hairK.C0 1 ∧ 116.3593 ≤ hairK.C0 2 ∧ 5.52694e-8 ≤ hairK.C1 1 ∧
      0.2605999 ≤ hairK.C1 2 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hK0 : 1.1328e-6 ≤ hairK.C0 0 ∧ 1.6626e-4 ≤ hairK.C0 1 ∧ 1.5226e-9 ≤ hairK.C1 0 ∧
      5.52694e-8 ≤ hairK.C1 1 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hBpos : ∀ j < 3, 0 < hairK.Bh j := by
    intro j hj
    interval_cases j <;> norm_num [hairK]
  exact ZG.late_open_bsCanon_of_parts S hN htip D I γ θtip τ₁ τm P u θ h ϑ θend _ hγ hsym H hP ht hτm hsol hF hUF
    (f1Open_bsCanon hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hC hairK_Eh_eq
      hKF hJB hD5 hO)
    (b3UaOpen_bsCanon hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hC hairK_Eh_eq
      hK0 hBpos hJB hD5 hO hUc hNum hZ3 hRN)

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.late_open_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_open_bsCanon

end CWFlow.Hairclip.Zone3V2.LO
