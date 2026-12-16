import CWFlow.Hairclip.Z3D.Reduce
import CWFlow.Hairclip.Z3D.Point
import CWFlow.Hairclip.Z3D.IntIII
import CWFlow.Hairclip.Z3D.Ramp
import CWFlow.Hairclip.Zone3V2.ZGlue

/-!
# D5A Wave 3, U10: `ZoneIIICore` proved and `endgame_handOff₇` discharged (`endgame_handOff₈`)

Assembles all Zone-III core obligations into `Z3D.ZoneIIICore`:
- `boxIII` (`Z3D.zoneIIIBox_of_bs` in `Z3D/Point.lean`);
- `boxOutIII` (`Z3D.boxOutIII_of_bs` in `Z3D/Point.lean`);
- `ramp` (`Z3D.rampNorms_of_bs` in `Z3D/Ramp.lean`);
- `intIII` (`Z3D.intIII_of_bs` in `Z3D/IntIII.lean`).

Exports:
- `Z3D.zoneIIICore_of_bs` (generic `BSData` core theorem);
- `Z3D.zoneIIICore_bsCanon` (`bsCanon` along any modulation path `P` with `BS(σ)`);
- `Glue.endgame_handOff₈` (`endgame_handOff₇` with its sole remaining open analysis premise `hZc`
  completely discharged).
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

namespace Z3D

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj A3 Zone3V2

/-- **`ZoneIIICore` from `BSData` hypotheses** (`boxIII`, `boxOutIII`, `ramp`, `intIII`). -/
theorem zoneIIICore_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hab : LemmaU.modAB_input B σ) (hαm : LemmaU.alphaMod_input B σ)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) :
    ZoneIIICore B σ := by
  have hBox : LemmaU.zoneIIIBox_input B σ :=
    zoneIIIBox_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax
  have hα1 : |B.alpha B.τ₁| ≤ alpha1 := hαm.2.1 B.τ₁ ⟨le_rfl, hστ⟩
  exact ⟨hBox,
    boxOutIII_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar,
    rampNorms_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hsm hϑc hPD hax hα1 hBox,
    intIII_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hab hαm hBS hsm hϑc hPD hax hfar hBox⟩

/-- **`ZoneIIICore` for `bsCanon`** along any modulation solution `P` with `BS(σ)`. -/
theorem zoneIIICore_bsCanon {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {τm : EReal} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S) (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hF : HandOffFar ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ZoneIIICore (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hid : HandOffId B P₁ u θ h ϑ θend := handOffId_bsCanon hP
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hSR := saReg_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  have hwinσ : Icc B.t1 (B.P σ).t ⊆ I := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · intro t ht'
      have h1 : (B.P τ₁).t = B.t1 := rfl
      rw [h1] at ht'
      have ht_eq : t = B.t1 := le_antisymm ht'.2 ht'.1
      rw [ht_eq, hid.t1_eq]; exact ht
    · exact (tWindow_bsOfMod S D I γ θtip τ₁ σ P _ _ _ _ _ _ hlt hsw).2
  have hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw τ hτ).2
  have hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ := fun τ hτ => lam_pos_win hτm hsol hσ hτ
  have hlam_le : ∀ τ ∈ Icc B.τ₁ σ, B.lam τ ≤ B.lam1 := fun τ hτ => lam_le_win hτm hsol hσ hBS hτ
  have hab : LemmaU.modAB_input B σ :=
    ab_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS
  have hαm : LemmaU.alphaMod_input B σ :=
    ⟨hSR.alpha_smooth, alphaLe_bsCanon hAB hBS,
      alphaMod_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS⟩
  have hsm : LemmaU.smooth_input B σ :=
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hle hsw
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
  have hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax) :=
    hϑc_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol σ hle hσ hBS
  have hPD : PathData S γ θtip B σ := ZG.pathData_bsCanon hτm hsol hle hσ hBS
  have hax : AxisAngles (B.f B.τ₁) := axisAngles_τ₁ hid H hγ ht
  have hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend := by
    rw [hid.2.2.2.2.2.1, hid.2.2.2.2.2.2]; exact hF.mem
  exact zoneIIICore_of_bs hγ ht hid H hle hwinσ hFL hlam hlam_le hab hαm hBS hsm hϑc hPD hax hfar

end Z3D

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **The endgame with all Zone-III core obligations discharged** (no open analysis premise). -/
theorem endgame_handOff₈
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {Bf : Finset ℝ}
    -- certificates
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S) (hCore : ArmCoreS S)
    (hDP : SA.DProfFacts D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table)
    (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hE02 : E02Num S D.toSlowData e02C) (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (hTE : SA.D1.TR.TipEncl S) (hCN : TipRay.ChartNum S D.toSlowData)
    (hSP : FluxM.ShellProfNum S D.toSlowData5) (hSW : Flux3.FluxShellNumW S D.toSlowData (BU1 S))
    (hHJW : HJW.HJWCert) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hNum : LemmaU.PU.NumUCanonOC)
    -- flow
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    -- hand-off
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5)
    (hF : Zone3V2.HandOffFar ϑ θend) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      ∃ (T' : ℝ) (pstar : ℂ),
        EndgameConclusionL Tmax
            (physEnd τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))) γ
            (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1
            (lamP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
              (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam)
            (pP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
              (xiOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)))
            (hairclipConsts 0.52 (0.0036 / P₁.lam)) T' pstar ∧
          T' - (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 ≤ 2.1e-17 := by
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, hI⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have ht : P₁.t ∈ Iend t₀ (Tmax : EReal) := hI P₁.t h01 h1
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  exact endgame_handOff₇ S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hDPC hC hNE hMod hE02 hMH hGC hGP
    hTE hCN hSP hSW hHJW hND1 hND2 hNum hγM hsymT ht₀ h01 h1 H hl1 hF
    (fun τm P hMP σ hσ hle hBS => Z3D.zoneIIICore_bsCanon hMP.2.1 hMP.2.2 hγ hsym hN htip hNE hE02
      hMod.spec hMH hMP.1 ht H hF (lbarPeakK_bsConsts lbarPeak_A15 τ₁ hairK)
      (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ) hle hσ hBS)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.zoneIIICore_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Z3D.zoneIIICore_of_bs

/-- info: 'CWFlow.Hairclip.Glue.Z3D.zoneIIICore_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Z3D.zoneIIICore_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff₈' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff₈

end CWFlow.Hairclip.Glue
