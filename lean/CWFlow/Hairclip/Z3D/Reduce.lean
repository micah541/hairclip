import CWFlow.Hairclip.Z3D.Box
import CWFlow.Hairclip.Glue.EndgameCanon6

/-!
# LU_Z3D (2): `ZoneIIIData` from the zone-III core; `endgame_handOff₇`

`Glue.ZoneIIIData B σ` has five fields. Two of them are now theorems (`Z3D/Box.lean`):

* `seg3` from `boxIII` (+ Lemma dU, `λ ≤ λ₁`, `700 ≤ Ymax`): `Z3D.seg3_of_boxIII`;
* `box_out` from member B3U(b,c) and the new, smaller zone-III input `Z3D.boxOutIII_input`
  (`|f| ≤ 2/5`, `|y f_y| ≤ 9/10` on `y ∈ [350, 700]`, `λy ≥ 253λ₁`): `Z3D.boxOut_of_parts`.

`ZoneIIICore B σ` collects what is left: `boxIII` (= `LemmaU.zoneIIIBox_input`), `boxOutIII`, `ramp`
(= `LemmaU.rampNorms_input`), `intIII` (the Lemma N zone-III integrals, verbatim from `ZoneIIIData`).

* `zoneIIIData_of_core` (generic data, given `BS(σ)` and Lemma dU's inputs);
* `zoneIIIData_bsCanon_of_core` (`bsCanon`; inputs produced as in `A3.sAGaps_of_Z3`);
* `endgame_handOff₇` = `endgame_handOff₆` with `hZ` (→ `ZoneIIIData`) replaced by `hZc` (→ `ZoneIIICore`).

No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/LU_Z3D/`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

namespace Z3D

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj A3

/-- **The zone-III core**: the open part of `ZoneIIIData` after `seg3` and the zones I/II half of `box_out`. -/
structure ZoneIIICore (B : BSData) (σ : ℝ) : Prop where
  boxIII : LemmaU.zoneIIIBox_input B σ
  boxOutIII : boxOutIII_input B σ
  ramp : LemmaU.rampNorms_input B σ
  intIII : ∀ τ ∈ Icc B.τ₁ σ, ∀ k : Fin 3,
    ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ LN.nIIIneed k

/-- **`ZoneIIIData` from the core** (generic data). -/
theorem zoneIIIData_of_core {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {σ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ)
    (hF : LemmaU.frame_input B σ) (hpos : LemmaU.lamPos_input B σ) (hab : LemmaU.modAB_input B σ)
    (hαm : LemmaU.alphaMod_input B σ)
    (hlam : ∀ τ ∈ Icc B.τ₁ σ, B.lam τ ≤ B.lam1) (hY : ∀ τ ∈ Icc B.τ₁ σ, 700 ≤ B.Ymax τ)
    (hC : ZoneIIICore B σ) : ZoneIIIData B σ :=
  ⟨seg3_of_boxIII hF hpos hab hαm hlam hY hC.boxIII,
    boxOut_of_parts (fun τ hτ => (hBS τ hτ).2.1.2.2.2.1) hαm.2.1 hY hC.boxOutIII,
    hC.boxIII, hC.ramp, hC.intIII⟩

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`ZoneIIIData` for `bsCanon` from the core** under `BS(σ)` (Lemma dU's inputs, `λ ≤ λ₁`, `700 ≤ Ymax` produced
as in `A3.sAGaps_of_Z3`). -/
theorem zoneIIIData_bsCanon_of_core (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S) (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hC : ZoneIIICore (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    ZoneIIIData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ := by
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hSR := saReg_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  exact zoneIIIData_of_core hBS (fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw τ hτ).2)
    (fun τ hτ => lam_pos_win hτm hsol hσ hτ)
    (ab_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS)
    ⟨hSR.alpha_smooth, alphaLe_bsCanon hAB hBS,
      alphaMod_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS⟩
    (fun τ hτ => lam_le_win hτm hsol hσ hBS hτ) (fun τ hτ => ymax_win hτm hsol hσ hBS hτ) hC

end canon

end Z3D

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **The endgame with `ZoneIIIData` reduced to its core** (`seg3`, `box_out` proved; `Z3D.ZoneIIICore` open). -/
theorem endgame_handOff₇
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
    (hF : Zone3V2.HandOffFar ϑ θend)
    -- analysis (open): the zone-III core (boxIII, boxOutIII, ramp, intIII), for every modulation path
    (hZc : ∀ (τm : EReal) (P : ℝ → P4), ModPath S D t₀ Tmax γ θtip τ₁ P₁ τm P →
      ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
        Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
        Z3D.ZoneIIICore (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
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
  obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  exact endgame_handOff₆ S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hDPC hC hNE hMod hE02 hMH hGC hGP
    hTE hCN hSP hSW hHJW hND1 hND2 hNum hγM hsymT ht₀ h01 h1 H hl1 hF
    (fun τm P hMP σ hσ hle hBS => Z3D.zoneIIIData_bsCanon_of_core hMP.2.1 hMP.2.2 hγ hsym hN htip hNE hE02
      hMod.spec hMH hMP.1 H (lbarPeakK_bsConsts lbarPeak_A15 τ₁ hairK) (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ)
      hle hσ hBS (hZc τm P hMP σ hσ hle hBS))

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.zoneIIIData_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Z3D.zoneIIIData_of_core

/-- info: 'CWFlow.Hairclip.Glue.Z3D.zoneIIIData_bsCanon_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Z3D.zoneIIIData_bsCanon_of_core

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff₇' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff₇

end CWFlow.Hairclip.Glue
