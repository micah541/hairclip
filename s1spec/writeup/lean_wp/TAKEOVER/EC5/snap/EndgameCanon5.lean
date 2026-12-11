import CWFlow.Hairclip.Glue.EndgameCanon4
import CWFlow.Hairclip.Glue.A4Wire
import CWFlow.Hairclip.Glue.LemmaNCanon

/-!
# EndgameCanon5: `endgame_handOff''''`, the composed endgame (TAKEOVER EC5; review `R_A4` §3, F-1, F-2)

`Glue.endgame_handOff'''` (`EndgameCanon4.lean`) with its inner antecedent `improve_statement` discharged by
`Glue.A4.improve_bsCanon_hair`, whose own premises are produced as follows:

* `hJB : TrajObligationJB … A15 totS` by `Traj.trajObligationJB_bsCanon` applied to
  `FluxM.fluxObligation_bsCanon` (at `K₀ = hairK`);
* `hO : OuterAt … N2supR2` (Lemma N) by `LN.outer_bsCanon`, from the zone-III integral field of `ZoneIIIData`;
* `hD5 : SAGapsD5a`, `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` from `ZoneIIIData` (F-2).

`τm`, `P` are produced existentially by `endgame_handOff'''`, so the open trajectory premises (`hZ`, `hUc`) are
stated **for every `(τm, P)` satisfying the modulation path conditions `ModPath`** (the conjunction of `hP`, `hlt`,
`hsol` of `endgame_handOff'''`, verbatim), exactly as `hsymT` is stated for every `T'` (review F-1).

## `ZoneIIIData` (F-2)
The five D5a-type premises, verbatim, as one `Prop` (a structure = a conjunction with named fields):
`seg3`, `box_out` (= `A4.SAGapsD5a`), `boxIII` (= `LemmaU.zoneIIIBox_input`), `ramp` (= `LemmaU.rampNorms_input`),
`intIII` (= the premise `hZ3` of `LN.outer_bsCanon`, budget `LN.nIIIneed`). It has no Lean producer yet
(design: D5a from member B4 + (H5)).

## Remaining premises of `endgame_handOff''''`, classified
**Analysis (trajectory-level, open):**
* `hZ : ∀ τm P, ModPath … → ∀ σ ≥ τ₁, σ < τ_mod, BS(σ) → ZoneIIIData (bsCanon …) σ` (D5a + Lemma N zone III);
* `hUc : ∀ τm P, ModPath … → LemmaU.uCrude_statement NumU … (bsCanon …) (bsConsts A15 τ₁ hairK)` together with
  `hNum : NumU` (Prop. U; `NumU` is a free `Prop`, so `hUc` + `hNum` is an analysis premise, review F-3).

**Flow (analysis input, from step 4 / Lean continuation):** `hγM : MaxCDF Tmax γ`, the symmetry `hsymT`.

**Hand-off (step 4):** `H : HandOffWith …`, `hl1 : P₁.lam ≤ 6.75e-5`, times `ht₀ : 0 ≤ t₀`, `h01 : t₀ < P₁.t`,
`h1 : ofReal P₁.t < Tmax`.

**Certificates (fixed-function facts):** `Num.TipS`, `ArmEndS`, `ArmRampS`, `ArmCoreS`, `DProfFacts D`,
`DProfFactsC (−σ_tip) D`, `CellsCert totS A15`, `NumEIW`, `ModNum`, `E02Num`, `ModHairNum2`, `GS2Cells`,
`GS2Sups`, `TipEncl`, `ChartNum`, `ShellProfNum`, `FluxShellNumW`, `HJW.HJWCert`, `NumD1`, `NumD1L2`.
(`HJWCert` also contains structural content, review R_A F-2.)

**Antecedents left inside the conclusion:** `LemmaU.launch_statement`, `late_open_statement`.

Gone relative to `endgame_handOff'''`: `improve_statement`; relative to A4: `hJB`, `hO`, `hD5`, `hZ3`, `hRN`.
No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/EC5/`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **Zone-III data (D5a + Lemma N zone III)** on `[B.τ₁, σ]`: the five D5a-type premises, verbatim.
`seg3`, `box_out` = `A4.SAGapsD5a`; `boxIII` = `LemmaU.zoneIIIBox_input`; `ramp` = `LemmaU.rampNorms_input`;
`intIII` = the zone-III integral premise of `LN.outer_bsCanon` (budget `LN.nIIIneed`). -/
structure ZoneIIIData (B : BSData) (σ : ℝ) : Prop where
  seg3 : ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (60 : ℝ) 350, rChi * B.lam1 ≤ B.lam τ * y →
    SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (350 : ℝ) 700, SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  boxIII : LemmaU.zoneIIIBox_input B σ
  ramp : LemmaU.rampNorms_input B σ
  intIII : ∀ τ ∈ Icc B.τ₁ σ, ∀ k : Fin 3,
    ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ LN.nIIIneed k

theorem ZoneIIIData.d5a {B : BSData} {σ : ℝ} (h : ZoneIIIData B σ) : A4.SAGapsD5a B σ :=
  ⟨h.seg3, h.box_out⟩

/-- **The modulation path conditions** of `endgame_handOff'''` (its `hP`, `hlt`, `hsol`, verbatim). -/
def ModPath (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P₁ : FramePt)
    (τm : EReal) (P : ℝ → P4) : Prop :=
  toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
    ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ

/-- **The composed endgame.** `endgame_handOff'''` with `improve_statement` discharged (A4 + flux + Lemma N);
premises classified in the module docstring. The antecedents left in the conclusion are `launch_statement` and
`late_open_statement`. -/
theorem endgame_handOff''''
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {NumU : Prop} {Bf : Finset ℝ}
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
    -- flow
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    -- hand-off
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5)
    -- analysis (open): Prop. U and zone III, for every modulation path
    (hNum : NumU)
    (hUc : ∀ (τm : EReal) (P : ℝ → P4), ModPath S D t₀ Tmax γ θtip τ₁ P₁ τm P →
      LemmaU.uCrude_statement NumU S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK))
    (hZ : ∀ (τm : EReal) (P : ℝ → P4), ModPath S D t₀ Tmax γ θtip τ₁ P₁ τm P →
      ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
        Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
        ZoneIIIData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) →
        ∃ (T' : ℝ) (pstar : ℂ),
          EndgameConclusionL Tmax
              (physEnd τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))) γ
              (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1
              (lamP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
                (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam)
              (pP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
                (xiOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)))
              (hairclipConsts 0.52 (0.0036 / P₁.lam)) T' pstar ∧
            T' - (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 ≤ 2.1e-17) := by
  obtain ⟨τm, P, hP, hlt, hsol, ht1, hrest⟩ :=
    endgame_handOff''' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hC hNum hNE hMod hE02 hMH hGC hGP
      hTE hCN hSP hSW hγM hsymT ht₀ h01 h1 H hl1
  have hMP : ModPath S D t₀ Tmax γ θtip τ₁ P₁ τm P := ⟨hP, hlt, hsol⟩
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  -- `TrajObligationJB` from the flux obligation
  have hJB := Traj.trajObligationJB_bsCanon (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym htip hlt hsol hNE hMod.numT hE02 hMod.spec hMH hP H
    (FluxM.fluxObligation_bsCanon hγ hsym hlt hsol hN hR hTE hCN hSP hSW)
  -- Lemma N (`hO`) from the zone-III integral field
  have hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      A4.OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2 := by
    intro σ hσ hle hBS
    exact LN.outer_bsCanon hlt hsol hγ hsym hN htip hNE hE02 hMod.spec hMH hP H
      (lbarPeakK_bsConsts lbarPeak_A15 τ₁ hairK) (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ) hairK_Bh hle hσ hBS
      (hZ τm P hMP σ hσ hle hBS).intIII
  have hIm := A4.improve_bsCanon_hair hlt hsol hγ hsym hN hR hCore hTE hNE hCN hDPC hDP hND1 hND2 hE02
    hMod.spec hMH hP H hHJW hJB (fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).d5a) hO
    (hUc τm P hMP) hNum (fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).boxIII)
    (fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).ramp)
  exact ⟨τm, P, hP, hlt, hsol, ht1, fun hL hLO => hrest hL hIm hLO⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.ZoneIIIData.d5a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZoneIIIData.d5a

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff''''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff''''

end CWFlow.Hairclip.Glue
