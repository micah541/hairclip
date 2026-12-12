import CWFlow.Hairclip.Glue.EndgameCanon5
import CWFlow.Hairclip.Glue.PropUCanon

/-!
# EndgameCanon6: `endgame_handOff₆`, the endgame with Prop. U, launch and late-open discharged (TAKEOVER LU_M11)

`Glue.endgame_handOff''''` (`EndgameCanon5.lean`) with

* `NumU := LemmaU.PU.NumUCanonOC` (the Lemma U certificate premise), `hUc` by `M11.uCrude_bsCanonC`
  (`LemmaU.PU.M9.uCrude_holdsC`, Prop. U proved);
* the antecedent `launch_statement` of its conclusion by `M11.launch_bsCanonC` (`launch_of_canonO`);
* the antecedent `late_open_statement` by `Zone3V2.LO.late_open_bsCanon`, whose U-crude premise is
  `M11.uCrude_bsCanonC` and whose U-fine premise `ZG.UFineObl` is `M11.uFineObl_bsCanon` (from
  `LemmaU.PU.M9.uFine_holdsC`); its trajectory premises (`hJB`, `hO`, `hD5`, `hZ3`, `hRN`) are produced exactly as
  in `endgame_handOff''''` (flux obligation, Lemma N, `ZoneIIIData`).

New premise relative to `endgame_handOff''''`: `hF : Zone3V2.HandOffFar ϑ θend` (the far-order hand-off
hypothesis, approved Dec 9; consumed by B4 open). Gone: `NumU`/`hNum` (replaced by `NumUCanonOC`), `hUc`, and the two
antecedents of the conclusion. The conclusion is unconditional.

## Remaining premises of `endgame_handOff₆`
**Analysis (trajectory-level, open):** `hZ : ∀ τm P, ModPath … → ∀ σ ≥ τ₁, σ < τ_mod, BS(σ) → ZoneIIIData (bsCanon …) σ`.
**Flow:** `hγM : MaxCDF Tmax γ`, `hsymT`.
**Hand-off (step 4):** `H : HandOffWith …`, `hl1 : P₁.lam ≤ 6.75e-5`, `ht₀`, `h01`, `h1`, `hF : HandOffFar ϑ θend`.
**Certificates:** as `endgame_handOff''''` plus `hNum : NumUCanonOC`.
Records `writeup/lean_wp/TAKEOVER/LU_M11/`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **The endgame with Prop. U, launch and late-open discharged.** Premises classified in the module docstring;
the only open analysis premise is `hZ` (`ZoneIIIData`). -/
theorem endgame_handOff₆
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
    -- analysis (open): zone III, for every modulation path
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
  obtain ⟨τm, P, hP, hlt, hsol, ht1, hrest⟩ :=
    endgame_handOff'''' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hDPC hC hNE hMod hE02 hMH hGC hGP
      hTE hCN hSP hSW hHJW hND1 hND2 hγM hsymT ht₀ h01 h1 H hl1 hNum
      (fun τm P _ => M11.uCrude_bsCanonC S D.toSlowData γ θtip _ τ₁) hZ
  have hMP : ModPath S D t₀ Tmax γ θtip τ₁ P₁ τm P := ⟨hP, hlt, hsol⟩
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, hI⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have ht : P₁.t ∈ Iend t₀ (Tmax : EReal) := hI P₁.t h01 h1
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  -- trajectory premises, as in `endgame_handOff''''`
  have hJB := Traj.trajObligationJB_bsCanon (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym htip hlt hsol hNE hMod.numT hE02 hMod.spec hMH hP H
    (FluxM.fluxObligation_bsCanon hγ hsym hlt hsol hN hR hTE hCN hSP hSW)
  have hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      A4.OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2 := by
    intro σ hσ hle hBS
    exact LN.outer_bsCanon hlt hsol hγ hsym hN htip hNE hE02 hMod.spec hMH hP H
      (lbarPeakK_bsConsts lbarPeak_A15 τ₁ hairK) (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ) hairK_Bh hle hσ hBS
      (hZ τm P hMP σ hσ hle hBS).intIII
  have hD5 := fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).d5a
  have hZ3 := fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).boxIII
  have hRN := fun σ hσ hle hBS => (hZ τm P hMP σ hσ hle hBS).ramp
  -- U-fine obligation from Prop. U-fine
  have hUF := M11.uFineObl_bsCanon hlt hsol hγ hsym hN hR hCore hTE hNE hCN hDPC hDP hND1 hND2 hE02 hMod.spec
    hMH hP H hHJW hJB hD5 hO hZ3 hRN hNum
  -- late open
  have hLO := Zone3V2.LO.late_open_bsCanon S D (Iend t₀ (Tmax : EReal)) γ θtip τ₁ τm P u θ h ϑ θend hγ hsym hN hR
    hCore hTE hNE hCN hDPC hDP hND1 hND2 hE02 hMod.spec hMH hHJW H hP ht hlt hsol hF hJB hD5 hO hZ3 hRN
    (M11.uCrude_bsCanonC S D.toSlowData γ θtip _ τ₁) hNum hUF
  exact ⟨τm, P, hP, hlt, hsol, ht1, hrest (M11.launch_bsCanonC _ τ₁) hLO⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff₆' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff₆

end CWFlow.Hairclip.Glue
