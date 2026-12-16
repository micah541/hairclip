import CWFlow.Hairclip.Z3D.Core
import CWFlow.Hairclip.C1.Gamma0

/-!
# M-H (light): Top-level certificate, initial-closure, and hand-off statement layer

Light-side packaging for `CWFlow.HairclipMain`:
* `Main.Certs`: bundles ONLY the 21 fixed-number certificate premises of `Glue.endgame_handOff₈`
  (zero trajectory, flow, or analysis hypotheses).
* `Main.ClosureSigns`: the IVT opposite-sign condition on `C1.closureInt` over `[b2_lo_q, b2_hi_q]`.
* `Main.Step4HandOff`: the step-4 hand-off bundle at some time `P₁.t ∈ (0, Tstar)` (note `(H6)` is
  discharged unconditionally in `HairclipMain` by `HairclipGlue.H6_at_time_of_maximal`).
* `Main.endgame_of_certs`: thin wrapper invoking `Glue.endgame_handOff₈`.
-/

open Set
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- Fixed-number certificate bundle for `Glue.endgame_handOff₈` (21 fields; zero trajectory/flow facts). -/
structure Certs (S : Shrinker) (D : SlowData6) (Bf : Finset ℝ) : Prop where
  /-- S1 tip profile enclosure (`M1Tip`). -/
  hN : Hairclip.Num.TipS S
  /-- Shrinker arm end enclosure (`RegOpenField`). -/
  hA : ArmEndS S
  /-- Shrinker arm ramp enclosure (`RegOpenField`). -/
  hR : ArmRampS S
  /-- Shrinker core enclosure (`RegOpenField`). -/
  hCore : ArmCoreS S
  /-- `D`-profile derivative bounds (`SA/Hyp`). -/
  hDP : SA.DProfFacts D.toSlowData
  /-- `D`-profile bounds in `-sigmaTip` ray coordinates (`SAD1/ChartTrue`). -/
  hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData
  /-- Cell table certificate `A15` on `Cells.totS` (`Cells/Statement`). -/
  hC : Cells.CellsCert Cells.totS Cells.A15.table
  /-- Eigenmode / inner weight certificate (`EIS/NumW`). -/
  hNE : NumEIW S eiC
  /-- Modulation spectral / numerical certificate (`ModM/ContSetM`). -/
  hMod : ModM.ModNum S D.toSlowData (BU1 S)
  /-- `E02` spectral certificate (`E02S/Statement`). -/
  hE02 : E02Num S D.toSlowData e02C
  /-- Hair-mode spectral certificate (`ModM/E02Block2`). -/
  hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf
  /-- GS2 boot cell certificate (`GS2Boot`). -/
  hGC : GS2Cells S D.toSlowData
  /-- GS2 sup certificate (`GS2Boot`). -/
  hGP : GS2Sups S D.toSlowData
  /-- Tip ray enclosure (`TipEncl`). -/
  hTE : SA.D1.TR.TipEncl S
  /-- Chart numeral bounds (`TipRay/ChartNum`). -/
  hCN : TipRay.ChartNum S D.toSlowData
  /-- Shell profile numerics (`FluxM/Num`). -/
  hSP : FluxM.ShellProfNum S D.toSlowData5
  /-- Flux shell window certificate (`Flux3/Window`). -/
  hSW : Flux3.FluxShellNumW S D.toSlowData (BU1 S)
  /-- HJW envelope certificate (`HJW/Defs`). -/
  hHJW : HJW.HJWCert
  /-- `D1` tip-ray norm certificate (`SAD1/NumD1`). -/
  hND1 : SA.D1.NumD1.NumD1
  /-- `D1` L² certificate (`SAD1/NumD1L2`). -/
  hND2 : SA.D1.NumD1L2.NumD1L2
  /-- Lemma U canonical outer-consistent certificate bundle (`LemmaU/PUQLinkC`). -/
  hNum : LemmaU.PU.NumUCanonOC

/-- Opposite-sign IVT hypothesis on `C1.closureInt` over `[C1.b2_lo_q, C1.b2_hi_q]`. -/
def ClosureSigns : Prop :=
  (C1.closureInt C1.b2_lo_q ≤ 0 ∧ 0 ≤ C1.closureInt C1.b2_hi_q) ∨
  (C1.closureInt C1.b2_hi_q ≤ 0 ∧ 0 ≤ C1.closureInt C1.b2_lo_q)

/-- Step-4 hand-off premises for a flow `γ(t, θ)` on `[0, Tstar)` at some positive time `P₁.t`.
Notice `(H6)` (`Step3.H6`) is provided separately by `HairclipGlue.H6_at_time_of_maximal`. -/
def Step4HandOff (S : Shrinker) (D : SlowData6) (Tstar : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop :=
  ∃ (P₁ : FramePt) (u θ h ϑ : ℝ → ℝ) (θend : ℝ),
    0 < P₁.t ∧ ENNReal.ofReal P₁.t < Tstar ∧ P₁.lam ≤ 6.75e-5 ∧
    Zone3V2.HandOffFar ϑ θend ∧
    (Step3.H6 (fun θ' => γ (P₁.t, θ')) 0 → HandOffWith S D.toSlowData γ 0 P₁ u θ h ϑ θend)

/-- Endgame theorem packaged against `Main.Certs`. -/
theorem endgame_of_certs
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {Bf : Finset ℝ}
    (hCerts : Certs S D Bf)
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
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
          T' - (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 ≤ 2.1e-17 :=
  Glue.endgame_handOff₈ S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend
    hCerts.hN hCerts.hA hCerts.hR hCerts.hCore hCerts.hDP hCerts.hDPC hCerts.hC
    hCerts.hNE hCerts.hMod hCerts.hE02 hCerts.hMH hCerts.hGC hCerts.hGP
    hCerts.hTE hCerts.hCN hCerts.hSP hCerts.hSW hCerts.hHJW hCerts.hND1 hCerts.hND2
    hCerts.hNum hγM hsymT ht₀ h01 h1 H hl1 hF

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Main.endgame_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_certs

end CWFlow.Hairclip.Main
