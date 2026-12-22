import CWFlow.Hairclip.Z3D.Core
import CWFlow.Hairclip.C1.Gamma0

/-!
# M-H (light): Top-level certificate (`Cert1`–`Cert3`), initial-closure, and hand-off statement layer

Light-side packaging for `CWFlow.HairclipMain` matching Theorem 1.1 (`paper/hairclip.tex`):
* `Main.Cert1_ShrinkerS1`: shrinker `S₁` profile/arm/chart enclosures and `D` profile/regularity facts.
* `Main.Cert2_LinearCoercivity`: direct linear coercivity (`NumSpectral`), modulation `8×8` Gram/loop
  bounds (`NumMod`, `NumModE0`, `NumNl0`), and intermediate envelope constants (`HJWCert`).
* `Main.Cert3_PointwiseTables`: Step-3 pointwise/window/flux/D1/Lemma-U tables and verifier B&B cells `A15`.
* `Main.certs_of_123`: constructs `Main.Certs` inside Lean — discharging `ModM.ModArith` via
  `ModM.modArith_hair`, the universal nonlinear pairing `ModM.NlPair` via `ModM.nlPair_of_modC3`,
  `SigmaTipBox` via `SA.D1.TR.tipEncl_bounds`, `Continuous D.f3` via `D.f3_cont`, and `0 < e02C.AG_MIN`
  by `norm_num`, with zero duplicate fields across `Cert1`–`Cert3`.
* `Main.ClosureSigns` and `Main.Step4HandOff`: light-side components of `Cert4_Step4Handoff` (note `(H6)`
  is discharged unconditionally in `HairclipMain` by `HairclipGlue.H6_at_time_of_maximal`).
* `Main.endgame_of_certs` and `Main.endgame_of_cert123`: thin wrappers invoking `Glue.endgame_handOff₈`.

**WARNING (tip parameter).** `Cert4_Step4Handoff` / `Main.Step4HandOff` put the tip at parameter `0`. That is FALSE for the real clip, whose tip is at `θ = π`. Use `hairclip_blowupPi` (`CWFlow/HairclipMainPi.lean`, `Main/StatementPi.lean`), which has the hand-off at the true tip `π`.
-/

open Set
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **Cert 1 (`Cert1_ShrinkerS1`)**: shrinker `S₁` profile/arm/chart enclosures and slow-manifold
profile/regularity data `D` (`11` fields; zero duplicate or trajectory assumptions). -/
structure Cert1_ShrinkerS1 (S : Shrinker) (D : SlowData6) (Bf : Finset ℝ) : Prop where
  /-- Tip arclength enclosure `-S.sigmaTip ∈ [tipLo, tipHi]` (`SAD1/ChartTrue`). -/
  hTE : SA.D1.TR.TipEncl S
  /-- `S₁` tip geometry enclosure (`M1Tip`). -/
  hN : Hairclip.Num.TipS S
  /-- `S₁` conical arm end enclosure (`RegOpenField`). -/
  hA : ArmEndS S
  /-- `S₁` arm ramp enclosure (`RegOpenField`). -/
  hR : ArmRampS S
  /-- `S₁` core curvature enclosure (`RegOpenField`). -/
  hCore : ArmCoreS S
  /-- `GS-2` 600-cell `|k|, |k'|` table on `S₁` (`GS2Boot`). -/
  hGC : GS2Cells S D.toSlowData
  /-- `GS-2` profile sups on `[-60.25, 60.25]` (`GS2Boot`). -/
  hGP : GS2Sups S D.toSlowData
  /-- Ray-chart change bounds for `(S₁, D)` (`TipRay/ChartNum`). -/
  hCN : TipRay.ChartNum S D.toSlowData
  /-- `D`-profile derivative bounds at reference shift (`SA/Hyp`). -/
  hDP : SA.DProfFacts D.toSlowData
  /-- `D`-profile bounds at true shift `-S.sigmaTip` (`SAD1/ChartTrue`). -/
  hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData
  /-- Piecewise-`C⁴` regularity of `D.f3` on `(-1, 61)` off finite break set `Bf` (`ModM/NlPairF3`). -/
  hF3R : ModM.F3Reg D.toSlowData Bf

/-- **Cert 2 (`Cert2_LinearCoercivity`)**: direct linear coercivity on `S₁` without Step 2 (`θ`-form
`3×3` Gram certificate, `8×8` modulation Gram/loop bounds, slow-manifold `NumNl0`, and `HJWCert`). -/
structure Cert2_LinearCoercivity (S : Shrinker) (D : SlowData6) : Prop where
  /-- `θ`-form spectral coercivity and projection bounds (`E02S/Hyp`). -/
  hSpec : E02S.NumSpectral S D.toSlowData E02S.e02C
  /-- `8×8` modulation Gram matrix and invertibility/loop bounds (`ModM/Statement`). -/
  hMod : ModM.NumMod S D.toSlowData ModM.modC E02S.e02C
  /-- `E₀` modulation coupling bounds (`ModM/E02Hair`). -/
  hE0M : ModM.NumModE0 S D.toSlowData ModM.modC
  /-- Slow-manifold inner nonlinear coefficients feeding `ModM.nlPair_of_modC3` (`ModM/NlPairFinal`). -/
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  /-- Intermediate Sturm/envelope constants (`HJW/Statement`). -/
  hHJW : HJW.HJWCert

/-- **Cert 3 (`Cert3_PointwiseTables`)**: Step-3 pointwise coefficient tables, outer-ramp flux/shell
tables, `D1` & Lemma-U tables, and the `18,879`-leaf verifier B&B cell table `A15` on `Cells.totS`. -/
structure Cert3_PointwiseTables (S : Shrinker) (D : SlowData6) : Prop where
  /-- Intermediate `E_I` weight bounds (`EIS/NumW`). -/
  hNE : NumEIW S eiC
  /-- Intermediate `E_I` pointwise coefficient tables (`EIS/NumT`). -/
  hNET : NumEIT S D.toSlowData (BU1 S) eiC
  /-- `E₀/E₂` Gårding, cubic, and strip tables (`E02S/Statement`). -/
  hE02 : E02Num S D.toSlowData e02C
  /-- Fixed-function `E`-row modulation fields (`ModM/E0Mod2`). -/
  hFF : ModM.NumModFF S D.toSlowData ModM.modC
  /-- Shell profile numerics for flux lemma v2 (`FluxM/Num`). -/
  hSP : FluxM.ShellProfNum S D.toSlowData5
  /-- Outer-ramp `[57, 60]` flux tables and `W(57)` bound (`Flux3/Window`). -/
  hSW : Flux3.FluxShellNumW S D.toSlowData (BU1 S)
  /-- `D1` tip-ray norm tables (`SAD1/NumD1`). -/
  hND1 : SA.D1.NumD1.NumD1
  /-- `D1` `L²` tables (`SAD1/NumD1L2`). -/
  hND2 : SA.D1.NumD1L2.NumD1L2
  /-- Lemma U canonical outer-consistent certificate bundle (`LemmaU/PUQLinkC`). -/
  hNumU : LemmaU.PU.NumUCanonOC
  /-- Verifier branch-and-bound cell table `A15` on `Cells.totS` (`Cells/Statement`). -/
  hCells : Cells.CellsCert Cells.totS Cells.A15.table

/-- Legacy 21-premise bundle matching `Glue.endgame_handOff₈`'s direct signature (derived from
`Cert1_ShrinkerS1`, `Cert2_LinearCoercivity`, `Cert3_PointwiseTables` by `certs_of_123`). -/
structure Certs (S : Shrinker) (D : SlowData6) (Bf : Finset ℝ) : Prop where
  hN : Hairclip.Num.TipS S
  hA : ArmEndS S
  hR : ArmRampS S
  hCore : ArmCoreS S
  hDP : SA.DProfFacts D.toSlowData
  hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData
  hC : Cells.CellsCert Cells.totS Cells.A15.table
  hNE : NumEIW S eiC
  hMod : ModM.ModNum S D.toSlowData (BU1 S)
  hE02 : E02Num S D.toSlowData e02C
  hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf
  hGC : GS2Cells S D.toSlowData
  hGP : GS2Sups S D.toSlowData
  hTE : SA.D1.TR.TipEncl S
  hCN : TipRay.ChartNum S D.toSlowData
  hSP : FluxM.ShellProfNum S D.toSlowData5
  hSW : Flux3.FluxShellNumW S D.toSlowData (BU1 S)
  hHJW : HJW.HJWCert
  hND1 : SA.D1.NumD1.NumD1
  hND2 : SA.D1.NumD1L2.NumD1L2
  hNum : LemmaU.PU.NumUCanonOC

/-- Derives `Certs` from the deduplicated external boundary `(Cert1, Cert2, Cert3)`, discharging
`ModM.ModArith` (`ModM.modArith_hair`) and `ModM.NlPair` (`ModM.nlPair_of_modC3`) inside Lean. -/
theorem certs_of_123 {S : Shrinker} {D : SlowData6} {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Cert2_LinearCoercivity S D)
    (hC3 : Cert3_PointwiseTables S D) :
    Certs S D Bf := by
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hC1.hTE
  exact
    { hN := hC1.hN
      hA := hC1.hA
      hR := hC1.hR
      hCore := hC1.hCore
      hDP := hC1.hDP
      hDPC := hC1.hDPC
      hC := hC3.hCells
      hNE := hC3.hNE
      hMod :=
        { arith := ModM.modArith_hair
          num := hC2.hMod
          spec := hC2.hSpec
          e0t := hC3.hE02.t
          e0n := hC3.hE02.n
          nl := ModM.nlPair_of_modC3 htip.1 htip.2 hC2.hNl0 hC1.hF3R hC3.hE02.t
          tip := htip
          f3c := D.f3_cont
          agmin := by norm_num [e02C]
          numT := hC3.hNET }
      hE02 := hC3.hE02
      hMH :=
        { num := hC2.hMod
          nl0 := hC2.hNl0
          f3r := hC1.hF3R
          e0m := hC2.hE0M
          numT := hC3.hNET
          f3c := D.f3_cont
          ff := hC3.hFF }
      hGC := hC1.hGC
      hGP := hC1.hGP
      hTE := hC1.hTE
      hCN := hC1.hCN
      hSP := hC3.hSP
      hSW := hC3.hSW
      hHJW := hC2.hHJW
      hND1 := hC3.hND1
      hND2 := hC3.hND2
      hNum := hC3.hNumU }

/-- Opposite-sign IVT hypothesis on `C1.closureInt` over `[C1.b2_lo_q, C1.b2_hi_q]` (`Cert4`). -/
def ClosureSigns : Prop :=
  (C1.closureInt C1.b2_lo_q ≤ 0 ∧ 0 ≤ C1.closureInt C1.b2_hi_q) ∨
  (C1.closureInt C1.b2_hi_q ≤ 0 ∧ 0 ≤ C1.closureInt C1.b2_lo_q)

/-- Step-4 hand-off premises for a flow `γ(t, θ)` on `[0, Tstar)` at some positive time `P₁.t`.
**WARNING: tip parameter `0` here is false for the real clip (tip `π`); see `Main.Step4HandOffPi` in `Main/StatementPi.lean`.**
Notice `(H6)` (`Step3.H6`) is provided separately by `HairclipGlue.H6_at_time_of_maximal`.
@cert file=s1spec/step3nl_v4c_premises/out/step4_clock.json key=fields/Step4.t1_pos/raw raw=4.597857477538968 lit=0 dir=down kind=d -/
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

/-- Endgame theorem packaged directly against `(Cert1_ShrinkerS1, Cert2_LinearCoercivity, Cert3_PointwiseTables)`. -/
theorem endgame_of_cert123
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Cert2_LinearCoercivity S D)
    (hC3 : Cert3_PointwiseTables S D)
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
  endgame_of_certs S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend (certs_of_123 hC1 hC2 hC3)
    hγM hsymT ht₀ h01 h1 H hl1 hF

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Main.certs_of_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certs_of_123

/-- info: 'CWFlow.Hairclip.Main.endgame_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_certs

/-- info: 'CWFlow.Hairclip.Main.endgame_of_cert123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_of_cert123

end CWFlow.Hairclip.Main
