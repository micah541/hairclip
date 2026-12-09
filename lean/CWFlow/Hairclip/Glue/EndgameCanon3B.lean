import CWFlow.Hairclip.Glue.EndgameCanon2
import CWFlow.Hairclip.Traj.TrajCanon

/-!
# EndgameCanon3, step B: `endgame_handOff''` (TAKEOVER wave 2B; review R_W1D §4.3 step B)

`Glue.endgame_handOff'` at the concrete constants `T := Cells.A15.table`, `totS := Cells.totS`, `K₀ := hairK`, with
the inner antecedent `Cells.TrajObligation …` **replaced by** the flux interface `Traj.FluxObligation …`
(`Traj/TrajCanon.lean`).

Premises dropped against `endgame_handOff'`: `hT` (`tableCheck_A15`), `hJ` (`totS_jointScaling`), `hLP`
(`lbarPeak_A15`), `hEh`, `hK6`, `hC0` (`hairK_Eh_pos`, `hairK_K6`, `hairK_C0`), and the free `K₀`, `T`, `totS`.
Premises added: `hE02 : E02Num`, `hMH : ModHairNum2 … Bf` (the fixed-number premises of `lamRate_le` /
`alphaODE_wSl` not contained in `hMod`; `NumEIT` and `NumSpectral` are `hMod.numT`, `hMod.spec`).

Step A (`endgame_handOff_JB`, the `TrajObligationJB` form at general `K₀`, `totS`) is in `Glue/EndgameCanon3.lean`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **The endgame at the concrete constants** (`A15`, `Cells.totS`, `hairK`), with `TrajObligation` reduced to the
flux interface. The antecedents left inside the conclusion are `FluxObligation`, `launch_statement`,
`improve_statement`, `late_open_statement`. -/
theorem endgame_handOff''
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {NumU : Prop} {Bf : Finset ℝ}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S) (hCore : ArmCoreS S)
    (hDP : SA.DProfFacts D.toSlowData)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table) (hNum : NumU)
    (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hE02 : E02Num S D.toSlowData e02C) (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (Traj.FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) hairFlux →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) →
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
    endgame_handOff' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hairK Cells.A15.table Cells.totS hN hA hR hairK_Eh_pos
      hairK_K6 hairK_C0 hDP Cells.tableCheck_A15 hC Cells.totS_jointScaling hNum hCore hNE hMod hGC hGP
      lbarPeak_A15 hγM hsymT ht₀ h01 h1 H hl1
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  refine ⟨τm, P, hP, hlt, hsol, ht1, fun hFl hL hIm hLO => hrest ?_ hL hIm hLO⟩
  exact Traj.trajObligation_bsCanon_of_flux hγ hsym hMod.tip hN hR hCore hlt hsol hNE hMod.numT hE02 hMod.spec
    hMH hC hP H hFl hIm

/-! ### Axiom check -/

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff''

end CWFlow.Hairclip.Glue
