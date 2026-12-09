import CWFlow.Hairclip.Glue.EndgameCanon2
import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.Traj.TrajInit

/-!
# EndgameCanon3, step A: `endgame_handOff_JB` (TAKEOVER wave 2B; review R_W1D §4.3 step A)

`Glue.endgame_handOff'` (`EndgameCanon2.lean`) at the production table `T := Cells.A15.table` (general `totS`,
general `K₀`), with

* the inner antecedent `Cells.TrajObligation …` replaced by the weaker `Traj.TrajObligationJB …` (`Jet810` and the
  BeBox row `Be0` added to the window antecedent), and
* the premises `hT` (`tableCheck_A15`) and `hLP` (`lbarPeak_A15`) dropped.

Everything else is verbatim. Proof: run `endgame_handOff'`, then rebuild `TrajObligation` from `TrajObligationJB`
by the jet induction (`trajObligation_bsCanon_of_jet`) and the BeBox induction (`trajObligationJ_bsCanon_of_be`,
which consumes `improve_statement`, already an antecedent of the conclusion), with the `τ₁` data from the hand-off
(`hinitJet_bsCanon`, `exists_trajHyp_τ₁_A15`). This is the composition of R_W1D §3.1.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **`endgame_handOff'` at `A15` with `TrajObligation` weakened to `TrajObligationJB`.** The remaining antecedents
inside the conclusion are `TrajObligationJB`, `launch_statement`, `improve_statement`, `late_open_statement`. -/
theorem endgame_handOff_JB
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hC : Cells.CellsCert totS Cells.A15.table) (hJ : Cells.JointScaling totS) (hNum : NumU)
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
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
      (Traj.TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
          (toWithTop τm) Cells.A15.table totS →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ K₀) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) →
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
    endgame_handOff' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend K₀ Cells.A15.table totS hN hA hR hEh hK6 hC0 hDP
      Cells.tableCheck_A15 hC hJ hNum hCore hNE hMod hGC hGP lbarPeak_A15 hγM hsymT ht₀ h01 h1 H hl1
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  refine ⟨τm, P, hP, hlt, hsol, ht1, fun hOJB hL hIm hLO => hrest ?_ hL hIm hLO⟩
  exact Traj.trajObligation_bsCanon_of_jet hγ hsym hMod.tip hNE hlt hsol Cells.tableCheck_A15 hC hJ lbarPeak_A15
    (Traj.hinitJet_bsCanon hP H)
    (Traj.trajObligationJ_bsCanon_of_be hγ hsym hMod.tip hN hR hCore hlt hsol Cells.tableCheck_A15 hC hJ
      (Traj.exists_trajHyp_τ₁_A15 hMod.tip hP H totS) hIm hOJB)

/-! ### Axiom check -/

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff_JB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff_JB

end CWFlow.Hairclip.Glue
