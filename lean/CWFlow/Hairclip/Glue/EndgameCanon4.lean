import CWFlow.Hairclip.Glue.EndgameCanon3B
import CWFlow.Hairclip.FluxM.Canon

/-!
# EndgameCanon4: `endgame_handOff'''` — the endgame with the flux interface discharged (TAKEOVER wave 3B)

`Glue.endgame_handOff''` (`EndgameCanon3B.lean`) with its first inner antecedent `Traj.FluxObligation …` removed:
it is proved by `FluxM.fluxObligation_bsCanon` (DESIGN1 F7) from four new fixed-number premises, named plainly:

* `hTE : TipEncl S` — the certified enclosure of `σ_tip` (`s1chart.py`);
* `hCN : ChartNum S D` — the chart block (`n1_chart.py`, chart addendum, `chart4_shell.py`);
* `hSP : ShellProfNum S D` — the shell profile integrals (`chart4_shell.json`, W3P);
* `hSW : FluxShellNumW S D (BU1 S)` — the flux coefficient sups on `OR` and `W(57)` (`flux2_coef.json`).

The antecedents left inside the conclusion are `launch_statement`, `improve_statement`, `late_open_statement`.
No sorry/admit/axiom/native_decide.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **The endgame at the concrete constants with the flux data proved.** -/
theorem endgame_handOff'''
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {NumU : Prop} {Bf : Finset ℝ}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S) (hCore : ArmCoreS S)
    (hDP : SA.DProfFacts D.toSlowData)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table) (hNum : NumU)
    (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hE02 : E02Num S D.toSlowData e02C) (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (hTE : SA.D1.TR.TipEncl S) (hCN : TipRay.ChartNum S D.toSlowData)
    (hSP : FluxM.ShellProfNum S D.toSlowData5) (hSW : Flux3.FluxShellNumW S D.toSlowData (BU1 S))
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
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
    endgame_handOff'' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hC hNum hNE hMod hE02 hMH hGC hGP hγM
      hsymT ht₀ h01 h1 H hl1
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  refine ⟨τm, P, hP, hlt, hsol, ht1, fun hL hIm hLO => hrest ?_ hL hIm hLO⟩
  exact FluxM.fluxObligation_bsCanon hγ hsym hlt hsol hN hR hTE hCN hSP hSW

/-! ### Axiom check -/

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff'''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff'''

end CWFlow.Hairclip.Glue
