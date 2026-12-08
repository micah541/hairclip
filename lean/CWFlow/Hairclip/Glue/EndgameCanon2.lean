import CWFlow.Hairclip.Glue.EnergyCanon

/-!
# Far/energy M12: `endgame_handOff'` — the M1 endgame with `far_cover` and `energy` discharged

`SCOPE_FAR_ENERGY.md` §4, module M12. `PROGRESS_LOG.md` §58.

**STATUS: compiled 2026-12-08** (`lake build CWFlow.Hairclip.Glue.EndgameCanon2`, after proof-level repairs; see
`PROGRESS_LOG.md` §58).

`Glue.endgame_handOff` (`EndgameCanon.lean`) has, inside its existential conclusion, six antecedents: the four OPEN
bootstrap premises (`TrajObligation`, `launch_statement`, `improve_statement`, `late_open_statement`) and the two
`Zone3M1Hyp` fields `far_cover`, `energy`. Here the last two are discharged by `FarCoverCanon.far_cover_bsCanon`
(M8) and `EnergyCanon.energy_bsCanon` (M11). Since the members `hMem` they need are produced only inside the
conclusion (from the four open premises), the proof re-runs the proof of `endgame_handOff` (same
`endgameInputs_handOff` witnesses) instead of composing with its statement.

Constants: `Cray = 0.52`, `Kfar = 0.0036/λ₁` (`λ₁ = P₁.lam`), `Crest = 0.52/28`, `L₁ = ∫_0^{2π} |∂_θ γ(t₁, ·)|`,
`Etip = 2E₀` from M10 (depends only on `S`, `D`). Only `Cray`, `Kfar` appear in the conclusion
(`hairclipConsts 0.52 (0.0036 / P₁.lam)`).

Premises: exactly those of `endgame_handOff` minus the free constants and their sign conditions. No new premise.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **`endgame_handOff` with `far_cover` and `energy` discharged.** The remaining antecedents inside the conclusion
are exactly the four OPEN bootstrap premises `TrajObligation`, `launch_statement`, `improve_statement`,
`late_open_statement` (for the produced `τm`, `P`). -/
theorem endgame_handOff'
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS) (hNum : NumU)
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (hLP : LbarPeak T)
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
          (toWithTop τm) T totS →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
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
  obtain ⟨Etip, hEt, hEn⟩ := EnergyCanon.energy_bsCanon S hN hNE D hGC hGP hMod.tip hCore
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, hI⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have ht : P₁.t ∈ Iend t₀ (Tmax : EReal) := hI P₁.t h01 h1
  obtain ⟨τm, P, hP, hlt, hsol, hin, hrest⟩ :=
    endgameInputs_handOff S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend K₀ T totS hN hA hR hEh hK6 hC0 hDP hT hC hJ
      hNum hCore hNE hMod hGC hGP hLP hγ hsym ht₀ H ht
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hBP1 : B.P τ₁ = P₁ := (bsOfMod_P_of_le le_rfl).trans hP
  have ht1 : B.t1 = P₁.t := by show (B.P τ₁).t = _; rw [hBP1]
  refine ⟨τm, P, hP, hlt, hsol, ht1, fun hO hL hIm hLO => ?_⟩
  obtain ⟨hMem, -, hP2c⟩ := hrest hO hL hIm hLO
  have hDm := durOf_pos hlt
  have hgs2 : ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), GSWith S ((B.P τ).curve γ) θtip XS 5.40e-4 0.0410 := by
    intro τ hτ
    have h12 := (mem_modDom_durOf_iff_withTop hlt τ).1 hτ
    exact regOpenGS2_bsCanon_table S hNE hMod.tip D hGC hGP _ γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K₀ T hLP hlt
      hsol τ h12.1 h12.2 fun s hs => hMem s (Icc_sub_modDom hDm hτ hs)
  have hlam1 : B.lam1 = P₁.lam := by show (B.P τ₁).lam = _; rw [hBP1]
  have hl1p : 0 < P₁.lam := by rw [← hlam1]; exact lam1_pos_of_handOff (handOffId_bsCanon hP) H
  have hK : 0.0036 / B.lam1 ≤ 0.0036 / P₁.lam := by rw [hlam1]
  have hKL := lbarPeakK_bsConsts hLP τ₁ K₀
  have hfar := FarCoverCanon.far_cover_bsCanon S hN hNE D hGC hGP _ γ θtip hγ hsym hMod.tip τ₁ τm P u θ h ϑ θend
    _ hKL hlt hsol hP H hMem (Cray := 0.52) le_rfl hK
  have hen := hEn _ γ θtip hγ hsym τ₁ τm P u θ h ϑ θend _ hKL hlt hsol hP H hMem hK
  have hZ : Zone3.Zone3M1Hyp S γ θtip B (durOf τ₁ τm) Etip (0.52 / 28) 0.52 (0.0036 / P₁.lam)
      (∫ θ' in (0 : ℝ)..2 * Real.pi, ‖deriv (fun x => γ (B.t1, x)) θ'‖) := ⟨hgs2, hfar, hen⟩
  have ht1p : 0 < B.t1 := by
    rw [ht1]; exact lt_of_le_of_lt ht₀ ((mem_Iend_coe_ennreal_iff ht₀).1 ht).1
  have hl1' : B.lam1 ≤ 6.75e-5 := by rw [hlam1]; exact hl1
  obtain ⟨T', pstar, hEnd, hT', -⟩ := Zone3.m1Inputs_of_BS hN hγM hDm (lam_pos_bsOfMod hlt hsol)
    (frameLaw_bsOfMod hlt hsol) hMem hZ hin hP2c ht1p hl1' hEt (by norm_num) (by norm_num) (div_pos (by norm_num) hl1p).le
  exact ⟨T', pstar, hEnd, hT'⟩

/-! ### Axiom check -/

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff'

end CWFlow.Hairclip.Glue
