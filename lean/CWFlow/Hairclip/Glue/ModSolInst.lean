import CWFlow.Hairclip.Glue.HandOffDet
import CWFlow.Hairclip.Glue.TipChartExt
import CWFlow.Hairclip.Glue.ChartReg

/-!
# G4/G5: the `modulation_bc` solution clause (`hτm`, `hsol`) for the actual hand-off data

**STATUS: COMPILED (2026-12-07, `PROGRESS_LOG.md` §49):** `lake build CWFlow.Hairclip.Glue.ModSolInst` succeeds;
the `#print axioms` guards pass with `[propext, Classical.choice, Quot.sound]`.

Nearly every bootstrap field theorem for `bsOfMod`/`bsCanon` (and `bootstrapHyp_bsCanon'`,
`Glue/BootstrapCanon2.lean`) takes the standing premises
```
(hP : toFP (P τ₁) = P₁) (hτm : (τ₁ : EReal) < τm)
(hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
  P τ ∈ OMod S D.toSlowData I γ θtip ∧ HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
```
Here they are PRODUCED (with `I = Iend t₀ Tend`) by applying `U1P.modulation_bc` (`U1P/ContSetMod.lean:95`) at the
hand-off point `Q₁ = (t₁, λ₁, ξ₁, α₁)` (`toFP Q₁ = P₁` definitionally):

* `hP₁ : Q₁ ∈ OMod` — `Glue.mem_OMod_handOff` (`Glue/HandOffDet.lean`, §45; via `ModM.subM_point` +
  M2 `exists_regular_handOff`);
* `hc : c_j(Q₁) = 0` — `Glue.cMod_handOff` (`Glue/HandOffInst.lean`, §18);
* `htip : SigmaTipBox S` — the field `ModM.ModNum.tip`.

No premise of `modulation_bc` is left open: it needs no box/`ContSet` premise for the existence part.

The END clause of `modulation_bc` (if the path stays in a `ContSet` `𝔅` and `τm = τr < ⊤`, then `Tend ≠ ⊤` and
`t(τ) → Tend` as `τ ↑ τr`) is carried along verbatim (`exists_modSol_handOff`), specialised to unit M's
`𝔅 = ModM.BmodM S D (Iend t₀ Tend) γ θtip Λ̄` — whose `ContSet` instance `ModM.contSet_BmodM_Iend` now has its
regularity premise discharged by `Glue.hreg_BmodM` (`Glue/TipChartExt.lean`, §45) — (`modEnd_BmodM`), and turned
into the endgame's `P2cEnd` and `hin` inputs for `bsCanon` (`exists_modSol_bsCanon`), given `Tend = ↑Tmax` and
`0 ≤ t₀` (both from `Glue.flowIend_of_maxCDF`, `Glue/FlowIend.lean`).

**Residual premise of the endgame form (G5b, NOT assumed here — it is a hypothesis of the `P2cEnd` implication
inside the conclusion):** the path stays in `BmodM … Λ̄` on the whole modulation interval, for one `Λ̄` with
`Λ̄ ≤ ε_E · B̄²`, `0 ≤ B̄`. `mem_BmodM_of_sol` reduces this, at each `τ`, to `BmodSet` (GS at `P τ`, `ValidityBox`,
`Λ ≤ Λ̄`) and `CoreBoxes` of `wAt (P τ)`; the three other `BmodM` clauses (`t ∈ I`, `λ > 0`, `c_j = 0`) come from
the modulation clause. Those remaining clauses are what the bootstrap members (B1(c), GS, `Λ ≤ L̄ + 2C′`) must give
on `[τ₁, τm)` — the closing argument (bootstrap ⇒ box never fails ⇒ `T_f = T_max`), not attempted here.

Premises (all): flow `IsCDF (Iend t₀ Tend) γ`, `SymAbout (Iend t₀ Tend) γ θtip`; hand-off `HandOffWith … P₁ …`,
`P₁.t ∈ Iend t₀ Tend`; existing fixed-number predicates `ModM.ModNum S D.toSlowData (BU1 S)` and
`EIS.NumEIW S eiC`; `D : SlowData6` (as in `modulation_bc` and `bootstrapHyp_bsCanon'`).
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-- **G4/G5: the `modulation_bc` solution clause at the hand-off.** From the flow, the hand-off with `t₁ ∈ I`
and the fixed-number predicates `ModNum`, `NumEIW`: a modulation path `P` started at the hand-off frame
(`toFP (P τ₁) = P₁`), a maximal time `τm > τ₁`, the solution clause on `[τ₁, τm)` (exactly `hτm`, `hsol` of
`bootstrapHyp_bsCanon'` with `I = Iend t₀ Tend`), the orthogonality `c_j(P τ) = 0` on `[τ₁, τm)`, and the end
clause of `modulation_bc` verbatim. Provenance: `U1P.modulation_bc` with `hP₁ := mem_OMod_handOff`,
`hc := cMod_handOff`, `htip := ModNum.tip`. -/
theorem exists_modSol_handOff (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ)
    (θtip τ₁ : ℝ) {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (hM : ModM.ModNum S D.toSlowData (BU1 S)) (hN : NumEIW S eiC)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (ht : P₁.t ∈ Iend t₀ Tend) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm → ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0) ∧
      ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
        ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
        ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
          Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend) := by
  have H' : HandOffWith S D.toSlowData γ θtip (toFP (P₁.t, P₁.lam, P₁.xi, P₁.alpha)) u θ h ϑ θend := H
  have hO : ((P₁.t, P₁.lam, P₁.xi, P₁.alpha) : P4) ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip :=
    mem_OMod_handOff S D.toSlowData5 hγ hsym hM hN H' ht
  obtain ⟨τm, P, hlt, hP1, hsol, hend⟩ :=
    modulation_bc S D t₀ Tend γ θtip hγ hsym hM.tip τ₁ _ hO (cMod_handOff hM.tip H')
  refine ⟨τm, P, ?_, hlt, fun τ h1 h2 => ⟨(hsol τ h1 h2).1, (hsol τ h1 h2).2.1⟩,
    fun τ h1 h2 => (hsol τ h1 h2).2.2, hend⟩
  rw [hP1]
  rfl

/-- **The end clause on unit M's box.** For the `ContSet` `𝔅 = ModM.BmodM S D (Iend t₀ Tend) γ θtip Λ̄`
(`ModM.contSet_BmodM_Iend`, its `hreg` discharged by `Glue.hreg_BmodM`): if `τm = τr` is finite and the path stays
in `BmodM … Λ̄` on `[τ₁, τr)`, then `Tend ≠ ⊤` and `t(τ) → Tend` as `τ ↑ τr`. Premise `hend` = the last conjunct
of `exists_modSol_handOff` (= of `modulation_bc`); `Λ̄ ≤ ε_E B̄²`, `0 ≤ B̄` are the numeric premises of
`contSet_BmodM_Iend`. -/
theorem modEnd_BmodM (S : Shrinker) (D : SlowData6) {t₀ : ℝ} {Tend : EReal} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {τm : EReal} {P : ℝ → P4}
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (hM : ModM.ModNum S D.toSlowData (BU1 S))
    (hend : ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
        ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
        ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
          Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend))
    {Λbar Bbar : ℝ} (hB0 : 0 ≤ Bbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2) :
    ∀ τr : ℝ, τm = (τr : EReal) →
      (∀ τ ∈ Ico τ₁ τr, P τ ∈ ModM.BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar) →
        Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend) :=
  hend _ _ _ (ModM.contSet_BmodM_Iend S D.toSlowData5 (BU1 S) hM hγ hsym hB0 hΛ
    (hreg_BmodM S D.toSlowData5 hγ hsym subset_rfl))

/-- **Reduction of the G5b residual at one time.** A point of the modulation path (solution clause and
`c_j = 0` at `τ`, from `exists_modSol_handOff`) lies in `BmodM … Λ̄` as soon as `BmodSet` (GS at `P τ`,
`ValidityBox`, `Λ ≤ Λ̄`) and `CoreBoxes` of `wAt (P τ)` hold: `t ∈ I`, `λ > 0` are the `OGS` part of `OMod`. -/
theorem mem_BmodM_of_sol {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ} {Q : P4}
    (hO : Q ∈ OMod S D I γ θtip) (hc : ∀ j : Fin 3, cMod S D γ θtip j Q = 0)
    (hB : Q ∈ BmodSet S D γ θtip Λbar) (hcb : ModM.CoreBoxes S Q.2.2.2 (ModM.wAt S D γ θtip Q)) :
    Q ∈ ModM.BmodM S D I γ θtip Λbar :=
  ⟨hB, hO.1.1, hO.1.2.1, hc, hcb⟩

/-- **The modulation clause + endgame inputs for `bsCanon`.** As `exists_modSol_handOff`, plus, with
`Tend = ↑Tmax` and `0 ≤ t₀` (from `Glue.flowIend_of_maxCDF`), for `B = bsCanon … P …` and
`Dm = durOf τ₁ τm`:
* `hin` of `M1.endgame_of_BS`: `ofReal (tOf B τ) < Tmax` on `modDom τ₁ Dm`;
* `hP2c` of `M1.endgame_of_BS` (`P2cEnd τ₁ Dm (tOf B) Tmax`) CONDITIONAL on the G5b residual: the path stays in
  `ModM.BmodM … Λ̄` on `modDom τ₁ Dm` for some `Λ̄ ≤ ε_E B̄²`, `0 ≤ B̄`. (If `τm = ⊤`, `P2cEnd` is vacuous.)
Provenance: `exists_modSol_handOff`, `modEnd_BmodM`, `Glue.p2cEnd_bsOfMod` (`bsCanon` is `bsOfMod` with chosen
charts), `Glue.tOf_bsOfMod`, `Glue.mem_Iend_coe_ennreal_iff`. -/
theorem exists_modSol_bsCanon (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ)
    (θtip τ₁ : ℝ) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt}
    (hγ : IsCDF (Iend t₀ (Tmax : EReal)) γ) (hsym : SymAbout (Iend t₀ (Tmax : EReal)) γ θtip)
    (hM : ModM.ModNum S D.toSlowData (BU1 S)) (hN : NumEIW S eiC)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (ht : P₁.t ∈ Iend t₀ (Tmax : EReal))
    (ht₀ : 0 ≤ t₀) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm → ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0) ∧
      (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        ENNReal.ofReal (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ) < Tmax) ∧
      ∀ Λbar Bbar : ℝ, 0 ≤ Bbar → Λbar ≤ epsE * Bbar ^ 2 →
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
          P τ ∈ ModM.BmodM S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip Λbar) →
        P2cEnd τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)) Tmax := by
  obtain ⟨τm, P, hP, hlt, hsol, hc, hend⟩ :=
    exists_modSol_handOff S D t₀ (Tmax : EReal) γ θtip τ₁ hγ hsym hM hN H ht
  refine ⟨τm, P, hP, hlt, hsol, hc, fun τ hτ => ?_, fun Λbar Bbar hB0 hΛ hB => ?_⟩
  · have h12 := (mem_modDom_durOf hlt τ).1 hτ
    have hI : (P τ).1 ∈ Iend t₀ (Tmax : EReal) := (hsol τ h12.1 h12.2).1.1.1
    have htOf : tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ = (P τ).1 := tOf_bsOfMod h12.1
    rw [htOf]
    exact ((mem_Iend_coe_ennreal_iff ht₀).1 hI).2
  · have hend' : ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
        ContSet S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip t₀ (Tmax : EReal) 𝔅 cbar αmax →
        ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
          (Tmax : EReal) ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 (Tmax : EReal)) := hend
    exact p2cEnd_bsOfMod hlt hsol hend'
      (ModM.contSet_BmodM_Iend S D.toSlowData5 (BU1 S) hM hγ hsym hB0 hΛ
        (hreg_BmodM S D.toSlowData5 hγ hsym subset_rfl)) hB rfl ht₀

/-- info: 'CWFlow.Hairclip.Glue.exists_modSol_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_modSol_handOff

/-- info: 'CWFlow.Hairclip.Glue.modEnd_BmodM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modEnd_BmodM

/-- info: 'CWFlow.Hairclip.Glue.exists_modSol_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_modSol_bsCanon

end CWFlow.Hairclip.Glue
