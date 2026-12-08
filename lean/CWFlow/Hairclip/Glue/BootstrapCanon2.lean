import CWFlow.Hairclip.Glue.BootstrapCanon
import CWFlow.Hairclip.Glue.GS2Boot

/-!
# M11 of `SCOPE_TIP_BOX.md`: `bootstrapHyp_bsCanon'` — the consolidated bootstrap theorem, tip-box block discharged

**STATUS: COMPILED (2026-12-07, `PROGRESS_LOG.md` §48):** `lake build CWFlow.Hairclip.Glue.BootstrapCanon2`
succeeds; the `#print axioms` guards pass with `[propext, Classical.choice, Quot.sound]`.

`PROGRESS_LOG.md` §47. Pure wiring. `bootstrapHyp_bsCanon'` is `bootstrapHyp_bsCanon` (`Glue/BootstrapCanon.lean`,
§42) with the premises `hB1c`, `hF2`, `hs1`, `hGS2` REPLACED by the theorems that prove them:

* `hB1c` ← `memB1c_τ₁_bsCanon` (`Glue/TipBoxFar.lean`, §46) at `D.toSlowData5`;
* `hF2` ← `memF2_τ₁_bsCanon` (`Glue/InitF2.lean`, §45) at `D.toSlowData5`;
* `hs1` ← `hs1_τ₁_bsCanon` (`Glue/TipBoxFar.lean`, §46) at `D.toSlowData`;
* `hGS2` ← `regOpenGS2_bsCanon_table` (`Glue/GS2Boot.lean`, §47).

New premises (all fixed-number predicates, statements about `S`, `D`, `T` and numbers only): `hCore : ArmCoreS S`
(§46), `hNE : EIS.NumEIW S eiC` (existing), `hMod : ModM.ModNum S D.toSlowData (BU1 S)` (existing),
`hGC : GS2Cells S D.toSlowData`, `hGP : GS2Sups S D.toSlowData`, `hLP : LbarPeak T` (§47). No new `structure …Hyp`,
no statement `def`. **This theorem is now THE single list of the remaining bootstrap obligations.**

## Field table (`B = bsCanon …`)

| field | proved by | residual premise (B) | what discharges it |
|---|---|---|---|
| `start` | `bs_start` | — | — |
| `gap` | `bs_gap` | — (numeric `hEh`) | — |
| `first_touch` | `bs_first_touch` (`Cells.cells_B1`) | `hO : Cells.TrajObligation …` | G4 (pairings ⇒ integrated `TrajHyp.energy`) |
| `init_reg` | `init_reg_of_handOff_flow` | — | — |
| `init_gap` `.b1c` | `memB1c_τ₁_bsCanon` (M4–M6) | — (cert `ArmCoreS`, `NumEIW`, `hDP`) | — |
| `init_gap` `.f2` | `memF2_τ₁_bsCanon` (M7) | — (cert `ModNum`, `NumEIW`) | — |
| `init_gap` `.b2core` | `bsQ_b2core_τ₁_of_s1` + `hs1_τ₁_bsCanon` (M5/M6) | — (cert `ArmCoreS`, `hDP`) | — |
| `init_gap` `.b2E j`, `.b3bc` | `init_gap_far_bsCanon` | — (numeric `hK6`) | — |
| `init_late` | `init_late_of_handOff_launch_flow` | `hL : LemmaU.launch_statement NumU …` (+ `hNum`) | G2 (Lemma launch (a) + (K2)) |
| `improve` | partial (`.b3bc` via `LemmaU.b3bc_improve_of_uCrude`) | `h_improve : improve_statement …` (whole field) | G2, G3, G4, D1 `mod_sups`, `SAHypT` producers, circle-sup boxes at the peak |
| `reg_closed` | `regClosed_bsCanon` | — | — |
| `reg_open` | `regOpen_bsCanon_gs2` + `regOpenGS2_bsCanon_table` (M10) | — (cert `ArmEndS`, `ArmRampS`, `NumEIW`, `GS2Cells`, `GS2Sups`, `LbarPeak`) | — |
| `cont_left` | `contLeft_field_bsCanon` | — | — |
| `cont_right` | `contRight_field_bsCanon` | — | — |
| `late_closed` | `lateClosed_field_bsCanon` | — | — |
| `late_open` | partial (B3U(a) via `LemmaU.memB3Ua_eventually_of_uCrude`) | `h_late_open : late_open_statement …` (whole field) | G2 (U-crude), G8/M20, (F1) Lemma S(A)/D, B4 strict OBounds (D5b/H6, G4) |

Remaining (B) premises: `hO`, `hL`, `h_improve`, `h_late_open`. Remaining (A) premises: flow `IsCDF`/`SymAbout`
(G6a), hand-off `H`/`hP`/`ht` (Cert4 + G6b), `modulation_bc` clause `hτm`/`hsol` (G4/G5; its `det m(P₁) ≠ 0` input is
`det_mMod_handOff`, §45). Remaining (C) fixed-number premises: `hEh`, `hK6`, `hC0`, `hDP`, `hT`, `hC`, `hJ`, `hNum`,
and the OPEN certificate items `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Cells`, `GS2Sups`, `LbarPeak` (no verifier yet),
`NumEIW`, `ModNum` (existing predicates, not re-audited against `certificates/`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS

/-- **`BootstrapHyp` for `bsCanon` with the tip-box block (`hB1c`, `hF2`, `hs1`) and the `reg_open` layer `hGS2`
discharged.** Premise groups: (A) standard global premises (`hN`, `htip`, `hA`, `hR`, `hγ`, `hsym`, `H`, `hP`,
`ht`, `hτm`, `hsol`); (C) fixed-number/certificate facts (`hEh`, `hK6`, `hC0`, `hDP`, `hT`, `hC`, `hJ`, `hNum`, and
`hCore : ArmCoreS S`, `hNE : NumEIW S eiC`, `hMod : ModNum`, `hGC : GS2Cells`, `hGP : GS2Sups`, `hLP : LbarPeak T`);
(B) the OPEN obligations: `hO` (first_touch, G4), `hL` (init_late, G2), `h_improve`, `h_late_open`. -/
theorem bootstrapHyp_bsCanon'
    (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal) (P : ℝ → P4)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop}
    -- (A) shrinker numerics
    (hN : Hairclip.Num.TipS S) (htip : SigmaTipBox S) (hA : ArmEndS S) (hR : ArmRampS S)
    -- (A) flow
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    -- (A) hand-off
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    -- (A) `modulation_bc` solution clause
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    -- (C) fixed numbers / certificates
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS) (hNum : NumU)
    -- (C) fixed numbers for the tip-box block and GS-2
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (hLP : LbarPeak T)
    -- (B) OPEN: first_touch (G4)
    (hO : Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS)
    -- (B) OPEN: init_late (G2, Lemma launch)
    (hL : LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀))
    -- (B) OPEN: improve, late_open (whole fields)
    (h_improve : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) :
    BootstrapHyp (bsBootstrapData S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) :=
  bootstrapHyp_bsCanon S D I γ θtip τ₁ τm P u θ h ϑ θend K₀ T totS hN htip hA hR hγ hsym H hP ht hτm hsol
    hEh hK6 hC0 hDP hT hC hJ hNum hO
    (memB1c_τ₁_bsCanon S hN hR hCore hNE htip D.toSlowData5 hDP hγ hsym H hP ht)
    (memF2_τ₁_bsCanon S D.toSlowData5 hγ hsym hMod hNE H hP ht)
    (hs1_τ₁_bsCanon S hN hR hCore D.toSlowData hDP hγ hsym H hP ht)
    hL
    (regOpenGS2_bsCanon_table S hNE htip D hGC hGP I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K₀ T hLP hτm hsol)
    h_improve h_late_open

/-- **Corollary (`bootstrap_closure` applied):** under the premises of `bootstrapHyp_bsCanon'`, all members hold for
`bsCanon` on `J = modDom τ₁ (durOf τ₁ τm) = [τ₁, τm)`. -/
theorem bsCanon_members'
    (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (τm : EReal) (P : ℝ → P4)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop}
    (hN : Hairclip.Num.TipS S) (htip : SigmaTipBox S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS) (hNum : NumU)
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (hLP : LbarPeak T)
    (hO : Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS)
    (hL : LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀))
    (h_improve : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
      Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts T τ₁ K₀) τ :=
  bsCanon_members S D I γ θtip τ₁ τm P u θ h ϑ θend K₀ T totS hN htip hA hR hγ hsym H hP ht hτm hsol
    hEh hK6 hC0 hDP hT hC hJ hNum hO
    (memB1c_τ₁_bsCanon S hN hR hCore hNE htip D.toSlowData5 hDP hγ hsym H hP ht)
    (memF2_τ₁_bsCanon S D.toSlowData5 hγ hsym hMod hNE H hP ht)
    (hs1_τ₁_bsCanon S hN hR hCore D.toSlowData hDP hγ hsym H hP ht)
    hL
    (regOpenGS2_bsCanon_table S hNE htip D hGC hGP I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K₀ T hLP hτm hsol)
    h_improve h_late_open

/-- info: 'CWFlow.Hairclip.Glue.bootstrapHyp_bsCanon'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootstrapHyp_bsCanon'

/-- info: 'CWFlow.Hairclip.Glue.bsCanon_members'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bsCanon_members'

end CWFlow.Hairclip.Glue
