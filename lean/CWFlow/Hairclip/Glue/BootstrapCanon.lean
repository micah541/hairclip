import CWFlow.Hairclip.Glue.ContField
import CWFlow.Hairclip.Glue.LateClosedInst
import CWFlow.Hairclip.Glue.RegClosedRay
import CWFlow.Hairclip.Glue.RegOpenField
import CWFlow.Hairclip.Glue.InitGapInst

/-!
# G1 consolidation: `BootstrapHyp` for the canonical bootstrap data `bsCanon`

`PROGRESS_LOG.md` §42. **This module is THE single place listing the remaining bootstrap obligations.** It adds no
mathematics: it instantiates `bootstrapHyp_of_fields` (`Glue/BootstrapInst.lean`) at

* `B = bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend` (`Glue/ChartReg.lean`),
* `Ds = D.toSlowData` (`D : SlowData6`), `θ₀ = θtip`,
* `K = Cells.bsConsts T τ₁ K₀` (`B.τ₁ = τ₁` by `rfl`, `bsOfMod_τ₁`), `τmod = toWithTop τm`,

and plugs in every field theorem proved for `bsCanon`. Each field that is still open appears as ONE explicit premise,
in its smallest known reduced form (an existing named statement / layer / member predicate, or the existing named
residual premise of a reduction theorem). No new `structure …Hyp`, no new statement `def`.

## Premises of `bootstrapHyp_bsCanon`

**(A) standard global premises** (shared with every `bsCanon` field theorem):
`hN : Num.TipS S`, `htip : SigmaTipBox S`, `hA : ArmEndS S`, `hR : ArmRampS S` (shrinker numerics; `ArmEndS`,
`ArmRampS` are OPEN certificate items, GAPS "OPEN certificate items: shrinker facts for `reg_open`");
`hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` (flow, G6a); `H : HandOffWith …`, `hP : toFP (P τ₁) = P₁`,
`ht : P₁.t ∈ I` (hand-off, Cert4 + G6b); `hτm`, `hsol` (the solution clause of `U1P.modulation_bc`, G4/G5).

**(C) fixed-number / certificate premises** (statements about fixed numbers or tables only, GAPS rule 1):
`hEh : 0 < Ê^A_j` (gap); `hK6` ((K6): `H₂ + H₂^f ≤ 2Ê^A`); `hC0 : 0 ≤ C0_k`; `hDP : SA.DProfFacts Ds` (`d` tables);
`hT : T.tableCheck = true`, `hC : Cells.CellsCert totS T` (Cert3), `hJ : Cells.JointScaling totS`;
`hNum : NumU` (Lemma U certificate conjunction, a parameter until M10).

**(B) open obligations** — the table below.

## Field table (`B = bsCanon …`)

| field | proved by | residual premise (B) | what would discharge it (GAPS item) |
|---|---|---|---|
| `start` | `bs_start` (inside `bootstrapHyp_of_fields`) | — | — |
| `gap` | `bs_gap` | — (numeric `hEh`) | — |
| `first_touch` | `bs_first_touch` (`Cells.cells_B1` proved) | `hO : Cells.TrajObligation …` | G4 (pairings ⇒ integrated `TrajHyp.energy`) |
| `init_reg` | `init_reg_of_handOff_flow` (ChartReg) | — | — |
| `init_gap` `.b3bc`, `.b2E j` | `init_gap_far_bsCanon` (InitGapInst) | — (numeric `hK6`) | — |
| `init_gap` `.b2core` | `bsQ_b2core_τ₁_of_s1` (`s0, f0, f1` proved, uses `hDP`) | `hs1` (`sup_{[34.25,60]} y\|w″(τ₁)\| ≤ 0.6`) | §32/GAPS 2026-12-07: C²/C³ tip-chart regularity at `t₁` + `closure.py` weighted Sobolev box bounds |
| `init_gap` `.b1c` | α-parts only: `b1c_alpha_τ₁_of_handOff` (not separable: `MemB1c` is one predicate) | `hB1c : MemB1c … τ₁` | same job as `hs1` (`closure.py` box bounds at `t₁`) |
| `init_gap` `.f2` | — | `hF2 : MemF2 … τ₁` | 1e-6-level modulation bound at the hand-off (same job; with `det m(P₁) ≠ 0`) |
| `init_late` | `init_late_of_handOff_launch_flow` (ChartReg; via `LemmaU.init_late_of_launch`) | `hL : LemmaU.launch_statement NumU …` | G2: Lemma launch (a) + (K2) (`SCOPE_LEMMA_U.md` M-items) |
| `improve` | partial only: `.b3bc` by `LemmaU.b3bc_improve_of_uCrude` (needs `uCrude/uFine_statement` + `UInputs`, themselves open) | `h_improve : improve_statement …` (whole field) | G2 (Prop. U, U-fine), G3, G4, D1 `mod_sups` for (F2), `SAHypT` producers for B2′, B1(c) boxes (Cert3 + Sobolev) |
| `reg_closed` | `regClosed_bsCanon` (RegClosedRay) | — | — |
| `reg_open` | `regOpen_bsCanon_gs2` (RegOpenField) | `hGS2 : RegOpenGS2 …` (layer A5, GS-2) | A5: D-region sups of `ψ̂₃, ĥ₂, ψ̂₃′, ĥ₂′`, Λ step on `[8, 10.25]`, chart evenness, `GS_boot_v4c.json` (§41) |
| `cont_left` | `contLeft_field_bsCanon` (ContField) | — | — |
| `cont_right` | `contRight_field_bsCanon` (ContField) | — | — |
| `late_closed` | `lateClosed_field_bsCanon` (LateClosedInst) | — | — |
| `late_open` | partial only: B3U(a) part by `LemmaU.memB3Ua_eventually_of_uCrude` (needs `uCrude_statement`, `UInputs`, `energyCont_input`, open) | `h_late_open : late_open_statement …` (whole field) | G2 (U-crude), G8/M20 (joint energy continuity), (F1) window bound (Lemma S(A)/D), B4 strict OBounds (D5b/H6, `Zone3GeomHyp`, G4) |

Why `improve` and `late_open` enter whole: their proved parts are single components (`.b3bc`; B3U(a)) and the
reductions need premises (`uCrude_statement`, `uFine_statement`, `UInputs`, `energyCont_input`) that are as open as
the field; splitting the field statement into "the rest" would need a new ad hoc statement `def` (forbidden here).

## Argument-shape check
All field theorems instantiate with the same data. Notes: `bsCanon`'s `D` argument is `D.toSlowData` everywhere
(`D : SlowData6` in the ContField/LateClosedInst/RegClosedRay/RegOpenField theorems); `init_reg_of_handOff_flow`,
`init_gap_far_bsCanon`, `bsQ_b2core_τ₁_of_s1`, `init_late_of_handOff_launch_flow` are stated for arbitrary `B` /
`SlowData`, and are used with `HandOffId` from `handOffId_bsCanon hP`. `hK6`, `hC0` are stated on `K₀`; they are
definitionally the same on `Cells.bsConsts T τ₁ K₀` (which changes only `alphaBar`, `Lbar`, `twoC`). No mismatch.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-- **`BootstrapHyp` for `bsCanon`, every proved field wired in.** Premise groups: (A) standard global premises
(`hN`, `htip`, `hA`, `hR`, `hγ`, `hsym`, `H`, `hP`, `ht`, `hτm`, `hsol`); (C) fixed-number/certificate facts (`hEh`,
`hK6`, `hC0`, `hDP`, `hT`, `hC`, `hJ`, `hNum`); (B) the OPEN obligations, one per open field/layer: `hO` (first_touch,
G4), `hB1c`, `hF2`, `hs1` (init_gap residuals), `hL` (init_late, G2), `hGS2` (reg_open layer A5), `h_improve`,
`h_late_open`. See the module docstring for the table. -/
theorem bootstrapHyp_bsCanon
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
    -- (B) OPEN: first_touch (G4)
    (hO : Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS)
    -- (B) OPEN: init_gap residuals (B1(c) box, (F2), B2′ `s1` at τ₁)
    (hB1c : MemB1c S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁)
    (hF2 : MemF2 (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁)
    (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60,
      yOf x * |wD2 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁) x| ≤ 0.6)
    -- (B) OPEN: init_late (G2, Lemma launch)
    (hL : LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀))
    -- (B) OPEN: reg_open layer A5 (GS-2)
    (hGS2 : RegOpenGS2 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    -- (B) OPEN: improve, late_open (whole fields)
    (h_improve : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) :
    BootstrapHyp (bsBootstrapData S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) := by
  have hI : HandOffId (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) P₁ u θ h ϑ θend :=
    handOffId_bsCanon hP
  -- `init_gap`: assemble the seven indices, then `scalar_iff`
  have h_init_gap : init_gap_statement S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) := by
    obtain ⟨hb3, hb2E⟩ := init_gap_far_bsCanon (S := S) (D := D.toSlowData) (Ds := D.toSlowData) (I := I)
      (K := Cells.bsConsts T τ₁ K₀) hP H hγ ht hK6
    refine (scalar_iff (S := S) (Ds := D.toSlowData) (B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (K := Cells.bsConsts T τ₁ K₀) τ₁).1 ?_
    intro i
    rcases i with _ | _ | _ | j | _
    · exact (qB1c_le_one τ₁).2 hB1c
    · exact (qF2_le_one τ₁).2 hF2
    · exact bsQ_b2core_τ₁_of_s1 hI H hγ ht hDP hs1
    · exact hb2E j
    · exact hb3
  exact bootstrapHyp_of_fields hτm hEh hT hC hJ hO
    (init_reg_of_handOff_flow hI H hγ ht)
    h_init_gap
    (init_late_of_handOff_launch_flow hI H hγ ht hL hNum hC0)
    h_improve
    (regClosed_bsCanon S hN D I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend _ hτm hsol)
    (regOpen_bsCanon_gs2 S hN hA hR D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend _ hτm hsol hP H hGS2)
    (contLeft_field_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend _ hτm hsol)
    (contRight_field_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend _ hτm hsol)
    (lateClosed_field_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend _ hτm hsol)
    h_late_open

/-- **Corollary (`bootstrap_closure` applied):** under the premises of `bootstrapHyp_bsCanon`, all members hold for
`bsCanon` on `J = modDom τ₁ (durOf τ₁ τm) = [τ₁, τm)`, in the form consumed by `M1.endgame_of_BS`. -/
theorem bsCanon_members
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
    (hO : Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS)
    (hB1c : MemB1c S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁)
    (hF2 : MemF2 (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ₁)
    (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60,
      yOf x * |wD2 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁) x| ≤ 0.6)
    (hL : LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀))
    (hGS2 : RegOpenGS2 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (h_improve : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm)) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
      Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts T τ₁ K₀) τ := by
  intro τ hτ
  rw [mem_modDom_durOf_iff_withTop hτm] at hτ
  have HB := bootstrapHyp_bsCanon S D I γ θtip τ₁ τm P u θ h ϑ θend K₀ T totS hN htip hA hR hγ hsym H hP ht
    hτm hsol hEh hK6 hC0 hDP hT hC hJ hNum hO hB1c hF2 hs1 hL hGS2 h_improve h_late_open
  have hBS := bootstrap_closure BSIdx _ HB τ hτ.1 hτ.2
  exact (mem_iff τ).1 (hBS τ ⟨hτ.1, le_rfl⟩)

/-- info: 'CWFlow.Hairclip.Glue.bootstrapHyp_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootstrapHyp_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.bsCanon_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bsCanon_members

end CWFlow.Hairclip.Glue
