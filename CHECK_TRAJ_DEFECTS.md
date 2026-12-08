# CHECK_TRAJ_DEFECTS.md — independent check of the two defects claimed in SCOPE_TRAJ_OBLIGATION.md §3

2026-12-08, read-only (no build, no `.lean` edited). Tags: **V** = verified by reading source, **D** = inferred.

## 0. Verdicts

| Claim | Verdict |
|---|---|
| 1. `Cells.TrajObligation` cannot be produced without circularity | **Partly confirmed, main conclusion REFUTED.** (i) The rows are real: on (8, 10.25) `MemOthers` gives only `\|w\| ≤ 0.02`, but `JetBox16`/`EBox` need `\|w\|,\|w′\| ≤ 1e-3` / `\|w\| ≤ 0.01` there. Still, `TrajObligation` *as stated* can be proved non-circularly by a first-touch argument nested inside the producer (§1.4). No baseline change is needed. (ii) The sliver `\|w″\| ≤ 0.02` on (x_χ₁, 34.25] is **not needed**: the compiled `ModM.E02_hair_block2_of_d2a` already drops `H8Box` (§1.3). |
| 2. `Flux2.NumFlux2` is false as stated | **CONFIRMED** for `win_N3`, `win_N4`, `win_s2` (explicit counterexample, §2.1). `k0_le`: **UNDECIDED, likely false** (§2.2). `NumFlux2` is **not** on the path to `endgame_handOff'`: `Flux2/Flux2.lean` has no importers (V). So the endgame theorem is not vacuous because of it. |

## 1. Claim 1 — `TrajObligation`

### 1.1 What it says (V)
`Cells/BSBridge.lean:62`: for every σ with `τ₁ ≤ σ`, `σ < τmod`, `(∀ τ ∈ [τ₁,σ], MemOthers … τ) → ∃ φ s Cp Sp,
TrajHyp T totS τ₁ σ s Cp Sp (trajOf S D B φ)`. Here `MemOthers = MemReg ∧ MemScalar ∧ MemLate` (`:55`), with no
B1(a,b). `TrajHyp` (`Cells/Statement.lean:116`) has these fields: lyap/continuity, flux (φ, s, Cp, Sp), the integrated
`energy`, `alpha_ode`, and the τ₁ data `init_L`, `init_al`.
Consumer: `firstTouch_of_cells` (`BSBridge.lean:71`) → `Glue/BootstrapInst.bs_first_touch` (`:258, :394`) →
`BootstrapHyp.first_touch` (`BootstrapStatement.lean:125`). In `endgame_handOff'` (`Glue/EndgameCanon2.lean:56`)
it is an antecedent *inside* the conclusion. It is not a premise.

### 1.2 Is the omission of B1(a,b) essential to the consumer? Yes (V)
`Bootstrap.lean:106–113` (Open step) calls `first_touch v` with `Others` on (s, v]. There, B1(a,b) is known only
on [τ₁, s]. The paper (`bootstrap_v44.tex:46`) says B1(a,b) "have no uniform gap and are *not* extended past τ* by
continuity". So the consumer cannot supply B1(a,b) on (s, v]. Putting B1 into the premise of `TrajObligation` would
make `first_touch` circular.

### 1.3 Which rows are really missing from `MemOthers` (V)
- `pairings_le_totS` (`Cells/TotSMono.lean:994`) takes `E0Box`, `H8Box`, `E2Box`, `JetBox16`, and `ModBounds` (via
  `ModHyp`, which has fields `jet16 : JetBox16`, `ebox : EBox`, `ModM/Statement.lean:225,228`).
- `B1cBox` (`BSMembers.lean:181`) has `tip` on [0, 8] (1e-4), `ir` on [10.25, 16.25] (1e-3), `d2a` on
  [16.25, 31.25] (0.01), and `w34` (`\|w\| ≤ 0.02` on [0, 34.25]). On (8, 10.25) nothing bounds `w′` pointwise.
  `ValidityBox.A/W1` are ρ-weighted L² norms only. `MemGS` gives only `\|ku\| ≤ ½` and `\|u′\| ≤ 1`. `MemG`, `B2′` and
  `B3U` live at y ≥ 14 / 28 / 56 (ray side). So `JetBox16` on (8, 10.25) and `EBox`'s `\|w\| ≤ 0.01` there do not
  follow pointwise from `MemOthers`. A state with a narrow `w′` spike in (8, 10.25) meets every `MemOthers` row and
  violates `JetBox16`. **(i) confirmed at the state level.**
- The paper agrees (`bootstrap_v44.tex:82, 108` Remark 3): GS-2 gets `\|w′\|` on [8, 10.25] from B1(b) (`√Λ ≤ peak`).
- **(ii) refuted.** `ModM/E02Block2.lean:70` `E0_nl_hair_d2a` and `:203` `E02_hair_block2_of_d2a` are compiled
  (axiom-checked). They replace `H8Box` by `B1cBox.d2a` and "drop the unused `H8Box.2` conjunct" (the [31.25, 34.25]
  `w″` row). They still take `ModHyp` (`jet16`, `ebox`). But `EBox` = `\|w\| ≤ 0.01` on [0, x_χ₀] plus `≤ 0.02` on
  [x_χ₀, x_χ₁]. That follows from `JetBox16` ([0, 16.25]) + `d2a` ([16.25, 31.25] ⊇ [16.25, x_χ₀]) + `w34`, with no
  `H8Box` (D: same proof as `ebox_of`, `E02Block.lean:58`, with `h8.1` replaced by `d2a`). So after a small wrapper,
  the sliver row is never needed. Only `pairings_le_totS` still names `H8Box`.

### 1.4 Why the claimed circularity can be avoided (the derivation the scope missed)
Fix σ with `MemOthers` on [τ₁, σ]. Let J(τ) := `\|w\|,\|w′\| ≤ 1e-3` on [8, 10.25] at time τ. Let
t* = sup{t ≤ σ : J on [τ₁, t]}.
1. J(τ₁) holds: `init_L` gives Λ(τ₁) ≤ Ly₁ = (5e-8)² ≤ (5.3085e-8)², and `jet812_of_peak`
   (`Glue/EndgameCanon.lean:66`) then gives 2e-4 ≤ 1e-3 on [8, 12] (V for the lemma, D for the wiring).
2. J is closed in τ, so J holds on [τ₁, t*]. This uses the same joint continuity as `ModM/CoreBoxesClosed.lean:200`
   (`hcl_jet` for `jet16`) (D).
3. On [τ₁, t*], J together with `MemOthers` gives `JetBox16`, `EBox`, `E0Box`, `E2Box`, `d2a`. So the pointwise
   energy rate holds via `E02_hair_block2_of_d2a` + `ei_hair`. This gives `TrajHyp … τ₁ t* …`.
4. `cells_B1_statement` (`Cells/Statement.lean:199`, proved, any σ) gives Λ ≤ Lbar + 2Cp on [τ₁, t*]. With
   `Cp_le` and `LbarPeak T` (`Glue/GS2Boot.lean:85`, already a premise `hLP` of `endgame_handOff'`) this is
   ≤ (5.3085e-8)². Then `jet812_of_peak` gives J with constant 2e-4 < 1e-3 on [τ₁, t*].
5. Strict margin + continuity in τ ⇒ J on [t*, t* + δ]. So t* = σ. Then step 3 on [τ₁, σ] gives `TrajObligation`.

This is the paper's own logic (`bootstrap_v44.tex:102`: "`Λ ≤ Ly^hi` … holds up to and just beyond a first touch"),
nested inside the producer. Extra inputs beyond the scope's plan: `hT`, `hC`, `hJ`, `hLP`, which are already premises
of `endgame_handOff'`, and right-continuity of the [8, 10.25] jet sup (D).

**Minimal repair for Claim 1: no statement change.** Add to the scope's T-plan:
- (a) `pairings_le_totS_d2a` (copy of `TotSMono.pairings_le_totS` with `E02_hair_block2_of_d2a`, a d2a-form of
  `ebox_of`/`modHyp_of_E02`). New file, ≈ 60–100 lines.
- (b) `Traj/JetInduction.lean`: the nested continuity argument in steps 1–5. ≈ 250–400 lines.

Blast radius: new light modules only. No existing declaration changes, so no rebuild of `BSMembers` importers and no
heavy module touched. Already-compiled producers (`initGap_bsCanon`, `memB1c_τ₁_bsCanon` in `Glue/TipBoxFar.lean`,
`regClosed_bsCanon`, `lateClosed_field_bsCanon`, continuity lemmas) get **no new obligations**.

The scope's alternative T0 (add rows `jet810`/`h8tail` to `B1cBox`) also works, but costs more. `BSMembers` is
imported (via `EIS.Defs`, `U1.ModStatement`, `SA.Defs`, `LemmaU.Closure`, …) by almost the whole light tree, and by
the heavy `CWFlow.HairclipGlue.SymInst` (via `U1P.Join → U1.ModStatement → BSMembers`), so that module rebuilds (V
imports). Every `B1cBox` constructor needs the new rows: 50 occurrences in 13 files, including
`memB1c_τ₁_bsCanon`/`initGap_bsCanon` (τ₁ value), `TipBoxLam`, `GS2Boot`, `E02S/B1c16`. The scalar-member
continuity lemmas (`cont_left/right`) would need +2 rows, and `improve` would need the `.b1c` improvement from B1(b)
via `jet812_of_peak` (≈ 200–350 lines of edits, D). `h8tail` is unnecessary in either variant.

## 2. Claim 2 — `Flux2.NumFlux2`

### 2.1 `win_N3`, `win_N4`, `win_s2`: counterexample (V definitions, arithmetic by hand)
The fields quantify over all `τ₁ τ' α a b w` with `Flux2Standing` (`Flux2/Flux2.lean:32`): `EIBox` at each τ,
`\|a\|,\|b\| ≤ 1e-6`, and continuity of `τ ↦ NOR (w τ) l` (l ≤ 4) and `τ ↦ s2OR (w τ)`. Definitions:
`NOR w l = √∫₅₇⁶⁰ W·(w^{(l+1)})²` and `s2OR = sup_{[57,60]} \|w‴\|` (`U1P/U1CStatement.lean:41,44`, `gj w j = w^{(j+1)}`,
`EIS/Defs.lean:265`), with W = exp(−ψ) > 0 (`DefsCutoff.lean:249`).
Take ψ₀ ∈ C_c^∞(57.5, 59.5), 0 ≤ ψ₀ ≤ 1, ψ₀ = 1 on [58, 59]. Let `w_k(x) = (0.01/k) sin(kx) ψ₀(x)` and
`w(τ) := w_k` for every τ. Let α ≡ a ≡ b ≡ 0, τ₁ = 0, τ' = 1.
- `EIBox`: `Ba` holds since α = 0. `Bb` holds since w = 0 on [10.25, 16.25]. `Bc`:
  `\|w′\| ≤ 0.01 + 0.01·sup\|ψ₀′\|/k ≤ 0.02` for k large. `Bd`: `\|w\| ≤ 0.01/k`. `Bf`: `shapeRhoSq` integrates
  `χw` over [0, x_χ₁ ≤ 34.25], where w = 0, so `A = W1 = 0`. The strip also lies where w = 0. (V: `BSMembers.lean:165`,
  `DefsEnergy.lean:91,128,132`.)
- Continuity: τ ↦ constant, so trivial.
- But `NOR(w_k, 3)² = ∫ W (w_k⁗)² ≥ c·k⁶·10⁻⁴·∫₅₈⁵⁹ W sin²(kx) → ∞`. With σ = 0, τ = 1, `win_N3` asks
  `NOR² ≤ n3c + n3s`, which fails for k large. The same holds for `win_N4` (∼k⁸) and `win_s2` (`s2OR ∼ 0.01·k²`).

So `NumFlux2` is unsatisfiable for any `S`, `D`, `FC`. Nothing in the hypotheses was overlooked: `Flux2Standing` has
no derivative bound of order ≥ 2 on [57, 60]. (`flux2Standing_of_U1c` only *produces* a `Flux2Standing`; it adds no
hypothesis to the fields.)

### 2.2 `k0_le` (D, not settled)
`K0OR = ∫ W v·orRest − ∫ (Wζv)′ N_low` with v = ζw′ (`EIS/Defs.lean:293–301`, `DefsEnergy.lean:94`). Since
`−commG − cK4 ∋ (1−c)(4ζ′w⁗ + 6ζ″w‴)` and 1 − c = J⁻⁴ > 0 (`GraphOpDefs.lean:131`), integrating by parts gives the
w″² coefficient 6WJ⁻⁴(ζ′² − ψ′ζζ′) + O(ζ²). On (57, 60) we have ζ′ < 0 and ψ′ > 0, so this is > 0. The N_low term
adds `−∫Wζ²d300 w″⁴` (`GraphOpDefs.lean:156`) plus cubic terms.
- If `d300 < 0` at some admissible jet on (57, 60), then `K0OR` is unbounded above under `Flux2Standing` (w″ is free),
  so `k0_le` is false.
- Otherwise the positive quadratic mode must beat `K0bar = 3.40978e-21` (`Flux2/Consts.lean:112`) before the quartic
  term takes over. This is a quantitative question, since W ≈ e^{−57} there.

To settle it: evaluate the sign of `d300` on the far box at x ∈ (57, 60). Either way, the trajectory form (§2.4)
removes the issue. `k2_le` (product form in N₃, N₄, s₂) is structurally plausible (Cauchy–Schwarz). It is unchecked:
a `d110 w″w‴` term in N_low′ could give an s₂·N₃·N₄ term that the right side lacks (D).

### 2.3 Where it is consumed (V)
`NumFlux2` appears only in `Flux2/Flux2.lean` (`abs_k2_le_split`, `phi2_win_le`, `flux2_I3p_holds`,
`trajHyp_flux_fields`). Grep for `Flux2.Flux2` over `lean/CWFlow` finds no importer (only a docstring in
`Flux2/Consts.lean:10`). `EndgameCanon2.lean` imports `Glue.EnergyCanon` and has no `Flux2`/`NumFlux2` in its
premises (`:37–50`). **`endgame_handOff'` does not assume `NumFlux2`, so it is not vacuous on this account.** The
`TrajObligation` antecedent sits inside its conclusion, so even an unprovable antecedent would make the theorem
unusable, not vacuous.

### 2.4 Minimal repair
Replace the universally quantified structure with a predicate on one trajectory:
`structure FluxTraj S D FC τ₁ τ' α a b w : Prop` with the same five fields, with `w`, `α`, `a`, `b` fixed (no inner
`∀ … Flux2Standing →`). Re-type `abs_k2_le_split`, `phi2_win_le`, `flux2_I3p_holds` and `trajHyp_flux_fields` to take
`hF : FluxTraj …` in place of `hN : NumFlux2 …`. Their proofs change only at the call sites
(`hN.win_N3 hs σ τ …` ↦ `hF.win_N3 σ τ …`; `hN.k0_le hs τ hτ` ↦ `hF.k0_le τ hτ`), about 15 lines. Optionally keep the
fixed-number part (`K0bar`, n3c…) as a certificate `def FluxShellNum : Prop`. The producer is the scope's T6
(`fluxData_bsCanon`).

Blast radius: one module (`CWFlow.Hairclip.Flux2.Flux2`), zero importers, no heavy module. No compiled producer
gains obligations. `Flux2Arith`/`flux2Arith_hair` are unchanged.

## 3. Not settled
- `k0_le` truth (sign of `d300` on (57, 60)); `k2_le` not checked.
- Right-continuity in τ of the [8, 10.25] jet sup for `bsCanon` (step 5 of §1.4): expected from the same joint
  smoothness that `CoreBoxesClosed` uses. Not located as a ready lemma.
- That `EIReg`/`E02Tip` at the true state (needed by `jet812_of_peak` and by the pairings alike) are obtainable as
  the scope's T2 assumes.
