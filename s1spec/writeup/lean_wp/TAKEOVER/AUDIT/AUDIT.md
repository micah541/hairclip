# AUDIT — hair-clip Lean formalisation at `hairclip` main = fa9efc4

Independent read-only audit, 2026-12-08 (Fable). Compared with `lean/` at 504ac27 (= CWFlow ac25485, the state
reviewed in `lean_wp/`). Python only; no Lean was compiled (compile status is taken from the repo's own notes and is
being checked by a separate agent). Tags: **[read]** = I read the Lean definition, **[cert]** = arb check run in this
audit, **[est]** = float estimate, **[doc]** = taken from the repo's notes, not re-derived.

## 0. Verdict

**Sound as far as it goes; not vacuous; about 40–50k Lean lines from a top-level theorem.**

- `Glue.endgame_handOff'` is a real, non-vacuous reduction: blow-up for the hand-off data follows from four open
  trajectory statements (`TrajObligation`, `launch_statement`, `improve_statement`, `late_open_statement`) plus
  fixed-number premises and the step-4 hand-off. I found no false statement on its import path.
- Every statement change to a file that existed at 504ac27 weakens a *hypothesis* (so strengthens the theorem) or
  repairs an unsatisfiable one. No conclusion of a previously proved theorem was weakened.
- **Three new findings that change the plan** (details in §2, §3):
  1. **`BeBox` first half cannot be proved as planned** (TrajObligation step (i)). The member gives
     `|v_A| + |d| ≤ 0.0153`; the level-0 chart identity has a nonzero additive term (`chiC0 = 3.95e-19`), so
     `|w′| ≤ 0.0153` exactly does not follow. Needs a design decision before step (i).
  2. **The `improve` constants cannot be reached with box-form norm bounds.** At the barrier peak the
     `TipBoxNum`-style bounds give `|(a,b)| ≤ 2.19e-7 > 2.141e-7` and strip `|w″| ≤ 0.0206 > 0.0158` [est]; the joint
     ("circle") sup gives `2.03e-7` and `0.01546`. Cheaper still: loosen `bsC'` now (only `c' < c` is used).
  3. **`HANDOFF_OPUS_FABLE.md` §4 Step 3 would make the main theorem vacuous if followed**: it puts the "Flux2
     pointwise certificate" (`NumFlux2`, false) and "LemmaW step-2 bounds" (`LemmaWStep2Hyp`, wrong literal) into
     `Cert3`. GAPS.md overrides it, but the recipe is still in the repo's entry-point file.
- Largest trust items outside the kernel: `HandOffWith` (a trajectory fact, no Lean producer, cannot be a
  certificate), `CellsCert` for the *Lean* `totS` (the "independent" verifier replays the same Python code), and the
  44 unverified Lemma U constants with (K2) slack 6.8e-5.

## 1. Statement repairs since 504ac27

Git shows only 9 changed Lean files; the rest of the diff is 18 new files/directories. `ND_mono`,
`Zone3GeomHyp`, `OverlapWitness` and all of `LemmaU/` are **new since 504ac27**, so their edit history is not in
git (and `PROGRESS_LOG.md` is not in the repo). For those I checked the current form only.

| Change | Kind | New statement true / non-vacuous? | Proved theorem affected? |
|---|---|---|---|
| `BootstrapHyp.cont` → `cont_left` + `cont_right` [read] | Correction. Old field (continuity on `[τ₁,σ]` from `Reg` alone) is not provable for real data (needs F2). | Both new fields are implied by the old one, so `BootstrapHyp` got weaker. Proved for `bsCanon` (`Glue/ContField`). | `bootstrap_closure`: hypothesis weaker, conclusion identical → stronger theorem. |
| `reg_open`, `late_open` gain `τ₁ ≤ σ` [read] | Correction (nothing is known before `τ₁`; the only use has `σ ≥ τ₁`). | Yes. | Same: `bootstrap_closure` stronger. |
| `M1.FarCover.cover`, `Zone3M1Hyp.far_cover`: mirror-arm disjunct [read] | Correction. Old form quantified over all θ but the ray graph covers one arm; unsatisfiable. I agree with the analysis. | Now a theorem for `bsCanon` (`FarCoverCanon.far_cover_bsCanon`), so true. | `FarCover` consumers (`far_bound`, `endgame_of_BS`): hypothesis weaker → stronger. |
| ModM `hreg` premises (`bridgeM_statement`, `subM_statement`, `contSetM_modBound_statement`, `contSet_BmodM*`, `bmodM_cMod_const_of_sol`): `EIReg (wAt…)` → `∃ wb regular, EqOn wb (wAt…) [-60,60]` [read] | Correction. `wAt` is built on a `Classical.choose` chart, arbitrary outside `[-60,60]`, so the old premise could never be discharged. | Premise weaker, conclusions unchanged; discharged on all of `BmodM` (`hreg_BmodM`). | `contSetM_modBound` (proved at 504ac27): stronger. |
| `ND_mono` gains `hN1 : N1.Nonneg` (new file `Cells/TotSMono`) | Correction (monotonicity needs nonnegativity). Added hypothesis on a lemma; its one consumer supplies it. | Yes. | New since 504ac27. |
| `Zone3GeomHyp.far_transfer` lost `kS`/`nS` args; `OverlapWitness` got `open Classical in` | Elaboration fixes. | See §2.4: per-trajectory predicate, no producer, not on the endgame path. | New since 504ac27. |
| B3U(b,c) improvement ratio `c'` 0.45 → 0.48 (`bsC'`) | Weakening of a target, justified: 0.45 needs per-cell energies. `gap` needs only `c' < 1`. | `qB3bc_le_048` is proved from U-crude + U-fine. | No. |
| `Numerics`, `K6/NumericsK6(C)`, `M1Tip` | `@cert` tag migration only; I diffed the non-docstring lines: **no literal changed**. | — | No. |
| `ModM/E02Block2` | Additions only (`E0_nl_hair_d2a`, `E02_hair_block2_of_d2a`). | — | No. |

`LemmaU/Closure.lean` (`LemmaUHyp`, `LemmaWStep2Hyp`) is marked do-not-use but is still **imported** by
`Zone3/Assemble` and therefore sits in the import closure of `EndgameCanon2` (554 modules,
`tools/import_closure.py`). Nothing on the endgame path uses its hypotheses; `memB4_closure_of_bs` (the intended B4
producer for `late_open`) does.

## 2. The end-to-end chain

### 2.1 Hypotheses of `endgame_handOff'` (and `bootstrapHyp_bsCanon'`) [read]

Free parameters: `S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend K₀ T totS P₁` and an implicit `NumU : Prop`.

| Hypothesis | Class | Certificate / producer |
|---|---|---|
| `hN : Num.TipS S` | (a) | cert1 (`prof_tight`), tags OK |
| `hMod.tip : SigmaTipBox S` | (a) | cert1 |
| `hA : ArmEndS`, `hR : ArmRampS`, `hCore : ArmCoreS` | (a) | **no verifier, no tag** |
| `hGC : GS2Cells` (5.3902e-4 vs 5.40e-4) | (a) | **no verifier**; local `GS_boot_v4c.json` has the number |
| `hGP : GS2Sups` (ψ̂₃′: 83.32 vs 83.4) | (a) | ψ̂₃/ĥ₂ parts **re-certified in this audit** (`tools/check_gs2sups.py`: 134.90/425.45, 2376.6/32014.0, 83.318/1690.33, PASS) [cert]; `k` part unchecked |
| `hLP : LbarPeak T` | (a) | derivable in Lean from `tableCheck` (not written) |
| `hNE : NumEIW S eiC` | (a) | tagged, pinned (v38/v39) |
| `hMod : ModM.ModNum …` | (a), but two fields should be theorems | `arith` (`norm_num`) and `nl : NlPair` (∀ w; proved as `nlPair_of_modC3`) should be supplied by their theorems, not assumed |
| `hDP : SA.DProfFacts` | (a) | tagged |
| `hT : T.tableCheck = true` | (a) | kernel `decide` (`tableCheck_A15`) |
| `hC : CellsCert totS T` | (a) | **replay only** (§3) |
| `hJ : JointScaling totS` | (a) | Lean theorem for `Cells.totS` |
| `hEh`, `hK6`, `hC0` (on `K₀`) | (a) | closed arithmetic once `K₀` is a literal |
| `hNum : NumU` | (a) | **`NumU` is an arbitrary Prop**; no definition yet (M10) |
| `hl1 : P₁.lam ≤ 6.75e-5` | really (c) | step 4; its tag (`exp(lnlam.1)`) is unreadable by `numerics_table` |
| `hγM : MaxCDF`, `hsymT`, `ht₀`, `h01`, `h1` | (b) | heavy side: `flowIend_of_gamma0`, `exists_maximal_from_gamma0` (built [doc]) |
| `H : HandOffWith …` | **(c)** | no Lean producer; step 4 + C-1 |
| inside the conclusion: `TrajObligation`, `launch_statement NumU`, `improve_statement`, `late_open_statement` | **(c)** | open |

`bootstrapHyp_bsCanon` has the same list plus `hB1c`, `hF2`, `hs1`, `hGS2`, which `bootstrapHyp_bsCanon'` discharges.

The conclusion (`EndgameConclusionL`: `Tmax` finite, `λ → 0`, rate, tip energy, `T' − t₁ ≤ 2.1e-17`) is substantive.

### 2.2 The four open (c) statements

**`Cells.TrajObligation`** — true for the real flow; provable, with one unplanned obstacle.
- The jet-induction route (`Traj/JetInduction`) is sound and non-circular [read].
- **New: `BeBox` ε-gap.** `pairings_le_totS_d2a` needs `BeBox eiC w`: `|w′| ≤ 0.0153` on `[34.25,60]`.
  `MemB2.s0` gives `|v_A(y)| + |d(y′)| ≤ 0.0153`. `SA.ChartIdAt` level 0 is
  `v_A(Y(σ)) = (w′+d)(σ) + χ₀(σ)` with `|χ₀| ≤ chiC0 = 3.948e-19` [read]. So members give
  `|w′| ≤ 0.0153 + 3.9e-19`, not `≤ 0.0153`. `eiC.S0V` cannot be padded (it is inside `totS`, hence `CellsCert`).
  GAPS step (i) says only "needs the chart identity". Repairs, cheapest first:
  - (R1) nested first touch, like `Jet810`: on `[τ₁,t*]` the producer already has all members (B1(a,b) from
    `cells_B1`), so `improve_statement` gives `s0 ≤ 0.473·0.0153`; then `|w′| ≤ 0.0072 + χ₀ < 0.0153` strictly and
    continuity extends it. No baseline change. Cost: `TrajObligation`'s producer takes `h_improve` as a premise
    (not circular: `improve` assumes `BS`, not `TrajObligation`); a crude chart comparison at general τ suffices
    (χ₀ ≤ 1e-5 from `ArmCoreS` is enough). ≈ 600–900 lines (generalise `TipRayCompare` from τ₁ to τ, plus a second
    scalar in `JetInduction`).
  - (R2) baseline change: lower the member constant (`MemB2.s0`, `qB2core`) to `0.0153 − δ`, or add a row
    `|wD1 w| ≤ 0.0153` on `[34.25,60]` to `B1cBox`. Same blast radius CHECK_TRAJ_DEFECTS §1.4 warned about.
- `NumFlux2` is false (I re-read `Flux2Standing`/`EIBox`/`NOR`: no bound of order ≥ 2 on `[57,60]`; the
  oscillating counterexample stands). It has no importer. `k0_le`: I could not settle it either; moot after the
  per-trajectory restatement, but `K0OR ≤ K0bar` must then be *proved* from S(A) data.
- The flux data (step (v)) and `BeBox` and `SAHypT` all need the **tip-chart ↔ ray-chart identity at general τ**
  (C:lem:id). It has no Lean producer (`TipRayCompare` is τ₁ only). GAPS lists it inside step (i); it is a shared
  block and should be built once, first.
- `T` and `totS` are free in the theorem. A producer exists only for `T = A15.table` (hand-off gives
  `|α₁| ≤ 1.5e-4`) and `totS = Cells.totS`.

**`LemmaU.launch_statement NumU B K`** — plausible [read]. It is `NumU → … → 𝔈^ρ_j(τ₁) ≤ K.Bh j`. With `NumU`
and `K₀` free it is a schema: false for small `K.Bh`, so it is provable only after `K₀` is a literal and `NumU` is
defined. Supports are consistent ((H2) on `[14,60]`, (H3) windows reach 379.7 ≥ 379.5).

**`improve_statement`** — plausible, consistent with the verifier's own ratios, but thin and not reachable by the
compiled bounds:

| index | `c'` | certified / computed worst ratio | room |
|---|---|---|---|
| `.b1c` | 0.79 | 0.78913 (`box_hypotheses.max_ratio.Bd_w_34_60`, local `rate_table_fin13v4c_a0.00015.json`) [cert] | 0.11 % |
| `.f2` | 0.2141 | 0.214039 (verifier `sup_ab`); Lean `modBoundsR2` form at the peak: 0.2032 circle, **0.2191 box** [est] | 0.03 % / fails in box form |
| `.b2core` | 0.473 | 0.47115 with the Lean constants (`S0core Ehdisp + dC0`) [est]; docstring says ×2.116 = 0.4726 | 0.4 % |
| `.b2E j` | `K.Eh j` | (A) theorem (a) | — |
| `.b3bc` | 0.48 | 0.4543 (proved, needs U-crude **and** U-fine); 0.5007 with U-crude alone | 5 % |

- Strip row of `.b1c`: at the peak the Lean box-form `sI2V` is 0.0206 (> 0.0158, and > the member box 0.02); the
  circle sup is 0.01546 = the verifier's `U3_strip_S2` 0.773 [est, `tools/improve_peak.py`]. So `improve` needs the
  joint optimisation over the Lyapunov sphere in Lean (small `nlinarith` lemmas, but new).
- `SA_leaf_statement` proves only the *strict* B2′ inequalities (`< 0.0153`, `< 0.6`, …), not the ratio 0.473. A new
  closed-arithmetic leaf is needed.
- **Recommendation:** `bootstrap_closure` uses only `gap : c' < c`. Loosen `bsC'` now (e.g. `.b1c 0.9`, `.f2 0.5`,
  `.b2core 0.6`, `.b3bc 0.51`). `.b3bc = 0.51` is already proved from U-crude alone (`b3bc_strict_crude`), which
  removes U-fine from `improve`. `Glue/BootstrapInst` is a new file, so this is not a baseline change.

**`late_open_statement`** — plausible [read]. Its B4 part has no usable producer: `memB4_closure_of_bs` takes
`LemmaWStep2Hyp` (K₃ literal `0.0541452` below the certified `0.054145223`; cert5 row L23) and `Zone3GeomHyp`.

### 2.3 `HandOffWith` [read]

Unchanged since 504ac27 (reviewed in `lean_wp/R3`). All fields are facts about `γ(t₁,·)`. Plausibly true (it is
what step 4 certifies, incl. the `[14,700]` (H4) transfer of `AUDIT_H4`). Under the repo's own rule it is not a
certificate. `certificates/cert4_step4` checks only the Γ₀ closure and spot-checks `curvjets`/`win` on test boxes; it
does not verify (H1)–(H5).

### 2.4 Other hypothesis structures (not on the endgame path yet)

| Structure | Assessment |
|---|---|
| `Flux2.NumFlux2` | **False** (`win_N3/N4/s2`). No importer. Replace before anything imports `Flux2.Flux2`. |
| `LemmaU.LemmaUHyp`, `LemmaWStep2Hyp` | Wrong statements (as GAPS says). Still compiled and imported. |
| `Zone3GeomHyp`, `Zone3GeomNoDriftHyp` | Per-trajectory predicates quantifying over all deviation triples `dc df` (only `d1 ≤ 1/10`), with hard-coded drift `1.6e-5, 8e-5` and unused parameters `I`, `abar`. No horizon premise. Truth for the real flow not checked by anyone; no producer; **unscoped**. Review the statement before building on it. |
| `UInputs` fields (`LemmaU/Spec`) | Read all 13. `modAB_input` needs the sharp `ā = 2.14039e-7` (same circle-sup issue as `.f2`). `zoneIIIBox_input`, `rampNorms_input`, `saData_input` open. Nothing false found. |
| `TrajObligationJ` | Sound weakening; intended target. |
| `uCrude_statement`, `uFine_statement` | Schemas in `NumU`, `K`; same remark as `launch_statement`. |

I looked for further fields quantifying over all `w` with only pointwise boxes in the new modules (`Glue`, `Traj`,
`LemmaU`, `Zone3`, `Far`, `Flux2`, `Cells/TotS*`): `NumFlux2` is the only one. Older ∀-`w` fields (`NlPair`,
`NumE0N`, `NumEIW` meaning fields) were reviewed in RC1/RM1–RM6 and are unchanged.

## 3. Fixed-number premises: certificates and tags

`numerics_table.py` (this machine's copy, run on the fa9efc4 tree): **1084 rows, 1078 OK, 0 FAIL, 6 UNREADABLE**
(5 are prose mentions of `@cert`; 1 is `NLambdaOneUpper`). `MANIFEST_addendum.json`: 20 of 21 pins are
byte-identical to this machine's proof tree; the 21st is the new `agC_arb256.json` (`tools/check_addendum_pins.py`).

**Premises with no verifier**
1. `ArmEndS`, `ArmRampS`, `ArmCoreS`, the `k` rows of `GS2Sups`: one S₁ arm pipeline. Not written.
2. `GS2Cells`: number exists locally (`GS_boot_v4c.json`), not in `certificates/`, no tag.
3. `CellsCert Cells.totS A15.table`: `sonnet_checks/verify_cells_bnb.py` re-runs `bb.bound_cell` from the same
   verifier code ("bit-for-bit, margin 0.0"). It is a reproducibility check. Nothing evaluates the **Lean** `totS`
   (≈ 600 lines of definitions); the Lean ↔ `rhs_pn` link is a float comparison on random states.
4. `NumU`: undefined. `cert5_lemmaU`: PASS 167, PASS-COND 60, **UNVERIFIED 44**, not wired into `verify_all.py`.
   - Unverified: Ĝ (6), K (10), footw, c₃₃, c₂₂₃, Γ/κ̃ (3), Y_next (3), zone-III N², Z1, ΔR, n_III (13), Ê (3), ā, β̄.
   - (K2) slack `B̂/𝔅 = 1.0000677` (1.0000640 with 6-digit literals), designed slack 1e-6; level-2 dissipation
     budget has zero slack [doc].
   - Ĝ/K come from `ghat_arb.py`, a port of the Lemma S(A) weight code in which three omissions were found when
     (A) was re-derived for Lean (outer-foot halves, `S33` radius loss, the `4^p` factor). I checked the `S33` line
     in `ghat_arb.py:162`: it has the correct `A(Q_(3,2))` form. The other two were not checked.
5. `HandOffWith`, `P₁.lam ≤ 6.75e-5`: trajectory facts (§2.3).
6. Future premises named by the scopes, none with a verifier: `E02Num`, `ModHairNum2` extras, `FluxShellNum`,
   `CoreChartNum`, `NumD1`/`NumD1L2` (certified here by the `d1_export*` stages, pinned in v39).

**Literals without `@cert` tags** (`tools/untagged_literals.py`, heuristic)
- Zero tags in `Glue/` (all six new predicates, `5.3085e-8`, `5.40e-4`, `0.0410`), `LemmaU/` (`BhFine`, `rampN2`,
  `0.10032/0.41974/0.014291`, `wminU`, `cdU`; cert5 rows L01–L23 cover 23 of them outside `numerics_table`),
  `Zone3/` (`1.6e-5`, `8e-5`), `H6/`, `LemmaO/` (the last two are `norm_num` from rational atoms by design).
- `bsC'` ratios (0.79, 0.2141, 0.473, 0.48): design targets, untagged, thin (§2.2).
- `ModM.Const`: ingredient fields tagged (147), derived fields proved by `ModArith`; consistent with RM1.

**New, not in GAPS:** `certificates/arb_print.py` documents "five upstream `sp.lambdify` rational-float bugs":
pinned scripts (`d1_replay_v3`, `n1_chart`, `chart4_shell`, `lem_integrals`, step-4 `curvjets.py`, `win.py`) let
sympy print rationals as Python float division before the value reaches `arb`. The cert3/cert4 verifiers re-evaluate
on a few test boxes and check overlap; they do not rerun the stages. Effect is at the 1e-16 relative level and every
affected margin I know is ≥ 7e-7, so no result moves, but these outputs are not strictly outward-rounded and the
records should say so (erratum line; rerun with `lambdify_arb` at the next re-pin).

## 4. Plan order and sizes

The GAPS order is right in outline. Changes I recommend (sizes in Lean lines unless noted):

**Step 0 — cheap gates and decisions first (≈ 2–3 days, mostly Python)**
1. Delete or restate `NumFlux2` as `FluxTraj` (15 lines) and strike the `Cert3` list in `HANDOFF_OPUS_FABLE.md` §4.
2. Instantiate now: `K₀` literal, `T = A15.table`, `totS = Cells.totS`, prove `LbarPeak`, `hEh`, `hK6`, `hC0`
   (150–300). The three Lemma U targets are schemas until this exists.
3. Loosen `bsC'` (§2.2). Decide the `BeBox` repair (R1 recommended).
4. **Lemma U replay gate** (Python, 2–4k lines): re-derive (K2)/(K3) in the form Lean will prove, with Lean-shaped
   literals, and port Ĝ/K so the 44 rows are recomputed. Ask Micah whether to **re-tune B̂ upward** for real slack
   (design slack is 1e-6; b3bc 0.4543 vs 0.48/0.51 and zone III ×1.24 leave room, but `B3bcStrict` hard-codes
   `K.Bh ≤ (4.8735e-6, 5.5941e-4, 0.36712)`, so a re-tune means new literals there). This is the analogue of the D1
   `G0` gate, which found three chain defects; 20–30k Lean lines depend on it.

**Step 1 — shared chart block (new, before (i) and (v))**: tip ↔ ray chart identity for `bsCanon` at general τ,
levels 0–2 on the core and k ≤ 4 on the shell. 1.5–3k.

**Step 2 — `TrajObligation`**, order (ii) congruence 200–300 → (iii) `ModState` 250–350 → (iv) `EnergyRate` 200 →
(vi-a) `AlphaODE` 150, `TrajCont` 300–450 → (v) flux data 1.5–3k + `Flux2Traj` 150 → (i) `BeBox` via R1 600–900 →
`TrajCanon` 300 (σ = τ₁ separately) → `EndgameCanon3` 100. Total **5–7.5k** (GAPS: 4–6.5k).

**Step 3 — `improve` non-Lemma-U parts**: `SAHypT` producers (28 fields; smoothness, slope equation and α-fields
exist, chart fields come from step 1), circle-sup lemmas for `.b1c`/`.f2`, B2′ ratio leaf. **3–6k** (GAPS: 1–2k; I
think that is low).

**Step 4 — Lemma U** M7–M19 ≈ 20k (12–32k) + M15 zone-III ramp norms 3k + M20 joint continuity + M21 ray→cylinder
2.5k (restate `ray_to_cyl` with `0.0541453`) + M22. **25–30k**, ±50 % [doc; I have no better basis].

**Step 5 — B4 part of `late_open`**: review then produce `Zone3GeomHyp` (H6 steps 2–6). Unscoped; **2–4k** guess.

**Step 6 — certificate verifiers** (Python, cheap model, parallel to steps 2–4): arm pipeline + GS2 0.5–1k;
independent evaluator for the Lean `totS` with its own branch-and-bound 1–2k; `NumU` generator; tags for `Glue/`
predicates; wire cert5 and all of it into `verify_all.py`. **3–6k Python** in total with the step-0 gate.

**Step 7 — `HandOffWith`**: a decision, not a formalisation. Keep one explicit, plainly named step-4 hypothesis
(`HandOffWith` + `λ₁ ≤ 6.75e-5` + `T* > t₁`) in the final statement. Formalising validated integration is out of
scope (lean_scope2: "never in kernel").

**Step 8 — heavy lift + `HairclipMain`**: 300–600 (the heavy pieces `flowIend_of_gamma0`,
`endgameConclusion_of_L`, `H6_at_time_of_maximal` exist).

**Total ≈ 37–52k Lean + 3–6k Python** (GAPS: 30–40k + 2–5k).

## 5. Vacuity risks

1. **Following the HANDOFF `Cert3` recipe** (`NumFlux2`, `LemmaWStep2Hyp` as certificate fields) → vacuous or
   unprovable main theorem. Highest priority to remove from the docs.
2. **Any false fixed-number premise** makes the theorem vacuous and the kernel cannot see it. The final statement is
   "for every `S`, `D` satisfying the Num facts …"; its content rests on S₁ satisfying all of them. Unverified today:
   item list in §3. `ast_polarity_audit.py` has not been run end to end [doc].
3. **Reading mismatches** (x vs σ, 34.25 vs `xChi1`, `yShift` vs `−σ_tip`) were the source of every earlier
   near-false Num field (V-1, chi32, true reading). The six new `Glue/` predicates use generous bounds except
   `GS2Cells` (0.18 %) and `|ψ̂₃′| ≤ 83.4` (0.1 %); the latter passes my recheck.
4. **`HandOffWith`**: the theorem is an implication from it. If step 4 is wrong at t₁ the theorem is vacuous for the
   real flow. Not kernel-checkable; say so in the statement layer.
5. `ModNum.nl`, `ModNum.arith`: supply by theorem at instantiation so they do not become assumed ∀-`w` facts.
6. I found no pair of jointly unsatisfiable hypotheses in `endgame_handOff'`. `τ₁` free is harmless (rescaled time
   is autonomous; the table march starts at `τ₁`). `hK6` (1.01e-6 ≤ 2Ê₀ = 2.4e-6) is consistent with `improve`'s
   `E^A(τ₁) ≤ Ê` (×1.188).

## 6. Prioritised list

1. Strike/annotate the `Cert3`/`Cert4` recipe in `HANDOFF_OPUS_FABLE.md`; restate `NumFlux2` as per-trajectory.
2. Decide the `BeBox` repair before TrajObligation step (i); recommended R1 (first touch using `improve`).
3. Loosen `bsC'`; add circle-sup lemmas only where still needed.
4. Lemma U replay gate + B̂ slack decision (Micah) before any M7–M19 Lean.
5. Instantiate `K₀`, `T`, `totS`, `NumU` so the open targets are concrete.
6. Build the general-τ chart identity once, ahead of `BeBox`, flux data and `SAHypT`.
7. Independent verifier for `CellsCert` on the Lean `totS`; arm/GS2 verifiers; wire cert5.
8. Review `Zone3GeomHyp` for truth; restate `ray_to_cyl`; stop importing `LemmaU/Closure` from `Zone3/Assemble`
   once the replacements exist.
9. Decide the final-statement form of `HandOffWith` (trajectory hypothesis, named as such).
10. Erratum for the `lambdify` float contamination; rerun affected stages at the next re-pin.

## 7. Not checked

- Compile status and axiom guards (no Lean run here).
- Proof bodies: I read statements and definitions, not proofs.
- `Zone3GeomHyp` truth; `k0_le`/`k2_le`; the `k` rows of `GS2Sups`; `GS2Cells`; `ArmS` facts.
- `outer`-type omissions in the Lemma U K-tables (`u2_K.py`).
- Statement history of files created between 504ac27 and fa9efc4.

## 8. Tools (`tools/`)

- `import_closure.py` — import closure of a module (text scan).
- `untagged_literals.py` — declarations with decimal literals and no `@cert`.
- `check_gs2sups.py` — arb recheck of the ψ̂₃/ĥ₂ rows of `GS2Sups` (uses this machine's `c4fun.py`).
- `improve_peak.py` — float estimate of `.f2` and strip rows at the barrier peak, box vs circle.
- `check_addendum_pins.py` — addendum pins vs the local proof tree.
