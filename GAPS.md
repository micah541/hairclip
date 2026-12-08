# GAPS.md — What is actually left before `hairclip_blowup` (2026-12-01, Fable session 4)

> **STATUS SNAPSHOT (2026-12-06, end of lead session 4) — read this first, then the sections below in order
> (later sections correct earlier ones).**
> - **NOTE FOR ANYONE CLONING FROM GITHUB:** `PROGRESS_LOG.md` (the long chronological session log, cited below and
>   in the `SCOPE_*.md` files as "PROGRESS_LOG §N") is deliberately NOT in the repository (kept local, in
>   `.gitignore`). Nothing is lost: every statement it quotes is in the named `.lean` file, each of which has a
>   header docstring saying what it proves and its compile status. The plan lives in this file plus
>   `SCOPE_LEMMA_U.md`, `SCOPE_TRAJ_OBLIGATION.md` + `CHECK_TRAJ_DEFECTS.md` (the check overrides the scope),
>   `SCOPE_FAR_ENERGY.md` (done), and `CLAUDE.md` (build rules). Compiled `.olean` files are not in the repo either:
>   after cloning, build bottom-up, one module at a time, single-threaded (`CLAUDE.md` §2).
> - **WHERE WORK STOPPED (2026-12-08) — pick up here.** No Lean process running; every `.lean` file in the tree
>   has compiled (each header says so) except the stale recompile-only set named in the next bullet. In progress:
>   the `TrajObligation` producer (`SCOPE_TRAJ_OBLIGATION.md` plan, as corrected by `CHECK_TRAJ_DEFECTS.md`).
>   Done and compiled under `lean/CWFlow/Hairclip/Traj/`: `PairingsD2a` (pairings bound without the sliver row),
>   `JetInduction` (`trajObligation_of_jet`: it suffices to produce `TrajObligationJ`, i.e. with `Jet810` on
>   [τ₁, σ] as an extra hypothesis), `JoinE02` (`rhsA = 2·pairE0`, `rhsB = 2·pairE2`, `lam_deriv_pairings`),
>   `StateBoxes` (`stateBoxes_of_mem`, `stateBoxes_bsCanon`). NEXT, in order: (i) `BeBox`: the `|w′| ≤ 0.0153` half
>   on [34.25, 60] is NOT given by `MemOthers` + `Jet810` (B1c gives 0.02) — needs the level-1 chart identity from
>   `MemB2.s0`; (ii) congruence of `normsOf`/`K0OR`/`K2OR` between the regular representative `wb` and `B.w` (all
>   of `JoinE02`/`StateBoxes` is stated at `wb`); (iii) `ModState` (`Constraints`, `ModEq`, `ModBounds` at the true
>   state); (iv) `EnergyRate`; (v) flux data — first replace the FALSE `Flux2.NumFlux2` by a per-trajectory
>   predicate; (vi) `AlphaODE`, `TrajCont` (`G_int` needs continuity of `totS`), `TrajCanon` (treat σ = τ₁
>   separately: the joins need τ₁ < τ'), then `EndgameCanon3`. After that: Lemma U (`SCOPE_LEMMA_U.md`, M7–M19),
>   certificate verifiers, `HandOffWith` from Cert4 (unscoped), heavy-side lift, `HairclipMain.lean` last. Caveat:
>   module reports were relayed by subagents; the lead verified compile status on disk but did not audit every proof
>   or statement line by line — the two statement defects found so far (`far_cover`, `NumFlux2`) suggest reading
>   each remaining hypothesis for satisfiability before building on it.
> - **LATEST (2026-12-08, lead session 4 cont.) — far-cover/energy block CLOSED.** `Glue/EndgameCanon2.lean`
>   `endgame_handOff'` (compiled; PROGRESS_LOG §50–§58) is now the single endgame statement for the hand-off data:
>   constants fixed (`Cray = 0.52`, `Kfar = 0.0036/P₁.lam`), `far_cover` and `energy` discharged
>   (`Glue/FarCoverCanon.lean`, `Glue/EnergyCanon.lean`; the old `far_cover` statement was unsatisfiable and was
>   repaired with a mirror-arm disjunct, §51). The ONLY antecedents left inside its conclusion are the four trajectory
>   items: `Cells.TrajObligation` (G4), `LemmaU.launch_statement`, `improve_statement`, `late_open_statement`
>   (Lemma U). Still open outside it: those four; certificate verifiers for the fixed-number premises (list at end
>   of this file, plus `P₁.lam ≤ 6.75e-5`); `HandOffWith` from Cert4 + `C1Main`; the heavy-side lift
>   (`endgameConclusion_of_L`); then `HairclipMain.lean` last. Housekeeping: `All`, `All2`–`All6`,
>   `Sonnet.EndgameNumbers` are stale since §51 (recompile only); `energy_bsCanon` has three unused premises
>   (`hNE`, `hGC`, `hGP`) that could be dropped; `Glue/TipEnergy.lean` takes ~450 s to compile.
> - **Builds:** every module in the tree compiles (all light bridge modules, the 5 heavy `Curve`/`HairclipGlue`
>   modules incl. `C1Main`, and `All6`). No Lean process running. Heavy builds need ~8–11 GB free RAM.
> - **VERDICT of the independent check (`CHECK_TRAJ_DEFECTS.md`, 2026-12-08) on the two suspected defects below —
>   the check OVERRIDES the scope where they differ.** (1) `TrajObligation`: NO statement change; do NOT edit
>   `B1cBox`. The sliver row is not needed (`ModM/E02Block2.lean` `E02_hair_block2_of_d2a` drops `H8Box`), and the
>   [8, 10.25] jets are obtained inside the producer by a nested first-touch argument (`init_L`, `jet812_of_peak`,
>   `cells_B1_statement` on [τ₁, t*], `LbarPeak`, continuity; margin 2e-4 < 1e-3). Needs two new light modules: a
>   d2a wrapper of `pairings_le_totS` (~60–100 lines) and the nested-continuity module (~250–400 lines; no ready
>   lemma found for τ-continuity of the [8, 10.25] jet sup). (2) `Flux2.NumFlux2`: CONFIRMED FALSE (oscillating
>   counterexample w = (0.01/k)·sin(kx)·ψ₀). It has no importers, so `endgame_handOff'` is NOT vacuous through it.
>   Repair = a per-trajectory `FluxTraj` predicate in a leaf module (not yet done). `k0_le` likely false too
>   (undecided), `k2_le` unchecked.
> - **TWO SUSPECTED STATEMENT DEFECTS (2026-12-08, `SCOPE_TRAJ_OBLIGATION.md`; reported by a scoping agent, an
>   independent check is in `CHECK_TRAJ_DEFECTS.md` if present — read it before acting):** (1) `Cells.TrajObligation`
>   is circular as stated: `pairings_le_totS`/`ModHyp` need `JetBox16`/`EBox` on x ∈ [8, 10.25] and `|w″| ≤ 0.02` on
>   (x_χ₁, 34.25], which `MemOthers` (no B1(a,b)) does not supply; proposed fix = two extra rows in `B1cBox`
>   (baseline statement change, NOT yet applied). (2) `Flux2.NumFlux2` is claimed false as stated (its window fields
>   quantify over every `w` satisfying only pointwise boxes + continuity, which does not bound N₃, N₄, s₂), so
>   `trajHyp_flux_fields` is inapplicable; in the paper this is trajectory lemma `F:lem:data`. Plan for
>   `TrajObligation`: ≈ 4.0–6.5k lines, 15–19 files under `Traj/`. Honest total still to write per that scope:
>   ≈ 30–40k lines Lean + 2–5k Python, excluding `HandOffWith` (no Lean producer; unscoped).
> - **New this session (all compiled, 0 sorry, axiom guards pass):** `Glue/{EndConv, PhysEnd, BootstrapInst,
>   BootstrapLate}.lean`, `LemmaU/{Weight, WindowSob, B3bcStrict, Spec, Profile}.lean`.
> - **Baseline statement changes made (all logged in PROGRESS_LOG Session 4):** `ND_mono` gained `hN1`;
>   `Zone3GeomHyp.far_transfer` lost the spurious `kS`/`nS` args; `OverlapWitness` got `open Classical in`;
>   `BootstrapHyp.late_open` and `.reg_open` gained `D.τ₁ ≤ σ`; B3U(b,c) ratio `c'` is 0.48. §44 (2026-12-07): the `hreg` premises of `bridgeM_statement`, `subM_statement`,
>   `contSetM_modBound_statement`, `subM_point` (now public), `contSet_BmodM(_Iend)`, `bmodM_cMod_const_of_sol` now ask
>   `∃ wb, EIReg D B wb ∧ E02Tip wb ∧ EqOn wb (wAt …) (Icc (-XS) XS)` (weaker; conclusions unchanged).
> - **Bootstrap fields:** proved `start`, `gap`, `first_touch` (modulo `TrajObligation`); reduced `init_late`,
>   `late_closed`; `.b3bc` part of `improve` and B3U(a) part of `late_open` proved from the Lemma U targets.
>   Everything else open.
> - **Do not use** `LemmaU/Closure.lean`'s `LemmaUHyp` / `LemmaWStep2Hyp` / `lemmaU_closure` /
>   `ufineStrip_of_ufine` (wrong statements). Targets are in `LemmaU/Spec.lean`.
> - **Next large blocks (none started):** far-field slope equation (M6), the Lemma U energy estimates
>   (M7–M19), `NumU` certificate definition + verifier (M10), `FrameLaw` (G4), hand-off identification (G6b),
>   Theorem U-1 continuity (G8), Lemma G / GS-2 for `reg_open`/`reg_closed`, `SAHypT` producers, restating
>   `ray_to_cyl` (G3). See `SCOPE_LEMMA_U.md` §4 and the checklist at the end of this file.
> - **Update 2026-12-06 (later):** `HairclipGlue/FlowIend.lean` now BUILT (its header comment still says
>   "NOT COMPILED" — stale; left unedited on purpose, since touching the file forces a 10-minute heavy rebuild). New scoping doc
>   `SCOPE_REG_CONT_SLOPE.md` (reg_open/reg_closed, `cont`, slope equation; global order; ≈45k lines left,
>   range 30–70k). Its findings: (a) `BootstrapHyp.cont` was unprovable as stated (needs F2/λ ≤ λ₁, not just
>   `Reg`) → being replaced by one-sided `cont_left`/`cont_right` (PROGRESS_LOG §22); (b) Theorem U-1 is
>   largely formalised already (`U1_holds`, `U1c_holds`, `U1dV_holds`), so G8 is medium, not large;
>   (c) `cert5_lemmaU` has 44 UNVERIFIED rows and (K2) slack is only 1.0000677 — not wired into `verify_all.py`.
> - **Update 2026-12-06 (latest):** two blocks closed (PROGRESS_LOG §22–§29, all built, 0 sorry):
>   (1) far-field slope equation — `Far/{RayGraphGeom, RayGraphEq, SlopeEqInst}.lean`; `slopeEq_input`
>   discharged for `bsOfMod`. (2) bootstrap continuity (G8) — `Glue/{SupCont, ContTip, ContRay,
>   ContField}.lean`; `cont_left_statement`/`cont_right_statement` proved for `bsOfMod`/`bsCanon` from global
>   premises only (`Num.TipS`, `SigmaTipBox`, `IsCDF`, `SymAbout`, the `modulation_bc` solution clause).
>   Not yet wired into `bootstrapHyp_of_fields`. **Next:** `late_closed_of` residuals (`hE`, `hArc`),
>   `init_gap`, `det m(P₁) ≠ 0`, `reg_closed`/`reg_open`, then Lemma U M7+.
> - **Update 2026-12-07:** PROGRESS_LOG §30–§34, all built, 0 sorry. For `bsOfMod`/`bsCanon`, from global
>   premises only: `late_closed` PROVED (`Glue/LateClosedInst.lean`); `reg_closed` PROVED for `bsCanon`
>   (`Glue/{RegClosedGS, RegClosedRay}.lean`); `init_gap` PARTIAL (`Glue/InitGapInst.lean`: `.b3bc`, `.b2E j`
>   done; `.b2core` minus the `w″` part; `.b1c` boxes and `.f2` at τ₁ OPEN — these and `det m(P₁) ≠ 0` are one
>   job: Lean form of the `closure.py` weighted Sobolev box bounds at t₁ + C²/C³ tip-chart regularity, and a
>   1e-6-level modulation bound at hand-off). Field scoreboard: proved `start, gap, first_touch*, init_reg,
>   cont_left, cont_right, late_closed, reg_closed`; partial `init_gap, init_late, improve, late_open`;
>   open `reg_open` (SCOPE rows A5–A10). None of the new field theorems is wired into
>   `bootstrapHyp_of_fields` yet (must instantiate with `B = bsCanon …`).
> - **Update 2026-12-07 (later) — `reg_open` layer table (PROGRESS_LOG §35–§36; `Glue/{RegOpenRay,
>   RegOpenArc}.lean`, built):** DONE A6 (GS open, given strict gap), A7b, A7 assembly, A8 (ray tube past the
>   moving top), A9 (uniform arc extension; uses only non-strict B4 at σ). OPEN: A5 (strict GS gap — needs a
>   Lean certificate, cf. `GS_boot_v4c.json`); A7a (slope on [14,28] — needs shrinker arm-vs-ray angle fact);
>   A8-link (needs certificate `rayY(S.Γ 60) > 14 + U`); **A7c (zone-III strict slope) — NO KNOWN SOURCE:**
>   needs an axis-vs-ray angle `|f(τ₁, y_c)| < 2/9` at member centres; (H5)'s s₀ = 0.08 is in the member's
>   own frame and does not give it (SCOPE_REG_CONT_SLOPE row A7c is wrong on this). Candidate fix: sup bound
>   on `f(τ₁)` over y ∈ [~150, 700] from `HandOffWith.h2f` by 1-D Sobolev, plus member coverage of zone III.
>   Check the paper's argument here before investing. A10 (assembly) waits on these.
> - **CORRECTION to the A7c line above (see `NOTE_ZONE3_SLOPE.md`):** not a gap. The paper covers zone III
>   (Lemma G "Strictness"/"Open", certified Z1 = 0.10032, Z2 = 0.2276 via Lemma O deviation bounds). The
>   axis-vs-ray angle IS available: member axis = unit tangent of γ(t₁,·) at the centre (`IsMemberCyl`), so
>   the angle is atan|f(τ₁, y_c)|, and compiled `sup_v_τ₁` (`Glue/ChartReg.lean`) gives |f(τ₁) − U| ≤ 0.02 on
>   [14,700]; with a sharper `|U(700)| ≤ 0.1618` this is κ₁ ≤ 0.182 < 2/9 (far centres must be restricted to
>   y_c ≤ 700). Remaining for A7c: lemma `axis_angle_τ₁` (small) + coverage of zone III by member arcs (large).
>   A7a needs a small shrinker certificate: |arg(S.Γ′(σ)·conj rayDir)| ≤ 0.1 for σ ∈ [16, 31].
> - **Update 2026-12-07 (zone III, PROGRESS_LOG §37–§38; `Glue/{RegOpenZone3, Zone3Cover}.lean`, built):**
>   axis angle κ₁ = 0.182 DONE; zone-III slope ≤ 0.453 DONE given `Zone3Cover`; `Zone3Cover` PROVED at
>   σ = τ₁ only. For σ > τ₁ the tool `mem_arc_of_preconnected` is ready but needs a bound on the transverse
>   displacement of the curve between t₁ and t(τ), which NO bootstrap member supplies directly (B4 bounds
>   h_x, h_xx, ‖h_xxx‖, not h). Lead's recommendation: take the paper's route (D5a) — Lemma O deviation
>   bound via compiled `lemmaO_holds` — rather than the crude route (which needs |h(τ,14)| and far centres
>   beyond 490, neither available).
> - **Update 2026-12-07 (A7c closed, PROGRESS_LOG §39–§40; `Glue/Zone3CoverLate.lean`, built):** `Zone3Cover`
>   proved for `bsOfMod`/`bsCanon` at every σ ≥ τ₁ via Lemma O's arc height bound (`H6.arc_eta_le_of_C0`; no
>   new certificate; far margin 223.77 < 226); zone-III slope ≤ 0.453 unconditional (`zone3_slope_late_bsCanon`).
>   `reg_open` now OPEN only in: A5 (strict GS gap), A7a ([14,28] slope), A8-link, A10 (assembly) — the first
>   three need new FIXED-NUMBER shrinker facts (not yet in `Num.TipS`, no certificate yet).
> - **Update 2026-12-07 (consolidation + tip-box scoping):** `Glue/BootstrapCanon.lean` (built, §42):
>   `bootstrapHyp_bsCanon` is THE single signature listing every remaining bootstrap obligation. Open
>   premises: tip-box block (`hB1c`, `hs1`, `hF2`, `hGS2`), Lemma U block (`hL`, `h_improve`,
>   `h_late_open`), `hO` (TrajObligation, G4). `reg_open` proved modulo `hGS2` + shrinker facts `ArmEndS`,
>   `ArmRampS` (`Glue/RegOpenField.lean`, §41). Tip-box plan: `SCOPE_TIP_BOX.md` (11 modules, ≈4.1k lines).
>   **DEFECT found by that scoping (FIXED 2026-12-07, PROGRESS_LOG §44):** `wAt` is built on `gsU` (a `Classical.choose`, arbitrary
>   outside [−60,60]) but `EIReg` asks C⁴ on (−1,61), so the `hreg` premises of `subM_statement`,
>   `contSetM_modBound_statement`, `contSet_BmodM(_Iend)`, `bmodM_cMod_const_of_sol` can never be
>   discharged as stated — this blocks `det m(P₁) ≠ 0` and the producer of `hsol` (G5). Fix: restate `hreg`
>   as "∃ regular w̄ equal to `wAt` on [−60,60]" and generalise the private lemmas in
>   `ModM/ContSetComplete.lean` (statement change to baseline — needs lead/Opus review).
> - **Update 2026-12-07 (tip-box block CLOSED, PROGRESS_LOG §43–§48, all built):** `Glue/{TipBoxNum,
>   TipChartExt, TipBoxLam, HandOffDet, InitF2, TipRayCompare, TipBoxFar, GS2Boot, BootstrapCanon2}.lean` +
>   `ModM/TipCongr.lean`. Proved for `bsCanon`: full `init_gap`, `MemF2` at τ₁, `det m(P₁) ≠ 0` /
>   `mem_OMod_handOff`, GS-2 at all times, `reg_open` with no layer premise. **Current single list of
>   remaining bootstrap obligations: `bootstrapHyp_bsCanon'` (`Glue/BootstrapCanon2.lean`).** Its open
>   trajectory premises are only: `hO` (TrajObligation, G4), `hL` (Lemma U launch), `h_improve`,
>   `h_late_open` (Lemma U + Lemma S(A) producers). Still to produce outside it: `hsol`/`hτm` from
>   `modulation_bc` (G4/G5 — now unblocked: `hreg_BmodM` discharges the regularity premise), flow facts on
>   `Iend` (G6a, built), `HandOffWith` from Cert4 + C1Main. Fixed-number premises with NO verifier yet:
>   `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Cells` (tight: 5.3902e-4 vs 5.40e-4), `GS2Sups` (tight: 83.32
>   vs 83.4), `LbarPeak`, `NumEIW`, `ModNum`, `DProfFacts`, `hK6`, `NumU`.
> - **Unverified by the lead:** subagent reports were relayed, not re-audited line by line. Before relying on
>   a new module, read its statements.

**Read this before `HANDOFF_OPUS_FABLE.md` §4 Step 3.** That section describes `HairclipMain.lean` as
150–250 lines of wiring. It is not. Several Step-3 modules reach "0 sorry" by taking the hard estimate
as a structure-valued hypothesis, and some connecting pieces do not exist. Verbatim signatures of every
declaration involved (with file:line) are in **[HAIRCLIP_MAIN_DIGEST.md](HAIRCLIP_MAIN_DIGEST.md)**.

Decision by the project owner (2026-12-01): **close the gaps properly** (no conditional theorem), in
small, separately compiled pieces.

## Disagreement with the previous handoff, and why

1. **"0 sorry" is not "proved".** A hypothesis about the *solution* (`γ`, `B : BSData`) is not a
   certificate. `Cert1`–`Cert4` may contain only statements about fixed numbers/tables that an external
   verifier checks. Anything quantifying over the trajectory must be a Lean theorem. Do not move
   `LemmaUHyp`, `LemmaWStep2Hyp`, `TrajObligation`, `FrameLaw`, `Zone3GeomHyp` or `BootstrapHyp` fields
   into the `Cert*` structures of `hairclip_blowup`.
2. **Do not write `HairclipMain.lean` first.** Written now it either fails to typecheck or carries
   solution-dependent hypotheses. Write it last, after G1–G5 below each compile.
3. **Hypothesis-structure rule for new modules:** a new `structure ...Hyp` is acceptable only if the
   same commit names the theorem that will produce it and it is listed here as open.

## Open gaps (status: V = verified by reading source; D = reported by digest, re-check before relying)

| ID | Gap | Where | Status |
|---|---|---|---|
| **G1** | No concrete `BootstrapData`/`BootstrapHyp` instance. Only the `Unit` toy example exists. 11 of 12 fields (`start`, `gap`, `init_*`, `improve`, `reg_closed/open`, `cont`, `late_closed/open`) have no producer; only `first_touch` has one (`Cells.firstTouch_of_cells`). Scalar members are stated as pointwise bounds, not as `Q i τ ≤ c i` with continuity. | `Bootstrap.lean:121,126`, `BootstrapStatement.lean:43–125`, `BSMembers.lean:238–242` | V |
| **G2** | Lemma U energy estimates assumed: `LemmaUHyp.energy_crude`, `.energy_fine`, `.v_bounds_zoneI_II` are hypotheses; `lemmaU_closure` returns them and discards `SA_theorem_holdsT`/`hU1dV`. Source maths: `lemmaU_v44.tex`. | `LemmaU/Closure.lean:112–127, 241–260` | V |
| **G3** | Lemma W / Lemma O step 2 assumed: `LemmaWStep2Hyp.ray_to_cyl` is the conclusion of `ufineStrip_of_ufine` up to constant rounding. Source: `lemmaU_v44.tex:475`, `lemmaO_v32.tex:79`. | `LemmaU/Closure.lean:311–339` | V |
| **G4** | No producer for `Step3.FrameLaw` on `modDom` (needs two-sided `HasDerivAt`; `modulation_bc` gives one-sided on `Ici τ₁` — extend `B.P` below `τ₁` and glue), nor for `Cells.TrajObligation` (`pairings_le_totS` is pointwise, `TrajHyp.energy` is integrated), nor `Zone3GeomHyp`. | `BSMembers.lean:124`, `Cells/BSBridge.lean:62`, `Zone3/Assemble.lean:368` | D (no producers found by grep: V) |
| **G5** | Modulation → endgame glue: `U1P.modulation_bc` returns `τm : EReal` + one-sided derivative, not `P2cEnd`; `M1.endgame_of_BS` wants `Dm : ℝ≥0∞`/`modDom`/`physEnd`; `Bootstrap` uses `WithTop ℝ`. No conversion lemmas. Also `contSet_BmodM_Iend.hreg` needs EIReg ∧ E02Tip on all of `BmodM`; path-in-`BmodM` needs `B1cBox16` not `B1cBox`; `Λbar ≥ sup(Lbar + twoC)` unchecked (`U1P/Misc.lean` doc). | `U1P/ContSetMod.lean:95–107`, `M1FrameLaw.lean:260`, `ModM/ContSetComplete.lean:856` | D |
| **G6** | Flow-side glue: `IsCDF`/`SymAbout` exported on `Ioo 0 T` only (and SymAbout only for `ofReal T < Tstar`), `modulation_bc` needs them on `Iend t₀ Tend`; no `IsCDF` mono/union lemma. `P₁ ∈ OMod`, `cMod P₁ = 0` not derived from hand-off. `H6_at_time_of_maximal` feeds only `HandOffWith.h6`, which nothing consumes. `endgame_of_BS` gives `EndgameConclusionL` (no `not_extendable`; re-derivable as in `HairclipGlue/OfFlow.lean:79–82`). | `HairclipGlue/C1Main.lean`, `HandOff.lean:163`, `EndgameCore.lean:94` | D |
| **G7** | `memB4_closure_of_bs`: fine as a bootstrap improvement step (weak `MemB4` in, strict `OBounds` out); its `MemB4 τ'` conclusion is redundant. No action beyond using the strict bounds in G1's `improve`. | `Zone3/Assemble.lean:356–381` | V |

## Name corrections to the handoff
- `jointScaling_totS` → `Cells.totS_jointScaling` (`Cells/TotS.lean:2221`)
- `Num.TipS` → `_root_.Hairclip.Num.TipS` (`M1Tip.lean:26`)
- `firstTouch_of_cells` takes `cells_B1_statement T` (= `cells_B1_A15`), not `B1_of_cells_A15`
- `exists_b2_closure_zero` takes a sign disjunction; the handoff's bracket is the second disjunct (`C1/Gamma0.lean:180`)
- Slow data is split `SlowData`/`SlowData5`/`SlowData6`; use one `D6 : U1P.SlowData6` and project.

## Recommended order (each item = one small module, compiled alone, logged in PROGRESS_LOG.md)
1. **G6a** `IsCDF` mono/restriction lemma + `not_extendable` re-derivation. Small, self-contained. `[SONNET]`
2. **G5a** interval-end conversions `EReal ↔ WithTop ℝ ↔ ℝ≥0∞` for `modDom`/`Iend`/`physEnd`. Small. `[SONNET]`
3. **G4a** two-sided `FrameLaw` at `τ₁` by extending `P` below `τ₁`. Medium. `[OPUS]` signature, `[SONNET]` proof.
4. **G1** concrete `BootstrapData` for the Step-3 members; prove fields one at a time (`gap`, `init_*` first; `improve` last — it consumes G2, G3, G4, Zone3). `[OPUS]`
5. **G2/G3** Lemma U / W energy estimates. Largest item; scope against `lemmaU_v44.tex` (in `archive/` or `s1spec/writeup/`) before estimating. `[OPUS]`
6. **G5b/G6b** `BmodM` continuation-set reachability; `OMod`/`cMod = 0` at hand-off.
7. Only then `HairclipMain.lean`.

Heavy `Curve`/`HairclipGlue` builds (handoff Step 2) are independent of all this and should still be
run, one at a time, with ≥ 10 GB RAM free (only ~3.7 GB was free at session start — close other apps).


## Progress
- **Traj T3–T4 2026-12-08, both COMPILED (`PROGRESS_LOG.md` §61):** `Traj/JoinE02.lean`: `rhsA_eq_pairE0`, `rhsB_eq_pairE2` (via `(ρw̃″)″ = ρD_ρw̃` a.e.), `pair0/pair2_congr_XS`, and `lam_deriv_pairings` (`Λ′ = 2(pairE0 + ε pairE2 + μ(pair0 + ε_I pair2))` at a regular representative `wb`, needs `τ₁ < τ′`). `Traj/StateBoxes.lean`: `stateBoxes_of_mem`/`stateBoxes_bsCanon`: `MemOthers` + `Jet810` ⇒ `EIBox`, `E0Box`, `E2Box`, `JetBox16`, `d2a` (deriv form), `EBox`, and the `w″` half of `BeBox` at `wb`. **Not given:** the `|w′| ≤ 0.0153` half of `BeBox` on [34.25, 60] (needs the level-1 chart identity, scope T3 `BeBox`). Next: `normsOf`/`K0OR`/`K2OR` congruence `wb ↔ B.w`, `ModState`, `EnergyRate`.
- **Traj T2 2026-12-08, compiled 2026-12-08 (user build, first attempt, no repairs) (`PROGRESS_LOG.md` §60):** `Traj/JetInduction.lean`: `trajObligation_of_jet` / `trajObligation_bsCanon_of_jet` give `TrajObligationJ` (`TrajObligation` with `Jet810` = `|w|,|w′| ≤ 1e-3` on [8,10.25] added to the antecedent) ⇒ `Cells.TrajObligation`. The argument is a nested first touch: `cells_B1` + `LbarPeak` + `jet812_of_peak` give 2e-4, and `jetQ` is continuous via `supR_tip_continuousOn`. Feasible and non-circular. Also `d2a_deriv` (`wD1`→`deriv`) and `jetBox16_of_B1c`. Left for T10: `hOJ`, `hinit` (hand-off `Λ(τ₁)`).
- **Traj T1 2026-12-08, COMPILED (`PROGRESS_LOG.md` §59):** `Traj/PairingsD2a.lean`: `pairings_le_totS_d2a`, the same conclusion as `Cells.pairings_le_totS` with `H8Box` replaced by the `B1cBox.d2a` row (`deriv` form), via `ModM.E02_hair_block2_of_d2a` + `ebox_of_d2a` (`JetBox16` + `d2a` + `E0Box.2`=`w34`). The sliver row `|w″| ≤ 0.02` on [31.25, 34.25] is no longer needed. Still open: the `wD1`↔`deriv` bridge at the call site, and `JetBox16` on (8, 10.25) (T2 `JetInduction`).

- **Far/energy M10–M12 2026-12-08, ALL THREE COMPILED 2026-12-08 (`Glue.TipEnergy` ✔, `Glue.EnergyCanon` ✔, `Glue.EndgameCanon2` ✔; proof-level repairs only, axiom guards `[propext, Classical.choice, Quot.sound]`; `PROGRESS_LOG.md` §58):** `Glue/TipEnergy.lean` gives the tip `L²` curvature bound on `x ∈ [0,31]` from `Λ`; the `wTilde`/`normRhoSq` coverage question is resolved: they do cover `[0,31]`. `Glue/EnergyCanon.lean` adds `energy_bsCanon` (`Crest = 0.52/28`). `Glue/EndgameCanon2.lean` adds `endgame_handOff'`, where only the 4 open bootstrap antecedents remain (`Cray = 0.52`, `Kfar = 0.0036/λ₁`). No new premises or open items.
- **Far/energy M9 2026-12-08, COMPILED (`PROGRESS_LOG.md` §57):** `Glue/FlowLength.lean`. `flowLength_antitone`: for `IsCDF I γ`, `Icc s t ⊆ I`, `s ≤ t`, `∫₀^{2π}‖∂θγ(t)‖ ≤ ∫₀^{2π}‖∂θγ(s)‖` (via `L′ = −energy1 ≤ 0`); exactly the `L₁` conjunct of `EnergyRegions`. No new hypotheses; reuses `Curve/Arclength`+`Curve/Energy` calculus.
- **Far/energy M7, M8 2026-12-08, COMPILED (`PROGRESS_LOG.md` §56):** `Glue/FarParam.lean` (period/mirror reduction; tip ∪ ray ∪ far arm ⊇ `uIcc θ₀ θend` by connectedness; tip arc `|Γ| ≤ 65` on GS-2; ray points with `|Γ| ≥ 130` have `y ≥ 43`) and `Glue/FarCoverCanon.lean` (`far_cover_bsCanon`: exactly the `far_cover` antecedent of `endgame_handOff` for `bsCanon`, any `Cray ≥ 0.52`, `Kfar ≥ 0.0036/λ₁`). No new hypotheses, no new open items. Not yet wired into `endgame_handOff` (waits for `energy`, M9–M11).
- **Far/energy M5 2026-12-08, COMPILED (`PROGRESS_LOG.md` §55):** `Glue/FarChain.lean`. Every parameter between `ϑ(σ, Ymax σ)` and `θend` lies on a far B4 arc at `t(σ)`, so the `Kfar` bound holds there and at the mirror (also for `bsCanon`). Feasible: the `Horizon` (ā ≤ 2.14e-7) premise was only needed for the arc height, which `eta_far` gives from (F2) (end-face margin 11.95λ₁ < 226λ₁). The chain uses connectedness of `farCentres` and local meeting. No new hypotheses. Compiled 2026-12-08 (axiom guards clean).
- **Far/energy M4, M6 done 2026-12-07 (`PROGRESS_LOG.md` §54):** `Glue/FarEndArc.lean` (`θend = θ₀ ± π` lies in its own far member's B4 arc at every time of `[t₁, t(τ)]`, `ξ_C(γ(s,θend)) = 0`; `Kfar` disjunct at `θend`) and `Glue/FarRayEnd.lean` (`ϑ(σ, Ymax σ)` lies on a B4 member arc via the public `Zone3Cover` (closed `y`-range), `Kfar` disjunct there and at the mirror, also for `bsCanon`; far-490 form via public `cover_core`/`eta_far`, no re-proof), both COMPILED, no new hypotheses.
- **Far/energy M3, M2 done 2026-12-07 (`PROGRESS_LOG.md` §53):** `Glue/FarCurvRay.lean` (`|κ_Γ(ϑ(τ,y))| ≤ |B.fD τ y|/y` on `(14, Ymax)`, ray/mirror disjuncts with `Cray = 0.52` from B2′.f1 / B3U(b)) and `Glue/FarCurvArc.lean` (`|κ| ≤ K₂/L` on a graph arc with (A); `Kfar` disjunct on all B4 member arcs for `Kfar ≥ 0.0036/λ₁`), both COMPILED, no new hypotheses; ray-chart C² at `τ ≠ τ₁` not needed (1D inverse function theorem from the C¹ chart + smooth slice).
- **Far/energy M1 done 2026-12-07 (`PROGRESS_LOG.md` §52):** `lean/CWFlow/Hairclip/Glue/FarSym.lean` (COMPILED, no sorry) proves the `SymAbout` symmetry facts — signed curvature even about `θ₀` (`curv_reflect`), `abs_curv_reflect`, `curve_symm` / `abs_curv_reflect_curve` for rescaled slices `(P).curve γ`, and `farEnd_real` (`θend = θ₀ ± π` real point, imaginary tangent).
- **STATEMENT DEFECT found 2026-12-07 (see `SCOPE_FAR_ENERGY.md`):** `M1.FarCover.cover` / `Zone3M1Hyp.far_cover` are unsatisfiable as stated: they quantify over ALL θ, but `S.rayPt y (h y)` covers only one arm; by `SymAbout` the mirror arm is `conj` of it, and there the only alternative `|κ_phys| ≤ Kfar` fails as λ → 0 (κ_phys ≈ Cray/(yλ)). Lead (Fable) checked `M1Regions.lean:47`, `Zone3/Assemble.lean:423`, `Shrinker.rayPt`, `U1.SymAbout` and agrees. Fix = add a mirror disjunct `conj (c θ) = S.rayPt y (h y) ∧ |curv c θ| ≤ Cray / y` (REPAIRED and compiled 2026-12-07: `M1Regions`, `M1Assemble`, `Zone3.Assemble`, `Glue.EndgameCanon` rebuilt by the user, build reported successful; PROGRESS_LOG §51. Light modules outside EndgameCanon's import closure — `All`, `All2`–`All6`, `Sonnet.EndgameNumbers`, and any `Glue.*` it does not import — are stale and need a recompile-only build, no edits). `energy` is producible; plan M1–M12 ≈ 3.3k lines in that scope doc; needs length decrease of the flow (not in tree).
- §50 `Glue/EndgameCanon.lean`: **COMPILED 2026-12-07** (two proof/import repairs, no statement change; guards pass). NEW OPEN ITEMS it exposes: `Zone3M1Hyp.far_cover` and `.energy` (`EnergyRegions`) have no producer anywhere in the tree; extra fixed-number premise `P₁.lam ≤ 6.75e-5` (should come from the hand-off certificate). G5b route: members at τ ⇒ `P τ ∈ BmodM … (5.3085e-8)²` (`mem_BmodM_of_mem`, `path_BmodM_bsCanon`); the `B1cBox16` worry is NOT a defect — the missing `[8,10.25]` jet rows come from B1(b)+`LbarPeak` via the region-[8,12] Sobolev sup on `0.94·w̄` (`jet812_of_peak`, ≤ 2e-4). `endgameInputs_handOff` (members, G5b, `P2cEnd`, `hin` from the hand-off data, conditional on `hO`, `hL`, `h_improve`, `h_late_open`) and `endgame_handOff` (`M1.endgame_of_BS` via `Zone3.m1Inputs_of_BS`, additionally conditional on the producer-less `Zone3M1Hyp.far_cover`, `.energy`). See PROGRESS_LOG §50.
- §49 `Glue/ModSolInst.lean`: built, guards clean. **G4/G5 `hτm`/`hsol` PRODUCED** for the hand-off data: `exists_modSol_handOff` applies `U1P.modulation_bc` at `Q₁ = (t₁,λ₁,ξ₁,α₁)` (`hP₁` = `mem_OMod_handOff`, `hc` = `cMod_handOff`; no open premise) and returns `τm`, `P`, `toFP (P τ₁) = P₁`, `hτm`, `hsol` (with `I = Iend t₀ Tend`), `c_j = 0` along the path and the end clause; `modEnd_BmodM` (end clause on `BmodM`, `hreg` by `hreg_BmodM`); `exists_modSol_bsCanon` gives `hin` and `P2cEnd` for `bsCanon` (inputs of `endgame_of_BS`) given `Tend = ↑Tmax`, `0 ≤ t₀` and the **G5b residual**: path in `BmodM … Λ̄` on the modulation interval (reduced by `mem_BmodM_of_sol` to GS, `ValidityBox`, `Λ ≤ Λ̄`, `CoreBoxes` of `wAt (P τ)` — from bootstrap members, not done). See PROGRESS_LOG §49.
- §48 CORRECTION to §47: `Glue/GS2Boot.lean` and `Glue/BootstrapCanon2.lean` are now **COMPILED**, guards clean (one fix: `abs_add` → `abs_add_le`; no statement changed). `RegOpenGS2` for `bsCanon`, `reg_open` without layer premise (`regOpen_bsCanon_noLayer`) and `bootstrapHyp_bsCanon'` are PROVED modulo the listed premises (open (B): `hO`, `hL`, `h_improve`, `h_late_open`; new cert items `GS2Cells`, `GS2Sups`, `LbarPeak`). See PROGRESS_LOG §48.
- §47 Tip-box M9/M10/M11 WRITTEN, **NOT COMPILED** (the build was killed for low memory before the module was reached): `Glue/GS2Boot.lean` (`regOpenGS2_bsCanon`, `regOpen_bsCanon_noLayer`: GS-2 at every bootstrap σ from members at σ + NEW certificate items `GS2Cells`, `GS2Sups`, `LbarPeak`) and `Glue/BootstrapCanon2.lean`: **`bootstrapHyp_bsCanon'` is now the single list of remaining bootstrap obligations**; open (B) premises: `hO`, `hL`, `h_improve`, `h_late_open`. Build both before relying on them. See PROGRESS_LOG §47.
- §46 Tip-box M5/M6 built, guards clean: `Glue/TipRayCompare.lean` (tip↔ray chart comparison on x∈[34.25,60] at τ₁: `|w′| ≤ 1.1e-3`, `y|w″| ≤ 0.13`) and `Glue/TipBoxFar.lean`: `hB1c` (`memB1c_τ₁_bsCanon`), `hs1` (`hs1_τ₁_bsCanon`) and the FULL `init_gap_statement` for `bsCanon` (`initGap_bsCanon`) PROVED from fixed-number premises only (`Num.TipS`, `SigmaTipBox`, `ArmRampS`, NEW `ArmCoreS`, `NumEIW`, `ModNum`, `DProfFacts`, `hK6`) + flow + hand-off. Not yet wired into `bootstrapHyp_bsCanon` (M11).
- §45 Tip-box modules without new certificate, all built, guards clean: `Glue/TipChartExt.lean` (M2: smooth even extension of the (GS°) chart via `local_GSo` + `ContDiffBump`; `∃ w̄, EIReg D (BU1 S) w̄ ∧ E02Tip w̄ ∧ EqOn w̄ (wAt …)` at every `tlx Q ∈ 𝒪_GS`, hence the §44 `hreg` premise is discharged on all of `BmodM` (`hreg_BmodM`) and at the hand-off), `Glue/TipBoxLam.lean` (M4 + `Lam_congr_XS`: `ValidityBox`, `CoreBoxes`, B1(c) rows on [0,34.25] at τ₁), `Glue/HandOffDet.lean` (M8: **`det m(P₁) ≠ 0` PROVED**, `mem_OMod_handOff`), `Glue/InitF2.lean` (M7: **`hF2` PROVED**, `memF2_τ₁_bsCanon`, no `hsol` needed). Fixed-number premises: existing `ModM.ModNum S D (BU1 S)`, `EIS.NumEIW S eiC`; `D : SlowData5`. Still open: `hB1c` rows `d1` on [34.25,60] and `w60`, `hs1` (M5, cert `ArmCoreS`), `hGS2` (M9/M10). See PROGRESS_LOG §45.
- §44 ModM `hreg` repair (approved baseline change): `EIReg`/`E02Tip` premises on `wAt` replaced by `∃ w̄` regular with `EqOn w̄ (wAt …) (Icc (-XS) XS)` in `bridgeM_statement`, `subM_statement`, `contSetM_modBound_statement`, `subM_point` (now public), `contSet_BmodM(_Iend)`, `bmodM_cMod_const_of_sol`; congruence lemmas in new `ModM/TipCongr.lean`. All6 + Glue/Far/LemmaU rebuilt OK; no heavy module depends on the change. Producer of `w̄` (M2 `TipChartExt`) still open. See PROGRESS_LOG §44.
- §43 `Glue/TipBoxNum.lean` (M1 of `SCOPE_TIP_BOX.md`): built, guards clean. Pure arithmetic: hand-off norms (`A<=5e-8`, `B<=1.5812e-5`, `V0<=1.7678e-7`, `V2<=3.2275e-5`) => `supsV`/`E02S.sset` entries below all first-cell boxes on [0,34.25] (IR `w'` 9.43e-4/1e-3, strip `w''` 0.01943/0.02) and `modBoundsR2` RHS `|(a,b)|<=2.06e-7<=1e-6`; `KR16<=30300`. Not covered: `S2r`, `supv2`, `w2tip` (need D4, V3, W3).
- §42 `Glue/BootstrapCanon.lean`: built, guards clean. **THE single place listing the remaining bootstrap obligations:** `bootstrapHyp_bsCanon` gives `BootstrapHyp (bsBootstrapData … (bsCanon …) (Cells.bsConsts T τ₁ K₀) (toWithTop τm))` with every proved field wired in; open premises: `hO` (TrajObligation, G4), `hB1c`, `hF2`, `hs1` (init_gap at τ₁), `hL` (launch_statement, G2), `hGS2` (RegOpenGS2, A5), `improve_statement`, `late_open_statement`; plus cert items `ArmEndS`, `ArmRampS`, `NumU`, `hK6`, `hDP`. Corollary `bsCanon_members` (`bootstrap_closure`). Field table in the module docstring and PROGRESS_LOG §42.
- §41 `Glue/RegOpenField.lean`: built, guards clean. `reg_open_statement` PROVED for `bsCanon` (`regOpen_bsCanon_gs2`) from the standard global premises + two NEW fixed-number shrinker facts (`ArmEndS`, `ArmRampS`, OPEN certificate items, see end of file) + ONE layer premise `RegOpenGS2` (= conclusion of A5, GS-2 `GSWith … 5.40e-4 0.0410` at every bootstrap σ). A8-link (`link_curve`: link abscissa at σ is in (0,60), then tip-chart closeness), A7a (`rampSlope_bsCanon`, |f| ≤ 1/5 on [14,28] from GS-2 + arm angle; no B1(c)/ψ̂₃/ĥ₂ number) and A10 DONE. A5 OPEN: needs slow-manifold (D) region sups of ψ̂₃, ĥ₂, ψ̂₃′, ĥ₂′, the Λ step on [8,10.25] (numeric `K.Lbar` premise), chart evenness, and `GS_boot_v4c.json` for the GS-2 numbers. See PROGRESS_LOG §41.
- §40 `Glue/Zone3CoverLate.lean`: COMPILED (proof-level repairs only, no statement changed, nothing removed; guards clean). `Zone3Cover` PROVED for every σ ≥ τ₁ (`zone3Cover_late_of`, `zone3Cover_bsOfMod`, `zone3Cover_bsCanon`), hence A7c — zone-III `|f(σ)| ≤ 0.453 < ½` for `bsCanon` at every σ without `hcov` — PROVED (`zone3_slope_late_bsCanon`). See PROGRESS_LOG §40.
- §39 `Glue/Zone3CoverLate.lean`: WRITTEN, NOT COMPILED (build killed for low memory before the module was reached). Proves (if it compiles) `Zone3Cover` for `bsCanon` at every σ ≥ τ₁ via Lemma O `C₀` (`H6.arc_eta_le_of_C0`) + open–closed arc identification along a fixed-radius path (U-1 (d) continuity), centres 300/490 only, F2-based time ratio; and `zone3_slope_late_bsCanon` (`hA7c`, κc=0.453) without `hcov`. See PROGRESS_LOG §39.
- §38 `Glue/Zone3Cover.lean`: built. `Zone3Cover` PROVED at σ = τ₁ for `HandOffId`-data / `bsCanon` (`zone3Cover_τ₁`, `zone3Cover_τ₁_bsCanon`; generic arc-identification `mem_arc_of_preconnected`), hence zone-III `|f(τ₁)| ≤ 0.453` without `hcov` (`zone3_slope_τ₁_bsCanon`). σ > τ₁ OPEN: needs a transverse positional bound (e.g. `|h(τ,14)|` on `[τ₁,σ]`, not supplied by BS) or the Lemma O deviation route, plus `ϑ₁(y_c) ∈ farCentres` for `y_c ∈ (490,700]`. See PROGRESS_LOG §38.
- §37 `Glue/RegOpenZone3.lean`: built. A7c layer (1) PROVED (`axis_angle_τ₁`: member axis within `κ₁=0.182<2/9` of the ray at τ₁, from `sup_v_τ₁` + sharpened `|U|≤0.1618`) and layer (3) PROVED given coverage (`zone3_slope_of_cover`, `_bsOfMod`, `_bsCanon`: `|f|≤0.453<½` = premise `hA7c`). Layer (2) coverage `Zone3Cover` still OPEN (only stated). See PROGRESS_LOG §37.
- §36 `Glue/RegOpenArc.lean`: built. `reg_open` layer A9 PROVED for `bsOfMod`/`bsCanon` (`oMembers_open_bsOfMod`, `_bsCanon`): `OMembersAt` at `t(τ)` for all `τ ∈ [σ,σ+δ]` from B4 at σ only (non-strict `|h_x| ≤ ¼`) + `modulation_bc` clause; uniform δ via `MonoArc.step` (step depends only on min speed and member-independent derivative bounds of γ, `xi_bounds`), no compactness of members. A7c still OPEN: missing axis angle `|f(τ₁,y_c)| < 2/9` at member centres (no producer; (H5) `s₀=0.08` is NOT an axis angle — SCOPE A7c estimate flawed) + coverage/identification; only the final step `axis_slope_compose` (`κc=(4κ₁+1)/(4−κ₁)`) compiled. See PROGRESS_LOG §36.
- §35 `Glue/RegOpenRay.lean`: built. `reg_open` layers PROVED for `bsOfMod`/`bsCanon`: A8 ray-chart tube (`ray_tube`, `ray_tube_frame`, `rayTube_bsOfMod`: charts with `|f| ≤ ½` on `[14, Ymax(τ)]`, `τ ∈ [σ,σ+δ]`, past the moving top, from strict slope `κ < ½` at σ), A6 GS open (`gsOpen_bsOfMod`, via `gsGap_open_holds`, premise = A5 GS-2), A7 assembly (`slope_strict_of_parts`, A7b from members; A7a, A7c premises). `reg_open_statement` NOT concluded: open A5 (NEEDS-CERT), A7a, A7c, A8-link (needs `x₀ < 60`, i.e. a shrinker fact `rayY(S₁(60)) > 14 + |u(60)|`), A9, A10. See PROGRESS_LOG §35.
- §34 `Glue/RegClosedRay.lean`: built. `reg_closed_statement` PROVED for `bsCanon` (`regClosed_bsCanon`) from `Num.TipS`, `IsCDF`, `SymAbout`, the `modulation_bc` clause + members on `[τ₁,σ)`: row A2 (ray-chart limit with the moving top) via a window root on all of `[14, Ymax(σ)]` (`ray_near`), tip-chart closeness (`tip_close`) and link-free section uniqueness (`sec_unique`, from `ray_core`) instead of Arzelà–Ascoli (`ray_limit_curve`, `ray_limit_frame`). Not yet wired into `bootstrapHyp_of_fields`; `reg_open` untouched. See PROGRESS_LOG §34.
- §33 `Glue/RegClosedGS.lean`: built. `reg_closed` layers A1 + A3 PROVED for `bsOfMod`/`bsCanon` from global premises (`IsCDF`, `SymAbout`, `modulation_bc` clause) + members on `[τ₁,σ)`: (GS) at `P(σ)` (`gs_closed`, via `gs_limit_frame`) and `OMembersAt` at `t(σ)` (`oGraph_closed`, via `arcPersist` + B4 + Lemma O1); `regClosed_gs_oMembers_bsOfMod`/`_bsCanon`. `reg_closed_statement` NOT yet concluded: remaining is A2, the ray-chart limit on `[14, Ymax(σ)]` with moving top (then ~30 lines via `memReg_bsCanon_of_wit`). See PROGRESS_LOG §33.
- §32 `Glue/InitGapInst.lean`: built. `init_gap` at τ₁: `.b3bc` PROVED (`memB3Ubc_τ₁_of_handOff`), `.b2E j` PROVED mod numeric (K6) `hK6` (`init_gap_far_of_handOff`, `_bsCanon`); `.b2core` reduced to `s1` (`sup y|w″(τ₁)|≤0.6`, OPEN) given `SA.DProfFacts Ds` (`bsQ_b2core_τ₁_of_s1`); `.b1c` (non-α) and `.f2` OPEN (first-cell box assertion / modulation lemma at the hand-off state); `det m(P₁) ≠ 0` reduces to the same box facts via `subM_holds`. See PROGRESS_LOG §32.
- §31 `Glue/LateClosedInst.lean`: **COMPILED** (corrects §30 "not compiled"): `lake build CWFlow.Hairclip.Glue.LateClosedInst` succeeds, axiom guards pass, no statement changed.
- §30 `Glue/LateClosedInst.lean`: WRITTEN, **NOT COMPILED** (single build killed for low memory). Discharges all four `late_closed_of` residuals (`hFL`, `hl1`, `hE` = `hE_bsOfMod`, `hArc` = `arcEndCont_of_flow` via Lemma O1 `graphGauge`) and states `lateClosed_field_bsOfMod`/`_bsCanon` = `late_closed_statement` from the same global premises as `contLeft_field_bsOfMod`. Build before use. See PROGRESS_LOG §30.
- B7 `Glue/ContField.lean`: built. **G8 bootstrap fields `cont_left`/`cont_right` PROVED** for `B = bsOfMod …` and `bsCanon` with `τmod = toWithTop τm`, exactly as `cont_left_statement`/`cont_right_statement` (`contLeft_field_bsOfMod`, `contRight_field_bsOfMod`, `_bsCanon`). Residual premises (global only): `Num.TipS S`, `SigmaTipBox S` (shrinker numerics), `IsCDF I γ`, `SymAbout I γ θtip` (flow, G6a), `↑τ₁ < τm` + the `U1P.modulation_bc` solution clause on `[τ₁, τm)` (G4/G5). No statement mismatch. See PROGRESS_LOG §29.
- B4 `Glue/ContRay.lean`: built. Far-field quantities continuous for `bsOfMod` data: full `bsQ .b2core` (with ContTip's wD2 part), all `bsQ (.b2E j)`, `bsQ .b3bc` (`contOn_ray_bsOfMod`; one-sided `contLeft_ray_bsOfMod` with `a ≤ ¼` only on `[τ₁,σ)`, `contRight_ray_bsOfMod` with `a < ¼` only on `[τ₁,σ]`; the point σ / right neighbourhood handled by continuity of `a`), from U-1 (d) (`U1dV_of_tipS`) + `Num.TipS` + `modulation_bc` clause + MemReg + flow facts. Every index of `cont_left`/`cont_right` now has a lemma; remaining: B7 assembly. See PROGRESS_LOG §28.
- B-M2 `Glue/ContTip.lean`: built. Tip-chart quantities continuous for `bsOfMod` data: `bsQ .b1c`, `bsQ .f2` and the `wD2` sup of `qB2core` (`contOn_tip_bsOfMod` on `[τ₁,σ]`; one-sided forms `contLeft_tip_bsOfMod`/`contRight_tip_bsOfMod` with exactly the `Reg` premises of `cont_left`/`cont_right`), from `modulation_bc` solution clause + MemGS + flow/shrinker facts (no F2 needed); generic `w_eq_dxk` (derivWithin ↔ dxk on the closed chart interval). Remaining for `cont_left`/`cont_right`: ray parts of `.b2core`, `.b2E j`, `.b3bc` (B4) and assembly (B7). See PROGRESS_LOG §27.
- C5 `Far/SlopeEqInst.lean`: built. `slopeEq_input_of_U1dV` (general B: `U1dVConcl` + path id + MemGS/MemG + `t∈I`/`IsCDF` + λ₁>0 + λ>0/FrameLaw on (τ₁,σ) ⟹ `LemmaU.slopeEq_input B σ`, cθ = −Re rayDir); `slopeEq_input_bsOfMod` (B = bsOfMod: from exactly the premises of `smooth_input_bsOfMod`). See PROGRESS_LOG §26.
- C-M2 (+C4) `Far/RayGraphEq.lean`: built (`rayGraphEquation`: H_τ = −∂_y gOp H − (¼−a)(yH′−H) − b(Re u·H′+Im u); `slopeEqAt_of_rayGraph`: exact `SA.SlopeEqAt` for V = ∂_yH(·,eˢ), cθ = −Re rayDir; `slopeEqAt_congr`). Remaining for `slopeEq_input`: C5 instantiation (open subset of `regionV`, `B.f = pθ H`, FrameLaw/IsCDF inputs). See PROGRESS_LOG §25.
- C-M1 `Far/RayGraphGeom.lean`: built (`kss_rayCurve`: ν = rayDir(i−H′)/J and J·κ_ss = ∂_y gOp H on ContDiffOn 3; gA=coefA, gB=coefB; rotation invariance of curv/dS/kss). See PROGRESS_LOG §24.
- G5a `Glue/EndConv.lean`: built.
- G5c `Glue/PhysEnd.lean`: built.
- G1 `Glue/BootstrapInst.lean`: built; exact encoding (`bs_iff`); 3 of 12 fields proved (`start`, `gap`, `first_touch`, the last modulo `TrajObligation`/G4); open: `init_reg`, `init_gap`, `init_late`, `improve`, `reg_closed`, `reg_open`, `cont`, `late_closed`, `late_open` (as `*_statement` defs). B4 moved from the scalar family to `Late`.
- B-M1 `Glue/SupCont.lean`: built; continuity of `supR` in a parameter (fixed/moving compact interval, `Ico`=`Icc` sup); for the `cont_left`/`cont_right` proofs (PROGRESS_LOG §23).
- Statement fix: `BootstrapHyp.reg_open` (and `reg_open_statement`) now carries the premise `τ₁ ≤ σ`, like `late_open` (PROGRESS_LOG entry 15).
- B3U(b,c) improvement ratio `c'` changed 0.45 -> 0.48 (`Glue/BootstrapInst.lean`, `bsC'`; provisional: certificate 0.449411 per-cell, about 0.462 with uniform B-hat): built; `BootstrapLate` rebuilt unchanged.
- `BootstrapHyp.cont` replaced by `cont_left`/`cont_right` (ContinuousWithinAt at one point, with member hypotheses; old `cont` unprovable without F2) and `late_closed_of.hE` given member hypotheses (PROGRESS_LOG §22); `cont_left_statement`/`cont_right_statement` in `Glue/BootstrapInst.lean` remain OPEN.
- Lemma U M1 `LemmaU/Weight.lean`: built (`w_min = 0.73492`, `D, phi >= 1`, support, window lower bound `PsiU >= w_min`).
- Lemma U M2 `LemmaU/WindowSob.lean`: built (`window_energy_le`, `windowSobolev`, `S0U`, `S1U`).
- G1 `init_late` (`Glue/BootstrapLate.lean`, `init_late_of`): reduced to `0 ≤ C0_k` (numbers), the B3U(a) bounds at τ₁ for ρ ∈ [56λ₁, r_χλ₁] (launch (a)/(K2), G2) and (H5) for `B` (hand-off, G6b). The (F1) and B4 parts are proved.
- G1 `late_closed` (`Glue/BootstrapLate.lean`, `late_closed_of`): the (F1) part is proved unconditionally. The rest is reduced to `FrameLaw B σ` (G4), `0 < λ₁`, joint left-continuity of the energies 𝔈^ρ_j (U-1, G8), and left-continuity of the end slice of the Lemma O graph functions (`ArcEndCont`, G6). Arc uniqueness (`monoArc_eq`) is proved.
- Lemma U M3 `LemmaU/B3bcStrict.lean`: built. `qB3bc_le_048` (the `.b3bc` part of `improve`) from U-crude `≤ B̂` (uniform) **plus U-fine `≤ B̂^fine` on [150,168.67]λ₁**, C³ of `v∘exp`, integrability, λ continuous and `λ ≤ λ₁`, `|α₁| ≤ 1.5e-4`; true worst ratio 0.4543. Uniform `B̂` alone does NOT give 0.48: `|y f_y|` ratio ≈ 0.5007 near r_χλ₁ (proved at 0.51, `b3bc_strict_crude`); SCOPE §1.5's 0.462 is the `|f|` ratio only.
- Lemma U M4 `LemmaU/Spec.lean`: built. Target statements `uCrude_statement`, `uFine_statement`, `launch_statement` (OPEN, replace `LemmaUHyp`); glue to `.b3bc` improve, B3U(a) part of `late_open`, and `init_late` proved. Open inputs: see last section.
- G4a/G5 `Glue/FrameOfMod.lean`: built. `bsOfMod` (B.P = affine extension of the `modulation_bc` path below τ₁, (a,b) = 𝒜₀,𝒜₁(P)); FrameLaw (two-sided, incl. τ₁), λ>0, `tOf B = t∘P` on `modDom τ₁ (durOf τ₁ τm)`; `P2cEnd` given a `ContSet` containing the path + `Tend = ↑Tmax` + `0 ≤ t₀`; `frame_input`/`lamPos_input` discharged; packaged `exists_bsOfMod` (PROGRESS_LOG §16).
- G6b `Glue/HandOffInst.lean`: built. `HandOffId` (B at τ₁ = hand-off frame/charts/(H5) data), `bsOfHandOff` (spliced chart choice); proved lam1Pos/alpha1/H2/H3 inputs, (H5) for B, B4 and `init_late` (mod launch/G2), MemGS, `init_reg` mod `|f(τ₁)| ≤ ½` (reduced to sup|f−U₁| ≤ 0.2), `cMod P₁ = 0`, `P₁ ∈ OMod` mod `t₁ ∈ I` and `det m(P₁) ≠ 0` (not a hand-off field), B2′ energies at τ₁ mod (K6) numbers + integrability (PROGRESS_LOG §18).
- Chart regularity `Glue/ChartReg.lean`: built. `smooth_input` for `bsOfMod`-data on [τ₁,σ] from MemReg on [τ₁,σ] + flow/shrinker facts (`smooth_input_bsOfMod`); canonical later chart family `bsCanon` (MemReg ⟸ any witness, chart-free); τ₁ residuals of G6b closed: `smooth_input` at τ₁, integrability, `|f(τ₁)| ≤ ½` (Sobolev sup ≤ 0.02), so `init_reg_statement` holds from HandOffWith + `IsCDF` + `t₁ ∈ I` (`init_reg_of_handOff_flow`) (PROGRESS_LOG §19).
- G6a `Glue/FlowIend.lean` (light): built — `IsCDF`/`SymAbout` mono + local gluing, `flowIend_of_maxCDF` gives `IsCDF`/`SymAbout` on `Iend t₀ ↑Tmax`, `t₁ ∈ I`, `Tend = ↑Tmax` (finite and ⊤). `HairclipGlue/FlowIend.lean` (heavy: `flowIend_of_gamma0`, `endgameConclusion_of_L` with `not_extendable`): **BUILT 2026-12-06** by the owner from PowerShell (`.olean` on disk; first attempt had been killed for low memory) (PROGRESS_LOG §20).
- Lemma U M5 `LemmaU/Profile.lean`: built. Prop. B′ and Lemma dU (`c_δU ≤ 1.46343e-8`, proved by norm_num) from the Spec inputs frame/lamPos/modAB/alphaMod.
- Lemma U M10 (Python half) `certificates/cert5_lemmaU/`: independent arb verifier of the Lemma U numbers. 0 FAIL; (K2), U-fine and (K3) hold (PASS-COND, conditional on the uncertified Ĝ, K, zone-III and (A) tables). Proposed `NumU` is in its README (not compiled, not wired); `ray_to_cyl` K₃ literal 0.0541452 is wrong-side (use 0.0541453). PROGRESS_LOG §17.

- `BootstrapHyp.late_open` / `late_open_statement` now carry the premise `τ₁ ≤ σ` (PROGRESS_LOG §14); Bootstrap, Glue chain, LemmaU.Spec/Profile and All6 rebuilt green. Audit: `reg_open` has the same defect (use site Bootstrap.lean:84, `hs1` in scope), left unchanged for the lead.
- Scoping (read-only) of `reg_open`/`reg_closed`, `cont`/G8 and M6: `SCOPE_REG_CONT_SLOPE.md`. Finding: `cont` as stated (only `Reg` hypotheses) is unprovable (needs F2 ⇒ λ ≤ λ₁); propose `cont_left`/`cont_right` (owner decision). U-1 is formalised (U1X/U1dV/U1c), so `cont` ≈ 1.2–1.8k; reg ≈ 4–6.5k; M6 ≈ 1.1–1.9k (PROGRESS_LOG §21).

## Addenda after the G1 scaffold (2026-12-03, lead session)

- **G8 (new, large) — Theorem U-1 / `BootstrapHyp.cont`.** Continuity in τ of the scalar bootstrap
  quantities has no Lean formalisation at all and is not covered by G2–G6. Hardest part: the B3U(b,c)
  quantity, whose domain end `r_χ λ₁ / λ(τ)` moves with τ. Target is pinned as `cont_statement` in
  `Glue/BootstrapInst.lean`.
- **B4 placement (supersedes G7's last sentence).** `MemB4` is an existence statement, not a scalar
  `Q τ ≤ c`, so the instance puts it in `Late` (with F1 and B3U(a)), not in the scalar family as the
  docstring at `BSMembers.lean:241` suggests. Consequence: the strict improvement from
  `memB4_closure_of_bs` is consumed by `late_open`, not by `improve`.
- **Unverified constant — check before relying on it.** The improvement ratio `c' = 0.45` for B3U(b,c)
  in `BootstrapInst.lean` is the authoring agent's reading of (K3) (worst margin ×2.225) and the M0z
  margin (`lemmaU_v44.tex:456`), not a number quoted from a certificate. The other ratios
  (0.79, 0.2141, 0.473) are cited to `bootstrap_v44.tex` / `numbers_A_v44.tex` but were not
  independently re-checked by the lead either. `gap` only needs `c' < 1`; `improve` needs the true value.
- **Open `BootstrapHyp` fields (9 of 12), each a typechecked `*_statement` in `BootstrapInst.lean`:**
  `init_reg` (small–medium, G6b) · `init_gap` (medium, hand-off facts; no producer) ·
  `init_late` (small/medium, G2) · `reg_open` (medium, Lemma G missing) ·
  `reg_closed` (medium–large, Lemma G + GS-2 missing) · `late_closed` (medium) ·
  `late_open` (large, G2/G3/G4) · `improve` (large, G2/G3/G4 — the analytic core) · `cont` (large, G8).
- **Suggested next small pieces:** `init_late`'s F1 part; `late_closed`; `reg_open` from the existing
  `OGS_open` / `gsGap_open_holds` / `OGSP_open` once Lemma G is stated. Lemma G itself and G2/G8 need
  to be scoped against the TeX sources before anyone starts proving.
- **Still unbuilt for lack of RAM (needs ~8–11 GB free, ~4 GB available on 2026-12-03):**
  `Curve.All`, `Curve.EndgameAll`, `HairclipGlue.{OfFlow, SymInst, C1Main}`. G6a (`IsCDF` gluing)
  cannot be compiled until these are.

## Lemma U scoping result (2026-12-06) — see [SCOPE_LEMMA_U.md](SCOPE_LEMMA_U.md)

Scoping agent's findings (read from the TeX and certificates; **not** independently re-checked by the lead):
- **G2/G3 are much larger than "a gap":** estimated 25–30k lines of Lean in 70–110 modules (±50%), comparable
  to Lemma S(A). Missing producers underneath it: far-field slope equation `SlopeEqAt` on the moving
  region, verifier (D1) outputs `ā = b̄ = 2.14e-7` and `β̄`, the 28 trajectory fields of `SAHypT` (needed
  by `SA_theorem_holdsT`), zone-III ramp norms (D5a), `FrameLaw` (G4). About 40 weight-specific
  certified tables have no verifier under `certificates/` (a `cert5_lemmaU` would be needed).
- **`LemmaUHyp` / `LemmaWStep2Hyp` are not just unproved, they are the wrong statements:**
  `energy_crude` concludes `≤ 2·B̂` (the membership itself; paper gives `≤ B̂`); `v_bounds_zoneI_II`
  (0.09 / 0.45) is too weak to improve anything (paper: 0.0123 / 0.2022); `ray_to_cyl` uses
  `0.0541452` < certified `0.054145223…` (should be `0.0541453`), lacks (H5) and FrameLaw premises, and
  ignores a ~1e-6·λ₁ frame drift of the strip. `energy_fine` matches. **Do not build on
  `lemmaU_closure` / `ufineStrip_of_ufine` as they stand; restate them.**
- **DECISION NEEDED (owner): B3U(b,c) ratio.** Certificate `U_cert_v36_pass2.json` gives worst ratio
  0.449411 (0.13% slack), valid only with per-cell energy bounds; with uniform `B̂` it is ≈ 0.462 > 0.45.
  Either keep 0.45 in `BootstrapInst.lean` and prove U-crude per cell, or raise `c'` to ≈ 0.48
  (`gap` only needs `c' < 1`; check nothing downstream needs 0.45).
- **Startable now (independent, small):** M1 `LemmaU/Weight.lean`, M2 `LemmaU/WindowSob.lean`
  (statements in SCOPE_LEMMA_U.md §4, uncompiled). M3 `LemmaU/B3bcStrict.lean` waits on the decision.
- Two cited sources were not found: `step3_proof_v32.tex`, `L4_general_weight.md`.

## Correction after M3 (2026-12-06)
- The "≈ 0.462 with uniform B̂" figure above checked only `|f|`. For `|y f_y|` the uniform crude bound
  gives ≈ 0.5007, so **`c' = 0.48` for B3U(b,c) is provable only with U-crude (≤ B̂) AND U-fine
  (≤ B̂^fine on centres [150, 168.67]λ₁) together** — true worst ratio then 0.4543. This is what
  `LemmaU/B3bcStrict.lean :: qB3bc_le_048` proves. Decision (lead): keep 0.48; `improve` must be fed
  both Prop. U and Prop. U-fine (the paper proves both). With U-crude alone only `c' ≥ 0.501` works
  (`b3bc_strict_crude`, proved at 0.51).
- B̂ / B̂^fine have no concrete Lean definition (`BSConsts.Bh` is an abstract field), so
  `qB3bc_le_048` takes their numeric values as premises `hBh`, `hBf`; discharge when `K₀` is instantiated.
- Namespace inconsistency to tidy eventually: `LemmaU/Closure.lean` is in `CWFlow.Hairclip.LemmaU`,
  the new M1–M3 modules in `CWFlow.Hairclip.Step3.LemmaU`.

## Lemma U open inputs (from LemmaU/Spec.lean)
Checklist; each is a `def …_input` in `LemmaU/Spec.lean` with producer and paper reference in its docstring.
- [x] `lam1Pos_input`, `alpha1_input`, `handoffH2_input`, `handoffH3_input`: DISCHARGED under `Glue.HandOffId B P₁ u θ h ϑ θend` + `HandOffWith` (`Glue/HandOffInst.lean`: `lam1Pos_input_of_handOff`, `alpha1_input_of_handOff`, `handoffH2_input_of_handOff`, `handoffH3_input_of_handOff`); `HandOffId` holds for `B = Glue.bsOfHandOff …` (`handOffId_bsOfHandOff`).
- [x] `lamPos_input`, `frame_input`: DISCHARGED for `B = Glue.bsOfMod … P …` (the modulation path of `modulation_bc`, extended affinely below τ₁) and σ ∈ `modDom τ₁ (durOf τ₁ τm)`: `Glue.frame_input_bsOfMod`, `Glue.lamPos_input_bsOfMod` (`Glue/FrameOfMod.lean`). Caveat: valid only for data built by `bsOfMod`; `B`'s chart fields `u, θ, h, ϑ, ϑ₁, θend` are free parameters there.
- `modAB_input` (|a|,|b| ≤ ā), `alphaMod_input` (β̄, |α| ≤ α₁): D1 verifier outputs (P-d); |α| ≤ α₁ also needs the barrier fact `K.alphaBar ≤ 1.5e-4`.
- [x] `smooth_input`: DISCHARGED for `B = bsOfMod …` (incl. `bsOfHandOff`, `bsCanon`) given `MemReg` on [τ₁,σ] (bootstrap `Reg`), the `modulation_bc` solution clause, F2 (`a ≤ ¼`), `IsCDF`/`SymAbout` on I, `Num.TipS`, `SigmaTipBox` (`Glue.smooth_input_bsOfMod`); at τ₁ from the hand-off alone (`Glue.smooth_input_τ₁_of_handOff`). `Glue/ChartReg.lean`.
- [x] `slopeEq_input`: DISCHARGED for `B = bsOfMod …` (incl. `bsOfHandOff`, `bsCanon`) from the same premises as `smooth_input` (`MemReg` on [τ₁,σ], the `modulation_bc` solution clause on [τ₁,σ], `a ≤ ¼` (F2), `IsCDF`/`SymAbout` on I, `Num.TipS`, `SigmaTipBox`): `Far.slopeEq_input_bsOfMod`; general B from `U1dVConcl` + FrameLaw/λ>0/`t∈I` on (τ₁,σ) + λ₁>0 + MemGS/MemG: `Far.slopeEq_input_of_U1dV` (`Far/SlopeEqInst.lean`, PROGRESS_LOG §26). Residuals = those premises (G4/G5 path in `OMod`, G6a flow, bootstrap `Reg`).
- `saData_input`: (A) conclusions, `SA_theorem_holdsT` (a),(b) — needs `SAHypT` (P-e, shared with G1 improve).
- `zoneIIIBox_input`, `rampNorms_input`: D5a zone-III box Z1 and ramp norms (P-f, module M15).
- `energyCont_input` (open step only): joint continuity of the energies (G8, module M20).
- `NumU` parameter of the statements: Lemma U certificate facts (M10, `cert5_lemmaU`); fixed numbers only.
- Statement-level: `uCrude_statement`, `uFine_statement`, `launch_statement` themselves (G2, modules M7–M19).
- Finding: `late_open_statement`/`BootstrapHyp.late_open` lack `τ₁ ≤ σ` (needed; the consumer has it).

## OPEN certificate items: shrinker facts for `reg_open` (PROGRESS_LOG §41, `Glue/RegOpenField.lean`)

Fixed-number facts about `S₁` only (no trajectory); to be verified by a rigorous (arb/interval) integration of the `S₁` profile ODE (`p′ = −kq, q′ = 1 + kp, k′ = m, m′ = p/4`, `step3_proof_v32.tex:44–48`) from the tip to `x = 60` (enclosures of `S₁(x)` and of the tangent angle `θ₁(x)`, grid + Lipschitz bounds between nodes), plus an enclosure of `θ_∞` (`rayDir = e^{iθ_∞}`) from the step-1 tail theorem (`hstail.profile_bounds`, `chart_lemma_body_v44.tex:40–57`, C:lem:bd(i)). Not yet in `Num.TipS`; no certificate exists yet.
- **`ArmEndS S`**: `57 ≤ rayY(S₁(60))` (true ≈ 57.7509) and `|rayH(S₁′(60))| ≤ 0.1` (arm-vs-ray angle at x = 60; true ≪ 1e-6). Used by A8-link.
- **`ArmRampS S`**: `rayY(S₁(x)) ≤ 13.25` on `x ∈ [0, 15]` (true max ≈ 12.751) and, on `x ∈ [15, 60]`, `rayY(S₁′(x)) ≥ 0.99`, `|rayH(S₁′(x))| ≤ 0.1` (arm angle; true ≈ 1e-8). Used by A7a.
- Still OPEN for A5 (not an S-only fact; outside this item): region sups of `|ψ̂₃|, |ĥ₂|, |ψ̂₃′|, |ĥ₂′|` and of `|k_{S₁}|` on `[0, 60]` (`GS_boot_v4c.json`, ~3840 cells for the GS-2 numbers).
- **`ArmCoreS S`** (PROGRESS_LOG §46, `Glue/TipRayCompare.lean`): on `x ∈ [28, 60]`: `|k| ≤ 1e-6`, `|k′| ≤ 1e-6`, `|rayH(S₁′(x))| ≤ 1e-6`, `|rayY(S₁(x)) − (x − yShift)| ≤ 1e-3` (true ≲ 1e-13 / 1e-10). Same ODE+tail pipeline. Used by `hB1c` (`d1`/`w60` on [34.25,60]) and `hs1`.
- **`GS2Cells S D`** (PROGRESS_LOG §47, `Glue/GS2Boot.lean`): `∀ x ∈ [0,8], |k(x)|·(1e-4 + 2.5e-4|ψ̂₃(x)| + (2.5e-4)²|ĥ₂(x)|) ≤ 5.40e-4` (cellwise on 1/64 cells; `GS_boot_v4c.json` region 0-8 ku = 5.3902e-4, binding). Used by `hGS2` (A5).
- **`GS2Sups S D`** (§47): on [8,16.25] `|k| ≤ 5e-3`, `|ψ̂₃| ≤ 140`, `|ĥ₂| ≤ 430`; on [16.25,60] `|k| ≤ 1e-4`, `|ψ̂₃| ≤ 2400`, `|ĥ₂| ≤ 32100`; on [0,60] `|ψ̂₃′| ≤ 83.4` (true 83.32, binding), `|ĥ₂′| ≤ 1700` (true 1690.33). Same arb pipeline (`c4fun`, `s1chart2`, `hstail`).
- **`LbarPeak T`** (§47): `T.Lbar τ₁ τ + 2C′ ≤ (5.3085e-8)²` for τ ≥ τ₁ (A15 table: max step hi 2.8180158e-15, tail N 2.8075531e-15). Derivable in Lean from `tableCheck` + a `decide +kernel` peak check (not yet written).
