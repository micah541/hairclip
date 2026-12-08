# Clean Proof & Refereeable Repository Roadmap

**Goal:** Deliver a clean, self-contained, refereeable computer-assisted + Lean 4 proof that an explicit embedded reflection-symmetric planar "hair clip" curve $\Gamma_0$ develops a finite-time geometric singularity under Curve Diffusion Flow ($\partial_t \gamma = -\kappa_{ss}\nu$) modelled on the one-loop self-similar shrinker $S_1$.

> **Takeover Entry Point:** Start with **[HANDOFF_OPUS_FABLE.md](HANDOFF_OPUS_FABLE.md)** for the exact current module inventory and 4-step completion checklist, **[PROGRESS_LOG.md](PROGRESS_LOG.md)** for chronological execution details, and **[CLAUDE.md](CLAUDE.md)** for build/memory/soundness rules.

---

## Target End-State Architecture

1. **One Top-Level Lean 4 Theorem (`lean/CWFlow/HairclipMain.lean`, `hairclip_blowup`):**
   - **Zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
   - Explicit curve $\Gamma_0$ defined directly in Lean from all 3,761 exact dyadic modes + enclosed mode 2 of `s1spec/step4/t2/gamma0_final.json` (`CWFlow/Hairclip/C1/Gamma0Data.lean`).
   - Takes only explicit, auditable external computer-assisted certificate hypotheses (`Cert1_ShrinkerS1`, `Cert2_LinearCoercivity`, `Cert3_PointwiseTables`, `Cert4_Step4Handoff`) — **Step 2 (Evans spectrum) is omitted** from the dependency graph because Step 3 proves linear coercivity directly via self-adjoint Sturm/Morse index + $3\times 3$ Gram matrix (`Cert2`).
2. **Consolidated, Bug-Fixed External Certificates (`certificates/`):**
   - `certificates/cert1_s1/`: ODE shooting + contraction for $S_1$ (`sigmaTip`, curvature/profile hulls).
   - `certificates/cert2_coercivity/`: Self-adjoint Sturm/Gerschgorin + $\theta$-certificate + Gårding + $3\times 3$ Gram matrix.
   - `certificates/cert3_tables/`: Rigorous `arb` (`python-flint`) bounds (`agC_arb256.json` 256-bit addendum, all `sp.lambdify` rational-printing bugs fixed via `arb_print.py`, `closure.py:125` checked without `or True`, plus independent `arb` B&B cell replay in `certificates/sonnet_checks/verify_cells_bnb.py`).
   - `certificates/cert4_step4/`: $\Gamma_0$ closure/Krawczyk + `curvjets.py`/`win.py` 256-bit `arb` checks.
   - `certificates/MANIFEST_addendum.json` + `certificates/verify_all.py` + `certificates/ast_polarity_audit.py` + `numerics_table.py --strict --require-pin` passing 100% (`1079/1079 OK, 0 FAIL, 0 unpinned`).
3. **Concise Mathematical Paper (`paper/hairclip.tex`):**
   - ~12–15 pages in plain mathematical English, mapping every step directly to Lean theorems and `Cert1`–`Cert4`, with a complete Proof-to-Code Audit Table, and `v3.1`–`v43` working drafts archived cleanly under `archive/`.

---

## Phased Execution Plan & Status (Updated 2026-12-01)

### Phase 0 — Toolchain, Lake Manifest, `@cert` Verifier, & Baseline Build `[DONE — LIGHT; HEAVY QUEUED]`
- [x] **0.1** Restore `lean/lake-manifest.json` (`ShortTime` pinned to `micah541/parabolic-short-time-lean` @ `7b15b01b`) and fix `lean/lakefile.toml` (`globs = ["CWFlow.+"]`).
- [x] **0.2** Install `elan` (`v4.33.1`), `sympy`, `python-flint`, and unpack all 8,690 Mathlib `.olean` cache files (`lake exe cache get`).
- [x] **0.3** Update `s1spec/writeup/lean_plan/tools/numerics_table.py` (`--selftest` `26/26 OK`).
- [x] **0.4** Migrate all 45 legacy `@cert` tags (`numerics_table.py --strict --require-pin` -> `1079/1079 OK, 0 FAIL, 0 legacy, 0 unpinned`).
- [x] **0.5a** Complete baseline `lake build CWFlow.Hairclip.All6` (`3343/3343` jobs built, `0 errors`).
- [x] **0.5b** Heavy baseline targets `CWFlow.Curve.All`, `CWFlow.Curve.EndgameAll`, `CWFlow.HairclipGlue.OfFlow`, `CWFlow.HairclipGlue.SymInst` built single-threaded 2026-12-05 (`.olean` on disk).

### Phase 1 — Geometry & Flow Identification Bridges `[LIGHT COMPILED; HEAVY C1Main AWAITING BUILD]`
- [x] **1A.1–1A.2** Write & compile `CWFlow.Hairclip.H6.EndFace` (`963` lines, `.olean` built, `0 sorry`): universal end-face separation (`endFaces_disjoint_of_common_pt`), Step-4/5 drift bounds (`h6_strict_drift`), and `meet_and_mem_of_handoff_overlap`.
- [x] **1B.1** Generate & compile `CWFlow.Hairclip.C1.Gamma0Data` (`1,033` lines, `.olean` built) + kernel-checked `CWFlow.Hairclip.Sonnet.Gamma0Checks` (`.olean` built).
- [x] **1B.2** Write & compile light C-1 modules (`0 sorry`, `.olean` built):
  - `CWFlow.Hairclip.C1.Gamma0` (`299` lines)
  - `CWFlow.Hairclip.C1.GaugePDE` (`254` lines)
  - `CWFlow.Hairclip.C1.Uniqueness` (`749` lines)
- [x] **1B.3** `CWFlow.HairclipGlue.C1Main` built 2026-12-06 (`.olean` on disk) after one proof-body fix at line 97; no statement changed.

### Phase 2 — Step-3 Core Links (`SAD1`, `Flux2`, `LemmaU`, `Zone3`) `[SAD1 & Flux2 COMPILED; LemmaU & Zone3 AUTHORED]`
- [x] **2.0 (`CWFlow.Hairclip.SAD1.CoreChartProof`)**: Compiled (`201` lines, `.olean` built, `0 sorry`), proving `SA_coreChartT_holds`, `SA_level_holdsT`, `SA_theorem_holdsT`, and `SA_F1_holds`.
- [x] **2A (`CWFlow.Hairclip.Flux2.{Consts, U1cKGuarded, Flux2}`)**: All 3 modules compiled (`176 + 1,063 + 302` lines, `.olean` built, `0 sorry`), proving guarded `K0OR`/`K2OR` continuity and Flux v2 window bounds (`EIS.I3p`, `TrajHyp.flux_win`).
- [x] **2B (`CWFlow.Hairclip.LemmaU.Closure`)**: Compiled 2026-12-01 (`.olean` built). NB: its energy estimates are still *hypotheses* (`LemmaUHyp`, `LemmaWStep2Hyp`) — see GAPS.md G2/G3.
- [x] **2C (`CWFlow.Hairclip.Zone3.Assemble`)**: **BUILT OK 2026-12-03** (statement fixes in PROGRESS_LOG §4; formerly blocked on 3 structure-field errors (`OverlapWitness` line 190 `Decidable`; `Zone3GeomHyp` lines 250/252 extra `kS`/`nS` args) — see PROGRESS_LOG Session 4 §2). Authored (`505` lines, `0 sorry`); run single-threaded `lake build` after `LemmaU.Closure` (`M1.EndgameNumbers` already compiled in `Sonnet/EndgameNumbers.lean`).

### Phase 3 — Continuation Set, `totS` Scaling/Monotonicity, & `HairclipMain` `[BRIDGES AUTHORED; MAIN ASSEMBLY NEXT]`
- [x] **3A.1 (`CWFlow.Hairclip.ModM.{E02Block2, CoreBoxesClosed}`)**: Both compiled (`238 + 248` lines, `.olean` built, `0 sorry`).
- [x] **3A.2 (`CWFlow.Hairclip.ModM.ContSetComplete`)**: Compiled 2026-12-01 (`.olean` built). Authored (`910` lines, `0 sorry`, proving `modSystem_eq_wtTau`, `bridgeM_holds`, `subM_holds`, `contSet_BmodM`); run single-threaded `lake build`.
- [x] **3B.1 (`CWFlow.Hairclip.Cells.{TotS, TotSMono}`)**: both compiled (`TotSMono` built 2026-12-03 after `ND_mono` got `hN1 : N1.Nonneg`; proof-body fix only); `0 sorry`; see PROGRESS_LOG Session 4 §6.
- [x] **3B.2 (`certificates/sonnet_checks/verify_cells_bnb.py`)**: Independent `arb` B&B replay of all 10 march cells + tail anchor of `A15.table` verified (`ALL CELLS OK`, bit-for-bit match).
- [ ] **3B.3 — Close Step-3 gaps G1–G6 (see [GAPS.md](GAPS.md))** `[NEW 2026-12-01 — BLOCKS 3C]`: concrete `BootstrapHyp` instance (G1), Lemma U / W energy estimates currently assumed via `LemmaUHyp` / `LemmaWStep2Hyp` (G2, G3), `FrameLaw` / `TrajObligation` / `Zone3GeomHyp` producers (G4), modulation→endgame interval-end glue and `BmodM` reachability (G5), flow-side `IsCDF`/`SymAbout`/hand-off glue (G6). Work in the order given in GAPS.md, one small compiled module at a time. Solution-dependent hypotheses must **not** be placed in `Cert1`–`Cert4`.
- [ ] **3C (`lean/CWFlow/HairclipMain.lean`)** *(after 3B.3; not a 150–250 line wiring job as previously stated)*: Author & compile top-level theorem `hairclip_blowup` (`#guard_msgs in #print axioms hairclip_blowup` = `[propext, Classical.choice, Quot.sound]`).

### Phase 4 — Consolidate, Bug-Fix, and Pin External Certificates `[95% DONE — FINAL AST RUN LEFT]`
- [x] **4.1–4.3** Built and verified `certificates/arb_print.py`, `cert1_s1/verify_s1.py`, `cert2_coercivity/verify_coercivity.py`, `cert3_tables/verify_tables_and_fixes.py` + `agC_arb256.json`, `cert4_step4/verify_gamma0_and_curvjets.py`, `MANIFEST_addendum.json`, and `verify_all.py` (`ALL PASS`, `1079/1079` `@cert` OK, `0 unpinned`).
- [ ] **4.4** Run `python certificates/ast_polarity_audit.py --run-lean` (6/6 self-tests and 8/8 `ModM` composite checks already PASS; `--run-lean` walks elaborated `Lean.Expr` ASTs) and add to `verify_all.py`.

### Phase 5 — Repository Cleanup & Refereeable Paper (`paper/hairclip.tex`) `[95% DONE — FINAL SYNC LEFT]`
- [x] **5.1** Authored `paper/hairclip.tex` (`492` lines, ~12–14 pages, omitting Step 2, with Proof-to-Code Audit Table; verified balanced via `check_paper_refs.py`).
- [x] **5.2** Archived `4,864` superseded `v3.1`–`v43` draft files into `archive/` (`archive/ARCHIVE_INDEX.md`) with zero broken `@cert` paths.
- [ ] **5.3** Sync exact `Cert1`–`Cert4` / `hairclip_blowup` declaration names in `paper/hairclip.tex`, `README.md`, and `STATUS.md` after Step 3C compiles.
