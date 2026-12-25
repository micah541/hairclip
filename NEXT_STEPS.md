# Next steps (written Dec 24, 2026, about 23:30 PT, by Claude Code)

Read this first. It replaces every older "next steps" list in this repo (HANDOFF_RELAY.md lower sections, ROADMAP.md, GAPS.md, STATUS*.md, PUNCHLIST_CLOSEOUT.md).
`T` = `s1spec/writeup/lean_wp/TAKEOVER/`, `L` = `lean/CWFlow/Hairclip/`.
Labels: [cert] interval arithmetic, [float] estimate only, [Lean] compiled.

**Branches.** On GitHub this file and all the uncommitted work named below are on branch `wip-dec24` (unfinished, UNREVIEWED, some Lean files do not compile). `main` stays at `ba85efc`. The local folder is on `main` with the same files untracked. Binary data files (`*.pkl*`, `*.npz`), `P2T/Draft.lean` and process files exist only on Micah's computer.

## Goal
A proof with nothing taken on trust: every analytic step in Lean; only finite certified computations stay outside. Do not close a gap with a hand proof. **The proof is not finished; do not call it closed.**

## Where it stands
- Pushed: `ba85efc` on `origin/main`. Main theorem `hairclip_blowupF3S` (`L/ThetaL/R7Final.lean`), reviewed (`T/R_LEAN23`). S1 and f3 are constructed in Lean.
- Its remaining hand-proved premises are two: `Cert4Split.EnclosureCert` (early phase) and `Cert4Split.Cert4P2` (late phase). The other premises are finite numerical certificates.
- NOT committed: `L/{P2,P2K,P2T,P2A,P2B,P1X,Redux}/` and `T/{P2L1,P2KL,P2T,P2ASM,P2B,P2CERT,P1X,REDUX,R_P2CERT,R_P1X}/`, plus edits to `T/P2NEW/{CERTS_v3,PROOF_v3}.md`. No aggregator, no lake build, and no independent review of this Lean yet.
- All Claude Code agents stopped on Dec 24 evening. At 23:09 no script of theirs and no Lean process was running, and the compile lock was free.

| directory | state |
|---|---|
| P1X (8 files) | [Lean] all compiled. `enclosure_of_data : P1Data .. -> EnclosureCert` |
| P2K, P2B | [Lean] all compiled |
| P2T | [Lean] compiled except `Link.lean` (only failed because `P2/Sup.olean` did not exist yet; it does now). `Draft.lean` is scratch: never import or commit it |
| P2 | [Lean] `Slab0 FourPt Slab4 Time4 Sup` and earlier files compiled. `Joint.lean` has 7 errors (first at 40:36 and 91:10). Never compiled: `Close2 Boot BootAt Assemble Flow Window Feedback Final`. `Close.olean` is older than `Close.lean` |
| P2A | [Lean] only `Gauge` compiled. Never compiled: `Rhs BaseCert Run Start Assembly` |
| Redux | [Lean] compiled except `ExportSurvey1.lean` (17:0, stuck match) |

## Step 1. Late phase: a level-4 constant fails (DO THIS FIRST, it decides definitions used below)
`T/P2CERT/out/c4l.json` (Dec 24, 18:27; one run, not yet repeated or reviewed): `Arith4.hC` and `Arith4.hB` FAIL on all 179 slabs; all other clauses pass.
- Needed: `Kf * kF <= Cc/2` with `Cc = 2.6e10`, so `Kf * kF <= 1.3e10`. Found: 1.46e10 on slab 2, 1.73e10 on slab 130, 6.14e10 on slab 180 (room 0.21).
- Cause: `Kf` was estimated as 3.1e9; it is 4.9e9 early and 2.0e10 on slab 180, where the majorants from the box `A4 = 3e-6` enlarge g2, g3, a2.
- Passing with one uniform constant needs `Cc` about 1.24e11. Then the end value N4 is about 2.1e-6 [float]: inside the box 3e-6, but above what the hand-off uses (1.2e-6 in P2A, 1.5e-6 in `nF`).
- This does not show that the theorem is false, but the certificate does not close as frozen.
- Options, none checked: (a) run the bootstrap twice, the second time with the smaller box the first pass gives; (b) let `Cc` depend on the slab in `P2.p2_bounds`/`closingJ` (currently uniform) and use the damping; (c) larger N4 at the hand-off, if the transfer rooms in `T/P2CERT` C6 allow it. Test the choice in Python with exact end sums on all slabs BEFORE editing Lean.
- Same place, already decided in `T/P2L1/LOG.md` ("Second finding from P2CERT"): the term `gx` must be restated with two derivatives moved off it: `gx' = |sg^2 z^4 (x th5 + 4 th4)|_w`, `alpha/2 + eta4/2 <= m`, `Kf kF + (g0 gx')^2/(2 eta4) <= Cc/2`. The program already uses this form; **`L/P2/Arith4.lean` does not yet** (nor the uses in FourPt/Slab4).
- `Cert0.f` stays as it is (the question about it was withdrawn).
- Write the new frozen constants with a date in `T/P2L1/LOG.md`, and change `nCc`, `nΦ4` in `L/P2A/BaseCert.lean` to match.

## Step 2. Late phase: finish the Lean
1. `Arith4 -> FourPt -> Slab4 -> Time4` with step 1; recompile `Close`, then `Joint` (fix), `Close2 Boot BootAt Assemble Flow Window Feedback Final`.
2. `P2T/Link`; then `P2A/Rhs BaseCert Run Start Assembly`. Target: `cert4P2_of_base (HB : BaseCert) : Cert4P2 S1Ex.S1 Main.DF3`.
3. `T/P2ASM/INTERFACES.md` lists who supplies what. Its open rows 1-6 are certificate rows (step 3).

## Step 3. Late phase: certificates for the exact Lean premise
- Produce every field of `BaseCert` as the Lean text states it: `T/P2ASM/INTERFACES.md` rows 1-6 and `T/R_P2CERT/REVIEW.md` F-1 to F-5. C0-C7 in the form of `T/P2NEW/CERTS_v3.md` are certified; the new level-4 structures are not (step 1).
- `T/P2CERT/scripts/link.sh` (mechanical comparison Lean text against programs) stopped with a RecursionError in `leaneval.py:218`; the 143 rows written before that are ok.
- `T/P2CERT/REDUCTIONS.md` lists the hand steps left inside these programs.

## Step 4. Early phase: finish the review and the driver, then ask Micah about the run
The run is 15-22 h, one process, up to 650 MB, resumable. **Do not start it without Micah's explicit yes.** Before asking:
1. `T/R_P1X/REVIEW.md` is UNFINISHED (verdict and forecast are placeholders). So far: `P1Data` is finite and correctly stated, no gap found in the Lean proof, own recomputation of slab 47 agrees.
2. Must fix, F-1: in `T/P1X/scripts/core2.py` (`residual3`) and `cert.residual2` a NaN or infinite ball becomes 0 through `max(0., nan)`. Test `is_finite()` on every ball first, and add a negative test.
3. F-2: do not reuse stored centres C_47, C_48 (rounded step lengths). Assert that the 96 steps sum to `sigma96_q` exactly.
4. Store what REVIEW section 6 asks for (global record, final block, script hashes, chained record hashes).
5. `T/P1X/scripts/drive.py` is an untested draft; its author was fixing an order bug (`Kn` logged before it is computed). Test the true chain from Gamma_0 for at most 1 h: error growth along the whole chain is only a forecast [float], exponent about 60 (review) against 75 (author).
6. Write the independent checker (Lean text against stored data), then finish the review with GO or NO GO.

## Step 5. Join and check
1. New main theorem: `P1Data` and `BaseCert` replace `EnclosureCert` and `Cert4P2`; the conclusion must stay identical, token by token.
2. Independent adversarial review, by a model that did not write the files, of P2, P2K, P2T, P2A, P2B, P1X, Redux.
3. `All18.lean`, lake build, scans, commit list; then ask Micah before the commit and again before the push.

## Step 6. Smaller open items
- `T/REDUX/LOG.md` section 4: the refinement of S1 (`chain.py`) still uses one step outside Lean. Recommended there: rerun the finite part of S1Ex with finer data (12-20 agent-hours [est]); do its 1 h Python test first.
- Same log, section 5: the stored S1 hull columns miss the true profile by up to 3.6e-8. The programs rerun with hulls widened by 1e-7 still close; NOT rerun: 12 more H1 points, `h1dt`, `win`, `clam`, the v33 programs. Put the widening into the next pinned rerun of step 4.
- Same log, section 7: `cf_of_partials` needs a cell-by-cell version. Then the exporter that prints all premise fields from Lean.
- Pin the new stages (after v44), including `End96Data`, `e96`, `dtP2_q`. Second-kernel replay (installing a tool needs Micah's OK).
- Text last: 19 fields of Cert2 are mislabelled as numeric in the paper; STATUS files and docstrings are outdated; then rewrite the paper for outside readers.

## Rules
- Lean: one file at a time, `bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/X.lean 4000` (6000 for HairclipGlue and main files). One compile at a time through the shared lock; never remove a lock that may belong to someone else. Lake builds with `LEAN_NUM_THREADS=1`. No `lake update` or `clean`.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `maxRecDepth`. Main results guarded by `#print axioms` = propext, Classical.choice, Quot.sound.
- Python: arb with outward rounding, `nice -n 19`, real memory at most 800 MB, one heavy job at a time. No sampling-based claims.
- Never weaken a statement silently and never edit pinned or closed files; use new files. Record every changed definition with a date.
- Never commit HANDOFF_RELAY.md, `*Print.lean`, `*_pre_*`, `*.pid`, `P2T/Draft.lean`, `T/S1LINK/data`, `T/S1LINK/run2/data`, `T/P2NEW/out/data/base.npz`.
- Every commit and every push needs a fresh OK from Micah.
