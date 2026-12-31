# Next steps (updated Dec 27, 2026, by Claude Code)

Read this first. It replaces every older "next steps" list in this repo.
`T` = `s1spec/writeup/lean_wp/TAKEOVER/`, `L` = `lean/CWFlow/Hairclip/`.
Labels: [cert] interval arithmetic outside Lean, [float] estimate only, [Lean] compiled.

## Goal
A proof with nothing taken on trust: every analytic step in Lean; only finite certified computations stay outside. Do not close a gap with a hand proof. **Do not call the proof closed: see "Open" below.**

## CORRECTION, Dec 28, 2026
At commit `da10609` and before, one certificate premise was **false as typed**: `NumD1.NumSliver` (field `hND1.sliver` of Cert3) asked its bounds for every shift `c >= X0lo`, but they fail from about `c = 44` (outer cutoff ramp). So every main theorem with that premise, including `hairclip_blowup_finiteFH`, was vacuous there. Refutations: `T/REDUX2/records`.
Repaired in place: `c <= 26` added (`L/SAD1/NumD1.lean`, `NumD1Link.lean`; the only use has `c = -sigma_tip`, about 2.25). No number changed; certified rerun for exactly the new range `T/REDUX2/out/sliver_cert.json`; lake build `T/HK25`.
Two audits of all premises for the same kind of defect found no other false clause (`T/R_SAT/REVIEW.md`, `T/REDUX2/SWEEP.md`; by reading and test points, not a proof). Rows `NumSliver.G0-G3` in `T/S1LINK`, `T/S1FINE` that say PASS were wrong for the old statement.
Also open: some row programs of Cert1-3 still use small hand reductions; being replaced in `L/Redux2` (unfinished).

## Where it stands
Steps 1-5 of the Dec 24 list are done. Branch `wip-dec24` is an old unfinished snapshot; ignore it.

Newest main theorem: `hairclip_blowup_finiteFH` (`L/P2W6/Combined.lean`), early and late phase with their newest premises; same conclusion as `hairclip_blowupF3S` (compared token by token).
Full lake builds passed: `T/HK21`, `T/HK22`, `T/HK23`, `T/HK24` (All22, P2W6.Combined).


| part | premise | evidence |
|---|---|---|
| S1, f3 | none (constructed in Lean, `S1Ex`, `F3Ex`); sharp enclosure `S1_fine` in `S1Fine` | review `T/R_S1FINE` |
| Cert1-3 | numerical rows | `T/S1FINE`: 1035 PASS, 1 row already proved in Lean, 0 FAIL [cert] |
| early phase | `P1F.P1CertF`, `P1F.SignsF` | run `T/P1X/run1` (69 slabs) [cert]; `T/P1FIN`; reviews `T/R_RUN1`, `T/R_RATE`, `T/R_P1FIN` |
| late phase | `P2W6.BaseCertH` | `T/P2CERT`, `T/WITN2`, `T/WITN3` [cert]; reviews `T/R_GROUPB`, `T/R_WITN`, `T/R_WITN2`, `T/R_WITN3`, `T/R_WITN4`, `T/R_WITN5`, `T/R_WITN6` |

The run's coefficient files (`T/P1X/run1/*.pkl.z`, 66 MB) are not in git; their hashes are in the `s_*.json` chain, and `T/P1X/scripts/drive.py` reproduces the run in about 2.5 h.

## Open
1. No premise quantifies over all functions any more. Several clauses still need more than plain arithmetic (integrals, sups on cells, enclosures of S1 and f3 between the points proved in Lean): list in `T/R_WITN5/REVIEW.md` item 5 (its `LamG.foot` entries are settled by `L/P2W6`). The late-phase base curve is fixed by `T/WITN3/data_baseD` with hashes in `T/WITN3/out/baseD.json`.
2. Pins: a new manifest after v44 with P2CERT, WITN*, P1X run1, P1FIN, S1FINE, `End96Data`, `e96`, `dtP2_q`; record library versions for the `rate` witness (`T/R_P1FIN` F-2).
3. The match between Lean text and programs rests on independent re-transcriptions by reviewers, not on a formal link.
4. `T/REDUX/LOG.md`: wiring of the Redux theorems into Cert1-3; S1 hull columns off by 3.6e-8 (tested reruns with wider hulls close; put into the next pinned step-4 rerun).
5. `CoerCert` (C2) and the per-time grids of the `time` clauses are certified but not stored as tables.
6. Second-kernel replay of the Lean proof (a tool install needs Micah's OK).
7. Text last: Cert2 fields mislabelled in the paper, STATUS files outdated; then rewrite the paper for outside readers.

## Rules
- Lean: one file at a time, `bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/X.lean 4000` (6000 for HairclipGlue and main files). One compile at a time through the shared lock; never remove a lock that may belong to someone else. Lake builds with `LEAN_NUM_THREADS=1`. No `lake update` or `clean`.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `maxRecDepth`. Main results guarded by `#print axioms` = propext, Classical.choice, Quot.sound.
- Python: arb with outward rounding, `nice -n 19`, real memory at most 800 MB, one heavy job at a time. No sampling-based claims.
- Never weaken a statement silently and never edit pinned or closed files; use new files. Record every changed definition with a date.
- Never commit HANDOFF_RELAY.md, `*Print.lean`, `*_pre_*`, `*.pid`, `P2T/Draft.lean`, `T/S1LINK/data`, `T/S1FINE/data`, any `tmp/`, `T/P1X/run1/*.pkl.z`, `T/S1LINK/run2/data`, `T/P2NEW/out/data/base.npz`.
- Every commit and every push needs a fresh OK from Micah.
