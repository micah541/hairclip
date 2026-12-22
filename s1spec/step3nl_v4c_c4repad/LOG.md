# C4 re-pad stage: log (resumable)
- Dec 21: directory created. chain.py = the 36-step certificate chain run unmodified in place inside an unshare+overlay namespace (writes to ov/<mode>_<rep>).
  c3_1 = baseline (must reproduce pinned outputs), c4_1, c4_2 = C^4 functions (double run). Runs: `tools/run_chain.sh "c3 1" "c4 1" "c4 2"` (background, runs/driver.pid); resumes from the last finished step.
  Incident-free: first attempt h2res failed (module path), fixed in run_h2res.py; int_garding argument order fixed.
- nlin_E2 pinned file was made with GROUP=100 (default 50 does not reproduce); chain.py fixed, reproduces exactly. e0_lemma_consts sha asserts relaxed in both modes (recomputed inputs, same numbers up to 1e-15 / float eigs).
- **State of the tools (Dec 21 evening).**
  - `runs/c3_1` ALLDONE (baseline; all tags reproduce; only 1e-15 rounding and float-eig diffs vs pinned: `out/cmp_c3_1_pinned.json`, `out/tags_c3_1.json`). Dry run of repad.py on c3_1: 0 literals changed; all gates pass (tool check).
  - `tools/compare_runs.py`, `tools/tagcheck.py`, `tools/mkcert.py <run>` (certificate JSONs -> `out/cert/`).
  - `modm/`: `mk_gen_c4.py` builds `modm/c4/gen_c4.py` (copy of the unit-M generator with keep-or-pad rule); on C^3 data byte-identical to the repo ModM/{Const,Arith,Chain,HDefs}.lean.
  - `repad.py`: builds `shadow/` (copy of the Lean tree, never the real one) with new literals and tags; writes `out/changes.json`. Composites proved in Lean from ingredients (ModArith `_ub` facts) and the cell tables' constants are KEPT unless their fact fails.
  - `gates/`: exact-rational gates on `shadow/` (arith_recheck 1656 ModArith facts, precheck_ff NumModFF, gate2b_copy E0_mod nodes, arith_exact E02Arith, recheck2 cell tables, lean_arith HJW).  originals in `gates/orig/`.
  - `decide.py` + `vrun.py`: B&B at constants >= the new Lean literals, certifies the CURRENT table rows U, anchors and HJW r1 (not yet run).
  - `refine.py`: finer-subdivision runs, to decide whether a not-covered sup literal is still true on C^4 (not yet run).
  - Runs: `runs/driver.pid` = run_chain.sh "c3 1" "c4 1" "c4 2".
- c4_1 stopped at c5_constants (c2 regression assert). Cause: the shim left its own c4fun (v3 copy) in sys.modules and masked the planB copy used by c2_t3d (same functions, other ball evaluation). c4shim fixed; steps from ibp_run on rerun in c4_1.
- c4_2 ALLDONE 18:35 (fixed shim); c1/c2/c3/c4 producers reproduce the pinned files (already C^4). c4_1 tail rerun in progress. repad.py run on c4_2.
- c4_1 ALLDONE 18:45, identical to c4_2. refine.py run twice (identical): 52 literals TRUE on C^4. repad + finalize run twice: byte-identical. Gates all pass on shadow/ (values equal to final/).
- decide.py via vrun.py (constants >= new Lean literals): 23 rows + 2 radial OK, rerun identical, pinned control OK.
- final manifest check done; C4REPAD_REPORT.md written. STAGE DONE. Rebuild: mkcert.py c4_1 -> repad.py -> gates -> finalize.py -> tools/changelist.py -> tools/consumers.py -> tools/classify.py.
