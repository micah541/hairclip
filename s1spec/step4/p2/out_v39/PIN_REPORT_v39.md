# PIN_REPORT v39: step-4 manifest stage pinning the certified stages created after manifest_v38 (Nov 28, 2026)

**Result.** `p2/out_v39/FINAL_manifest_v39.json` has sha256 `72bf1de50b1c9a8aeae6ed2015a48bec5ecff085625cc44f2b34091bf23b9415` and 38 stages: the 29 v38 stages carried by hash, stage 29 (v4c runs pins plus their exception), and stages 30-37 (the 8 new stages). All 8 new stages reproduce and are pinned. No stage failed.

## Pin counts
I counted pins the way v38's `hashes_verified_at_end` does: stage paths at their last write, plus reused_v32, plus script_sha256.
- **v39:** 770 + 262 + 58 = **1090 pins**.
- **v38:** 629 + 262 + 55 = 946. All 946 were re-hashed at the start and again at the end, with 0 mismatches. The 13 v38 stage logs were also re-hashed and are equal.
- The new stages pin 239 paths. 141 of them were pinned nowhere in v38.
- The figure "992 pins" quoted earlier for v38 used a different counting convention that I could not reconstruct. The v38 manifest itself reports 629 / 262 / 55.

## Exceptions (the documented v38 rules, nothing new)
- **v3.2 manifest e01cb4da** verifies, at start and end, through `p2/v33/EXCEPTION_v32_B8_check_outA5.json`. This is the only accepted path: `s1_tight/consistency/check_outA5.json`.
- **v3.3 manifest 8bc47e83** verifies, at start and end, with only the F34 circular pin accepted: `fix1/lemmaU_rev/constants_needed_v34.json`. The rule is V33_KNOWN.
  - For both of these I used the v38 driver's own `verify_v32`, `verify_v33` and `_known_ok`, imported read-only.
- **Stage 29.** `runs/P` pins all match. `runs/P_A` and `runs/reg_fin13v4b` are not pinned; their stale pin is accepted only through `p2/v38/EXCEPTION_v4c_PA_reg_e2v4b.json`. The script is `v39/verify_v4c_runs_with_exceptions_v39.py`, a v38 copy whose output path is the only change.
- No v38 pin needed an exception.

## New stages
Each stage was reproduced in a fresh scratch copy (`p2/v39/scratch/<stage>/`) by `v39/repro_v39.py`, in each of the two driver passes.

| # | stage | result | pinned objects |
|---|---|---|---|
| 30 | v4c_sliver | PASS: 6/6 outputs reproduce; 261 needed, 0 fail; min margin x1.0000007 | out/run_A/*.json (6), compare_runs.json, run_B summary, code, 5 helper modules |
| 31 | audit_h4 | PASS (byte-identical even raw) | h4_true.json 05de3722, h4_true.py, 64 win_arb + n3_b1, C1_ke, t9_h2f |
| 32 | audit_chi32 | PASS | cert_chi32.json, cert_chi32.py, AUDIT_CHI32.md, s1_tight/README.md (tip enclosure source) |
| 33 | v4c_d1export | PASS: 3/3 outputs; tagcheck and margins OK | d1_export.json b0851f5b, d1_tree_v3.json, work/d1_tree_v2_reimport.json, 46 args inputs |
| 34 | v4c_d1export_L2 | PASS: 10/10 outputs | d1_export_L2.json 752798be, replay v4, u0 d9/d16, audit, diag, 4 work trees |
| 35 | v4c_d1export_L2b | PASS: 6/6 outputs | d1_export_L2b.json eba872f0, replay v5, u0, work trees |
| 36 | v4c_outer2_addendum | PASS | outer2_addendum.json e7f369c2, tool, reports |
| 37 | v4c_d1export_L2c | PASS: 6/6 outputs | d1_export_L2c.json 0d1b59a4, replay v6, u0, work trees |

- **Sliver helpers.** The 5 previously unpinned sliver modules are now pinned (in stage 30's inputs): `s1_cap/gen_input.py`, `s1_tight/laplace.py`, `s1_tight/tail2.py`, `s1spec/cap/gen_evans.py`, `s1spec/step3/gen_hs2.py`.
- **d1_export inputs.** Every input listed as unpinned in D1EXPORT_REPORT.md section 4 is now pinned: the chain helper code, the chain data, the r3_forcing.json chain file, the replay and tree files, and the 3 Lean sources `SA/Consts.lean`, `SA/Defs.lean`, `SAD1/ChartTrue.lean`.
  - The Lean sources were only read for hashing. Their current hashes equal the recorded ones.

## Reproduction rules (repro_v39.py)
- **Scratch copies.** Only the code files are copied. Where a script hard-codes its stage directory, that string is replaced by the scratch directory. The replacement is reversible, and the counts are recorded in the manifest's `code_copies`.
- **Mapping back.** In the scratch outputs, the scratch directory is mapped back to the stage directory in three forms: absolute, relative to /home/claude, and relative to s1spec. The sha256 of each scratch file is mapped to the sha256 of the original it reproduces.
- **Accepted differences.** Only these were accepted:
  - timing keys: `timing/runtime_s` in sliver `garding` and `c2`;
  - `log` strings that differ only in a printed wall time `<n>.<d>s`;
  - the order of the sorted path list `pins/unpinned`, because the scratch path sorts differently. The set of paths is equal.
- **Everything else was identical.** In every output, no other leaf differed.
- **Inputs.** Every input sha256 recorded in the args blocks of the proof-tree outputs was asserted equal to the disk.
- **Check tools.** The read-only checks (L2/L2b/L2c `tagcheck`, d1export `tools_tagcheck` and `tools_margins`) were run as the original files on the original outputs. The L2 tagcheck requires the tag's file to resolve to the proof-tree file, so it cannot run on a scratch copy.
- **Limits.** Children ran with RLIMIT_AS 800 MB where the stage originally ran under `ulimit -v`, at nice 19, one at a time.

## Double run
- Pass A `FINAL_manifest_v39_passA.json` (8a32e35d…) and pass B `FINAL_manifest_v39.json` (72bf1de5…) are identical apart from timing: stage `seconds` and the log sha256. Without timing, the sha is c7485402… for both. The record is `double_run_v39.json`.
- An earlier pair of passes (`superseded_pass1/`) differed in `repro.json`. That file listed which timing leaves happened to differ, and the list depends on the run. The list now goes to the stage log only, and both passes were rerun.

## Outside-write check
- I ran `find /home/claude -newer p2/v39/.start_marker -type f`, excluding `v39/` and `out_v39/`.
- It lists only files of other concurrently running Lean agents: `writeup/lean_wp/WP19/`, `WP20S/`, `WP22S/`, and `lean_plan/tools/closure_cache.json`. That last file is written only by `import_closure.py` (not used here), at 17:36:49, after my pass ended.
- No proof-tree, v38 or stage-directory file changed. No `__pycache__` was created. The Lean repo was not touched; 3 of its files were read for hashing.

## Files
- **Driver and tools:** `p2/v39/final_tail_v39.py`, `p2/v39/repro_v39.py`, `p2/v39/verify_v4c_runs_with_exceptions_v39.py`, `p2/v39/tools/compare_passes_v39.py`, `p2/v39/V39_LOG.md`.
- **Outputs:** `p2/out_v39/FINAL_manifest_v39.json`, `<stage>/repro.json`, `v4c_runs_pins_v39.json`, `logs/`, `final_tail_v39_pass{A,B}.log`.

Usage: `cd /home/claude/s1spec/step4/p2/v39 && nice -n 19 python3 -I -B final_tail_v39.py` (about 3.6 min).
