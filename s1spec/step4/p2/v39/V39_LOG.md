# V39 manifest stage log (pins the certified stages created after manifest_v38) - started Nov 28 2026
Approved by Micah (relayed by the coordinator). Resumable: each entry says what was done and what is next.

- [start] Marker `p2/v39/.start_marker` created before any write. Read v38 driver, V38_LOG, REPIN_REPORT, the 8 stage dirs/reports.
- [repro harness] `repro_v39.py <stage>`: fresh scratch copy `p2/v39/scratch/<stage>/` of the stage code only (stage dir string replaced by the
  scratch dir where hard-coded, reversible, counts recorded), runs the stage's own commands there, compares each proof-tree output with the
  scratch output after mapping the scratch dir (absolute, /home/claude-relative, s1spec-relative) and scratch file sha256s back. Accepted
  differences: timing keys (`timing/runtime_s` in sliver garding/c2), `log` strings differing only in `<n>.<d>s`, and order-only differences of
  sorted path lists (`pins/unpinned`, the scratch path sorts differently). Read-only check tools (tagcheck, margins) run as original files on
  the original outputs (the L2* tagchecks require the tag file to resolve to the proof-tree file, so they cannot run on a scratch copy).
- [trial] all 8 stages reproduce standalone (chi32, h4 first; d1export needed the relative-path mapping; addendum needed out/ precreated).
  Every input recorded in the args blocks matches the disk (incl. 3 Lean sources on /mnt/c read for hashing only).
- [driver] `final_tail_v39.py`: verifies v3.2 / v3.3 with the v38 functions (B8 exception, F34 known pin), re-hashes every v38 pin,
  carries v38 stages 0-28 by hash, stage 29 v4c runs pins with the v38 exception record (`verify_v4c_runs_with_exceptions_v39.py`,
  output path changed only), stages 30-37 = the 8 new stages via repro_v39.py. Atomic write.
- Next: pass A -> `out_v39/FINAL_manifest_v39_passA.json`, pass B -> `FINAL_manifest_v39.json`, compare apart from timing; find -newer check.
- [pass 1] Both passes ran OK, but repro.json differed (it listed which timing leaves happened to differ; this is run-dependent). Moved that list to the log only. Superseded files: out_v39/superseded_pass1/.
- [pass 2] Pass A 8a32e35d, pass B (final) 72bf1de5. Identical apart from timing (double_run_v39.json). 1090 pins (770 + 262 + 58); the 946 v38 pins were re-hashed with 0 mismatches.
  find -newer: only other agents' Lean files. PIN_REPORT_v39.md written. DONE.
