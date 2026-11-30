# SLIVER_LOG (v4c_sliver), Nov 26 2026
- Read R_K6 V-1, RC1 2.4; precedent step4/p2/v38/f12_sliver_v38.py (exec-with-asserted-prefix harness pattern reused).
- Located sigma-box certificates with x-breakpoints (make_segments/make_box/sig_of_x): v2/int_garding, v4cert/c2_t3d (planB pb_common),
  v4cert/c3_modx, v3/int_n3d, v3/int_res3; c4_hardy consumes c2 per-box sups. c4switch int_s2/int_s3 are sigma-from-8 (not affected).
- Test run (out/test, deleted): all needed comparisons pass except F1b psi3 level0 absorption -> added additive bound (passes x1.00016).
- Added right-end coverage asserts (16.25, 34.25, 60).
- run_all.sh: run_A, run_B (each ~70 s, peak 214 MB). compare_runs.py v1 flagged sliver_summary (it pins the child outputs, which carry
  timing); v2 drops those args.inputs entries -> ALL IDENTICAL (compare rerun by hand after run_all; logs/compare_runs.log).
- find -newer .stamp_start: no file outside this dir changed except other agents' writeup/lean_wp/EI_L0 logs.
- Result: 261 needed rows, 0 fail; min margin x1.0000007. Report SLIVER_REPORT.md.
