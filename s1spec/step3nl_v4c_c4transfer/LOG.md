# c4transfer LOG (resumable)
Stage dir /home/claude/s1spec/step3nl_v4c_c4transfer. Purpose: rerun C^3-jet certificate producers (R_SDDEF F-1) on c4fun PSI/H2.
Resume: `python3 -I -B stages.py <stage> <c3|c4> <rep>` for any stage lacking runs/<stage>/<mode>_<rep>/args.json; then `python3 -I -B tools/compare.py`.
Order per stage: c3_1 (baseline must reproduce the pinned output), c4_1, c4_2 (double run).

## Dec 21 log
- attempt 1 (runs_attempt1_prehook/): shim pre-imported h2res before the script -> global arb ctx.prec order changed
  (e0_strip_drift ran at 120 instead of the original 200; baseline mismatch) -> shim rewritten as a post-import hook
  (tools/c4shim_pre_hook.py = old version).  alin baseline mismatch was the GROUP argument: pinned output = GROUP 100
  (probe runs_alin_group_probe/: 20/50 differ, 100 identical).
- attempt 2 (runs/): all stages rerun with hook shim; started via tools/run_all.sh (PID in runs/run_all.pid).
- attempt 2: 5 stages' c4 runs crashed in the shim self-check (tolerance 1e-40 too strict when the producer sets ctx.prec = 100
  before importing the jet modules; balls ~1e-35 wide). Self-check changed to "balls overlap and |diff| < 1e-20". Rerun of the
  missing c4 runs via run_all.sh (skips completed runs).
- restarted all c4 runs with the final shim (sha recorded in each args.json); c3 baselines kept (shim inactive in c3 mode).
- (final) cleared runs/ entirely and reran every stage (c3_1, c4_1, c4_2) with the final shim, so all args.json pin the same shim sha.
- final run done 17:26: all 30 runs rc=0; compare: 145+13+2 PASS, 73 FAIL, 16 NOT_RERUN (downstream). STOP rule: no literal changed.
  Report: TRANSFER_REPORT.md; tables out/compare.md.
