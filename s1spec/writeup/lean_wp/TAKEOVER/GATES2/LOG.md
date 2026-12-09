# GATES2 log (follow-up to gate A0: chiR3, XR3, b32R)

- 2026-12-08 19:42:26 PST: read GATES/GATES_REPORT.md §A.4 + LOG.md. The three literals are ramp fields of n1_chart.py (fix13_v37chain, sha c29f4d77): ramp.sup_add[3], ramp.X_W[3], ramp.beta32. chart4_shell is not involved (shell fields only).
- Micah's new rule: no ulimit -v; RSS watchdog 800 MB (tools/rsswatch.py, polls VmRSS of the child process tree every 2 s, SIGKILL on > 800 MB), nice 19, one process. `ulimit -v` in the run shell: unlimited.
- tools/check_inputs.py: n1_chart.py, pinned output n1_chart_fin13v4c.json (459fa058), v36cfg.py, rate_table_fin13v4c_a0.00015.json, c4fun/psi3fun/h2fun, s1chart, hstail, lintail2 all equal the manifest_v39 pins (out/input_check.json).
- tools/run.sh 1 and 2: pinned n1_chart.py run unmodified in place, writes only via its own --out flag into out/run{1,2}/ (env as manifest: env -i, venv python3 -I -B, PYTHONHASHSEED=0, V36_VER=fin13v4c, V36_R3=1, V36_R2=1). Both rc 0, watchdog not tripped, peak RSS 100.6 / 100.4 MB, 10 s each. The lambdify compile of A3/B32 succeeds without the address-space cap.
- Raw outputs differ only in args.argv (the --out path). With argv reset to [] both serialise byte-identical to the pinned n1_chart_fin13v4c.json (sha 459fa058). Logs identical apart from the timing line.
- tools/compare.py (out/compare.json): exact Fraction comparison of the Lean literals (repo SA/Consts.lean, sha 9767f67c) against the certified doubles: all 3 hold. Verdict PASS.
- No file outside GATES2 written (find -newer check: none).
