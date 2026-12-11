# SPECP log (Dec 10): apply u_export Spec_lean.patch to LemmaU/Spec.lean
- pre sha256 92b1d7c3... (= HEAD 8043db9 blob 11f7fdb0; = Spec_pre_specp.lean); patch applied with git apply; post sha256 aeded4f6... [CORRECTED 17:30: first version of this line had pre/post swapped]
- consumers: see SPECP_REPORT.md. dependants: order.txt (138 incl. Spec), tools/topo_deps.py
- compile driver tools/run_all.sh (resumable via done.txt; summary.txt, compile.log)
- 13:24 first driver run stopped after Spec: cmd.exe in lq_hc.sh consumed the while-read stdin -> fixed with </dev/null, restarted (resumable).
- 14:37 ALL DONE: 138/138 rc=0 killed=False; no error/sorry text in compile.log; no source in order.txt modified after 13:23:21; dependant set rechecked 17:30 (order_recheck.txt identical).
- 17:30 after usage-limit stop: verified state (Spec.lean = post aeded4f6, oleans from this run, no lean/lake/lock alive). Nothing recompiled.
- numerics_table --strict (repo root): 1217 OK / 3 FAIL (wR0-2, pre-existing) / 177 UNREADABLE (174 = cert file not in repo, incl. u_export.json). With --root /home/claude: 1391 OK / 3 FAIL (same) / 3 UNREADABLE (wR key formats); Spec Z1R, GhatU, QOuterDelta pad rows OK.
