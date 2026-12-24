# S1LINK log (resumable)
- Plan. Route B': S1Facts (k0,p0,m0=q0=0, ODE, sigma_tip, tail bounds hk hm hp hq) feed an interval Newton chain at growing X. The boundary information at X is
  the exported tail bound itself (|k|,|m| <= c exp(-(sigma-Sx))), so the cone lemma is not needed. Result: a tiny box for (k0,p0) and balls for sigma_tip and theta_inf.
  Then the checker (copy of INDEP_CHECK/scripts, only the profile layer changed) is rerun on a profile made from that box.
- Route A (exported tube as profile): tested on thin rows to have the numbers.
## Dec 23, 10:45
- chain.py reworked: boundary data at X from field `mem` (Tube.bd / Tube.r: |k|<=HH en, |m|<=15/8 HH en, |q-sigma|<=vr en^2), X = 29..81 step 4. Run 1 OK (17 min): radii k0 3.1e-105, p0 4.2e-104 [cert]; no cone lemma, no step-1 theorem.
- master.sh (log/master.pid) = second chain run, negative runs, contain.py, queueA.txt (route A thin rows -> outA/), queue_all.txt (full rerun -> out/). Resumable: rerun master.sh; finished jobs are in log/done.txt.
## Dec 23, 15:10
- Full run (out/) finished 12:55: 1062 PASS, 1 HAND, 0 other. tubecheck first failed: q-sigma rounding at 200 bits (upper end 4.8e11); at 700 bits all ratios < 1.
- Second full run: run2/ (own adj4.pkl, gen/), driver pid 387753 in run2/log/runall.pid, current python pid in run2/log/<job>.pid; resume: cd run2; setsid ./runall.sh queue.txt
- 15:35: f3lean.py: F3 S1 of F3Ex/Adj.lean integrated from the Lean text data; adj_lean.pkl byte-identical to adj4.pkl (so all f3 rows are about F3 S1; f3cmp not needed).
- study.sh (pid log/study.pid, results log/study.txt) = tube accuracy needed for route A; run2 is paused with SIGSTOP and is continued by study.sh at its end (else: kill -CONT the pids of session run2/log/runall.pid).
- 15:45 REPORT.md written (RUN2RESULT placeholder); after run2 ends: scripts/cmp_runs.py, fill in, hand back
- 20:10 run2 finished (ALL 17:12); cmp_runs: 42 files equal, 0 different, 0 missing; REPORT.md filled in; task complete
