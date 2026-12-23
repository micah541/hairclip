# R_INDEP log (Dec 22, 2026)

All runs: `python3 -I`, nice 19, one thread, in a scratch copy of INDEP_CHECK/scripts whose caches and outputs point to scratch. INDEP_CHECK, the Lean tree and the profile data were only read.
"One process" was not kept strictly: `cells3.py` (small) ran beside the rerun, and `cells.py` was paused (SIGSTOP) during short tests.

| script | purpose | result |
|---|---|---|
| scripts/structs.py | prints Lean structures and definitions without comments | used for reading |
| scripts/cover.py | recursive field enumeration from Cert1L-3L | clauses without rows listed in REVIEW M-2 |
| scripts/leanx_test.py | operator precedence and arithmetic of leanx.py | 18 of 18 agree; the `if` with a real comparison is refused (no order function in the test), not misread |
| scripts/r_f3cmp.py | checker's f3 against the 3425 CAPD boxes (run in a scripts copy) | 128 midpoints outside at order 0, x in [31.57, 34.25] |
| scripts/f3eff.py | rho-norms of the difference | out/f3eff.log |
| scripts/cmp_capd_all.py | S1 profile against all CAPD boxes | 7960 boxes, 0 outside (out/capd.log) |
| scripts/bvp.py, third.py | third route: S1, Gram, f3, theta, q2lead [float] | out/third1.json |
| scripts/third2.py | third route: weights, kernels, launch, NumD1 [float] | out/third2.json |
| scripts/cells3.py | float maxima of the cell functionals | out/cells3.log |
| scripts/perturb.py, pert.sh, cellpert.py | falsified literals and objects | out/pertA, pertB, pertC, cellpert.log |
| scripts/rerun.sh, cmp_runs.py | rerun of the groups with the final code | out/rerun_ALL.log |

Notes
- The first round of falsified values for SB, R143, MU1, CF3 and IR_d300 was not false enough (still above the own upper bound), so PASS was right. The second round used false values.
- In pert.sh the psi3 change is in the copy's base.py; the other object changes are in a copy of the Lean files.

Delta check (Dec 22, late evening): scripts f3third.py (third route for f3, log out/f3third.log), cone.py (cone lemma), hashes.py, run2.sh + cmp_delta.py (reruns), pertlit.py (litcheck sensitivity), regclauses.py. First pertlit run changed T0 only in a docstring (correct PASS); repeated on the definition.
