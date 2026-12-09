# GATES2: chart literals chiR3, XR3, b32R (follow-up to gate A0)

**Verdict: PASS.** All three Lean literals are ≥ the certified arb upper enclosures (exact rational comparison). The pinned certificate's own evaluation reproduces bit for bit without the virtual-memory cap.

## What was run
- Source: the pinned `writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py` (sha c29f4d77), unmodified and in place. Its `--out` flag points output into `GATES2/out/run{1,2}/`, so no copy was needed and nothing outside GATES2 was written.
- Inputs: all asserted equal to the `manifest_v39` pins (`out/input_check.json`).
- Limits: no `ulimit -v`. An RSS watchdog (`tools/rsswatch.py`) polls the VmRSS of the process tree every 2 s and kills above 800 MB. nice 19, one process at a time.
- **Peak RSS:** 100.6 MB (run 1), 100.4 MB (run 2). About 10 s per run. The A0 failure was address space during `lambdify`'s compile, not real memory.
- **Reproducibility:** the two runs differ only in `args.argv` (the `--out` path). With argv reset to `[]`, both are byte-identical to the pinned `n1_chart_fin13v4c.json` (sha 459fa058…).
- **No new run was needed for the values.** The pinned output already contains these three enclosures: `ramp.sup_add[3]`, `ramp.X_W[3]` and `ramp.beta32`. The `@cert` tags in `SA/Consts.lean` cite them. The rerun confirms they are the certificate's own values.

## Exact comparison (`tools/compare.py`, `out/compare.json`)
The certified value is the stored double, which is `nextafter(float(arb.upper()), +inf)` and therefore ≥ the arb upper bound. The Lean file is `hairclip/lean/CWFlow/Hairclip/SA/Consts.lean` (sha 9767f67c).

| Literal | Lean literal | Certified upper (pinned = rerun) | Holds | Relative room |
|---|---|---|---|---|
| chiR3 | 0.0002306152545807737 | 0.00023061525458077368 | yes | +6.5e-17 |
| XR3 | 2.707354666856358e-13 | 2.7073546668563575e-13 | yes | +1.7e-16 |
| b32R | 1.818312891974768e-7 | 1.818312891974767e-07 | yes | +5.3e-16 |

## Remarks
- The negative rooms in GATES §A.4 (−3.1e-8, −6.3e-8, −4.8e-9) came from the independent DAG evaluator. It uses a different association order and so gives wider enclosures. They do not concern the certificate.
- These literals are still tied to this one evaluator, with about 1 ulp of room. That is acceptable because the evaluator is pinned and reproduces bit for bit. Any re-derivation in Lean or a different arb order must not tighten them.
- To rerun: `tools/run.sh 1; tools/run.sh 2; python3 -I -B tools/compare.py`.
