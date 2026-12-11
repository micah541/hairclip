# u_export_outer stage log (tag v4c_uexport_outer)

Real timestamps from `date`.

- 2026-12-10 08:18:30 Started earlier today: read QH_REPORT.md, UEXPORT_REPORT.md, u_export.py, base/g_K.py, g_ghat.py, g_zone3.py, gate_core.py (outer block), lemmaU_v44.tex Step 8, QH gen_ghat_pe.py. Wrote tools/outer_fn.py (function kernel: phi exact Leibniz, theta(s,g), extra coordinate v = ln(lambda_1/lambda) >= 0), u_outer.py, gen_lean.py, patch_export.py, run_all.sh; wd.py = copy of the frozen u_export wd.py.
- Timing proto (scratch): fn kernel Ko_22 tol 1e-6 not reached at 400k evals (gap 1.6e-6, 220 s); production tol 1e-6, maxeval 200000; ball-kernel comparison tol 1e-5, maxeval 60000.
- Fix 1: repo LemmaU/NumUHair.lean differs from the u_export generated text in docstrings only (QH edits) -> assert field-literal lines equal instead of the file hash.
- Fix 2: footw_out_j literals must dominate the DAG value at xLit (chip rounded up), not only the arb enclosure -> fields created after the DAG from the union.
- Debug runs at loose tolerance (tol 1e-3/1e-2): pipeline completes; Delta fails only from the loose B&B (expected).
- 2026-12-10 08:18:30 Production chain tools/run_all.sh started (background).
- 2026-12-10 12:32:27 Production chain ALLDONE (runs 2392 s / 2337 s, peak RSS 87 MB): u_outer run1 = run2 mod argv; gen_lean x2 byte-identical; replay_v2 (frozen) on the unchanged export = u_export replay_v2.json mod args (x2); replay_v2 on the patched export (tighter outer literals) PASS. Verdict PASS, 0 FAIL. B&B gaps <= 1.1e-5 (13/21 stopped at maxeval 200000 before tol 1e-6; upper bounds certified regardless).
