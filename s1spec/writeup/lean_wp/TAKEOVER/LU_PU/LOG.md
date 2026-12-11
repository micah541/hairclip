# LU_PU log (G-PU gate, Dec 10)
- start: read LU_PLAN (G-PU row, §4 F-1..F-14), u_exact.py, replay_v2.py, u_sweeps.py, u_export.json; LU_PUS/ does not exist yet (PUForm not fixed) -> Lean emission held.
- design: tools/gpu_gate.py parses the literals from the Lean sources (repo working tree: Spec.lean as patched aeded4f6, NumUHair*, NumUOuter, HairConsts, SA/Consts, Defs2Far, HandOff), asserts sha256, cross-checks every literal vs u_export.json (lit + certified ball), re-runs the frozen u_exact closure (hash-asserted) on Lean literals, and an independent named-witness transcription of UX:87-122 that must agree exactly; per cell x level rooms; witness-digit sensitivity; sweep-list monotonicity. wd.py copied from the uexport stage (0.5 s RSS poll, nice 19, kill > 800 MB).
- run1/run2 (2.5 s, 53 MB each, wd 800 MB): first attempts fixed two parser issues (ST_E regex case; derived lit_* fields); final PASS 168/168 rows, 69/69 nodes; runs identical mod argv; cells json byte-identical. Rooms = replay_v2 exactly (66 common nodes identical).
- gen_puarith.py prepared (--plan only); emission held: LU_PUS/ absent (PUForm not fixed).
- report: GPU_REPORT.md. Hashes: SHA256SUMS.
