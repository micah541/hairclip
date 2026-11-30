# LOG_B (fork B: PW1Coef, PW1Base, PW1Sum)
- 10:19 SAD1/PW1Coef.lean run B1 rc=0 (coef_bounds1, A12_jet). NOTE: Ab12 has `2 * b 0 * pExp ^ 3 * Um` (chain sympy key (1,2) `134453795867*fb0/1250000000000` = 2 p^3 U at U = 1/20); the brief's `b 0 * pExp ^ 3 * Um` was a transcription slip (A1j 2 term 𝔟(V₃+U₃) with V₃ = z₃ + p³U gives 2p³U). This IS the chain formula, not a loosening.
COEF READY sha=0f1b96cae43f7bc514253764394c602a1824135f20c52966112450cf35c18248
- 10:3x PW1Base B3 rc=0 (CZ1_decomp, base_pt1, baseSpec_C/S/O); tools/b_check.py ALL EQUAL (logs/b_check.log)
- PW1Sum B1 rc=0 (czSplit_1_2, sumSpec_holds), 1 linter warning (non-blocking).
## Final (fork B)
- PW1Coef.lean 0f1b96ca..., PW1Base.lean 2494a57c..., PW1Sum.lean 203f1539... (snap/ + SHA256SUMS).
- Proved: coef_bounds1, A12_jet, CZ1_decomp, base_pt1, baseSpec_C : BaseSpec 14 60 YC0bC YC1bC YC2bC UbC WC1,
  baseSpec_S : BaseSpec 60 350 … UbS WS1, baseSpec_O : BaseSpec 350 700 … UbO WO1, sumSpec_holds : SumSpec.
- Lints: int_lint 0, int_plus_lint 0, token scan 0, numerics_table --strict SAD1 81 OK 0 FAIL; 7 guards std axioms.
- b_check.py: Lean constants == chain Reg.level (exact Fractions), all 15.
- Finding: brief's Ab12 had b0·p³U; chain (and A1j 2) gives 2·b0·p³U — used the chain formula.
