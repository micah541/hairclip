# G_ELL log
- Read LU_SCOPE §2.2–2.3, TipRay/RampSupNum.lean, ModM/Exports2.lean (modBoundsR2_2), Glue/BootstrapInst.lean (qB1c, qF2, bsC'),
  EIS/DerivedSups.lean (interp, sset0/1, S0r/S1r), EIS/Expr.lean (Fn, Qs), SAD1/HypT.lean (ab, alpha_mod, lam_peak), LemmaU/Spec.lean (UInputs).
- tools/ell_witness.py: first run had a TypeError (cos(pi/2) < 0 inside sqrt; Fraction/mpf division); fixed by clamping and wrapping. Run 3 s.
- Result: ALL_PASS. AB x1.0552, BETA x1.2428, IR1 0.7485 (x1.2023 vs 0.9), IR0 x21.2. Double run byte-identical (g_ell.json 8071f7c4).
- sanity_sample.py (2e5 random feasible states): max(row value / witness bound) = 0.998 or less. PASS.
- Wrote G_ELL_REPORT.md.
