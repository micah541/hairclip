# R_P1X LOG (review before the run)
Started Thu Dec 24 18:00:31 PST 2026. Read DESIGN, REPORT, LOG.
- Lean read completely (8 files, hashes = SHA256.txt, axiom guards clean, no sorry). sum of history h = sigma96_q exactly. Statement = EnclosureCert.
- Candidate findings: (a) residual2: `max(mx,l2(..))` drops NaN; (b) rate grid ends at double pi, not real pi (last cell / dx); (c) gate `close` = ONE piece with average mu, not Lean `Arith` per piece;
  (d) A0 omits 2e, 64e; (e) dx>0 not asserted. Q is nondecreasing along the chain.
- Plan: E1 residual slab 47 own arb; E2 own Rate slab 47; E3 own start0/start5+closure; E4 chain simulation (rates + residuals at >=10 slabs).
- E1 done (out/e1_47.log): slab 47 own max over 313 nodes r0 6.3701e-38, r3 1.24145e-31; theirs /4.219 (Lebesgue) = identical; own sup 9.01e-38 / 1.756e-31 < theirs 2.687e-37 / 5.24e-31. PASS.
- NaN defect confirmed: abs_upper(nan)=nan, max(0,nan)=0 in residual2.
- rates.py (out/rates.log): own optimum exponent with eps: 51.18 (theirs true 48, certificate 74.6).
- Queue scripts/q1.sh: residual probes 72, 1, 90, 8 -> out/res_*.log. E2 = scripts/e2.py (first slack choice failed, second in e2_47.log)
- E2 PASS (out/e2_47.log): slab 47 piece 0/32, own Riccati + own 5x5 arb check, 119911 cells, VERIFIED at mu/K4=.3333 (theirs .3331 there). E3 PASS (out/e3.log): beta box, closure 3.08e-124, slope 1.99703672549, start0 1.337e-118, start5 7.758e-111 (theirs x2 norms). e1 first slab: 4.590e-43 * 4.31 (Lebesgue) = 1.978e-42 theirs.
- sim.py: exponent 60.3 (certificate), 48.8 optimum; their 74.6 is an overestimate (log-mean over coarse tau near blow-up). Last constraint = e96 j=4.
- Running: res_1, res_90, res_8 (q1.sh). Then graded probe, then REVIEW.md, SubagentHandback.
- len2.py: stored gate centres C_47, C_48 use h from rounded time stamps (rel -6.7e-16, +4.4e-16) -> int m off by 7.4e-18 (> old radius 4e-22); C_95 ok, agrees to 2e-28. gate.py now uses history h. Length budget total 3.02e-17.
- NaN drop confirmed out/nan.log. During my review the author is writing a driver (drive/core2/rate2/arith.py; snapshot snap/). It already fixes: pi end node, per-sub-piece Arith, 2e/64e. NOT fixed: max(0,nan) in residual3; allow() uses fore.json exponent 74.6*1.06.
- res_1 (slab 1 from checkpoint 1): r0h 3.7e-25, plateau 1e-32 in the time coefficients: artefact of the probe (checkpoint is off the smooth manifold by 1e-22 in modes with lambda h ~ 1..30). Only a true chain is meaningful. -> run snapshot of the author's driver from Gamma_0 (snap/run, RUNDIR out/runA) for at most 55 min, and late part.
