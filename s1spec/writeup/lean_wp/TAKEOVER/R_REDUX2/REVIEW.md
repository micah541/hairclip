# R_REDUX2: independent review of L/Redux2 and T/REDUX2 (working notes; verdict at the end when finished)

Preliminary findings (written as found)
- P1. `AlphaNum.tame` (x in [0,60], |beta|<=1e-3) has no program row: coverage_FI.py:69-71 credits `CfTab.tame`, evaluated only on [0,xChi0] (cftab.py:17). True [float]: sup |k||u0| = 1.54e-3 on [0,60], 6.1e-20 on [xChi0,60].
- P2. `E0TNum.cf` is credited with `CfTab.coef` only, not `CfTab.tame` (the row exists): bookkeeping.
- P3. REPORT.md has unfilled placeholders @COV@, @CTRL@.
- P4. coverage is by names and hand-typed conjunct counts.
- Conclusion of finiteFI token-identical to finiteFH; hP1, hP2, hSigns identical; no extra hypothesis (script comparison of comment-stripped text).
- Own float samples: NumUFin 130/133 clauses, AlphaNum 12/12 + tame, E0TNum, E0NNum, GabNum: no violation (out_*.txt).
- Nl0Num [float, own model nl0own.py/nl0run.py, 320-bit, literal Lean definitions of Lam, QR, Q0-Q2, H]: core (mI0-2, offab), sl0-2, gq (18), sg (18) hold; values lie inside or just below the author's certified enclosures (e.g. sg0_02 2.757e-28 vs cert <= 2.764e-28).
- CfTab.coef: all 140 literals hold at 500 bit samples, max ratio 0.9999; C3S_201/210/300, M_STRIP_00 hold (the earlier double-precision excesses were rounding noise).
- g0norm, h2c, u3n, u3g hold (u3n 4.67e-5 vs 6.65e-5).
- Nl0Num.rm (Mc 9, sM 9) hold [float]; thinnest Mc2_2 -12.5%, sM2_1 -7.4%.
- ThetaPiv [float]: natural-order pivots of symP(Nmat) positive at 13 points in each of 69 cells (min 5.7e-4), min eigenvalue 2.1e-4. theta_cells.py read: literal Nmat, congruence by T, LDL => Piv5 follows (positive definite => natural pivots > 0). Match.
- HdTab [float, sup over box corners, literal EIS/Defs derivatives]: h/H for A0, B0, EA1 hold. The printed HEA1 value 1.297e-9 contains double-precision noise of my psi3 jets on [50,57] (out_hd, hdparts.py); without that range 9.5e-10, below the certified 1.1624e-9 and the literal 1.3028e-9.
- NumUFin program audit (read): numu.py inner/outer/cxi/Lmax/Ceta/c2/CA_D/Fa/Fb/Delta_in and ufin.py wt/cpr/c3/qd/intw/sw evaluate the Lean chart expressions on the full Lean boxes (InnerTab [0,1]^2x[3e5,6.4e5]; OuterTab [0,1]^2x[3e5,6e5]x[0,1]; WtTab both charts; c2 [a,b]x[28,60]; C3Tab 5 windows; SweepList every [Y_i,Y_i+1] x [28,56]). iA,iB,iE,iF,oA..oD, remV, rhoV, cxV re-derived: agree. sw float part: directed by 1e-12 factors, sup of W over z range is bounded monotonically per term; sound.

# FINAL (Dec 31): SOUND WITH FIXES. Nothing blocking, no false or vacuous premise found.
The 17 files did not change during the review (sha_start.txt = REDUX2/SOURCES_SHA256.txt = files at the end). Labels: [cert] arb, [float] sample, [read] by reading.

## Findings
F-1 (low/medium; program does not prove the new clause as typed) `NumEITF.hd_A0, hd_B0, hd_EA1`, Redux2/HdCells.lean:30-33, EITab.lean:99-101. HdTab asks P x (M i) on CLOSED cells;
  BoxF (EIS/Defs.lean:204) has |w0| <= 0.02 only for x < 26 and 0.5 AT x = 26. S1FINE/scripts/eit.py:22 (`wF`) gives the cell ending at 26 the box 0.02, so its M i is not certified at the point x = 26.
  Created by the new shape (the old envelope f could be changed at one point). The clause is true: with the 0.5 box on that cell the sups change by about 1e-12 relative and the whole cell carries
  <= 2e-14 of literal^2 [float, out_hd26.txt]. Fix: use the 0.5 box for the cell that ends at 26, rerun envl (about 2 min). Same kind of defect as NumSliver and as drift, harmless in size.
F-2 (low/medium; missing row) `AlphaNum.tame` (AlphaFields.lean:142), x in [0,60]. coverage_FI.py function `neit` credits `CfTab.tame`, which cftab.py:17 evaluates on [0,xChi0] only. True: I certified
  sup |k| |u0| <= 1.5444e-3 on [0,60] [cert, tame.py, out_tame.txt]. Fix: add the row.
F-3 (low) coverage_FI checks names, not statements. `E0TNum.cf` is credited without `CfTab.tame` (row exists); ThetaPiv.range and .cell share one status; conjunct counts of ArmEndS .. GS2Sups are typed by hand
  (I recounted: right). F-1 and F-2 are exactly what it cannot see. The sentence "543 clauses, all with PASS rows" should say this.
F-4 (low; REPORT section 5 is not complete). Missing: (a) the interval ODE enclosures of S1 between the Lean nodes and beyond, and of F3 (S1FINE data prof_A.pkl, adj_A.pkl: Taylor steps, tail), used by nearly all rows;
  (b) the existential witnesses (cells, M i, w_k, n) exist only inside the programs, the Grid conditions and sums are not exported; (c) the sweeps SW_* run in numpy doubles with outward factors 1e-12 (ufin.py `sw`),
  not in ball arithmetic; (d) small analytic steps in the programs: affine in alpha so the two ends suffice (e02.py alin2), 1/400 gradient term for the cubic cf coefficients (e02.py cf),
  W largest at the left end of a cell (chart.py ramp, wW(a)), pivots after a congruence (theta_cells.py); (e) the assignment clause -> row itself.
F-5 (low, records) REPORT.md: placeholders @COV@ and @CTRL@ unfilled. REDUX2/logs has compile logs for 8 files only, two of them for deleted files, and lc_AlphaFields is a failed run (rc=1); nothing for the other 11, Main included.
  All 17 oleans are newer than their sources; one import edge is out of order (EITab.olean older than AlphaFields.olean, 9 min) and ThetaL/R7Plug.olean is newer than Forms.olean. An aggregator + lake build settles it. SliverFalse/SliverFixed.olean are stale.
F-6 (low, records) five outputs carry no hash block of code and Lean (rdx_cells_run2, quot_run1, sliver_cert, cert7_A, theta_cells_redux2); cert7_A.json records another sha of THETA7/scripts/cert7.py than the file there (the HULL45 run used a copy).

## Checked
1. Conclusion and hP1, hP2, hSigns token-identical to finiteFH (script); only hC1-hC3 new; no hidden hypothesis. Proof = finiteFH applied to toF/toFS/toLM (Main.lean:125-141).
2. Own models written from the Lean text [float; 320-500 bit where cancellation matters]: NumUFin 130 of 133 clauses, AlphaNum, E0TNum, E0NNum, GabNum, 140 cf literals, Nl0Num complete, g0norm/u3n/u3g/h2c, ThetaPiv, HdTab.
   No violation. Every new quantifier is over a compact set; no sSup or infinite sum left in the new fields; denominators (1 - k u0, compact charts) stay away from 0; the witnesses are not vacuous.
3. Read against the programs, clause by clause, more than 60 changed clauses: all kernel, launch, sweep, qD, integral and cprime rows, AlphaNum, CfTab, E0TNum (alin, cdr, mstrip, c3s, drift, strip, comm), GabNum, ra2/rb2, Nl0Num,
   ThetaPiv, HdTab, ramp_chi, CellsCertN. Only F-1, F-2 found. I looked for further sign/|.| slips like the drift one: none.
   cov.py re-read every row credited by coverage_FI: all exist, 787 numeric comparisons hold again exactly from the stored bounds; the 3 that do not are the recorded UNDECIDED strip3 rows, replaced by strip4.
   fresh.py: code, data and Lean hashes stored in the outputs equal the present files, except NumD1.lean for nd1/nd1L2 (the c <= 26 edit).
5. No forbidden token, autoImplicit off, `#guard_msgs` axioms standard, oleans newer than sources.

## Not checked
Delta_in_0..2, ramp_chi and CellsCertN by an own evaluator (program read only); unchanged clauses beyond the re-read of their rows; truth of hP1, hP2, hSigns; the ODE enclosures; the Lean proofs line by line; no Lean run by me, so the
compile claim rests on oleans and the author's log; my samples are float and prove nothing.
