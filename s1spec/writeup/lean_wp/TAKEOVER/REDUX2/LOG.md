# REDUX2 log (resumable)
Task: no hand reduction between a program output and a premise of `Cert1F`, `Cert2FS`, `Cert3_PointwiseTablesLM` (at `Main.DF3`, `S1Ex.S1`).
Rules as in REDUX; Lean only in `Hairclip/Redux2/`; `Redux/Export*.lean` belongs to the EXPORT2 agent. Record correction to HULL45/v45: `data_baseD` IS in git (commit da10609).

## 1. Inventory
Link classes: **=** the program evaluates exactly the Lean statement (literals, box, integrand; parametrised variables are interval variables);
**W** theorem exists (L/Redux, CertRed, ThetaL), not wired; **L** no theorem so far; **P** the program uses a reduction that disappears if the
program evaluates the Lean form directly (new program version, no Lean).  "expr." = the program evaluates an expression proved equal by exact symbolic identity (REDUX id_*.py).

| premise field | program certifies | link |
|---|---|---|
| **Cert1F** hA `ArmEndS` | numbers at x=60 | = |
| hR `ArmRampS`, hCore `ArmCoreS` | sup over x cells | = |
| hGC `GS2Cells` | A abs psi + A^2 abs h majorant, sign patterns | P |
| hGP `GS2Sups` | sup over x cells | = |
| hCN `ChartNum.ramp_chi` (exists M) | cell bounds, cell sums | W `ramp_chi_of_cells`; expr. |
| `ChartNum.ramp_jet`, `core`, `shell` | sup over boxes | =; expr. (id_chart) |
| hDP `DProfFacts`, hDPC `DProfFactsC` ramp, core | alpha majorant | P |
| `wnorm` | alpha^2 A + 2 alpha^3 abs G + alpha^4 B from three integrals | P |
| **Cert2FS** hTh `ThetaCert` (for all s, 5x5 form) | elimination pivots on x cells | L (forms) |
| hSC `SpecCert` (proj, gb, q2, qf: 13) | integrals, finite inequalities | = |
| hSpec g0norm, u3n, u3g | integrals | = |
| hSpec `nf12` (for all y1 y2) | 2x2 test on Gram entries | L |
| hMod (12), h2c | integrals | = |
| hNl0 lin0-2, sl0-2, off | alpha derivative at 0, second derivative, Minkowski | W `lin/sl/off_of_cells` |
| hNl0 gq0-2, mc0-2 | sup over boxes | =; expr. (id_nl0) |
| hNl0 sg0-2 | integral of abs, Taylor form in alpha | = (evaluation by Taylor form); expr. |
| hNl0 sm0-2 (exists K) | cell bounds, cell sums | W `remL1_of_cells`; expr. |
| hHJW `HJWCertN` | sup over boxes | = |
| **Cert3** hNE `NumEIW` (43) | sup, squares of square roots, sign patterns, PHI34 as an integral | = / P; PHI34, KW, KWIR provable |
| hNET `IR_*`, `ZA_*`, `ZB_*` | sup over boxes; square root clauses by squares | = / P |
| `B0`, `B1` clauses (x outside breakpoints) | cells ending at the breakpoints | = |
| hd_A0, hd_B0, hd_EA1 (exists f) | cell bounds; sum f^2 int W; sum f^2 int W times Phi(right end) | L (wiring of `majorant_L2`) |
| C0Hb, C0P, NP3, NH2, NP12 | integrals (C0Hb with cumulative Phi) | = ; Phi as polynomial: L |
| NAB (bound times abs alpha) | alpha Taylor coefficients, Minkowski | L |
| FN, FNW, FNWd (cubic in abs alpha) | alpha Taylor coefficients, Minkowski, joint polynomial test | L |
| hE02 `NumE02T`, `NumGard`, `comm` | sup over boxes, integrals | = |
| `cf` | 140 coefficients per cell, excess moved to lower monomials | L (region/cell version of `cf_of_partials`) |
| `alin` first clause (for all h0 h1) | 2x2 determinant of alpha derivative | L (form) + W `alin_of_deriv` |
| `alin` rest, `cdr`, `mstrip`, `c3s` | alpha derivatives, third partials | W |
| `drift` | A abs psi + A^2 abs h | W `drift_of_max` / P |
| `strip` | integrals, sup; chi' clause | W `strip_of_num` |
| ra2, rb2 | quotient norm (`rdx_quot.py`) | W |
| nh2r | integral | = |
| gabn (for all y1 y2) | 2x2 test | L |
| hFF agC, agS | sup over cells | = |
| hFF rest | integrals | = |
| hSP dDint, Pint, P2sq | alpha polynomial from integrals | P |
| hSW tables | sup over boxes | = |
| hSW G00, G10, G20, G21, X0lin | corners in J, J', mt (affine) | P |
| hND1, hND2 tables | sup over [0,1]; smooth majorant of abs, sqrt(chi) = cos | = / P |
| hND1 NumSliver (for all c >= X0lo) | only x = sigma + c <= 16.25; zeta = 1 holds only for 16.25..57 | **FALSE AS STATED**, see section 2 |
| hND1 NumForc, NumUprof | integral over alpha cells, numbers | = |
| hNumU `NumUHair QHair` literal fields | identity of literals | L (norm_num) |
| SW_*, ST_* (sweeps, tails over unbounded Y) | cells in (t, Y); W <= e^{1.2}(y/Y)^4 or compact chart | L |
| QLinkLR PwLe on WtDom, InnerDom, OuterDom (unbounded) | compact charts u = e^{-4w}, v; kernels in P,Q,R | L (charts); expr. (id_kernel) |
| Gamma1_Theta, G1, kap | closed form / branch and bound (`rdx_numu.py`) | as above |
| Fa, Fb, CA_D | sup on an interval | = |
| cprime (Ioc 0 0.1, division by U) | polynomial in 1/(1+U^2) | L |
| launch c2, c3 (sSup) | branch and bound; sum of five sups | L |
| qD (infinite sum), int_W_em2s | 80 terms + geometric tail; [-12,12] + exponentials | W |
| Delta_in | integral | = |
| hCells `CellsCert` | `CellsCertN` (`rdx_cells.py`) | W `cellsCert_of_N` |

Other items of the reviews: TRUST_LEDGER R1 (cone lemma), R2 (tails): closed by S1Fine/S1Ex; R6-R9 by ThetaL/CertRed/F3Ex; R_LEAN23 F-2..F-6 = rows cf/alin/cdr/mstrip/c3s/ra2/rb2/lin/sl/off, hCells, exists-rows, strip, nf12/gabn.

## 2. Progress

### BLOCKING: `NumD1.NumSliver` (field `hND1.sliver` of Cert3) is false [Lean]
It asks the bounds for every `c >= X0lo`. At c = 60, sigma = 14: zeta(74) = 0, its Lean inverse is 0, G0 reads 1 <= 1.95e-14.
`Redux2/SliverFalse.lean` `not_numSliver`; `Redux2/SliverFixed.lean` `not_numD1` (rc=0, standard axioms). So Cert3 is unsatisfiable and every main
theorem with `hND1` (up to `hairclip_blowup_finiteFH`) is vacuous as committed. File in git since 504ac27.
Missed by: my rows `NumSliver.G0..G3` in S1LINK/S1FINE/v45 (nd1.py `sliver` checks only x <= 16.25 and took "zeta = 1 beyond"), marked PASS wrongly.
Repair: add `c <= 26 ->` to the four clauses (`NumSliver26`). `sliver_link26` proves the same conclusion as `NumD1.sliver_link`, the only consumer
(it already has c <= 26). No number changes. Needs an edit of the committed SAD1/NumD1.lean (and its generator) + 4 tokens in NumD1Link.lean + rebuild
of everything downstream. NOT done: committed file. `New -> Cert3` cannot be proved from true premises before that.

### Units (Lean per file, rc=0 unless said)
- CfTable, CfCells (`cf_of_tab`), Forms (`theta_of_piv`, `nf12_of_mod`, `gabn_of_num`, `alinQ_of_det`), Cells, E0T (`numE0T_of`, `numE0N_of`).
- AlphaFields: NOT compiled; placeholders FN1' FN2' FN3'. [cert] tables: FNW, FNWd pass; NAB N1 0.26567, N2 3.6754, N3 0.0009 (literals now 0.2675 4 1, not rerun).
- FN open: N1 8.148e-7 > FN0 7.9325e-7 on 14916 cells (point values 7.79e-7 [float]); needs a finer grid. N2 4.165e-6, N3 11.5535.
- No negative tests run yet (gab.py, acell.py). alinQ_of_det rows and c3T rows (sorted partials) have no program output in the new shape yet.
- Not started: V3 hd_*, V5 nl0, V6 charts, V7 NumUHair, V8, class P programs, V10 assembly and finiteFI.
- Not re-examined for the same defect (Lean domain wider than the program's): SW_*/ST_*, QLinkLR PwLe domains, cprime, launch c2/c3.

### After the sliver repair (Dec 28, evening)
- The coordinator applied the repair in place (`c <= 26`; old copies in T/SLIVERFIX/pre). The refutation files are in `records/` (they refute the OLD statement).
- `sliver_cert.py` [cert]: G0-G3 for all c in [X0lo, 26], both intervals read from the Lean text; controls c = 44 and "c up to 44" fail.
- `acell.py` [cert]: FN N = 7.8237e-7, 2.5491e-6, 11.5536 (Lean 7.9e-7, 4.3e-6, 11.9; 21114 cells); NAB, FNW, FNWd pass.
- Lean written: SlowSm, SlowReg, Nl0Tab (`numNl0_of`), HdCells (`HdTab.env`), KerSys, KerChart, KerMisc, KerGam (Gamma1, G1, kap proved), NumUFin (133 premises,
  `numU_of`), EITab (`numEIT_of`), Main (`Cert1I`, `Cert2I`, `Cert3I`, `hairclip_blowup_finiteFI`). Generators: gen_numufin.py, gen_final.py.
- `pform.py` [cert]: class P rows, the Lean expression evaluated directly (abs, sqrt, inverse kept; alpha, J, J', mt as interval variables).
  FOUND: S1FINE/e02.py `drift` used q(x) where Lean has |q(x)|; q < 0 near the tip, so its rows CD1, CD0, CA0 bounded the wrong function (CD1 0.0735 instead of 0.6069).
  The true bounds hold, with less room than reported: CD1 1.7e-4, CD0 4.5e-4, CA0 2.2e-4 relative [cert, pform.py].
- `theta/scripts/theta_cells.py` [cert]: ThetaL table on the S1FINE profile (the THETA stage used the older INDEP_CHECK profile): 1098 cells ok; omega 0.06 fails.
- `ufin.py`, `cftab.py`: rows for the new shapes (run_new.sh).
- Second round (22:00): ufin.py c3/qD/int_W/sweeps and pform.py zone fixed (point of the maximum of Wz used for w_k; Real.sqrt clipped at 0) and PASS; controls in out/*_neg*.log
  (run_neg2.sh). Conclusion of finiteFI = finiteFH token for token (123 tokens). Lean queue (12 files) waits for the HK25 lock. REPORT.md rewritten.

### Dec 31
- Lean queue finished: KerMisc, SlowReg, AlphaFields, Nl0Tab rc=0 (Dec 29, 00:08-00:12); `NumUFin.lean` rc=0 (14:03, 225 s; per-field lemmas `hq_*` instead of one tuple: the tuple timed out);
  `Main.lean` rc=0 (14:10, 410 s), axioms of `hairclip_blowup_finiteFI`: propext, Classical.choice, Quot.sound. All 17 files rc=0, every source older than its olean. Conclusion = finiteFH token for token (rechecked).
- New scripts: neg_s1f.py (S1FINE programs alin, alin2, c3s, envl, ramp, nl0 unchanged, or with every literal times a factor), neg_ramp.py, quot_s1f.py (ra2, rb2 on the Lean S1),
  run_neg3/4/5.sh (resumable queues, logs out/n3_*, out/n5_*), coverage_FI.py (clause table, out/coverage_FI.tsv).
- REPORT.md rewritten: clause table, section 5 = complete list of what Lean does not check.
- 18:10: rounds 3-5 finished, all rc 0. Reruns (alin, alin2, c3s, envl, ramp, lin, sl, gam, rem, strip3-5) agree with S1FINE/out5. strip3 rows sm*.M1 UNDECIDED, decided by strip4 (as in S1FINE); alin W1B, BB by alin2.
  ra2, rb2 on the Lean S1: 26.7187 <= 26.9025, 1.5698 <= 5.4997 [cert]. coverage_FI.py: 543 clauses, all with PASS rows.
  Controls that still PASS (true value below the reduced literal) get smaller factors in run_neg6.sh (out/n3_*, out/n6_*): running.
- 18:10 SOURCES_SHA256.txt written: the 17 files of Redux2 are frozen for review. New task (coordinator): items 2, 4, 3, 5 of REPORT section 5 in new files (L/Redux3).
- Inspection for item 3: the majorant (x^2/d+d)/2 is used for ONE row only (`supq`: NumRamp2.q_2_2, a sup, not an integral); sqrt(chi)=cos,sin only in Yz, Yz2, already rerun literally. So item 3 = one rerun of q_2_2.
  Item 4: three rows Feps2_0,1,2 (also use a hand-written formula for the profile term) and I_int: rerun from the Lean definitions with alpha as an interval.
- 19:35 **REDUX3 item 2 done (Lean)**: L/Redux3/Squares.lean (generated by REDUX3/scripts/gen_squares.py) rc=0. `NumEITS` = `NumEITF` with 11 clauses changed (IR/ZA/ZB_EA0, IR_EA1, *_DQ0, *_DQ1, hd_EA1), `FluxShellNumS` = `FluxShellNum` with t_EA1 changed: `a^2+b^2 <= l^2` instead of `sqrt(a^2+b^2) <= l` (equivalent for l >= 0, proved). REDUX3/scripts/sqrows.py = rows in this form.
- Control round 6 finished: every family that still passed (c3s, alin/mstrip, lin, off, sg, gq, mc) now fails with a small enough literal. dprof control had a wrong output path, being rerun (run_q2.sh).
- 19:40 REDUX3: I_int rerun by quadrature (no closed form) PASS, control 0.9999 FAIL. L/Redux3/Main.lean (gen_main.py) = `hairclip_blowup_finiteFJ`, Cert3J (hNET, hSW squared), compiling.
- **Item 5 design and size estimate (before any Lean).** Per leaf box Lean must check (a) coefficients of a quadratic upper form of totS_H + totS_L in the ten norms, (b) tangent parameters, multipliers, LDL with stored rationals.
  (b) is small (150-250 lines, `decide +kernel`, pattern of theta_of_piv). (a) is the work: totS_H is built from about 1000 operations and 300 constants; plan: predicate `UB f q` (f <= q on the box, q a rational polynomial of degree <= 2)
  with about 12 rules, a tactic that builds q from the Lean definition once, then evaluation per leaf; sups at the upper corner (27 numbers per leaf, with sqrt) as evaluated premise.
  Estimate: 900-1500 lines by hand + generated tables, 8-15 h of agent time; risk: speed of the tactic on the large definitions, kernel time for about 200 leaves.
  Gate running: REDUX3/scripts/box5.py = exact test with stored rationals on ALL leaves (not one).
- 19:56 finiteFJ rc=0 (L/Redux3/Main.lean), axioms guard ok, conclusion token-identical. sqrows: 13 rows PASS, control at l/2: 11 FAIL, hd sums still PASS at 0.98 (room 0.17, true). dprof control: all families FAIL at 1e-5 [controls complete: every family in coverage_FI now has a failing control].
- feps: first version (alpha interval directly) did not finish (cancellation, factor 5000); now mean value form in alpha with automatic differentiation: Feps2_0 PASS.
- **Item 5 gate PASS** (REDUX3/out/box5.json): all 109 leaves of the 10 march cells, anchor, HJWU, HJWT (box, rad) pass the exact rational LDL test with stored rationals (12-digit coefficients); smallest room 1e-6 (units of rate).
  Improved plan: reflection with an expression type `E` whose constants carry (real, rational, proof); sups, sqrt, max evaluated by the checker too, so hCells and hHJW would need NO premise at all (kernel `decide`). Starting with the risky part (speed of the kernel on one leaf).
- 20:10 review fixes (T/R_REDUX2/REVIEW.md). **F-1 done**: REDUX3/scripts/envl26.py (box 1/2 on every closed cell reaching 26): the 6 rows PASS with unchanged literals; control at 1/2: EA1 undecided as it must be.
  REDUX3/scripts/breaks.py: jump audit of all piecewise boxes and definitions in the premises of hC1-hC3: 13 rows PASS. Jumps exist only in BoxF (26), etaE2 (8, 16.25), wBz/wB1z (t = 4/5) and 4th derivatives of the septic steps
  (Lean value 0 there); each is covered from both sides and at the point. The old rule was wrong on exactly one cell.
- Items 3, 4: I_int by quadrature PASS; Feps2_0,1,2 from the definitions with alpha as interval PASS; q_2_2 without the majorant PASS. Controls at 0.9999 pass for Feps2 (true room about 1e-4), rerun with a smaller factor below.
- Item 5, second gate box5g.py (graded product rule exactly as the Lean checker will apply it): all cells PASS, exact_fail 0, smallest room 1e-6, 98 s.
- 20:50 **F-2 done**: REDUX3/scripts/tame60.py: |k||u0| <= 1.5444e-3 < 1 on [0,60], |beta| <= 1e-3; control at 0.0015 FAIL.
- **F-4, sweeps done**: REDUX3/scripts/sweepb.py = all 4 x 2817 entries in ball arithmetic (no numpy, no factor 1e-12); results in REDUX3/out/sweepb_{inn,E,X,rs}.json, controls at 0.98.
  Found on the way: numu.bnb repeats a collapsed box for ever when a box end is not dyadic (it then reports UNDECIDED, never a wrong PASS); sweepb.py rounds the ends outward to dyadic numbers.
- 20:2x **F-5**: all 17 Redux2 files (sources unchanged) and the 2 Redux3 files are being recompiled in import order, logs with source sha256 in REDUX2/logs, REDUX3/logs; old failed logs moved to REDUX2/logs/old; oleans of SliverFalse/SliverFixed (no longer a source file) deleted.
- **F-3, tools**: REDUX3/scripts/samp.py evaluates both sides of every exported clause of Cert1I-3I at points of the Lean domain (reader EXPORT2, copies in scripts/x2) -> out/samp.jsonl (points only, no proof).
  coverage_FJ.py will compare, clause by clause and literal by literal, this ratio with the certified supremum / literal of the producing row; another expression, domain or literal shows up as another ratio. rec.py records the cells and boxes covered by a program.

## Dec 31, 21:25 (after the review R_REDUX2)
- Controls finished: NEG rows of feps0/1/2 FAIL as wanted, q22 UNDECIDED (not PASS); sweeps, I_int, square rows, tame60, sliver: controls fail as wanted.
- F-6 reruns (`*_x3`): quot, rdx_cells, cert7, theta_cells, sliver all rc=0 and the same verdicts.
- F-5: the 17 files of Redux2 and Redux3/{Squares,Main} compiled once more in import order, 0 errors, logs with sha256 in REDUX2/logs, REDUX3/logs.
- F-3: samp.py got a mode for integrals (Gauss rule, NOT certified, only for the comparison); coverage_FJ.py merges samp_int.jsonl and compares also by ratio. 5 clauses were 'ABOVE' by 1e-9..6e-5 relative; cause = quadrature across joints; rerun with panels ending at the joints running (samp_fine.jsonl).
- **Item 5 (boxes) in Lean**: L/Redux3/Quad/{Core,Eval,Leaf,Cell}.lean compile, 0 errors, no sorry: integer upper forms at scale 2^160 (Ub classes), tangents, 7x7 integer matrix, elimination test, trees of boxes, and `cell_box, cell_rad, hjw_box, hjw_rad`.
  leafgen.py (55 s) gives 122 leaves for the 22 + 4 bounds (the radial faces need one leaf each: 1/2 Q^2 = 1/4 Q^2 + 1/4 rad2); gen_leaves.py writes Cells0..6.lean and Final.lean. Kernel time about 15 s per leaf. Cells6 (HJWCertN) is compiling.

## Jan 1, 00:41 (after the limit): state of Redux3
- rc=0, 0 errors, olean newer than source: Squares 88b51773, Main 7f04813f, Quad/Core 2c167e7b, Eval 000025c7, Leaf eb6b03bc, Cell 8bee9ce2, Cells6 658be67c (`hjw*`, kernel), Cells5 8629bc66 (`cell_anchor`, kernel).
- rc=1, no olean: Cells0-4 (100 error messages each, see below); Final (needs them); MainK not compiled yet. The wrapper lc3.sh printed rc=0 for them (the rc of a pipe): only the `errors=` count and the last line of the log count.
- samp_fine, samp_fine2, samp_np, samp_off all finished.
- 00:51 Cells0 failed again: muQ, epsIQ live in `Cells`, not in `Cells.AEq`; only the norm_num arguments were wrong, the kernel checks were not reached by the message list (100 errors at most). Fixed in gen_leaves.py; norm_num parts are tested alone first.
- F-3 finished: coverage_FJ.py: 555 clauses, every one with a PASS row, no 'above' (the earlier ones were quadrature across joints; panels now end at the joints). The first version of the comparison accepted equal ratios with any literal:
  the swap control showed it (357 of 433 swapped rows not noticed). Now the literal must be a right side of the clause or be named in it: 459 of 463 swaps noticed; halved bounds: 456 of 464 noticed.
- 01:00 Cells0 rc=0, 0 errors. premdiff.py: FK against FI: hHJW, hCells gone; hNET, hSW square form; conclusion token-identical (123 tokens) FH = FI = FJ = FK.
- 01:22 Quad/Cells0..6 and Quad/Final all rc=0, 0 errors: `cellsCertN_A15`, `hjwCertN` are theorems, axioms propext, Classical.choice, Quot.sound (#guard_msgs). MainK (finiteFK) compiling. REPORT.md: sections 3, 5, 6 rewritten, 7 and 8 new.
- 01:27 **MainK rc=0: `hairclip_blowup_finiteFK`**, axioms guard ok. 01:28 control of the Lean checker (scripts/NegTest.lean.txt): lowered goal, missing multiplier, root box halved: all three `= false` by `decide +kernel`. File and olean removed again; log kept.
- Logs of all Redux3 files with source sha256 in REDUX3/logs; REDUX2/SHA256_FI.txt written. Nothing of mine is running, lock free.

* Jan 1 2027, record fixes after R_REDUX3: F-1 breaks.py with full names (clos.py) and max/min, 15 rows PASS; F-2, F-3 REPORT 7a and 5; F-4 REDUX3/scripts/cert7.py, cert7_x4.json; F-5 INDEX_status.json; REDUX3/COMMIT_FILES.txt. No Lean file changed.
