
## 7. Changes after the review, and the comparison of rows with clauses
### 7a. Review items
- **F-1** `REDUX3/scripts/envl26.py`: box 1/2 on every closed cell that reaches x = 26; the six rows of hd_A0, hd_B0, hd_EA1 pass with unchanged literals. `breaks.py`: 15 rows; the closure of the premises by full names (1437 definitions), search for if, max, min, sup, and one row per piecewise box used in hC1-hC3;
  each closed cell covers both one-sided values and the value at the point. The cell at 26 was the only wrong one.
- **F-2** `tame60.py`: |k||u0| <= 1.5444e-3 < 1 on [0, 60], all |alpha| <= 1e-3; control 0.0015 fails.
- **F-3** 7b. **F-4** section 5. **F-5** placeholders filled; the 17 files of Redux2 and Redux3/{Squares, Main} compiled again in import order, logs with source sha256 in `REDUX2/logs`, `REDUX3/logs`.
- **F-6** `REDUX3/out/hash_records.json`: hashes of output, program, library, data and Lean files for the five outputs. All five were run again (`*_x3.json`): equal up to times. cert7_A.json records the sha of `HULL45/theta7/scripts/cert7.py`;
  it differs from THETA7/scripts/cert7.py only in the line that sets the library directory (INDEP_CHECK -> S1FINE, that is the profile of the Lean S1). The copy is the right one.
  Record repaired after R_REDUX3, F-4: `REDUX3/scripts/cert7.py` (copy, same computation) -> `REDUX3/out/cert7_x4.json`, rows and integrals equal to x3, with the hashes of all S1FINE modules and of the two data files.
  The HULL45 program and its outputs stay as they are, because manifest v45 pins them.
- Rows that are superseded or are negative controls inside mixed outputs are listed in `REDUX2/out/INDEX_status.json` and `REDUX3/out/INDEX_status.json`.

### 7b. coverage_FJ
555 clauses of Cert1I, Cert2I, Cert3I and of the changed premises of Cert3J; every one has a PASS row. For the comparison the exported Lean clause is evaluated at points of its own domain (`samp.py`, reader of EXPORT2; integrals by a Gauss rule, NOT
certified), and the largest ratio left/right is compared with certified supremum/literal of the row. A literal that is not a right side of the clause must at least be named in the clause.
Result: 469 agree, 6 agree in part, 12 square-form clauses (their rows read the Lean text of Squares.lean directly), 68 without a comparison of values, 0 contradictions.
Strength of this test: with rows exchanged between neighbouring clauses 459 of 463 exchanges are noticed; with every certified bound halved 456 of 464 are noticed. The rows that were not noticed are those with equal numbers in both clauses (swap), and rows whose sampled ratio is below one half (scale).
No row contradicts its clause. Clauses without a comparison of values ("notes"), by reason:
- **no single value**: hTh (pivots), hSC (gb, qf, q2, proj: yes/no tests), hHJW and hCells (now Lean theorems), sliver G0-G3, alinQ, strip, CfTab, the sweeps SW_*.
- **existential clauses; the evaluator has no witness**: ramp_chi, hNl0 core/sl/rm/sg2, hd_A0, hd_B0, hd_EA1, alpha, c3s, the 18 c3_*, qD, int_W_em2s, ra2/rb2 (quotient form), C0Hb.
  For these the link row - clause rests on reading (done twice: by the author and by R_REDUX2, item 3).
- **sample clearly below the row** (mstrip, t_A0, t_B0): the program bounds a majorant (sum of absolute values) there; this is allowed and the literal still covers it.
- **shell A0..A4, B22..B44, EQ4**: at a point the Lean expression is a difference of almost equal numbers (values 1e-44..1e-35); with the stored accuracy of S1 the evaluator gets only 0 as lower bound, so nothing is compared. The rows use the formula after
  exact cancellation (section 5b, item 3). Y - sigma and the other shell clauses agree.

Earlier "above" messages (c1, e1, kapR, comm; 1e-9 .. 6e-5 relative) came from quadrature across joints of S1 and vanish with panels that end at the joints.

