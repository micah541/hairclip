# REDUX2: Cert1-3 without hand reductions

Author's report, not independently reviewed. Lean: `lean/CWFlow/Hairclip/Redux2/` (new files only). Numbers are [cert] (arb, outward) unless marked [float].

## 1. Result
Compiled: all 17 files of `Redux2/` with rc=0 (per file, not a lake build), last `NumUFin.lean` and `Main.lean` on Dec 31. `hairclip_blowup_finiteFI` depends only on
propext, Classical.choice, Quot.sound (checked by `#guard_msgs`). No sorry, native_decide, maxHeartbeats, maxRecDepth or axiom in the directory. Old build files
`SliverFalse.olean`, `SliverFixed.olean` (they refute the statement before the repair) may still lie in the build folder; no source imports them.

`Main.lean`: `hairclip_blowup_finiteFI (hC1 : Cert1I) (hC2 : Cert2I) (hC3 : Cert3I) (hP1 : P1F.P1CertF) (hP2 : P2W6.BaseCertH) (hSigns : P1F.SignsF)`.
The conclusion equals that of `hairclip_blowup_finiteFH` token for token (checked again on Dec 31, comments stripped). It is a corollary of finiteFH through
`Cert1I.toF`, `Cert2I.toFS` (uses Cert3I for `NumE0T`), `Cert3I.toLM`. No committed premise structure was changed by this unit.

Continuation in `Redux3/`: `hairclip_blowup_finiteFJ` (two premises in square form) and `hairclip_blowup_finiteFK` (moreover without `hHJW` and `hCells`), see section 8.

## 2. Changed premises (all others copied unchanged)
| old field | new field | what is now proved in Lean |
|---|---|---|
| hC1.hCN.ramp_chi | cells `t`, bounds `M i`, finite sum | majorant function from cells |
| hC2.hTh `ThetaCert` | `ThetaPiv` (pivots per cell) | the 5x5 form for all s |
| hC2.hSpec.nf12 | dropped | follows from hMod by a 2x2 test |
| hC2.hNl0 | `Nl0Num` (alpha derivative at 0, second derivative, cells for the remainder) | all-alpha statement, Minkowski step, remainder integral |
| hC3.hNET | `NumEITF` = same fields, but hd_A0, hd_B0, hd_EA1 by `HdTab`, and NAB, FN, FNW, FNWd by `AlphaNum` | majorants from cells; alpha polynomials with Minkowski |
| hC3.hE02 `NumE0T` | `E0TNum` (cf per cell, determinants for alin, sorted third partials, per-cell drift) | cf at all coefficients, the forms in h0, h1, the cubic, x-dependent products |
| hC3.hE02 `NumE0N` | `E0NNum` (Gram integrals; ra2, rb2 as quotient norms) | gabn for all y1, y2 |
| hC3.hNumU | `NumUFin`, 136 fields | unbounded domains by compact charts, sweeps as finite lists, tails, sSup, infinite sum, division by U; Gamma1, G1, kap without any premise |
| hC3.hCells `CellsCert` | `CellsCertN` | sup over the unbounded range by scaling |

New premises are sufficient conditions for the old ones; none is weaker. They can be stronger than needed, so each was certified again in the new form.

## 3. Rows
| premise | program | result |
|---|---|---|
| NumD1.NumSliver after the repair | scripts/sliver_cert.py | G0-G3 PASS for all c in [X0lo, 26], both intervals read from the Lean text; c = 44 and c up to 44 fail |
| GS2Cells, NumEIW square root and sign rows, drift, strip, FluxShellNum G rows, ShellProfNum, DProfFacts, DProfFactsC, F3 zone rows | scripts/pform.py | PASS; evaluates the Lean expression itself |
| ThetaPiv | theta/scripts/theta_cells.py (S1FINE profile) | 1098 cells PASS |
| AlphaNum | scripts/acell.py | PASS; FN needed a finer grid (N1 7.8237e-7 against 7.9e-7) |
| GabNum | scripts/gab.py | PASS; thinnest room 1.1e-5 |
| cf table (140), tame | scripts/cftab.py | PASS |
| NumUFin: G2, G3, kap2, cprime, c3, qD, int_W, sweeps and tails | scripts/ufin.py | PASS; thinnest c3_c220_253, 7.9e-8 relative |
| CellsCertN, HJWCertN | proved in Lean (Redux3/Quad) from the data of REDUX3/scripts/leafgen.py; rdx_cells.py and cells.py are only a second check | theorem |
| hd_A0, hd_B0, hd_EA1 (F-1) | REDUX3/scripts/envl26.py | 6 rows PASS |
| AlphaNum.tame on [0,60] (F-2) | REDUX3/scripts/tame60.py | PASS, 1.5444e-3 < 1 |
| NumEITS, FluxShellNumS (square form) | REDUX3/scripts/sqrows.py | 13 rows PASS, rooms 0.13 to 0.20 of l^2 |
| SW_inn, SW_E, SW_X, SW_rs in ball arithmetic | REDUX3/scripts/sweepb.py | 4 x 2817 entries PASS; smallest relative rooms 2.3e-3, 2.7e-3, 1.2e-4, 9.6e-3 |
| I_int, Feps2_0..2, q_2_2 from the Lean expression | REDUX3/scripts/nd1x.py | PASS; I_int 25360.14329790411 against 25360.143297905 |
| all remaining fields (shape unchanged or identical to the old program) | S1FINE/scripts, S1FINE/out5 | PASS (earlier) |

### Clause table
`scripts/coverage_FI.py` reads the field names of every structure in Cert1I, Cert2I, Cert3I from the Lean text and assigns each one its output rows:
`out/coverage_FI.tsv` (one line per clause: premise, structure, clause, Lean file, rows, output file) and `out/coverage_FI.json`. Result there: all clauses have a PASS row, but this table matched only field names (review F-3).
It is replaced by `REDUX3/scripts/coverage_FJ.py` -> `REDUX3/out/coverage_FJ.{json,tsv}`, which also compares each row with the exported Lean clause; result in section 7.
Rows of S1FINE that bounded something else than the Lean clause (drift, sliver) or an older shape are excluded by name in the script. The assignment is by field name;
that the formula in the program is the Lean formula rests on the parser `leanx` or on reading (section 5).
Producers by premise:

| premise | output |
|---|---|
| hA, hR, hCore, hGP | S1FINE/out5/cert1.json |
| hGC; hDP, hDPC | REDUX2/out/pform_gs2.json; pform_dprof.json |
| hCN | REDUX2/out/chart_ramp.json (cells); S1FINE/out5/chart_core.json, chart_shell.json |
| hTh; hSC | REDUX2/theta/out/theta_cells_redux2.json; REDUX2/theta/out/cert7_A.json (copy of the HULL45 output pinned in manifest v45) |
| g0norm, u3n, u3g, hMod, h2c | S1FINE/out5/f3_mod.json |
| hNl0 | S1FINE/out5/nl0_lin, nl0_gam, nl0_rem, nl0_strip3, nl0_strip4, nl0_strip5 .json |
| hHJW; hCells | none needed for finiteFK (for finiteFI/FJ: S1FINE/out/cells.json; REDUX/out/rdx_cells_run2.json) |
| hNE | S1FINE/out5/eiw.json, REDUX2/out/pform_eiw.json |
| hNET | S1FINE/out5/eit.json, eit2.json; REDUX3/out/envl26.json, tame60.json, sqrows.json; REDUX2/out/acell_{NAB,FN,FNW,FNWd}.json, cftab.json |
| hE0T | REDUX2/out/cftab.json, e02_alin.json, e02_alin2.json, e02_c3s.json, pform_drift.json; S1FINE/out5/e02_strip.json |
| hE0N | REDUX2/out/gab.json, quot_run1.json (ra2, rb2 rerun on the Lean S1); S1FINE/out5/e02_e0n.json (nh2r) |
| hGard, hE2T, hFF | S1FINE/out5/e02_gard.json, e02_e02t.json, f3_ff.json, cert1.json |
| hSP, hSW | REDUX2/out/pform_shell.json; S1FINE/out5/shell_tabs.json, shell_one.json |
| hND1, hND2 | S1FINE/out5/nd1.json, nd1L2.json; REDUX2/out/pform_zone.json, sliver_cert.json |
| hNumU | REDUX2/out/ufin_*.json; S1FINE/out5/numu_link, numu_launch, numu_outerl, numu_ints .json |

The rows alin, alin2, c3s, envl, ramp and nl0 were already computed by the S1FINE programs in exactly the new shape (compared by reading, Dec 31); they were rerun here.

### Negative controls
Every literal is multiplied by a factor below 1; the row must then not pass. The factor has to be smaller than the ratio true value / literal, otherwise PASS is correct.
The outputs `*_neg*.json` hold the controls. Summary (rows that still pass at the reduced literal are true there: the certified lower end `own_lo` of the supremum, or the recorded room, is below it):

| group | factor | result |
|---|---|---|
| ThetaPiv, CellsCertN, quot, sliver (c up to 44), cf table, tame, ST tails, cprime, kernel rows, I_int, Feps2_0..2, tame60, sweeps | own factor in the file | every row meant to fail fails |
| ramp_chi cells | separate cuts of the sups and of the sums | every row fails in one of the two runs |
| Nl0Num lin, sl, mc, gq, sm, sg | 1/10 .. 1/2000 | all undecided or failed; at 97/100 the majorants still pass (they have room) |
| alin, cdr, mstrip, c3s | 1/10, 1/20 | all undecided except C3S_210, whose true value is far below the literal |
| hd_A0, hd_B0, hd_EA1 | 1/100 | all undecided; at 1/2 only hd_EA1 |
| AlphaNum | per family | the family's sum row fails; the other addends pass, as they are unchanged |
| GabNum | literals 100 (too coarse) | the three sups pass, the 2x2 inequality fails as wanted; with 98/100 of the stored literals the lower ends already exceed them |
| dprof, drift, strip, shell, gs2, eiw, zone | 0.999 or 1e-5 | fail; wnorm passes at 0.999 and fails at 1e-5; strip RW passes: its certified enclosure shows a large true room |
| square rows | l/2 | 11 fail, the two sums of hd_EA1 pass (room 0.17) |

An undecided control shows only that the program does not claim the false statement.

## 4. Errors found in my earlier work
1. `NumD1.NumSliver` was false as committed (all c >= X0lo); my rows G0-G3 were marked PASS wrongly. Repaired in place with Micah's OK. Refutations in `records/`.
2. S1FINE/scripts/e02.py `drift` used q(x) where Lean has |q(x)|, and q < 0 near the tip. Rows CD1, CD0, CA0 in S1LINK, S1FINE and v45 bounded the wrong function
   (CD1 0.0735 instead of 0.6069). The Lean statements are true, with less room than reported: CD1 1.7e-4, CD0 4.5e-4, CA0 2.2e-4 relative.
   Manifest v45 still pins the old outputs; the pform.py rows must replace them.

## 5. What is still done by hand or outside Lean
(rewritten after the review R_REDUX2, F-4; completed after R_REDUX3, F-3)

### 5.0 The largest part left outside: hP1, hP2, hSigns
The premises `hP1 : P1F.P1CertF` (early phase), `hP2 : P2W6.BaseCertH` (late phase) and `hSigns : P1F.SignsF` (closure signs) of `finiteFK` are finite numerical statements that other programs check
(P1F, P1X; P2CERT, WITN3; closure.py). They were not touched in this work, and the lists 5b and 5c below describe the programs of hC1, hC2, hC3 only. For hP1, hP2, hSigns the same kinds of steps occur
(interval evaluation, witnesses, splitting of domains, transcription). In computed numbers they are the largest part that Lean does not check.

### 5a. Removed since the first version
- Square roots: Lean (`Redux3/Squares.lean`), premises `NumEITS`, `FluxShellNumS`.
- |x| <= (x^2/d + d)/2, sqrt(chi) = cos/sin, closed form of I_int, factor alpha^2 in Feps2: the rows were computed again from the Lean expression (pform.py evaluator), without these steps.
- `hCells`, `hHJW`: no premise any more. `Redux3/Quad/Final.lean` proves `CellsCertN Cells.A15.table` and `HJWCertN` in the kernel, from integers that `leafgen.py` found. Tangent planes, degree reduction,
  multipliers and the elimination test are Lean lemmas (`Quad/Core, Leaf, Cell`). The program cells.py / rdx_cells.py is not used by `finiteFK`.
- Sweeps SW_*: ball arithmetic instead of numpy doubles with a factor 1e-12.

### 5b. Steps inside the programs that Lean does not check
1. **Enclosure of S1 between and beyond the Lean nodes, and of F3** (data `S1FINE/data/prof_A.pkl`, `adj_A.pkl`), used by nearly all rows. Lean proves values of S1 at nodes (`S1Fine`, radius about 1e-19) and bounds
   for the tail; the program continues from there with interval Taylor steps (remainder by the usual a-priori box) and with the linear equation of F3.
   Lean lemma: "a polynomial p on [a,b] with defect <= d and initial error <= e stays within e' of the solution" (Gronwall), applied to stored polynomials. `S1Ex` has this pattern for S1 already;
   for S1 with finer polynomials and for the linear system of F3 it would be new data plus one linear Gronwall lemma.
2. **Witnesses exist only inside the programs**: cells of ramp_chi and HdTab, the `M i`, the `w_k`, the number n in AlphaNum, CfTab, CfCells, Nl0Num. The premises are `exists` statements; the sums and grid conditions
   over these witnesses are checked by the program in ball arithmetic. Lean: export them as rational lists; the sums and grid conditions then are `decide`/`norm_num`, and only the per-cell sups stay outside.
3. **Rewritten formulas** for ramp/core/shell of `ChartNum`, `Nl0Num` and the kernel rows of `NumUFin`: the program evaluates another formula, whose equality was shown by exact computer algebra
   (REDUX id_chart, id_nl0, id_kernel). Lean: the three identities (`ring`/`field_simp` after unfolding), or a reader that evaluates the Lean expression itself (EXPORT2).
4. **Derivatives** in alpha, h and x of explicit formulas (alin, cdr, mstrip, c3T, HdTab, AlphaNum, Feps2, tame) come from automatic or symbolic differentiation, and are used in mean value forms. Lean: `HasDerivAt` lemmas for these
   formulas, or a verified differentiation of an expression type.
5. **Small analytic steps**
   - e02.py `alin2`: the expression is affine in alpha, so the two end values suffice. Lean: convexity of |affine| on an interval (`abs_le_max_abs_abs` pattern, 10 lines per use).
   - e02.py `cf`: for the cubic coefficients the variation over the (h0,h1,h2) box is bounded by a gradient term times 1/400 (half width of the boxes). Lean: mean value inequality on a convex box.
   - chart.py (ramp): the weight W is largest at the left end of a cell. Lean: W is decreasing in x (one monotonicity lemma).
   - theta_cells.py: pivots are computed after a fixed congruence of the matrix. Lean: positivity is invariant under congruence; or store the pivots of the original matrix (the premise `ThetaPiv` itself speaks of the
     original pivots, the congruence is used only to enclose them).
   - unbounded coordinates were removed from the premises; programs use the compact charts of the Lean statement.
6. **Assignment of rows to clauses.** That row X is about clause Y is fixed in `coverage_FJ.py`; it is now tested against the exported clause at sample points (section 7), which is a strong test but not a proof.
   It disappears if the verdict is computed from the exported expression (EXPORT2).
7. **Transcription.** Formulas are parsed from the Lean text (`leanx`) or were typed after reading it. Removal: as in 6.

8. **Splitting of domains at breakpoints.** Taylor and quadrature remainders need a smooth integrand on each cell. The programs split at the joints of psi3, h2, zeta, chi, the bump end of f3 and the pieces of S1 (`base.grid`);
   that the list of points is complete is checked from the Lean text (`breaks.py`, full names), not proved.
9. **Collapse of a box to one end** when a derivative has a constant sign on it (`bx.bsup`, `numu.bnb`, `sliver_cert.py`): monotonicity from an enclosed derivative. Lean: `monotoneOn_of_deriv_nonneg` per use.

### 5c. What stays outside, or is trusted
10. **Interval evaluation itself**: ball arithmetic (python-flint), Taylor and mean value forms, quadrature remainders.
11. **Trusted software**: python-flint; sympy for the identities of item 3; the Lean kernel, with its built-in big-integer arithmetic (used by every `decide +kernel` leaf).

If every row is recomputed by a generic evaluator from the exported Lean expressions, items 3, 6 and 7 disappear. Items 4, 5, 8 and 9 become smaller but do not disappear: such an evaluator still needs a rule for derivatives,
splitting at breakpoints and monotone boxes; these would be checked once, in the evaluator, instead of once per row. Items 1 and 2 need the Lean work named there.

## 6. Open
- Review of `Redux3/` (Squares, Quad, Main, MainK), leafgen.py, tame60.py, envl26.py, sweepb.py, coverage_FJ.py.
- Aggregator and lake build including Redux2 and Redux3; pin stage (new outputs, replaced drift rows of S1LINK/S1FINE/v45).
- `hP1`, `hP2`, `hSigns` are those of finiteFH; they are outside this unit.
- nd1.json, nd1L2.json were computed before the edit `c <= 26` of `NumSliver`; only that field changed, and its rows come from sliver_cert.json.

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

## 8. Lean theorems of Redux3 and what they change
| theorem | file | premises |
|---|---|---|
| `hairclip_blowup_finiteFJ` | Redux3/Main.lean | finiteFI with hNET -> `NumEITS`, hSW -> `FluxShellNumS` (squares instead of square roots; each implies the old field) |
| `cellsCertN_A15 : CellsCertN Cells.A15.table` | Redux3/Quad/Final.lean | none |
| `hjwCertN : HJWN.HJWCertN` | Redux3/Quad/Final.lean | none |
| `hairclip_blowup_finiteFK` | Redux3/MainK.lean | finiteFJ without `hC2.hHJW` and `hC3.hCells` |

**Premises that disappear against finiteFI: `hHJW` (Cert2) and `hCells` (Cert3). Changed: `hNET`, `hSW` (square form). All others are copied unchanged.** Conclusion token-identical to finiteFI, finiteFJ and finiteFH (gen_main.py, gen_mainK.py).

Control of the checker (`REDUX3/scripts/NegTest.lean.txt`, compiled once): lowered goal, missing multiplier, halved root box all give `false`.

How the kernel proof works: 122 boxes ("leaves") for the 24 bounds (11 box and 11 radial bounds of the cells, 2 + 2 of HJW; the radial ones need one leaf each). `leafgen.py` (not trusted) finds rational multipliers, tangents and boxes;
`Quad/Cells0..6.lean` store them as integers at scale 2^160. The Lean function `cellB` recomputes the coefficients of the form from `EIS`, `E02S` constants with upward rounding, builds a 7x7 integer matrix and tests it by elimination;
`tree_sound`, `cell_box`, `cell_rad`, `hjw_box`, `hjw_rad` prove that `cellB = true` implies the bound. Each tree is one `by decide +kernel`; no native_decide, no `set_option`, no raised limits. The seven data files take 4 to 7 minutes each (about 37 minutes in total, one thread; about 10 s per leaf in the kernel, the rest is norm_num).
