# WITN3: C6 and C7 of the late phase on cells (Dec 26, 2026)

Lean: `lean/CWFlow/Hairclip/P2W3/` (Start, Cyl, Ray, Tip, CertD, Main). Compiled per file with lq_hc.sh (rc=0); source sha256 at start and end in each `snap/*.compile.log`, list in `snap/SHA256SUMS`. No lake build, no commit, not reviewed.
P2W2, P2CERT, S1FINE, WITN2 not edited.

- `P2W3.baseCertM_of_D : BaseCertD → P2W2.BaseCertM`; `hairclip_blowup_finiteD` (Main.lean): only `hP2` changed (scripts/compare3.py: conclusion identical, same length).
- `CertForD` has the 16 clauses of `CertForM`; only `start` and `fin` are new. Axioms: propext, Classical.choice, Quot.sound.

## Clause table (clauses not listed: as in WITN2/DESIGN.md)

[cell] = bound of an explicit function on a cell; [num] = comparison of printed numbers.

| clause | kind | program, output |
|---|---|---|
| `time.dI` | cell | P2CERT c1.py `damp_in` |
| `time.dO` on [16, 1.9 l] | cell | **scripts/dO.py** `out/dO_run1.json` (corrects WITN2/DESIGN.md:89: c1.py leaves [16, 16.5245]) |
| `start : StartCert` : lam0, l1, len, x0, xn, mono | num | scripts/c7b.py `out/c7b_run1.json`, chk_c7.py `out/chk_c7.json` |
| `start` : d0, d4, w0, w4 | cell | c7b.py |
| `start` : c0, t0, c4, t4 | num (sums) | chk_c7.py |
| `fin : CylD.U` (table t, v of U, windows) | num, weight at knots | scripts/utab.py, c6cylb.py `out/c6cylb_run1.json` |
| `CylD.hK, hC, hF` (`CylCell`) | base jets on one interval [cell]; rest num | c6cylb.py |
| `CylD.nK, nK4, nC, nFar, inX, top, yK, yC, yF`; `XmF ≤ cF.b` | num | c6cylb.py |
| `RayD`: dir, psi, y0, yL, y1, xr, lo, hi, hdx, hK, hu, val | cell | scripts/c6rayb.py `out/c6rayb_run1.json` |
| `RayD`: ord, hmc, tipL, hdgm, Y0, Ym, hd, h2, h2f, h3 | num | c6rayb.py; tipL also c6tipb.py (its own last delta) |
| `TipD.cell` (`TipCell`: del .. jet) | cell | scripts/c6tipb.py `out/c6tipb_run1.json` |
| `TipD.dq, w0, lamv` | cell x box (range of explicit functions) | c6tipb.py (`lamv`: one step by hand, below) |
| `TipD.frame` | integrals per cell (Taylor), sups per cell; sums num | c6tipb.py |
| `TipD`: Rq, det, alp, chi, kn, smono, lam; `lmaxF*(q0 1+R)` | num | c6tipb.py |
| `X1 ≤ (1-nW) l` | num | 707.15 against 3.6997e5 (c6ray.json, c6cyl.json `l`) |

`lamv`: the program encloses the jets through the exact foot point (x~, u~) of the base in the frame q and transfers to the printed X, V with |X - x~| <= eps q1/mc and |V - u~| <= eps' + ms |X - x~|/q1.
The clause itself is a range over a box; this transfer is an argument inside the program, not a Lean lemma.

## Input data
All C6 programs read S1FINE/data/prof_A.pkl, adj_A.pkl (built from `S1_fine`) through scripts/c6base.py; hashes `out/s1_inputs.sha256`. adj_A.pkl changed during the work (6fbaeaac.. -> 83095d34..); everything was rerun on the new file.
Against P2CERT: c6ray, c6cyl identical; c6tip all flags and printed totals the same, only table coefficients differ (largest relative 8.7e-5) (scripts/cmp_c6.py).

## Results
- C7: rooms c0 1.199, t0 1.0088, c4 1.113, t4 1.025, lam 1.00002, l1 1.0015. Negative test fails.
- Cylinders: true; thinnest top 1.0012, y 1.0012-1.0016. Rooms printed as "1" are numbers rounded outward and compared with themselves. Negative test fails.
- Ray: true, 666 cells; thinnest yL 1.00028, y1 1.0046, y0 1.0062, h3 (j=3) 2.43. Negative test fails.
- Tip: true, 1005 cells; eta 2.19, start 7.17 / 13.5 / 36.7, lam 166, lmax 1.040, alp 1.328, du 2.30, tipL 3.66. Negative tests (--dal 3e-9: start_2; --dx 1e-7: start, lam) fail.
- dO: largest value -1.0075 (bound 0), 179 slabs. Reviewer's dO16.py: -3.03 on element 26 (other normalisation, not divided by sg). Negative test fails.
- Double runs byte-identical for c7b, c6cylb, c6rayb, c6tipb, dO.

## Zone boundaries that are not program knots (by reading c1, c3, c4l/c4n2, wt2)
Only `dO` at 16 had a gap. 1.02 l: core sums use the whole cell containing 1.02 l, zone cells start at (1.02 - 1e-13) l; 1.9 l: last cell passes it; 40 (K table) is a knot; c3 takes the reflected part from the element containing 0.1 l.
C6: xChi1, 10.25, 60, X0, XL, X1 and the windows 14, 60, 700, yWin are explicit clauses.

## Failures on the way (all in the programs or proofs of this directory, none of a certificate)
- first c6rayb.py used a global joint allowance (4th derivative at x = 16) and failed h3 (j = 3); made local per cell.

# Round 2 (after R_WITN3): tables checked as read; P2W4

The table programs above (c7b, chk_c7, c6cylb, c6rayb, c6tipb) are superseded; their outputs are kept. Corrections to the text above: "rooms printed as 1 are numbers compared with themselves" was the reason why the two
printing defects F-1, F-2 were not seen (M-3); the room of `tipL` is 3.57, not 3.66 (M-4).

## Programs (scripts/, run with py.sh)
`tab.py`: `make TABLE` writes the numbers, `check TABLE RESULT` reads the file (exact rationals) and evaluates every clause on what was read; only RESULT has a verdict, with the sha256 of the table.
| program (derived by) | table | verdict | Lean structure |
|---|---|---|---|
| utab2.py | out/c6U_table.json | (checked by c6cyl2) | `UCert` |
| c6tip3.py (gentip.py, gentip3.py) | out/c6tipE_table.json | out/c6tipE_check.json | `P2W4.TipE` |
| c6ray2.py (genray.py) | out/c6ray_table.json | out/c6ray_check.json | `P2W3.RayD` |
| c6cyl2.py (genray.py) | out/c6cyl_table.json | out/c6cyl_check.json | `UCert`, `P2W3.CylD` |
| c7c.py (genc7.py) | out/c7_table.json | out/c7_check.json | `P2W3.StartCert` |
| dO.py | none (verdict only) | out/dO_run1.json | `P2W4.TimeE.dOs` |
Order: utab2 make, c6tip3, c6ray2, c6cyl2 (the later ones read the earlier tables); c7c alone. (c6tip2.py = the same for `P2W3.TipD`; replaced by c6tip3.)
- F-1: cell ends at joints, xChi0, f3 break are dyadic (2^-80) inside the balls, printed exactly and used; `xChi1` symbolic. C7 had the same defect (cell ends not printed at all): ends now dyadic 2^-100, last end `19/10*l`.
- F-2: every number is rounded once. M-1: `tipL` uses q0, r(60), delta of the tip table. M-2: pads JT = 1e-28 (angle, position), PJ = 1e-14 (jets at the exact foot point); crossing of joints stated in the headers, jumps checked.
- Negative tests on the files: scripts/mut.py, neg.sh, negE.sh, results out/neg.log, out/negE.log. One digit altered per kind of number. Accepted alterations: xl, xh, X0, XL, X1, cylinder ends a and G, and the coefficients of
  order >= 5 (c2: 7) of printed polynomials, and the derivative bound of u in U (exactly 1, printed 1.00001); there the altered table still satisfies all clauses (free choices, resp. change far below the printed error), it is not an undetected error. All others are rejected.

## The other late-phase tables (F-1/F-2 type defects), by reading
None. c1 (norms, zone, l), c1k (Kmax, Kfar): rounded outward once, later programs read the strings. c1 LIM and c3 NEED flags are tested before rounding, but the arithmetic uses the printed values. c1j: tested on read-back strings.
c4n2: exact fractions as used. rows.py: rounds outward again, but `Row.OK` is evaluated on the rounded rows by the Lean kernel, and the clauses are monotone in the raised fields. c0, c5, wt2, the, dO: verdicts only, no Lean data.
Not stored anywhere: the grids `G` of `time` (existence only, inside c1/c3/c4n2); they never had a file, so this check cannot be made for them.

## Lean L/P2W4 (P2W3 unchanged)
Tay (series: `TaySup.bound`, `TayInt.bound`, `tan_diff`), Foot (`duF_near`, `TipCell.exact`, `UJ_near`, `lamI_le`), TipE (`TipE.toD`), TimeE (`TimeE.toM`), CertE (`baseCertD_of_E`), Main (`hairclip_blowup_finiteE`).
TimeE, CertE, Main are generated by scripts/gen_E.py from the frozen texts.
| new clause | program |
|---|---|
| `TipCellE.res, res0` (series of the residuals on the cell) | c6tip3 `res` |
| `RowE.tan, s12, d0, d1, e, w0` | c6tip3 `tan, s12, e0, e1, dq, ew, w0` |
| `LamE.sx, dd, P0-P3, foot, W, M` | c6tip3 `sx, dd, P0, P, tb/W0/G, W, lamv` |
| `TipE.frame` with `TayInt` | c6tip3 `int, mh, mF, contr, start` |
| `TipE.mid` | c6tip3 `m` |
| `TimeE.dOs` | dO.py |
## Still by hand
1. The derivatives of the graph function of the base (series of the foot equations) are the formulas `UJ` (chain rule; for arcs of the flow it is `P2T.uJ_deriv`): used in `LamE.foot`.
2. The position of the base = integral of e^{i theta} (series with a Cauchy remainder, summed over sub-nodes): inside the enclosures of `footF`, `footV`, `dist`, ray and cylinder ends.
3. Power-series and automatic-differentiation arithmetic of the programs (that p, rho, B, G are the coefficients and derivatives of the functions in the clauses); crossing of base joints (`jt`).
4. `time` clauses: as in WITN2/DESIGN.md.
Second run (make and check) of c6tip3, c6ray2, c6cyl2, c7c byte-identical; hashes in out/SHA256SUMS_round2.

P2W4 compiled per file (lq_hc.sh, rc=0, no sorry): Tay, Foot, TipE, TimeE, CertE, Main; copies and logs with source hashes in snap4/. scripts/compareE.py: only `hP2` changed, conclusion identical; CertForE has the 16 clauses of CertForD, `time` and `fin` changed.
Not reviewed, no lake build, no commit.

# Round 3 (Dec 27)

## Item 0: joints (scripts/joints.py, joints7.py; out/joints.json, joints7.json, run twice, identical)
theta~ .. kappa~'''' are continuous (`SlabData.fixed`, JetR 5 / JetR 4), so the true jumps are 0. What the pads cover is that a program evaluates the polynomial of the neighbouring element up to 1.62e-4 past a joint
(NOT "less than 1e-6" as the header of c6tip3.py says) and that polynomial coefficients are balls. The 1e-24 of `jumps` is the test threshold for kappa~''' at the joint; certified there 8.9e-29; no pad of the tip acts on kappa~'''.
| quantity | certified max | pad | place |
|---|---|---|---|
| position/L (footF, footV) | 1.18e-36 | 1e-28 | c6tip3 res, dist |
| angle, tan | 7.30e-33, 7.37e-33 | 1e-28 | c6tip3 dsup, ta |
| frame derivatives | 2.34e-31 (thinnest, x428) | 1e-28 | c6tip3 e0, e1 |
| t, K0, K1, U at the exact foot | 2.4e-32, 2.3e-28, 7.1e-24, 1.2e-36 | 1e-14 | c6tip3 tb, BX, W0 |
| ray angle, position | 4.63e-33, 4.63e-39 | 1e-28 | c6ray2 psi, ends, v_ |
| ray kappa, kappa', kappa'' | 2.1e-36, 3.3e-36, 4.1e-31 | JP >= 8.97e-18 | c6ray2 W |
| C7 theta, kappa''' | 1.5e-31, 5.6e-29 | 1e-20, 1e-16 | c7c S0, S4 |
No pad changed.

## Items 1-3 and the premise `BaseCertG` (Lean P2W5, programs c6tip4, c6ray3, c6cyl3, posch)
- `P2W5/Pos.lean`: `exp_taylor` (Taylor polynomial of exp(i q(t)), q of degree 11, coefficients by recursion `expC`, Cauchy remainder 2 M / Rr^n); `PosD` (chain of cells: angle polynomial `θP`, printed positions `G`, error numbers);
  `PosD.pos`: |gt - gP| <= eg on every cell; `cB`: the arc whose angle is exactly `θP k` (no joints), `PosD.cpos`: the same bound for it.
- Item 3 (joints): clause `PosD.jc`: on the WHOLE cell J k (it reaches 5e-4 past the printed ends) |ft j - θP k j| <= eps k j. This is the only place where a joint of the base is crossed. JT, PJ, JP and the `jt` terms are not used any more.
- `P2W5/Fam.lean`: `footFam`: the exact foot points of an arc over a cell form a differentiable family (existence by the intermediate value theorem, derivative by the mean value theorem); `uJ_within`: the derivatives of u are the formulas uJ
  (`P2T.uJ_deriv` cannot be used directly: `Arc` wants all derivatives of the angle; the base has them only piecewise. Same computation, on the closed cell, for cB).
- `P2W5/TipG.lean` (`TipG.toD`), `EndG.lean` (`RayG.toD`, `CylG.toD`), `CertG.lean` (`baseCertD_of_G`), `Main.lean` (`hairclip_blowup_finiteG`).
  The clause `LamG.foot` contains no formula for w'' or w''': it speaks of any solution (x, u) of the foot equations of the arc `θP c` and any family of derivatives of w = u - α ψ₃ - α² h₂.
- Generators: gen_tipG.py, gen_endG.py, gen_G.py (Lean), gen_endprog.py (c6ray3, c6cyl3). c6tip4.py was made from c6tip3.py by a list of replacements and is edited as a file.
- Economisation: the angle of the base has degree 12 on an element, θP degree 11 (T12 subtracted); the rest is in eps.
- R_WITN4 L-3: the numbers of item 0 are ball radii and differences of neighbouring polynomials beyond a joint; the jumps of theta~, kappa~ .. kappa~'''' are exactly 0 (same nodal data on both sides). In Lean: `SlabData.fixed` (`JetR 5` of the angle),
  from `el_left`, `el_right`. With it `PosD.jc` is a clause about differentiable functions; it is a finite comparison (coefficients of the elements that meet J k).
- R_WITN4 L-1: all sups printed by c6tip4, c6ray3, c6cyl3, posch are padded by 1e-3; c7d.py = c7c.py with S0, S4 padded (new table out/c7G_table.json; V0, V4, lam not padded). Not padded: q0, R, nodes, coefficients, functions of printed numbers
  (Dx, Du, D, sx, d, C, s: exact rational comparisons).  L-2: `ChkR` computes the room from the ends of the balls: room.lamv 1.001.
- `P2W5/Combined.lean`: `hairclip_blowup_finiteFG` = `P1F.hairclip_blowup_finiteFS` with `P2W5.BaseCertG` for `P2W3.BaseCertD`.
- Negative tests: negG.log (one digit / 6th digit: unpadded numbers are found; padded ones stay true, as they must), negG2.log (padded numbers reduced by 0.2 %: must all fail), negG7.log.  c7 with 0.2 %: in negG2.log.
- Hashes: scripts_round3.sha256, out/SHA256SUMS_round3, snap5/SHA256SUMS.  Token comparison: out/compareG.txt.

### What is still outside Lean for C6/C7 after P2W5
1. The programs evaluate the clauses (arb, or exact rationals of the tables): series of S1, f3, psi3, h2, of the polynomials θP, gP on cells.
2. `LamG.foot`: a priori box + Taylor series of order 8 of the two equations for (x, u) encloses the solution (validated ODE step), and the derivatives of w are read from this series; psi3, h2 are smooth on a closed cell (breaks are cell ends).
3. `jc`, `trig`, `angp`, `jet`, `hK`, `psi`, hulls: the base spline as polynomials per element (coefficients from slabc.py), as before.
4. Derivatives of the formulas UJ, rayZ in the boxes: forward series.

# Round 4 (Dec 27, 2026): R_WITN5 M-1, L-1 .. L-4; Lean P2W6

## M-1: no foot point, no functions
- Finding: `TipD.lamv` compares perturbations of the jets of the base AT X(s), not at the exact foot.  So the comparison point can be the printed point (X, V) itself: the exact foot, |x - X| <= sx, `dd`, `footFam`, `uJ_within` are not needed.  The box P is
  D j + eps j (j = 0, 1, 2) and Du; it is SMALLER than in TipG (the review expected a larger box).
- `P2W6/TipH.lean`: `LamH` = mcP, tb, P0-P3, `box` (partial derivatives of UJ_j around the printed point), `val` (|UJ_j - q2 psi3^(j) - q2^2 h2^(j)| <= W0 j at the printed point), W, M.  `TipH.toD : TipH -> TipD`.  `CertH.lean`: `BaseCertH`, `baseCertD_of_H`.  `Combined.lean`: `hairclip_blowup_finiteFH`.
- Pre-check with the STORED numbers of c6tipG_table.json (W0, P, G, W, M, tb): out/preH.json, all 1005 cells, all clauses true; room of `val` 1.00021.
- c6tip5.py: `val` by the Taylor series (order 8) of the explicit function of s.  No ODE, no a priori box.  New table c6tipH_table.json: tb, P, G, W0, W, M new, all other numbers copied from c6tipG_table.json; keys sx, dd dropped.  lam room 316 (before 164.9).
- What remains of "What is still outside Lean", item 2: nothing.  Items 1, 3, 4 as before.

## L-1: the base D
- Definition (as in P2CERT/BASE.md): D = polynomials of degree 8 in s through the CENTRES m 2^e of the stored balls (dyadic numbers), at the dyadic nodes of t6/base.py; divided by the normalisations nrm (doubles).  D is fixed by dyadic numbers; its coefficients are exact rationals, not dyadic numbers
  (the interpolation divides).  It is NOT the polynomial of the ball centres of the 128-bit loader (those lie in the same balls: radius up to 9.9e-27, absolute, for the largest coefficients).
- data_baseD/D_XXX.txt.gz (179 files, 28 MB, 34 MB on disk; not meant for the commit) and out/baseD.json (nodes, nrm, knots, K0, dt, sha256 per slab and of its source).  baseD.py checks for all slabs that every coefficient of the 128-bit loader (a ball) contains the coefficient of D: 1661751 coefficients, 0 outside; slabs 170-180 written twice, identical.
- exbase.py: the loader with the centres and 320 bits (coefficient radius < 1e-88).  c6tip5, c6ray4, c6cyl4, c7e use it.
- Other late-phase programs: C0 (c0), C1 (c1, c1x, c1k, c1h), C3, C5, dO, joints7, c4n2/c4l take the 128-bit balls, which contain D: valid for D, no rerun needed.  C1(6) (c1j) uses the centres with 256 bits: the same D.  C2 (P2KA) uses STEP4_RECHECK/mybase.py, own nodes as balls;
  P2KL/same_base.py: its time basis contains the one of t6/base.py: valid for D.  So all speak of one D by containment; nobody needs a rerun.  A checker that wants to use D itself imports exbase.py first.

## L-2: padding
- c6UH_table.json (padU.py): m, m' times 1 - 1e-6, v recomputed and times 1 + 1e-6.  c6cylH_table.json: k_j, m padded by 1e-6.  c7H_table.json (c7e.py): V0, V4 times 1 + 1e-6; t0 room 1.008768, t4 1.025424, lam 1.0000202 (a true margin).  c6rayH_table.json: made with the new U table and D.
## L-3 (c6tip4.py header, frozen)
- The words "a priori box" there are wrong: the box of (x, u) was given by the hypothesis `near` of `FootSol`; a root of fF outside X +- sx is excluded by `near`.  c6tip5.py has no such box.
## L-4
- out/negG7.log contains one case that stays TRUE (last digit of a number padded by 1e-3); this is right and not a failed test.  The tests that must all fail are in negG2.log (0.2 %) and, for this round, negH.log.
## Compiles, hashes
- `P2W6/{TipH,CertH,Combined}.lean`: rc=0 each (lq_hc.sh, 75 / 245 / 370 s), axiom guards propext, Classical.choice, Quot.sound; sources and logs in snap6 (SHA256SUMS).  Per-file compiles; no lake build, no aggregator, no commit, no review.
- scripts_round4.sha256, out/SHA256SUMS_round4; token comparison out/compareH.txt: finiteFG -> finiteFH differs in the one token `P2W5.BaseCertG` / `P2W6.BaseCertH`; CertForG -> CertForH: only `TipG` / `TipH` in `fin`.
