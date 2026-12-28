# R_WITN4: second review of WITN3 (round 2) and L/P2W4 (Dec 27)

**Verdict: SOUND. Nothing blocking. F-1 and F-2 of R_WITN3 are gone.** Every clause of `TipE`, `UCert`, `CylD`, `RayD`, `StartCert` holds for the stored files, read by my own parser: finite clauses in exact rationals, function clauses in arb on whole cells.

Labels: [cert] own arb/exact computation; [float] own quadrature without error bound; [read] by reading. Reviewed hashes: LOG.md. L/P2W5 and round-3 programs were not reviewed.

## 1. Joints [cert, joint.py]
In Lean `el_left` and `el_right` use the same nodal data at a joint, so theta, position and kappa .. kappa'''' are continuous there and at l: the true jumps are 0. The 1e-30 .. 1e-24 of round 2 are ball radii.
Only kappa^(5) jumps (<= 2.6e-7 on slab 180, 3.4e-7 on slab 2). No clause of C6/C7 uses it.
So a pad must cover (a) the program using the neighbour's polynomial slightly past a joint, (b) ball radii.
| quantity | (a) at 1e-6 past | (a) at 1.7e-4 past | (b) program vs Lean, 1710 points | pad |
|---|---|---|---|---|
| angle | 3.5e-46 | 8.4e-33 | 3.9e-30 | 1e-28 |
| kappa | 2.1e-39 | 3.0e-28 | 6.0e-31 | 1e-14 |
| kappa' | 1.1e-32 | 8.7e-24 | 1.5e-29 | 1e-14 |
| kappa'' | 4.2e-26 | 2.1e-19 | 3.2e-28 | 1e-14 |
| kappa''' | 1.3e-19 | 3.6e-15 | 5.9e-27 | not used past a joint in the tip |
True overhang of the tip cells: 5.7e-15; ray cells 1.0e-6; C7 cells 5.2e-31. The Lean value lies in the program's ball at all 1710 points (both sides of all 170 joints of slab 180; 119 joints of slab 2 likewise).
All pads cover. The author's round-3 text (joints.json) says the same; the header of c6tip3.py ("less than 1e-6") is wrong for his interval hulls, harmless.

## 2. Tables [cert]
- **Tip** (tipx.py, tipz.py): all 1005 cells, all clauses, whole cells; no unused key. Knots: 0, ..., 41/4 at kI, xChi1 (the only symbol) at kE, 60 at n+1, strictly increasing, no gap. Series: 8 coefficients and the supremum of the 8th on the cell, the `TaySup`/`TayInt` shape.
  contr x1.45e5, start x7.17 / 13.5 / 36.7, lam sum 1.5057e-17 against 2.5e-15 (x166).
- **U** (raycyl.py): 1838+1 cells x 4 orders, windows and values exact. **Cylinders**: all three, every cell of the range. **Ray**: 666 cells, knots cover [14, 700], `lo/hi/val/psi/K/u/d` on whole cells, h2, h2f, 279 windows of h3, `h3C` on all 19881 pairs.
- **C7** (c7x.py): 7100 cells, d0 and d4 on whole cells (Taylor degree 34 of the 2800-mode sum with remainder, from End96Data.lean), last end 19/10 l symbolic, sums exact.
- First runs of my checker failed on some cells (tip mF 137, G 74, M 3, TayInt 599; ray val 196). Cause each time: my enclosure was wider by 1e-8 .. 1e-3 relative. With finer cells / the true supremum all pass. See L-1.

## 3. Lean [read]
- Six files = snap4 = hashes in the compile logs (rc=0). P2W3 = snap. No sorry, admit, axiom, native_decide, set_option, unsafe in P2W2, P2W3, P2W4. Axiom checks: propext, Classical.choice, Quot.sound.
- `CertE` against `CertD`: only `time` (TimeE) and `fin` (TipE) changed, 14 other fields literal. `Main`: only `hP2` changed; conclusion identical.
- `TimeE` = `TimeM` with `dO -> dOs`; `dO_of`: identity phW = -5/(2y), y^2 = 64(sg - 1) checked by hand; decreasing in c; correct.
- `TipE.toD`: every field of TipD is produced. `lamv`: exact foot (`TipCell.exact`, needs BaseReg), tangent difference, mean value over a real box: correct. `dq`: tan + duF_near + two series: correct. `w0`: triangle inequality. Integrals: `TayInt.bound` with continuity of D.f3.
  `baseReg` (from `SlabData.fixed`) and `f3_cont` are theorems used in CertE, not premises.
- No clause quantifies over functions: only reals, cell points, the cube of q, real boxes. The families in `Tay` are existential (to be given by the prover, not assumed). Satisfiable: item 2.
- Function, sign, index and range of each clause agree with what I evaluated from the Lean text. RowE is demanded for c <= kE (one cell more than needed); the table has it.
- `dOs` [cert, dOx.py]: whole range y in [16, 1.9 l] at 5 times on all 179 slabs with the author's C: 0 violations; over the whole slab time (64 balls) for slabs 2, 80, 180 with C reduced by 1 % (the clause is existential in C): 0 violations. Largest value of sg(...) - 4C: -1.0153.

## 4. Older tables
- **RowData.lean** [exact, rowx.py]: all 179 rows x 50 fields against the strings of c1, c3, c4n2: every bound is on the safe side (l0 down, others up), A1, A3, A4, d1 recomputed from the printed l0. 0 violations. No F-1/F-2 defect.
- Against the base itself [float; slabs 2, 40, 80, 130, 180 at both ends]: kz, K3, K3z, gk, kw, e1, kk2, gx, j1, j2, m, rm, f, dX, g1-g4, a2, l0, l1 recomputed from the Lean text: row >= value everywhere; thinnest l1 1+8.0e-10 (outward rounding of l), kw 1+3.4e-8, gk 1+8.8e-8 (norms at the slab end, they grow in time).
  Not recomputed: H0-H2, e2, Ak, s1, s2, R2.
- c0, c5, wt2: verdict files without numbers used in Lean; nothing to compare. The grids G of `time` are not stored anywhere.

## 5. Thin rows, from the files [cert]
C7 lam 0.0524589384080309 <= 0.05246: x1.0000202366. C7 l <= 461: x1.00153. Ray yL: x1.00027868823. Next: cylinder y 1.00124 / 1.00143 / 1.00163, reach 1.00168, y1 1.00464, y0 1.00622, C7 t0 1.00877. h3 (j=3) 2.426, h2f 8.62, eta 2.19.

## Findings
Blocking, major: none.
- **L-1 (low, for the next step).** Many printed numbers (G, W0, M, mF, TayInt radii, ray K/u/d/mr, C7 S0/S4) exceed the true supremum by only 1e-10 .. 1e-4. Correct, but any checker with a slightly coarser enclosure (a Lean reflection, or mine at first) fails. Pad them by about 1e-3 before moving to Lean; the final sums have room x2.4 to x1e5, so nothing is lost. Exceptions, not to be padded: q0, R, L-dependent ends, C7 lam.
- **L-2 (records).** `room.lamv` = 0.999999996 in c6tipE_check.json is an artefact of the lower ball end in `Chk.le`; the clause M holds (own check).
- **L-3 (records).** Round 2 text on "jumps" is misleading (they are 0); header of c6tip3.py on the overhang. Round 3 corrects the first.
- **L-4.** The clauses still rest on program arithmetic outside Lean: the list "Still by hand" 1-4 of the author's LOG is complete for P2W4 as far as I see. Item 1 (jets of the graph function) I confirmed numerically on all cells: W0 from differentiating the series of u agrees with the bounds for `UJ`.

## Not checked
Lean not compiled. P2W5 and round-3 programs. S1 profile/adjoint pickles taken as input (checked in round 1); lean_link's table reader. Clauses of CertE other than time.dOs, start, fin (reviewed in R_WITN). `time` (except dOs) on whole slabs; dOs over whole slab time on the other 176 slabs. The second-order term of W0 in the frame offset (R^2 ~ 5e-20) is covered by the tail allowance, not separately bounded.
