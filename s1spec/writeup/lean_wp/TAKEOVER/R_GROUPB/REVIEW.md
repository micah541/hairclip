# R_GROUPB: adversarial review of the Dec 25 edits (Lean late phase, P2CERT programs)
Reviewer: Claude Code (did not write any of it). Labels: [Lean text] read; [exact] rationals; [cert] arb, whole stated range; [cert, s fixed] arb at single slab times; [est] points.
No Lean compile was run. Baseline: commit ed9d04f.

## Verdict: SOUND WITH FIXES (records and wording only). No blocking item found.
This is about the implication and the numerical coverage of `P2A.BaseCert`. It does not say that the main proof is finished.

## A. Lean diff
Changed: P2/{Arith4,BootAt,Flow,FourPt,Joint,Slab4,Window}, P2A/{Assembly,BaseCert,Rhs,Run,Start}, P2T/Link, Redux/Export, new Main/Final. P2K, P2B, P1X unchanged.
- gx in moved form: `gx_bound` (FourPt) is a proved theorem; `Rsrc` lost the G-term and `second_eq` puts it back; the price is eta4 in `hm`, `hC`. No new hypothesis.
- `JointCert`: parameters renamed because field names shadowed them; content as intended. Others: proof repairs.
- BaseCert constants: A0, A4 smaller box (harder), W larger (harder for the window, easier for `pos`), Cc larger (tested in the end sums), finWt s3 = 5.4 (3.2 was false; own value 5.378).
- `BaseCert` mentions no flow, no unknown solution, no test function. All quantifiers: finite index, s in [-1,1], x in an interval, frames in a cube, tuples of reals. One `D`, one `X`. Weakenings: none found.
- Junk values: upper bounds `wl2 .. <= c`, `int .. <= c` would be true for non-integrable data; the integrands are continuous (base) or carry `IntervalIntegrable` fields (iU, iU2, iq, iE, iI, iM); so no loophole found.
- `P1Cert` is `P1Data` with existential data; finite in the same sense. Main/Final: conclusion equal to that of `hairclip_blowupF3S`; only the two step-4 premises are replaced.

## B. Fields of BaseCert
| field | program / output | result |
|---|---|---|
| tk0, mesh | c0; c4l `meshX` | ok |
| coer | P2KL cert1.jsonl (read from the Lean tables; independent of the box) | ok, not re-run here |
| slab: Pos, OK, signs, eK.., gk, m1 | c4l | ok |
| slab: ar0, full | c4l; own exact check 179/179 (rooms P 1.143, Q 1.165, Phi 1.137, all slab 4) | ok |
| slab: ar4 | c4l; own exact check 179/179 | ok |
| time: SupCert | w4 (WtN), c4l (chain, U table, mu, Lambda, z1, z2, hks, pos), c1 (l abs k >= 19) | ok; choice of ks by hand (H-1) |
| time: Cert0N.zone | c1, c1w/w4 | ok; `hc` by hand (H-1) |
| time: lam, s1, s2, hD, Nb, m, rm, f | c4l, c3, c1 | ok |
| time: iU, iU2, iq | none; step functions | by hand (H-1) |
| time: Cert4 | c1 (kk2, gx, q1, damp, cut), c3 (R2), c1x + c4l (g1..g4, a2, q2) | ok |
| joint, jointX, jointLam | c1j, c4l; own check of 4 joints incl. the inserted knot 50/51 | ok |
| the | c4l bound 3.2052e-14 <= 3.5e-14; own: abs(the+pi) <= 5.1e-19 at the start, <= 1.1e-24 at s = +-1 of all other slabs | ok, very generous |
| size, clock, rate, lamLow | c4l, c5 | ok |
| start | c7 (N0 8.01e-15 of 1e-14); c4l compares L96, e96 with the Lean files | ok |
| fin | c6err, c6tip, c6ray, c6cyl, rerun Dec 25 with the new nF, W | ok; iE, iI, iM, r_cont, dg, U as step/linear functions by hand |
| finL, finLam | c4l; own check (finLam room 1e-8 relative to a 1e-9 factor) | ok |
| finWt | w4 (all l >= 444); own cell cover | ok |
Fields without any certificate: none of the numerical ones. By hand only: `hc`, `iU`, `iU2`, `iq`, `iE`, `iI`, `iM`, `r_cont`.

**Older outputs.** c1, c1x, c1k, c3, c1j, c5, c7 contain only the base and the weight, so the box does not enter. The one exception is the window and slack inside H0..H2, e1, e2 of c1; c4l tests both for W = 5e-5 (`window`, `slack`). They stay valid. `c4_boot`, `c4_final`, `c4a` belong to the OLD box and prove nothing about BaseCert.

**lean_link / leaneval.** Compares the DEFINITIONS of the base (knots, l, ln lam, c, k and 4 derivatives, reflection, d/dtau k, theta) in P2K/Base.lean and Spline.lean with the program's reader, as Taylor models for all s in [-1,1] (largest relative difference 2.5e-20, tolerance 1e-15): intervals in s, not points. It compares NO field of BaseCert, no constant, no weight, no Arith4. "PASS" = the programs use the Lean base, not = BaseCert holds.
**check.py.** Double runs equal, flags true, row counts, negatives rejected. It reads no Lean file, and does not test that an output came from the present script or the present constants.

## C. Own recomputation (scripts/, out/)
| item | own | program | |
|---|---|---|---|
| hPhi slab 18 | room 1.02037 [exact] | 1.0204 | equals 1/0.98: the optimiser stops there (penalty in `opt_slab`), so this is not a true bottleneck |
| hC slab 180 | 1.02458 [exact] | 1.0246 | true thin item (Kf 7.8080e9) |
| hD | 1.00046 [exact] | not reported | by construction |
| Kf / Ks slab 2 | 2.166692e9 / 5.13786 | same | |
| Kf / Ks slab 18 | 2.044949e9 / 6.28958 | same | |
| Kf / Ks slab 180 | 7.808050e9 / 8.40059 | same | |
| kF, dF | formula exact on 179 slabs | same | |
| Y0 | 1.0301e-24, room 1.000097 to nY0; nY0 to A0^2 1.1745 | same | |
| Z0 | 1.782213e-12, room 1.02261 to (1.35e-6)^2 | same | |
| final chain | 1.00540, 1.00526, 1.02511 | ok | |
| bootstrap chain | 1.0000098, 1.0000126, 1.0000331 | ok | by choice of A1..A3 |
| finWt slab 180 [cert] | 1.6011, 2.2815, 5.3780 against 1.61, 2.29, 5.4 | 1.6019, 2.2827, 5.3803 | |
| gk, gx, R2, kk2, q1+q2 on slabs 2, 18, 42, 100, 180 at 3 or 5 times s [cert, s fixed] | all below the program; ratios 1.000000 to 1.077 | | R2 slab 180: 2.0206468e-8 <= 2.020647e-8 |
| g1..g4, a2, q2, rm, damp, cut, same slabs, s = 1 [est] | all below the program | | |
On slab 180 the program's g3, g2, a2 are 3.7 to 4.3 times the pointwise minimum [est] (constant bounds K_j in place of k_j(x)). So the hC room can be raised cheaply.

## D. Hand steps left in the programs, by importance
1. H-1 (NOT in REDUCTIONS.md): the witness functions. `Zone0.hc` asks for continuous ks, while c1 and c4l use step functions. A valid choice exists: ks_m = sup of abs(k_m) over the moving window + constant slack; it lies below both majorants used (checked by reading, a = 1, 2: 73.5/l^2 against 665/l^2, 7260/l^3 against 16179/l^3 near l). Also the integrability of the step functions U, M. Should be a short Lean lemma or a REDUCTIONS row.
2. Transcription Lean text -> programs of every field other than the base definition (norms, weights, Arith0, Arith4, C6 clauses). Read here for level 0, level 4, SupCert, C7; no tool checks it.
3. Row 1, 20: Taylor-model arithmetic, 12-node interpolation.
4. Rows 18, 19: foot points and admissible tuples of C6.
5. Row 17: tail and origin shift in C7. 6. Row 3: reflection (also in Lean). 7. Rows 4, 5, 6, 2, 15, 16: elementary.
8. NOT listed: `the` from th0_w / sqrt(IW_lo) (needs int w >= IW_lo; correct, and the direct value is 1e-19). The witness D = midpoints of the stored balls (BASE.md); all programs with balls contain it.

## Fixes (none blocking)
- F-1 REDUCTIONS.md: add H-1 and the `the` step; better, prove H-1 in Lean.
- F-2 c4l.py: read the constants from BaseCert.lean instead of typing them (my r1_exact.py asserts equality of 13 of them today).
- F-3 c1.py was changed (guard `fin(v)`, line 113) after its runs; rerun once or record that only a refusal was added. check.py cannot see this.
- F-4 check.py: state its scope; drop or label c4_boot, c4_final, c4a as old box; add the hash of BaseCert.lean and Arith4.lean.
- F-5 Report hPhi room as "set by the optimiser", and hD, finLam, Y0 -> nY0 among the thin items.
- F-6 R_STEP5/REVIEW.md line 86 still has the placeholder @@BUILD_AND_SCANS@@: its build and scan section is empty. INTERFACES.md rows 1, 3, 6 and line 10 quote the old constants.
- F-7 Outputs and scripts of P2CERT are not pinned in a manifest.

## Not checked
CoerCert (P2KL) and c5, c7, c6tip, c6ray, c6cyl, c1k by own code (read only); c3's n1, n2 and c1's e1, e2, K3, K3z, kz, zone A1, A3, A4 by own code; own norms are for single times s, not sup over s; other slabs than those listed; joints other than 2, 50, 100, 179; the proofs in the Lean files beyond the diff; axioms and builds; P1Data's certificate (long run).
My own scripts had three bugs on the way (clamp giving nan, element matching over the inserted knot at joint 50, ball radii in the joint norms); the final versions are in scripts/, only r5 replaces r4 parts 3 and 4.
Scratch incident: I overwrote a file `ds.txt` in the shared scratchpad that I had not made.
