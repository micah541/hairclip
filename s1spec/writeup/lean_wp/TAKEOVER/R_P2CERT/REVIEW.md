# R_P2CERT: adversarial review of the late-phase certificates (Dec 24, 2026)

Labels: [cert] own arb computation; [float] own computation at points; [read] by reading only. Own code: `scripts/mybase.py` (own reader of the stored base from BASE.md,
own Radau nodes, basis and product rule; no import of rep/base/tp), `own13.py`, `sweep.py`, `owncoer.py`, `coerint.py`, `last.py`, `own4.py`, `own5.py`, `own6.py`, `ownchain.py`, `guard.py`.

## Verdict
- **A (P2CERT, C0, C1, C3-C7): SOUND AS CERTIFICATES OF CERTS_v3.2; not yet certificates of the present Lean level-4/bootstrap structures (F-1).** No wrong PASS found.
- **B (P2KA, P2KL coercivity): SOUND.**
- **C (S1LINK chain.py): SOUND.**

## Findings
**F-1 (must be done before the Lean premises can be claimed; statement mismatch, not an error of the numbers).** `P2/Boot.lean` (`Maj.OK`, `SupCert`, `WtN`), `P2/BootAt.lean` (`Cert4`),
`P2/Arith4.lean` (`C4`, `Arith4`, `FullNum`) were written after CERTS_v3. They use other cut-off powers (whole powers of t, for example t^4 at level 3, instead of Z^(2+3a/2)),
majorant functions U_1..U_3 valid on all of [0, 1.9 l], and fields g1..g4, a2, qJ, kk2, gx, q1, q2, damp, cut that no program evaluates. C4(2) (`lvl4_exact.py`) and C4(3) (`c4.py`) prove other inequalities.
Feasibility [float, not a certificate]: point sups of the products of the base alone g1 39.3, g2 569, g3 142.3, g4 31.36, a2 444.6 (nine slab/time samples, u-terms left out), qJ about 123, kk2 3.45, optimal Young parameters: Kf about 3.1e9 at Ks = 4,
6.1e9 at Ks = 2.2, where Cc/2 = 2e10 allows Kf kF. So the present form looks closable, but with Ks = 4 the forcing number must be about 6e-15 and not 3.3e-15 (it is far from critical: 2 Phi4/alpha = 1.5e-13 against 9e-12).
Repair: one new program per field of `SupCert`, `Cert0`, `Cert4`, `FullNum`, `Arith4`, `JointCert`; CERTS section C4(2),(3) replaced.

**F-2 (latent, repaired by the author while this review ran).** NaN holes of the same kind as the reported one: `tp.tsup_sub` (Python max dropped a NaN cell), `common.fmax/fmin/up/amax`, sup over `max(.., key=float)` in c1, c4.
The present `common.py` refuses non-finite balls. Two holes are left:
 (a) `t6/tp.py:35 addrad(c, R)`: `R != 0` is False for a NaN R, so the radius is dropped silently (closed file: patch it in `common.py` like `tsup_sub`);
 (b) `c1.py:113`, clause `lk`: a box whose value is NaN fails `v > -1e299`, and `ok` must be False for the failure to be recorded; make it `fin(v)` before the test.
Effect on the results: none. `guard.py` reruns with addrad, tsup_sub, usum, amax asserting finiteness: C3 slabs 2, 3, 180; C1 slabs 2, 3, 180; C5 and C7 complete: 0 non-finite balls in about 8 million calls, output identical.
The author's own guarded rerun of everything (`out/guard`): identical except for F-3.

**F-3 (record).** `out/c4_boot.json`, `out/c4_final.json` are older than `c4.py`: they lack the field `kslack` (.001564, 4.781, 13570), which `c1.py` uses as (.04, 5, 14000). The guarded outputs contain it; rooms are only 1.046 and 1.032 there, not listed in the report.
Repair: replace the two files by the guarded ones, make `check.py` assert kslack <= (.04, 5, 14000).

**F-4 (wrong label).** REPORT row C1(1) "certified" largest values are values at the centres of accepted boxes. True sups are larger: |k'| sg >= 10.31059 (slab 2, tau_a, x = 831.94) against 10.3026;
|k'''| sg^2 >= 387.7107 against 387.70. The bounds 10.4 and 392 are proved box by box, so nothing fails. Likewise "maxima at x = 1.9 l" is false for |k'|, |k''| (inside, x = 1.81-1.86 l). Repair: words.

**F-5 (small).** `c4a.py` default K' is 16, certified run used `--Kp 10` (remove the default). `c4a.py` uses w(l) <= 6e-8, false for slabs 2, 3 (6.44e-8 at l = 460.3; effect about 1e-29).
Text: level-4 total is 1.8894e10 + 1e8 = 1.8994e10 (REPORT and CERTS agree once this is said); PROOF_v3 section 8 has 4e10 Y0^2 where CERTS has 4e10 Y0.

**Closed during the review.** The failing clause `RayCert.h3`, j = 3: `P2T/Cert.lean` now has `bM3`, `c3`, `n3`; `c6ray.py` proves this form [read].

## Own numbers against theirs
| quantity | own | theirs | need |
|---|---|---|---|
| C3 slab 3, s = -1 | 4.574115e-14, 1.223311e-14, 2.581715e-8 | 4.574342, 1.223312, 2.581716 | 4.6, 1.25, 2.7 |
| C3 slab 2, tau_a | 4.568624e-14, 1.223877e-14, 2.583087e-8 | 4.568624, 1.223878, 2.583088 | same |
| C1 \|k''\|_om, slab 180, s = 1 | 3.444589 | 3.515120 (weight bounded per cell) | 3.55 |
| C1 \|k\|, slab 180 | 1.747446 | 1.747446 | 1.75 |
| C1 \|x k'\|, slab 180 | 1.881036 | 1.881036 | 1.9 |
| C1(1) j = 0..4, slab 2 tau_a | 5.60084, 10.31059, 31.56370, 387.7106, 2750.96 | see F-4 | 5.61, 10.4, 31.6, 392, 2770 |
| l \|k(l)\| | 19.2379 (one early slab only) | 19.219 (slab 180) | > 19 |
| C4(2) total | 1.8894041e10 (exact) + 1e8 | same | 2e10 |
| C5 sum of int lam^4; min lam | 7.4867507812e-6; 6.49201899e-5 | same | 8.074e-6; 6.4e-5 |
| C0 max l / min l | 1.038500 (slab 5, 65 times) | 1.03851 | 1.05263 |
| C6 lambda_1 L | 6.491987196e-5 | 6.491987263e-5 (with error) | 6.75e-5 |
| C6 h3, j = 3, window at 252.67 | (6.518e-4 + 1.094e-3)^2 = 3.05e-6 | (8.834e-4 + 1.137e-3)^2 = 4.08e-6 | 1e-5 |
| C6 h3_0; h2f_0 (base part) | 1.283e-8; 1.0005e-7 | 1.345e-8; 1.0228e-7 (with error) | 2e-7; 1e-6 |
| coercivity, smallest pivot | 4.94e-4 (piece 365, slab 80, s = 1, x = 5.615) | cell accepted | > 0 |
| S1 chain, step 1 radii k0, p0 | 5.55e-16, 3.63e-15 | 5.42e-16, 3.54e-15 | |
| S1 chain, step 2 radii | 2.70e-21, 1.76e-20 | 2.51e-21, 1.64e-20 | |

C3 and C1 norms were also evaluated on ALL slabs 2..180 at three times (`out/sweep.txt`, 537 rows): maxima 4.57412e-14, 1.22388e-14, 2.58309e-8, 61.2827, 1.88104, 1.74745, 3.44459, 2.47035; every one below its need.

## What was checked, by object
**A.** Statements against CERTS_v3.2 [read]: C1 (1)-(6), C1w, C1j, C3, C4a (P, R, Q, L, t2 = Arith0), C4(3), C5, C6 all four programs, C7, C0. Time: Taylor models on the whole of [-1,1]; space: cells cover [0, 1.9 l] with joints and
weight kinks as cell ends; no sampling where a sup is claimed (float searches only choose parameters or start values). 1/(w sg^2) <= 141 used in c4: own point sup 140.797 at x = 15.69 (grid) [float].
Joints: l and ln lambda of neighbour slabs are EXACTLY equal at all 178 joints for the midpoint data, so `JointCert.l` (an equality) can hold; C^4 at knots 7e-57.
**B.** cert_lean.py, outq.py, cert.py [read]: comparisons are of the form `not d > 0 -> refuse`, NaN-safe. The matrix was rebuilt from `P2/Coer.lean`, tables read from T00-T11: 212,496 points on all 466 pieces, no failure;
cell with the smallest pivot: 5000 balls covering x in [5.5, 6] at s = 1, all pivots > 1.7e-4 [cert]; 33 times x 41 points in slab 80 [float]: the minimum is at s = 1.
Cells [0,35], then the outer certificate to 1.9 l: no gap [read].
**C.** Each step [read]: z* - c = Y(d - Phi(c)) + (1 - YJ')(z* - c), J' entrywise in the enclosure of DPhi over the box (row-wise mean value theorem; box convex, solution exists on the box since the integrator closes);
Phi(c) with its own remainder; d from `Tube.bd` (|k| <= HH en, |m| <= 15/8 HH en) and `Tube.r`, `s >= Sx` asserted; tail int |k| <= HH en/mu since d(3 mu^4)/dsigma = mu. A-priori box: contraction test V in U before use.
Remainder: coefficient N+1 over U. Only existence of z* is used (Lean); no uniqueness is claimed or needed. X values need no order: the box only shrinks. Literals parsed from Lean with exactly-one-match assertions.
Two wrong inputs give EMPTY. The negative test `badtail` named in the program has no output file: run it or delete it.
Own recomputation with a different integrator (12-vector state + variations, Picard series, step 1/12, order 28) confirms the first contractions; centres agree with the final k0, p0 to all digits of the own radii.

## Not checked
C2/C1/C3 kernel link to Lean definitions (`lean_link.py`, in progress by the author); own recomputation of: C4(1) level 0, C4(3) nonlinear terms, C7, the frame contraction and Lambda of c6tip (start 1.27e-11 against 1.16e-10), c6cyl, C1 zone fields e1, e2, H_m;
interval proof in time for the worst coercivity cell with own code (points only); the later steps X >= 33 of the chain; PROOF_v2 sections 3, 5, 7-9 line by line.
