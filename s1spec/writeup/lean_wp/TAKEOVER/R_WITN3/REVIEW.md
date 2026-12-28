# R_WITN3: review of P2W3 (C7 start, C6 hand-off on cells), Dec 26 2026

**Verdict: SOUND WITH FIXES.** Lean statements, constants, signs and programs agree. No clause is false as mathematics, no hole in the cells, no hidden "for all functions" clause.
But the stored tables of two outputs are not the tables that were checked (F-1, F-2): read literally as Lean data, they violate clauses. Both are printing defects, repaired by reprinting; every threshold keeps its room.

Labels: [exact] rational arithmetic; [ball] arb evaluation at sample points or non-rigorous quadrature in ball arithmetic (no bound over a whole cell); [read] by reading only.

## Must fix before the tables become Lean data
- **F-1 (c6tipb_run1.json, cell ends).** 40 cell ends (preimages of base joints) are balls of radius ~1e-10..1e-9 in the program and are printed by `a.str(30, radius=False)`, which keeps only the ~9 certain digits
  (c6tipb.py:71). The printed end can lie outside the ball. At the printed ends, 478 of 7044 frame-integral clauses `|int - I0| <= r0` fail, in 41 cells (27, 28, 48, 49, ...), by up to x4.38 [ball, out/tipint.json].
  No threshold is touched: the summed differences are <= 1.5e-7 (contraction, limit 1/2) and <= 1e-17 (start, limit 1.16e-10). Fix: choose a dyadic end inside the ball, use it in the program, print it exactly.
  The end t(kE) = xChi1 = 32 - sigma_tip is not a decimal; it must stay symbolic in Lean (`kn` asks equality).
- **F-2 (c6cylb_run1.json, k0, k1, k2).** Line 63 prints `up(k[j],5)` of numbers already rounded up; `up` adds 1e-35 relative first, so each printed value is one unit too high in the 5th digit.
  With the printed numbers `k_j <= kappa_j r0^(j+1)` fails in all three families (ratios 0.99990-0.99998) and `Q` fails for cF (1 - 1.4e-8). With the values one unit lower (those really checked) hull, kappa and Q all hold [exact, out/cylfix.log].
  Fix: keep the string. In general: write the table, read it back, and check the read-back table.

These two also show that `all: true` refers to in-memory numbers, not to the file.

## Minor
- M-1 c6rayb.py tests `tipL` with the delta of the older c6tip.json; with the needed value the room is 3.57 [ball]. Harmless.
- M-2 JP pad not added to the angle/position terms (~1e-36); X(s) may pass a base joint by ~1e-10, covered by existing pads but not documented.
- M-3 LOG.md says "rooms printed as 1 are compared with themselves": true, and it is why F-1, F-2 were not seen.
- M-4 LOG.md of WITN3 quotes tipL 3.66; own value 3.57 (different XL/delta rounding).

## 1. Clause by clause
| Unit | Own evaluation from the Lean text | Result |
|---|---|---|
| StartCert | modes96 (Lean) = checkpoint xbar, 2800 modes, exact. 7100 cells x 3 points [ball]; sums [exact] | 0 violations; largest ratio S0 0.99999999, S4 0.99988 |
| UCert | 1838 cells, 7356 windows, all, incl. j-th weights, coverage, t(n+1)=377000 [ball, all cells] | holds |
| CylD | kb on ~1500 points + all joints per family; all number clauses | holds except F-2; kb ratios <= 0.999999 |
| RayD | 667 cells: lo, hi, hdx, hu, hd, windows, h2, h2f, h3, C; `val` at 3996 random (x, corner q, extreme p) | 0 violations; val ratios 0.99972-0.99999 |
| TipD | 1005 cells x 3 points x corners of the cube, extreme p and v: win, dist, angp, angn, trig, res, res0, jet, ku, dq, w0, lamv; number clauses on all cells | 0 violations; res 0.99998, dist 0.999999, dq 0.9992, lamv 0.986/0.665/0.953/0.923 |
| TipD.frame | own Gauss quadrature, all 587 cells, 12 integrals each | F-1; Gram defect <= 1.9e-6, start <= 1.3e-24 |

Ratios just under 1 mean the stored bounds are attained at the sampled points: same function, sign, index and power of l.
Base object: C7 slab 2 at its start time (tau = 0) and End96Data; C6 slab 180 at s = 1. Both are asked at one time only, which is what BaseCertM asks. Cells are gapless: [0, 1.9 l] (end 3.4e-12 beyond), [0, 60] exact, Y from <=14 to >=700, t from 0 to 377000.

## 2. BaseCertD
Quantifies only over reals, points of cells, the cube of q and bounded numbers p, v; no functions. Satisfiable on the evidence above (after F-1, F-2). `baseCertM_of_D` returns every other field unchanged [read]; nothing is dropped.

## 3. Hand arguments left (each correct [read]; size as a Lean lemma, my estimate)
- lamv transfer, exact foot point to printed polynomials: |x~-X| <= eps q1/mc, |u~-V| <= eps' + ms|x~-X|/q1, then mean value in (t, K0, K1, U). 100-200 lines.
- dq: tan difference (1+(|t|+2D)^2) D 1.001. 40-80 lines. w0: triangle inequality, 20.
- admissible tuples (p, v boxes from D, Du): already in Lean (`C.jets`); the program only evaluates over the box. 0.
- Taylor with n-th coefficient enclosure and its integral: one generic lemma, 100-150. Pads: covered by it.
- C7 arclength shift (printed cell ends vs l): the ends are exact rationals, 0 lines beyond `xn`, which is an equality with 1.9 l: the last end must be symbolic. Sine series is finite (2800 modes), no tail; the P1 ball enters only through 1e-16 x and 1e-13 in the sums.
- c6 position integral of e^{i theta}: same generic lemma plus summation, 80-120.
- dO closed form for y >= 16: 40-60.

## 4. Thin rooms, own arb
lam 1.00002023663 (stored 1.00002); l1 1.00152830673; yL 1.00027868; top 1.00120811; y 1.0012439 / 1.0014257 / 1.0016320; y0 1.0062219; y1 1.0046402; t0 1.00876909, c0 1.199285, c4 1.112655, t4 1.025425 [exact];
eta 2.1907, start 7.171/13.490/36.70, lam sum 166.04, lmax 1.03974, alp 1.32788, h3_3 2.42624, reach 1.00168. All agree with the author's.

## 5. S1 input
prof_A.pkl a45a9168, adj_A.pkl 83095d34, base.py 980ed2ee: unchanged at 20:31 and at the end of this review; equal to s1_inputs.sha256 and to the `s1` field in the outputs. No import of S1LINK or chain.py.
Own check of the profile: ODE residuals <= 1.1e-17, joints <= 5.8e-18, radii <= 3.2e-18, sigma_tip and theta_inf agree with the far end; adjoint equation (cAdj of Adj.lean) residual 1e-58 relative, end value = wsD_0.
Still outside Lean, as the S1FINE design says: the Taylor chain from the S1_fine nodes and the adjoint integration.

## 6. dO and other boundaries
Evaluated on all 179 slabs at 30 points and 2-3 times each, y in [16, 1.9 l] incl. y = 16 exactly and the reflected part: 0 violations; (lhs - rhs)/sg^2 <= -0.00750, i.e. 7/2 k'^2 - 3c/4 + 9/50, c >= 0.250006 (needed 0.24). The author's -1.0075 is the same quantity with the term -4c added at sg = 1.
Other zone boundaries (40, l, 1.02 l, 1.9 l, 0.1 l): the author's list by reading; I agree by reading, and evaluated dO at 40, l, 1.02 l, 1.9 l. The other clauses at 1.02 l and 0.1 l were not evaluated.

## 7. Hygiene
`fin` refuses non-finite balls in up, dn, fmax, fmin; asserts active (no -O). All six negative-test outputs fail as they should. run1 = run2 byte for byte for all five programs.
Forbidden tokens: none. 7 `#guard_msgs` axiom checks, all standard. Six source hashes = snap/SHA256SUMS. `hairclip_blowup_finiteD` differs from `finiteM` only in the name and `hP2`.

## Not checked
Bounds over whole cells (only points; the Taylor remainders are by reading); Lean not compiled; the clauses inherited from BaseCertM; the C7 `switch` proof and `CylD.cyl/norm` beyond reading; correctness of lean_link itself (used for the base numbers); psi3, h2 taken from S1FINE/base.py (transcription reviewed in R_SDDEF).
