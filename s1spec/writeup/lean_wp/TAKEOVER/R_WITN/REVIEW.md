# R_WITN: adversarial review of `P2W.BaseCertN` (witness functions removed)
Reviewer: Claude Code (wrote none of it). Labels: [Lean text] read; [exact] rationals; [cert] arb; [cert, s fixed] arb at single slab times; [float]. No Lean compile run by me (compile logs and hashes of WITN/snap agree with the files).

## Verdict: SOUND WITH FIXES (one missing assert, records). Nothing blocking.
The finding H-1 of R_GROUPB is closed in Lean.

## 1. `baseCert_of_N : BaseCertN -> P2A.BaseCert` [Lean text; own field diff w4_diff.py, out/w4.txt]
- Conclusion and all other premises of `hairclip_blowup_finiteN` are token-identical to `hairclip_blowup_finite`.
- Dropped clauses: hc, iU, iU2, iq, id0, id1, ie, iwc, iwe, r_cont, r_odd, iE, iI, iM, pos, and in SupCert U0, c1, c2, c3, z1, z2, hks. Each is proved, for every table and every base with the mesh clause. Every other field is the old one after U -> UE, ks -> ksE.
- New clause: `slack` only. It is used exactly where `hks` needs it (window |y-(2l-x)| <= 2Wl, x in [1.02 l, 1.9 l], so y in [l/10-2Wl, .98 l+2Wl]). The windows stay below 1.02 l because W <= 1/100, so UE = Uc there.
- No free function is left: D, X are number sequences; FinTab is numbers; Uc, ksE, UE, dgF are formulas. "Finite" still means inequalities over real x, s, frames and admissible tuples, not a decidable statement.
- Loopholes looked for, none found:
  - ksE is a sup over a compact set of a continuous function (a true maximum, not the junk value 0).
  - Table with n = 0: one constant piece; the clauses then must hold for that constant. Non-monotone knots only change the function; the clauses are about the function.
  - Tab4 is 0 for j >= 4: only j <= 3 is used by Adm, jets, lamI, bM.
  - All integrands in upper bounds (H_m, e1, e2, rm, f, q2, contr, start, lam, h2, h3) are integrable, so no integral is 0 by convention. dgF: integral >= 0 for x >= 0, equality in `pos`.
- Jointly satisfiable: by the programs, section 2.

## 2. Do the outputs certify every clause?
**c4n.py against UE/ksE: yes.**
| point | result |
|---|---|
| zone value | max(Uc_a(x), Uc_a(2l-x) + 2(K_a + slk_a/l^(a+1))/kapm Lambda_b), window 2Wl included in the bound of k_a, x-cells cover [1.02 l, 1.9 l]; a = 3 only Uc | 
| H0, H1, H2, e2 | c1 uses 2 max abs(k_m) + (.04, 5, 14000)/l^(m+1); .04 = 2(.0011) + .002(18.9) exactly; window = own and neighbouring subcells, tested by `window` |
| factor 1 + 1e-8 | needed: kapm = 18.9/l1, l1 printed. True: max l1/l = 1 + 8.38e-9 (slab 84), l increasing on all 179 slabs [cert, w3]. **DESIGN.md says "tested"; no program tests it** (F-1) |
| slack | upper end of l, interval as in Lean |
| Arith4, FullNum with the new numbers | own exact check: 179/179 (w0_exact.py) |
| the | own values at 7 slab times lie below the bounds of the.py |

**C6 tables against FinTab/dgF: they fit, no program change needed.** [exact on the stored numbers, w1_tables.py]
| table | result |
|---|---|
| c6tip cells | 1005 cells from 0 to 60, neighbours share knots, a < m < b |
| d0, d1, wc (TabP) | exactly 8 integer coefficients (degree 7), first 587 cells = [0, xChi1]; last piece extends right, so sigma = xChi1 is covered |
| delta, eta, e, we, M0..M3 (Tab) | constants; M0, M1 > 0 on the 587 cells, M2, M3 > 0 on all cells from 10.25 |
| r (rodd) | 961 integers/2^40, rn 0 = 0, increasing, every j/16 is a knot |
| continuity | not needed by any clause; jumps of d0, d1, wc are <= 6e-6 of e (sanity test of the centre and power convention) |
| c6ray MR | 666 cells, Y increasing from 13.73 to 711.7; as a step table in s = ln y (real knots ln Y_i); component 3 must be `M3_amended`, not column 4 of `MR` |
| c6err U | 4 step tables on common knots 0..377000 (1839 cells) |
| dgF | program's delta >= dgF at 70 points [cert]; both monotone, all clauses monotone in dg |
| c6cyl | reads only U on hulls and delta, numbers of CylData; fits |
| lam, h2, h2f, h3 | recomputed from the tables: 6.90044e-18 (need 2.5e-15); h2, h2f, h3 below the program's totals [float] |
Remark: 84 cells end at a preimage of a base knot, known as a ball (radius up to about 1e-7). Both neighbours are certified on the hull, so any real in the ball is a valid Lean knot. The Lean witness is the program's internal number (exact dyadic m), not the 25-digit print. Only if somebody replays the tables from the file: print m as a dyadic and re-test (F-3).

## 3. Own recomputation from the Lean text (w2_sup.py) [cert, s fixed: cell suprema and upper sums, own reader of the base]
Room = Lean field used by c4n / own upper bound of the clause's left side. All clauses hold.
| slab, s | hkappa | slack 0/1/2 | H0 | H1 | H2 | e1 | e2 | g4 | g3 | g2 | g1 | a2 | q2 | f |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2, tau_a | 1.025 | 418/345/396 | 1.054 | **1.0125** | 1.017 | 1.085 | 1.154 | 1.0033 | 1.0072 | 1.0068 | 1.028 | 1.0056 | 6.7 | 1.34 |
| 2, 1 | 1.023 | 418/345/395 | 1.056 | 1.016 | 1.024 | 1.087 | 1.158 | 1.0033 | 1.0072 | 1.0069 | 1.031 | 1.0057 | 6.7 | 1.34 |
| 4, 0 | 1.042 | 399/329/377 | 1.238 | 1.118 | 1.161 | 1.420 | 1.889 | 1.0049 | 1.0079 | 1.0076 | 1.102 | 1.0066 | 8.0 | 1.42 |
| 18, 0 | 1.040 | 265/217/246 | 1.255 | 1.118 | 1.163 | 1.420 | 1.893 | 1.017 | 1.012 | 1.013 | 2.03 | 1.013 | 10 | 1.45 |
| 90, 1 | 1.018 | 34/28/31 | 1.255 | 1.149 | 1.216 | 1.438 | 1.931 | 1.033 | 1.060 | 1.040 | 18.5 | 1.058 | 35 | 1.68 |
| 180, 1 | 1.018 | 2.71/**2.20**/2.49 | 1.115 | 1.119 | 1.166 | 1.124 | 1.261 | 1.148 | 4.28 | 3.67 | 18.6 | 3.64 | 150 | 1.68 |
| 180, -1 | 1.056 | 2.79/2.27/2.56 | 1.095 | 1.058 | 1.062 | 1.093 | 1.204 | 1.148 | 4.28 | 3.67 | 18.6 | 3.64 | 150 | 1.68 |
mu 1.0002 (rounded up by choice), pos >= 2.8, m and rm >= 86.
Exact, all slabs: hC 1.06649 (slab 180; c4l had 1.0246, the difference is only the optimiser's choice), hPhi 1.0204 and hD 1.00046 (set by the optimiser), Y0 1.000097, Z0 1.0226, bootstrap chain 1.0000098, final chain 1.0053.

## 4. Hand steps left in the late phase, most important first
1. **Transcription Lean text -> programs** of every field except the base definition (norms, weights, zeta, Arith0, Arith4, C6 clauses). Only reviews cover it. Cheap: extend the existing Lean export (Redux) to print BaseCertN's fields and compare them with the programs as `lean_link` does for the base. Tool, not a proof; best value.
2. **Interval and Taylor-model arithmetic** (REDUCTIONS 1, 20). This is "certified computation"; moving it to Lean is a large project.
3. **C6: foot points, admissible tuples, padding** (18, 19). The largest real mathematics left. Lean candidate: from `TipAdm` to "x within dg/cos(eta) of the base foot, abs(U-u) <= ..." and the ray version. Moderate, a few hundred lines [est].
4. **C7: arclength shift and tail of the sine series** (17). Moderate.
5. **Reflection in the zone** (3). Cheap: `SlabData` already has the reflection; state the zone clauses in y = 2l - x.
6. **Cell steps** (2, 4, 5, 6, 7, 8, 12, 15, 16): w decreasing, sg increasing, Uc <= table value on a cell, sums of cell bounds. Cheap: lemmas such as "Uc on [a,b] <= sqrt(CU/(w(b) sg(a)^a sqrt(sg(a))))", "zeta decreasing"; about 100 to 200 lines [est].
7. **Arith0, Arith4, FullNum, WtN, closing sums**: exact rational. Cheap: prove in Lean by `norm_num`/`decide` from the printed numbers; then they leave the premise. 179 slabs, or one tuple per group of slabs.
Closed since the last review: choice of ks, U and all regularity; the joint-sum argument for `the`.
Suggested order: 7, 6, 5 (cheap, shrink the premise), 1 (tool), then 3, 4.

## Fixes
- F-1 c4n.py or check2.py: assert l1/l_upper <= 1 + 1e-8 (or correct DESIGN.md item 2). The fact holds.
- F-2 WITN is not pinned and P2W is not in an aggregator or lake build (known to the author).
- F-3 only for a later replay from files: dyadic m in c6tip.json; state that MR component 3 = `M3_amended`.
- F-4 REDUCTIONS.md row 12: ks is now a formula; note the new `slack` clause and that the joint-sum step for `the` is gone.

## Not checked
Sup over all s by own code (single times only); slabs other than 2, 4, 18, 90, 180 for the U-clauses; the C6 inequalities themselves (only shape, sums and jumps); CoerCert, c1j, c3, c5, c7 again; a full re-run of c1.py; compile and axioms by me.
First version of w2_sup.py bounded abs(2k1^2+4k0k2) by separate absolute values and failed g2 on slabs 2, 18, 90 (688 against 573); that was my estimate, not the claim; the signed combination gives the table above.
