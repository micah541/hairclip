# Kill check K-A: coercivity by pointwise matrix inequalities (Riccati tables)

Unit P2KA, Dec 23. Labels: [cert] arb with outward rounding; [float]; [est]; [hand] proof by hand; [sym] sympy identity.
Not reviewed by anyone else. The certified statement is about the stored step-4 base curve, not about the true flow.

## Result: PASS
Form: P2NEW/FORMS.md version 2, in one line: for every tau in slabs 2..180 and every odd u supported in [0, 1.9 ell],

    <Lu,u>_w + (1/20) int_0^35 w u''^2 + (1/2) int_35^oo w u''^2 + r0 |u|_w^2  <=  8 <xk,u>_w^2 ,      r0 = 3/50.

(The stronger reserve starts at 35 here, FORMS asks for 40.)

| | value |
|---|---|
| slabs certified at r0 = 0.06 | 179 of 179 (2..180), whole slab in time, x from 0 to 1.9 ell with reflected base, k = 0 beyond [cert] |
| highest rate of the same tables on x <= 35, slab 2 / 20 / 80 / 180 (steps of .001; outer zone run only at .06) | 0.069 / 0.071 / 0.061 / 0.063 [cert] |
| tables | **12** (4x4, piecewise polynomial in x) |
| time pieces | 466 in total, at most 8 per slab |
| 4x4 interval tests | 97,189 on [0,35]; 1,073,333 on [35, 1.9 ell] (crude uniform cells; can be reduced a lot [est]) |
| time, memory | about 10 min, one process, below 200 MB |

Kill limits were: rate 0.03 and about 60 tables.

## 1. The lemma
Full statement and proof: LEMMA.md [hand]; both algebraic identities: scripts/sym.py -> out/sym.txt [sym], residuals 0 and 0.
In words: put a = sqrt(w) u, b = sqrt(w) u', Vt = sqrt(w) int k'''u, G = int w x k u. If a symmetric 4x4 matrix function W(x) satisfies the matrix inequality N(x) >= 0 at every x
(N contains W', W, the base jets, and a rank-one term from completing the square in u''), if W_bb(0) >= 0, and if at infinity W - (cx-Q)/2 e_a e_a^T <= diag(0,0,0,K), then the
inequality above holds for all u. The non-local term is a state with its own ODE. The unstable scale mode is not removed by a constraint: G is a state whose end value is paid with weight K,
and K is exactly the strength of the feedback in the scale law.
Known-answer test: 7 cases, critical values agree to 4e-3 (out/selftest.txt) [float].

## 2. What is stored, what is checked
- out/tables.json: 12 tables, at the ends of slabs 5, 10, 15, 20, 25, 31, 38, 47, 60, 80, 180 and the start of slab 2. Each: 70 x-cells [n/2,(n+1)/2] on [0,35], 10 entries, value at 71 nodes plus
  5 bubble coefficients per cell, integers / 2^30. About 29 kB per table, 345 kB in total. Same shape as ThetaL.RTab with 4 states.
- Between two table times: W = (1-t) W_n + t W_{n+1}. t is a multiple of 1/64, one value per time piece. No continuity in tau is needed.
- scripts/cert.py, run.py: N > 0 on [0,35] by LDL^T of the interval matrix; base jets as intervals from the stored element polynomials; whole slab in time; x and time split adaptively.
- scripts/outer.py: [35, 1.9 ell] with an explicit formula for W and the reflected base beyond ell; then k = 0. Four time pieces per slab.
- Independent comparison of the certified N with the floating-point N: scripts/xcheck.py, out/xcheck.txt.

Checks done:
- Q(35) of all 179 inner runs lies in [0.5623, 0.6556], inside the ball 0.61 +- 0.06 used outside [cert].
- Certified N against floating-point N: difference <= 8.7e-8 on slabs 2, 20, 80, 180.
- Reruns: tables.json, inner.jsonl, outer.jsonl byte-identical (sha256 3aee5f75..., ee8c06cf..., 045d8e6f...).
- Negative tests all fail as they should: rate 0.08 on slabs 2 and 180; one table node changed by 0.02; base curvature times 1.03; wrong neighbour table. The control passes.

## 3. How far one table reaches
out/extra.txt (b) [cert]: one table without mixing at rate 0.03 covers 1-2 slabs early, 3 at slab 60, 7 slabs around 80, 40 slabs at the end; at 0.06 almost nothing early.
Without mixing (one table per time piece) about 38 tables at rate 0.03 [float], out/frozen.txt: also below 60, so mixing is a convenience, not a necessity, for the 0.03 limit.
With mixing of two neighbours 12 tables are enough at 0.06; fewer tables, [float] only (weaker reserve of FORMS v1 in the outer zone): 7 tables give min rate 0.059, 5 tables 0.039.

## 4. Form of the Lean premise
    RiccatiCert := for each time piece (466): (table index n, t) and for each x-cell: 0 < d1, 0 < d2, 0 < d3, 0 < d4
where d1..d4 are the LDL^T pivots of an explicit 4x4 matrix built from (i) rational table entries, (ii) interval bounds of k, k', k'', k''', Q, c on the cell. No quantifier over functions.
Best split: BaseNum (bounds of the base jets on cells: external, or kernel-checked from the element polynomials) + a purely rational check that could run by `decide +kernel` [est, not tried].
Lean pieces needed: the lemma (IBP, completing the square, limit at infinity), the weight, bubble polynomials (ThetaL has the pattern), outer-zone formula. KC4 of P2NEW/KC_UNITS.md.

## 5. Findings
1. PLAN section 5 has a slip: the end condition at the tip is W_bb(0) >= 0, not W_aa(0) >= 0. (The wrong feedback sign of PLAN section 0 was found by P2NEW already.)
2. A weight that vanishes at a finite point (zeta^2 w) cannot be treated by a pointwise certificate near its zero. The cut-off has to stay a separate error term, as in P2NEW/PROOF section 4.
3. The last state (G) has the tightest budget early: int w x^2k^2/N_aa over [35,oo) uses 1/W_GG(35) - 1/K ~ 0.4 at slab 2. It passes, but this fixes K = 8 (a smaller K would need new tables).

## 6. Not finished
- The hand lemma assumes decay or compact support at infinity; the cut-off commutator, the moving cut-off, the residual and the nonlinear terms are P2NEW's part and are not certified here.
- The base jets are read by project code (STEP4_RECHECK/mybase.py for x <= 35; t6/base.py with the v42 tip knots outside). The two readers share the stored data.
- On x >= 35, Q(35) is taken as 0.61 +- 0.06; it contains the certified Q(35) of every inner run (section 2).
- No Lean was compiled. No second implementation of the 4x4 check in exact rationals.

- The step-4 readers may have refreshed python cache files (*.pyc) under /home/claude/s1spec/step4; no data file was written there.

## 7. Reproduce
    python3 -I scripts/mktab.py out/tables.json      (needs scripts/jets.py run once; float design, scratch pickle)
    bash scripts/all.sh out                          (about 10 min, one process)
    python3 -I scripts/extra.py ; scripts/xcheck.py ; scripts/selftest.py ; scripts/sym.py
