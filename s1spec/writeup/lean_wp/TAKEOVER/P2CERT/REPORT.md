# P2CERT: certificates of the new P2 proof (Dec 24)

Statements: `P2NEW/CERTS_v3.md` (v3.2). Base: `BASE.md`. Closing check: `scripts/check.py` -> `out/check.json`. All numbers [cert] unless marked. Unreviewed.
Every certificate: python-flint arb, whole slabs in time, two byte-identical runs, a negative test that is rejected.

| | statement | certified | need | room |
|---|---|---|---|---|
| C0 | steps > 0; max l / min l per slab | .2608; 1.03851 | > 0; 1.05263 | 1.014 |
| C1(1) | \|κ^(j)\| sg^((j+1)/2), j = 0..4 | at box centres (lower bounds of the true sups; every box is proved below the need): 5.6018, 10.3026, 31.5637, 387.70, 2753.4; true sups of j = 1, 3 are ≥ 10.31059, 387.7107 (R_P2CERT) | 5.61, 10.4, 31.6, 392, 2770 | 1.001-1.011 |
| | \|(κ²)^(j)\| sg^((j+2)/2) | 31.380, 71.142, 260.56, 4287.5 | 31.5, 71.3, 262, 4340 | 1.002-1.012 |
| C1(2) | weight slopes | .932, 1.497, 2.182; 1.803, 2.469, 3.139 | .94, 1.5, 2.2; 1.81, 2.47, 3.2 | 1.0004-1.02 |
| C1(3) | damping inequality, largest value of the tested difference (as scaled in c1.py) | -.0167 (slab 2) | < 0 | |
| C1(4) | norms κ', xκ, κ, κ'', xκ''''+4κ''' | 61.58, 1.8811, 1.7475, 3.5310, 2.4983 | 62, 1.9, 1.75, **3.55**, 2.5 | 1.0007-1.01 |
| C1(5) | c~ | .25000615 | 1/4 | |
| C1(6) | joints (178): \|θ\|_w, \|κ'''\|_om, l | 6.2e-33, 6.7e-29, 6e-74 | 1e-30, 1e-15, 1e-30 | 160 |
| C3 | residual | 4.575e-14, 1.224e-14, 2.584e-8 | 4.6e-14, 1.25e-14, 2.7e-8 | 1.0056, 1.021, 1.045 |
| C4(1,4) | level 0, 179 slabs: P, Q, Φ | .01806, .02210, 3.733e-26 | .02, .025, 4.12e-26 | 1.107, 1.131, 1.103 |
| C4(2) | level-4 form [exact rationals] | 1.8894e10 + 1.0e8 = 1.8994e10 | 2e10 | 1.053 |
| C4(3) | nonlinear sources, cell by cell | 1.98e-11, 3.39e-11, 4.63e-6, 1.12e-7, 2.74e-5; f = 2.506e-15 | 1e-10, 1e-9, 1e-3, 1e-3, 1e-4; 3.4e-15 | ≥ 1.35 |
| C4(5) | closing | N0 1.01494e-12, N4 1.1915e-6 | 1.1e-12, 1.5e-6 | 1.083, 1.259 |
| C5 | Σ∫λ⁴; min λ | 7.48675e-6; 6.49201e-5 | 8.074e-6; 6.4e-5 | 1.078; 1.014 |
| C7 | N0, N4, length, angle | 8.01e-15, 3.08e-10, 3.1e-17, 5.1e-19 | 1e-14, 1e-8, 1e-16, 1e-15 | 1.249, 32, 3.3, 2e3 |
| C6 | clauses of `P2T/Cert.lean`, `Norms.lean` | table in CERTS_v3, C6 | | ≥ 2 except below |

## C6: one clause of the Lean text does not hold with these norms
`RayCert.h3`, j = 3 (θ''' bounded pointwise): 3.03e-4 against 1e-5. With θ''' - θ~''' kept in L2 of the window: 4.08e-6, room 2.45. Exact replacement text: CERTS_v3, C6. **Unit P2T has to change `RayCert` (and carry the n₃ norm in `Near`).** Until then C6 is not certified as typed in Lean.
All other clauses hold as typed. Rooms below 2 there: α 1.33 and λ 1.040; both are values of the base itself.

## Requests to unit P2L1 (from C4)
K' = 10; `LamD` := √w(l)(μ + 1000 d_e) and "2/1000" in `hhOf`; t2 = s2 + f + d1 s1. With the definitions as they were on Dec 24 08:00 level 0 does not close (room about .7 [est]).

## Rooms below 1.5 and what would help (the repairs are proposals, not tested)
- C1, C3, C5, C0: exact properties of the base; the needs were set just above them. They have no error in the solution. More room = larger needs, which costs C4 (level 0: 10 %, level 4: 5 %).
- C4(1,4) 1.10: comes from the coercivity reserves .08 and .05 (C2). Repair: a smaller time piece at slabs 2-6, or a larger r0 in C2.
- C4(2) 1.053: rational form with global constants. Repair: K3, K4 only on x < 16 instead of everywhere.
- C4(5) N4 1.26, N0 1.083: driven by C3. Repair: a higher-order base in slabs 2-3.
- C7 N0 1.249: dominated by the stored end data of P1.

## Comparison with the earlier [float] values
C1, C3, C5, C7 agree to the digits printed there, with two exceptions: C1(1) was missed at the closed end 1.9 l of slab 2 (2 %, found by the review), and |κ''|_om was assumed ≤ 3.5.
C6: the sums of BUDGET_v2 used old outputs over larger frame boxes; the new values are smaller (√Λ 2.63e-9 against 2.29e-8; float value at the centre 6.6e-10).

## Errors found on the way
- First C6 tip run: the Λ integrand was NaN (power of a ball containing 0) and was printed as 0, so the clause passed wrongly. Fixed; `up`/`dn` in `c6base.py` now refuse non-finite numbers, and `check.py` searches the C6, C4a and C1 outputs for "nan".
- The first negative test of c6ray (α + 1e-6) was too weak and passed; replaced by α - 2e-5.
- The negative test of C0 stops with an exception (negative step), it does not reach a false flag.

## What this rests on
- C6 uses the enclosure of S1 and f3 of `TAKEOVER/S1LINK` (`base.py`, `prof_sf1.pkl`, `adj4.pkl`); that unit is unreviewed.
- C2 is not part of this directory. The time derivatives of the base (unit T) and the reading check of `base.py` against `P2K/Base.lean` are open.
- Mathematical reductions used inside the programs (written in the headers of the scripts) are by hand.
