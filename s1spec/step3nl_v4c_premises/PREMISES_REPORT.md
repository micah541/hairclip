# Premise certificates without a producer (Dec 21, 2026)

**Result: 76 certified rows, 0 failed. No Lean literal needs a change.** Not pinned yet.
[cert] = python-flint arb at 128 bits (outward) or exact rationals. Comparisons with the Lean literals are exact (Fraction).
Each script first asserts that the Lean statement text it certifies is still in the source.

Run: `run_all.sh` (double run identical, one process, nice 19, 800 MB watchdog, peak 154 MB, about 10 s per run).
Outputs `out/s1_arms.json`, `out/step4_clock.json`, `out/misc_checks.json` (args block, input sha256, unpinned inputs listed); second run in `out_run2/`.

## Certified
| structure | fields | tightest room (relative unless noted) | object and domain |
|---|---|---|---|
| TipEncl; ttLo, ttHi | 4 | 5.7e-14 absolute (tipHi) | CAPD return-time bracket `curve_br2.txt` |
| TipS | 5 of 5 | X0 <= 10.2491: 2.2e-6 | CAPD state at the axis crossing; turning = 3.43242 |
| ArmEndS | 2 of 2 | 57.7509 against 57: 1.3% | x = 60, tail theorem |
| ArmRampS | 3 of 3 | cos >= 0.99: 1% (12.7510 against 13.25: 3.8%) | [0,15] by row hulls, [15,60] by the tail theorem |
| ArmCoreS | 4 of 4 | position 9.2e-10 against 1e-3 | [28,60], tail theorem |
| GS2Cells | 1 | 5.38971e-4 against 5.40e-4: 0.19% | [0,8], closed cells <= 1/256, C^4 psi3/h2 |
| GS2Sups | 8 of 8, k rows included | psi3': 83.3182 against 83.4: 0.098% | [8,16.25], [16.25,60], [0,60] |
| NumModFF agC, agS | 2 (C^4) | agC 3.3e-4; agS essentially 0 against 0.0169 | [0,xChi0], [xChi0,xChi1] for every sigma_tip in the bracket |
| Step4HandOff numbers | 4 rows | lambda1 <= 6.740068e-5 against 6.75e-5: 0.147% | every time in slab 180; also t1 >= 4.5978, lambda1 >= 6.4920e-5 |
| LaunchLink c2, c3 | 36 (18 cells each) | c2_200_220: 1.0e-11 (bisection stops once a cell passes, so this is not the true room) | the full sup over [a,b] x [28,60], y_c included |
| Cells.lamtAbs | 1 | 8.8e-8 | against the exact slowLAMT |
| NumEIT hd_A0, hd_B0, hd_EA1 | 6 integrals | 2e-16 (literals are one ulp up by construction) | explicit step majorant, boxes checked to cover [16.25,57] |

Method for S1. x in [xa,xb] and sigma_tip in its bracket give a tau interval; the hulls of all certified CAPD rows meeting it bound the state. Rows are checked contiguous on
tau in [-5, 10.249]. For sigma >= 13 the step-1 tail bounds are used; they decrease in sigma. The angle to the ray is at most k_b/mu. So all S1 rows are for the true S1.
Exact check: the numbers in `SDDef/Data.lean` equal those of `c4fun.py` (coefficients, breakpoints, STIP, LAMT). Bounds for psi3 and h2 come from c4fun's jets;
that its formulas are Lean's psi3C/h2C is by code reading.

The launch rows no longer rest on the two hand facts of R_QH F-2: 1/W is convex with critical point ln(1.5)/2 (two lines, in the script), and D, phi are decreasing (in Lean).

## Qualitative or structural: no numerical certificate, reasons only
- **NumEIT hd_*, integrability.** The majorant is a step function on finitely many boxes; W and PhiH are continuous. So both products are interval integrable. That each box value bounds the coefficient is the pinned `c2_t3d` stage plus the V-1 slivers (its `all_needed_ok` is asserted here).
- **NumModFF.f3c1.** f3 is C^3, by the construction in F3Def (`f3Reg_of_def`), given `IsF3Def`.
- **u3 integrability.** u3 uses f3 up to fourth order; f3 is C^4 off a finite set with bounded one-sided jets, rho is continuous, so rho u3^2 is bounded and piecewise continuous.
- **IsF3Def.** F solves a linear ODE whose coefficients are smooth along S1; it is C-infinity on its interval, and extends past both ends because S1 does. Hand step.
- **EA/EB rows "for all C^1 w".** Weighted Cauchy-Schwarz from the fixed-function norms, which need the agC, agS bounds certified here. The norms belong to the C^4 re-pad stage.
- **MODA = 25.** A chosen constant, not a claim about S1. Tag kind `a` is right; the source citation can stay or be dropped.
- **Step 4.** The rows here concern the certified numerical solution and its modulated frame. That these are the Lean gamma and P1 is the hand argument C-1. `t < Tstar`, charts, h1-h5 and HandOffFar are not treated.

## Not covered
- CellsCert and HJWCertN (excluded), all rows of the re-pad stage, h1-h5 transfer constants.
- ChartNum, NumE0N, the quadratic part of NumNl0: status P or T in the audit, not redone.

## Records owed
- Pin this stage, and with it the unpinned inputs: `s1_tight/curve_br2.txt`, `c4_hardy.json`, and the Lean sources read. `t1clock.json` is pinned in the closed 34-stage manifest only.
- `out/PROPOSED_TAGS.txt`: 74 tags, not applied. A trial read by `numerics_table.py` on a stub Lean file: 74 OK, 0 FAIL. For agC and agS the declaration contains `1 - AGL`, not the number, so the tool would need the number in the text.
- These tags replace the four README citations, the two of `s1chart.py`, and those of `constants.py` and `exp(lnlam.1)`.
