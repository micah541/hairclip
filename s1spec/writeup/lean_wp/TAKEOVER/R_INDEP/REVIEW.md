# R_INDEP: adversarial review of INDEP_CHECK (Dec 22, 2026)

Reviewer: Claude (Opus). Nothing outside this folder was changed. All runs were made in a scratch copy of the scripts.
Labels: [cert] = arb enclosure from the checker's code, [float] = double precision, [read] = checked by reading, [hand] = hand argument.

## Verdict

**The claim "1061/1061 PASS for Cert1L-Cert3L" is sound for the statements the checker evaluates.** No false row was found and no row passes for a wrong reason.
The headline is slightly too broad in three ways: the f3 it checks is not the f3 of step 4 (M-1), some clauses inside Cert1L-3L are not rows (M-2), and most result files were made by older versions of the code (M-3, closed here by a rerun).
Cert4 is outside the checker.

## Findings

### Major

**M-1. One f3 does not yet serve all four certificates.**
- Yes, Cert4 depends on f3. `Constraints S D` contains `ipRho (chi w) f3 = 0`, and that condition fixes the frame (alpha, lambda1, xi) at t1. Every clause of the hand-off refers to that frame.
- `hairclip_blowupPi` therefore needs one f3 (and one S) for Cert1L, 2L, 3L and Cert4Pi together.
- The checker uses its own adjoint function (eigenvalue -0.25615322053588). Step 4 uses the 3425 step-3 CAPD boxes (`step3/outA5.txt`, lambda = -0.25615322245775).
- The checker's f3 is not inside those boxes: at 128 of 3425 box midpoints, all with 31.57 <= x <= 34.25, it lies outside, by up to 89 times the box radius. For x < 31.57 it lies inside. One box also misses slightly in the first derivative. (`r_f3cmp.py`, own side [cert], midpoints only.)
- The difference is tiny in the relevant norm: 7.7e-7 on x < 31.5 and 4.7e-9 on x >= 31.5, against |f3| = 1.95e-2 (`f3eff.py`, [float]). But some f3 rows have relative room 2.5e-6 (`NumNl0.gq2.22`), less than the 4e-5 relative difference. So smallness alone does not transfer the rows.
- This is a missing link, not a sign that a premise is false: the original certificates cover the CAPD f3.
- To close it, any one of these is enough:
  (a) rerun the f3 rows of the checker (list below) with the CAPD boxes as the enclosure of f3;
  (b) change the checker's F on [31.5, 34.25] so that it lies in the boxes (Lean allows any C^4 F), then rerun the f3 rows and certify containment on whole boxes with the derivatives step 4 uses;
  (c) repeat the step-4 modulation solve and hand-off clauses with the checker's f3.
- f3 rows: `NumSpectral` theta, proj123, u3res; `NumMod` c0, c1, g33, gA, gB, nf3, u3; `NumModE0` both; `NumModFF` index 2; `NumNl0` rows that involve f3; `IsF3Def`.

### Medium

**M-2. Clauses of Cert1L-3L that are not rows.** From my own recursive enumeration (`cover.py`):
- `NumMod.EA0-2, EB0-2, SU0-2`: these follow in Lean from `NumModFF` (`Ge_fields_of_FF`, `SU_of_FF`; conclusions compared, [read]). They are still separate premises of the theorem, so the implication should be used or cited.
- `NumMod.SR0-2`: rest on the checked `kapR` integrals and one integration by parts. I re-derived it: the w'' coefficient is 2 f chi'' - 4 f' chi' + 4 phi' f chi', the same as `r2Coef`; boundary terms vanish because chi' = 0 at both ends [hand].
- `QLinkL.int_W_integrable`: a hard-coded PASS with a correct hand argument. The other hard-coded PASS, |chi'| <= 35/48, is exact and correct.
- Smoothness, integrability and measurability clauses (`NumModFF.f3c1`, integrability parts of `NumSpectral.u3res` and `NumNl0`), and `IsF3Def` itself: by construction only.
- 136 of the `NumUHair` rows compare a literal with itself, because `QHair` is a table of literals. The real content is in the `QLinkL` and `QLinkOuter` rows, which are computed.

**M-3. Reproducibility: closed by this review.** 38 of the 49 result files with code hashes (846 of 1061 rows) were produced with older versions of base.py, leanx.py, ad.py or chk.py. I reran every such row with the final code, 991 fields in all: all PASS, and no Lean literal differs (`cmp_runs.py`, `rerun.sh`). The other `NumNl0` fields already came from the final code. (My rerun of `nl0.py strip` also leaves 18 `sg`/`sm` fields UNDECIDED. That is the first, coarser method; their recorded PASS comes from the finer `strip5`, already run with the final code, which I did not rerun.) cells.json (25 rows) stores only hashes of the Lean files, not of the code; I reran it with the final code: 25 of 25 PASS. The rerun outputs should replace the old ones.

**M-4. Identification of S.** `Shrinker` leaves S free, and uniqueness is proved only in the checker's small Krawczyk box. The checker compared every 10th box with the step-1 curve. I compared all 7960: 0 outside [cert values at box midpoints]. So it is the same curve to the box width. A formal statement needs one of the two uniqueness boxes to contain the other solution.

### Minor

- m-1. About 60 literals (TipEncl, TipS, Arm*, GS2*, shell tables, `AGL`) are typed in the scripts, not read from Lean. I compared them with the Lean text and found no mismatch [read]. An edit in Lean would not be noticed.
- m-2. `coverage.py` matches names by regular expression only. It does not notice a weaker statement.
- m-3. A false lower-bound literal can crash the run (`MU1`, TypeError in chk.py) instead of giving FAIL. It cannot give PASS.
- m-4. The scratch profile (`prof.pkl`, `prof2.pkl`, `adj.pkl`) lies outside the repo, and result files do not pin `adj.pkl`.

## What was checked

**1. Coverage.** Recursive enumeration of all fields from the Lean text. Apart from M-2, every numerical field has a row. Ranges, closed endpoints, the break points x = 8, 16.25, 26, 30.25, 34.25, the alpha and w boxes, and `max`/`sqrt` forms agree.

**2. Fidelity.**
- Orientation, sigma = x + sigma_tip, cutoffs, weights, psi3, h2, f3, totS and the kernels agree with the Lean definitions [read].
- `leanx.py`: 18 precedence and arithmetic tests agree with Lean's rules. Integer literals are divided as reals, which is right because every such expression has type R. Division by zero raises an error or gives nan, never PASS.

**3. Rigor.**
- The S1 existence and tail argument, the Riccati certificate, and the LDL^T scheme with sup norms frozen at the upper corner are valid. Nonnegative coefficients are asserted at run time, for the HJW parts too.
- The 17 `NumE0T.cf` rows whose own coefficient exceeds the literal are legitimate. The Lean inequality is about the sum of the monomials, and excess is moved only to monomials that bound it on |h0|, |h1| <= 0.01 with the same power of h2.
- UNDECIDED rows became PASS only through a finer method with the same literal. No FAIL was overwritten.

**4. Sensitivity.**
- 15 literals were set to false values: thOmega, SB, R143, GABN, NH2R, m00, MU1, CF3, IR_d300, C_eta, Kraw_22, ramp_a0, Feps2_0, cell U, HJW r1. None passed: 11 gave FAIL, MU1 stopped the run (m-3), and thOmega, U and r1 were not proved.
- Values that were lowered but still true (SB, CF3, IR_d300, MU1, cell U = 0.03) did pass, as they should.
- 3 objects were changed: psi3 x 1.001 (23 FAIL), d300 x 1.001 (FAIL), c300 x 1.5 (stopped by the self-test). A 1% change of c300 was not noticed by the `cf` rows, because their room is larger than that.

**5. Third route [float].** 45 rows, theta, 4 cell bounds and 2 HJW boxes were recomputed; the 45 rows and theta without any checker code (`bvp.py`, `third.py`, `third2.py`): S1 by collocation, integrals by Gauss quadrature, the adjoint function by collocation, theta and q2lead by a Ritz method, kernels by direct maximisation. The cell and HJW maxima (`cells3.py`) use the checker's Lean translator `leanx.py`, but not its proof method.
- All satisfy the Lean literals. Smooth rows agree with the checker to 1e-10 or better; sup rows lie below its upper bounds, as they must.
- theta: the Ritz supremum is -0.048907; Lean needs -0.03125.
- Cells: the float maximum of (totS + F0)/L is 0.0299270 on cell 0 (U = 0.0304270) and 0.0067482 on cell 5 (U = 0.0072481). The HJW march maximum is 0.0133740 (r1 = 0.0138714). The room is about 5.0e-4 each time (3 march cells, the A15 anchor, both HJW boxes).

## Premises not independently confirmed

1. All of `Cert4_Step4HandoffPi`.
2. That one f3 satisfies Cert1L-3L and Cert4 (M-1).
3. That the checker's S is the S of step 4, beyond agreement within the CAPD boxes at midpoints (M-4).
4. `NumMod.EA0-2, EB0-2, SU0-2` (Lean implication from checked rows) and `SR0-2` (hand integration by parts).
5. Regularity, integrability and measurability clauses: `f3c1`, `IsF3Def`, `u3res` and `NumNl0` integrability, `int_W_integrable`.

# Delta check (Dec 22, 2026, late evening)

Object: round 2 of INDEP_CHECK (REPORT.md, `out/`, `PIN_LIST.json`, code version 4b74fc03ccb2). All runs in a scratch copy; nothing outside this folder was changed.

## Verdict

**M-1 and M-4 are closed. All 1064 computed rows come from one code version, and the reruns give the same values.** I found no error. What is left is hand work and wording, listed at the end.

## 1. M-1: the f3 of step 4

**Confirmed: the f3 now used is the f3 in Cert4's constraint.**

- *Data.* `inA5.txt` gives exact doubles ws0..3 at sigma = 32 and lamt = -0.2561532224577463 (`slowLAMT`). The equation in `gen_hs3.py` is the adjoint equation of the checker. Given S, this is a linear initial value problem, so there is no free scale.
- *Third route* (`f3third.py`, 120+ digits, own integrator, no checker code; [float] in the sense that truncation is not bounded). I solved the same problem and wrote `f3Of` myself from `F3Def/Def.lean` and `Bump.lean`. Result: a = 2.99048e-15, b = 7.69814e-15, the checker's values.
- *Same cut-off and bumps.* The report calls this point "read only". It is now tested: I ran step 4's own generator `ibp_boxes.boxes()` unchanged and compared chi f1, chi f2, chi f3 and rho with the Lean formulas at 3 points in each of the 3425 boxes. All lie inside (largest distance 0.93 of the box radius). The bump polynomials, T0, LB = 4 and the formulas for a and b agree term by term [read].
- *How step 4 uses it.* `h1.py` (`ift_pass`) and `ift.py` sum rho dX * w * (chi f_j) over these boxes. This is `Constraints S D`: weight rho, half line [0, 32 - sigma_tip], one factor chi from w~ and one inside f_j [read]. The box lengths add up to 32 - sigma_tip within their radius.
- *Bumps in step 4* enter as balls with |a| <= 9.1e-8 and |b| <= 2.6e-7. The true values are 1e-15, so they are covered.
- `step3nl/.../ibp_boxes.py` (used by step 4) and the `step3nl_v4c` copy are byte-identical.
- The containment over whole boxes [cert] is the checker's `f3cmp.py`; rerun, same result.

## 2. M-4: S is the step-1 curve

**The argument is right, and the inclusion goes in the needed direction.** Step 1 gives a decaying solution in its box. `s1link.py` shows that every decaying solution in that box lies in the box of `prof.pkl`, and `proflink.py` that it lies in the box of `prof2.pkl`. The rows hold for every start value in those boxes, so they hold for the step-1 curve.

- *Cone lemma.* I re-derived it. `cone.py` checks symbolically the system for y, C u0 = -u0, and the symmetric part 1/2 on the complement. The two differential inequalities, the bound on |y1+y2| and |y2+y3|, and the bound on |u| from the first or third component hold on 200000 random states. Both conditions improve as q grows, and q' = 1 + kp > 0.
- *Newton step.* The scale a is one fixed unknown number for the solution in question, so leaving out its derivative is correct. The Jacobian is taken over the whole box; |z - c + YF| <= C/(1-C) |YF| is right. Sub-boxes are dropped only when the enclosure misses them.
- *Taken from `s1_proof.tex`.* Existence in the box k0 in [1.539789, 1.539858], D in [2.500798, 2.500813] (Theorem 1), decay (Prop. 2) and |p| <= 1.01e-3, |kp| <= 1e-3 for sigma >= 8. From the radii in Prop. 2 I get |p| <= 1.00497e-3, |k| <= 1.6e-4, |kp| <= 1.6e-7 [hand]. The numbers are used correctly. The step-1 theorem itself (CAPD shooting) was not checked here.

## 3. Frozen scripts, f3 rows, reruns

- `hashes.py`: every pin in `PIN_LIST.json` and every code, data and Lean hash inside the 44 versioned output files matches the present files. One `code_all`. (My script prints 3 mismatches because it looks for the data files under a wrong path; `prof.pkl`, `prof2.pkl` and `adj4.pkl` were then hashed separately and match.)
- f3 rows were recomputed: 13 of 23 rows in `f3_mod`, 15 of 33 in `f3_ff` and all `NumNl0` rows have new values. The unchanged rows in those two files do not involve f3 (all concern f1, f2 only). `theta` has no stored value, but its cell count changed (2192 to 2193, from the new break point). No row is missing; the only status change is `int_W_integrable`, PASS to HAND.
- Rerun: `f3orig`, `f3cmp`, `f3 mod`, `f3 ff`, `theta`, `e02 gard`, `nl0 lin`, `proflink`, `s1link`. All PASS, every stored bound identical, and `adj4.pkl` is reproduced exactly.
- Minor (d-1): `proflink.py` is not in the script list behind `code_all`; it was added after the freeze. It is in `PIN_LIST.json` and is older than its output, so nothing is wrong.

## 4. negtest.py and litcheck.py

- `negtest.py` passes. It is a small test: 4 synthetic cases for `sup1` and `row` only. It does not test the other bounding routines (`tint`, cells, theta, sweeps). For those the evidence is the 15 falsified literals of round 1.
- `litcheck.py` passes and works. I changed the Lean text in a copy (`pertlit.py`): 57 to 58 in `ArmEndS`, the last digit of T0, the last digit of `tipLo`, and a bump coefficient. Each change was reported. A change in a comment is ignored, as it should be.
- Limits (d-2): "compares exactly" is not quite right. Row values are stored with 18 digits and compared to 1e-16 relative; the 12 constants are compared exactly. Retyped formulas and box sizes are protected only by the snapshot: after `--write`, the changed bump coefficient passed. The snapshot shows later changes. It does not prove that the first transcription was right; that rests on reading (done in round 1) and, for f3, on section 1.

## 5. Premises of Cert1L-3L that are hand or not independently confirmed

**No computed row, by hand**
1. `IsF3Def`: F is C^4 near [0, 32 - sigma_tip] (linear equation with smooth coefficients).
2. `QLinkL.int_W_integrable`: two explicit exponential tails. I agree with the argument.
3. `NumModFF.f3c1`, and the integrability clauses in `NumMod.u3` / `NumSpectral`, `NumNl0`, `NumEIT.hd_*` and `ChartNum`: continuous or piecewise smooth integrands on bounded intervals.
4. `NumMod.EA0-2, EB0-2, SU0-2`: Lean lemmas from the checked `NumModFF` rows.
5. `NumMod.SR0-2`: checked integrals plus one integration by parts (re-derived in round 1).

**Computed, with a hand reduction that has only been re-read, not formalised**

6. `NumSpectral.theta` (integration by parts and Riccati argument), `NumNl0` (second-order reduction), `CellsCert` and `HJWCertN` (scaling for the outer region), sweep tails, monotonicity in |alpha|, and the sum argument for 17 `NumE0T.cf` rows.

**Common assumption of all profile rows**

7. Existence and tail bounds of S1 from `s1_cap/s1_proof.tex` for the link to step 4, the cone lemma (re-derived here), and the dictionary p(0) = -D, T(0) = -i, x = sigma - sigma_tip.

No numerical premise of Cert1L-3L is left without an independent evaluation. Items 2 and 3 of the round-1 list ("one f3", "same S") are removed. Cert4Pi is still not covered by this checker.
