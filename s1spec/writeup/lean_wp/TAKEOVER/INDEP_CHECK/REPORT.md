# INDEP_CHECK: independent interval check of the numerical premises of `hairclip_blowupPi`

Scope: `Cert1_ShrinkerS1L`, `Cert2_LinearCoercivityL`, `Cert3_PointwiseTablesL` at `D = slowData6F S slowLAMT f3`. Cert4 is not covered.
The statements were read from the Lean text; the own value of a field was always computed first. One original script was read afterwards in round 1 (`cubic_E0fine.py`, to explain the split of `NumE0T.cf`), and in round 2 the scripts that define step 4's f3 (list in `LOG.md`); no code was reused.
Round 2 answers the review `../R_INDEP/REVIEW.md`. Every row below comes from one code version (`code_all` in `out/SUMMARY.json`; hashes in every output file and in `PIN_LIST.json`). All values are certified (python-flint arb, outward) unless marked otherwise.

## Result

**1065 rows: 1064 PASS, 0 UNDECIDED, 0 FAIL, 1 HAND.** (A row is one Lean inequality or one part of it.)

| Lean structure | PASS | UNDECIDED | FAIL | smallest relative room of the own bound |
|---|---|---|---|---|
| `ArmCoreS` | 4 | 0 | 0 | 1.0e+00 (`|rayY(Gamma)-(x-yShift)|`) |
| `ArmEndS` | 2 | 0 | 0 | 1.3e-02 (`rayY(Gamma 60)`) |
| `ArmRampS.rayY(Gamma)<=13` | 1 | 0 | 0 | 3.8e-02 (`rayY(Gamma)<=13.25 on [0,15]`) |
| `ArmRampS.rayY(T)>=0` | 1 | 0 | 0 | 1.0e-02 (`rayY(T)>=0.99`) |
| `ArmRampS.|rayH(T)|<=0` | 1 | 0 | 0 | 1.0e+00 (`|rayH(T)|<=0.1`) |
| `CellsCert` | 21 | 0 | 0 |  |
| `ChartNum` | 56 | 0 | 0 | 4.4e-06 (`shell.EQ4`) |
| `DProfFacts` | 12 | 0 | 0 | 3.2e-06 (`core[2]`) |
| `DProfFactsC(-sigmaTip)` | 12 | 0 | 0 | 3.2e-06 (`core[2]`) |
| `FluxShellNum` | 41 | 0 | 0 | 8.3e-07 (`z4`) |
| `GS2Cells` | 1 | 0 | 0 | 1.4e-03 (`GS2Cells`) |
| `GS2Sups` | 8 | 0 | 0 | 9.8e-04 (`|psi3'|`) |
| `HJWCertN` | 4 | 0 | 0 |  |
| `LaunchLink` | 36 | 0 | 0 | 1.4e-08 (`c2_c200_220`) |
| `M-1:` | 2 | 0 | 0 | 1.9e-02 (`M-1: normalisation, <g0,f3> in [g33Plo,g33Phi]`) |
| `NumE02T` | 16 | 0 | 0 | 6.0e-06 (`far NF6 (d300)`) |
| `NumE0N` | 4 | 0 | 0 | 2.1e-05 (`gabn GABN`) |
| `NumE0T` | 178 | 0 | 0 | 1.7e-13 (`drift CA1`) |
| `NumEIT` | 93 | 0 | 0 | 1.1e-08 (`IR_d300`) |
| `NumEIT.hd_A0` | 2 | 0 | 0 | 9.6e-01 (`hd_A0.hA0`) |
| `NumEIT.hd_B0` | 2 | 0 | 0 | 9.7e-01 (`hd_B0.hB0`) |
| `NumEIT.hd_EA1` | 2 | 0 | 0 | 8.8e-02 (`hd_EA1.hEA1`) |
| `NumEIW` | 43 | 0 | 0 | 4.3e-16 (`KWIR`) |
| `NumFab` | 32 | 0 | 0 | 1.8e-08 (`ramp_a0`) |
| `NumFabL2` | 24 | 0 | 0 | 1.8e-07 (`ramp_a4`) |
| `NumForc` | 3 | 0 | 0 | 3.5e-14 (`I_int`) |
| `NumForc2` | 1 | 0 | 0 | 3.5e-05 (`Feps2_2`) |
| `NumGard` | 3 | 0 | 0 | 2.2e-05 (`R143`) |
| `NumMod` | 16 | 0 | 0 | 3.4e-09 (`m00`) |
| `NumModE0` | 2 | 0 | 0 | 3.2e-02 (`qfull`) |
| `NumModFF` | 35 | 0 | 0 | 1.9e-04 (`agC`) |
| `NumNl0` | 7 | 0 | 0 | 1.7e-01 (`lin2`) |
| `NumNl0.gq0` | 6 | 0 | 0 | 1.1e-06 (`gq0.22`) |
| `NumNl0.gq1` | 6 | 0 | 0 | 4.5e-06 (`gq1.22`) |
| `NumNl0.gq2` | 6 | 0 | 0 | 1.6e-06 (`gq2.22`) |
| `NumNl0.mc0` | 3 | 0 | 0 | 2.7e-05 (`mc0.M3`) |
| `NumNl0.mc1` | 3 | 0 | 0 | 2.0e-05 (`mc1.M3`) |
| `NumNl0.mc2` | 3 | 0 | 0 | 9.8e-06 (`mc2.M3`) |
| `NumNl0.sg0` | 6 | 0 | 0 | 3.0e-02 (`sg0.11`) |
| `NumNl0.sg1` | 6 | 0 | 0 | 2.9e-02 (`sg1.11`) |
| `NumNl0.sg2` | 6 | 0 | 0 | 1.8e-02 (`sg2.11`) |
| `NumNl0.sm0` | 3 | 0 | 0 | 3.5e-02 (`sm0.M1`) |
| `NumNl0.sm1` | 3 | 0 | 0 | 3.4e-02 (`sm1.M1`) |
| `NumNl0.sm2` | 3 | 0 | 0 | 2.2e-02 (`sm2.M1`) |
| `NumOuter` | 2 | 0 | 0 | 1.0e-03 (`sup_rho`) |
| `NumOuter0` | 2 | 0 | 0 | 3.5e-04 (`cls01_sup_w`) |
| `NumOuter1` | 5 | 0 | 0 | 1.7e-04 (`cls12_sup_w`) |
| `NumOuter2` | 14 | 0 | 0 | 3.6e-08 (`sup_e2_over_theta`) |
| `NumRamp0` | 8 | 0 | 0 | 2.2e-05 (`q_0_0`) |
| `NumRamp1` | 12 | 0 | 0 | 2.7e-06 (`cls13_data_3_2`) |
| `NumRamp2` | 25 | 0 | 0 | 2.7e-06 (`cls24_data_2_2`) |
| `NumRampAux` | 5 | 0 | 0 | 5.0e-05 (`infl_0_0`) |
| `NumRampAux2` | 3 | 0 | 0 | 2.5e-04 (`infl_tab_2_1`) |
| `NumSliver` | 4 | 0 | 0 | 6.2e-06 (`G0`) |
| `NumSpectral` | 6 | 0 | 0 | 5.1e-07 (`nf12`) |
| `NumUHair` | 144 | 0 | 0 | 9.7e-31 (`ell1_lo`) |
| `NumUprof` | 3 | 0 | 0 | 2.7e-15 (`U_350`) |
| `NumZone` | 1 | 0 | 0 | 2.9e-03 (`Ycoef_250_350_lvl1`) |
| `NumZone2` | 1 | 0 | 0 | 7.8e-03 (`Ycoef_250_350_lvl2`) |
| `QLinkL` | 71 | 0 | 0 | 1.3e-22 (`Gamma1_Theta`) |
| `QLinkOuter` | 21 | 0 | 0 | 3.1e-08 (`Ko_22`) |
| `S1` | 2 | 0 | 0 |  |
| `ShellProfNum` | 9 | 0 | 0 | 3.9e-03 (`Pint[0]`) |
| `TipEncl` | 2 | 0 | 0 | 1.8e-10 (`hi`) |
| `TipS` | 5 | 0 | 0 | 2.2e-06 (`X0_le`) |


Of these, 1060 PASS rows are premises of the theorem and 4 are the link rows for f3 and S (next sections). Except for the row now marked HAND, every row has the same status as in round 1.
No FAIL and no convention mismatch was found.

UNDECIDED means that the own enclosure was too wide; it says nothing against the Lean value.

No row is open.

## Objects

- **S1** (`prof.py`): own Taylor integration of k'=m, m'=p/4, p'=-kq, q'=1+kp from the tip, order 100 and 1000 bits (second run: order 165, 1200 bits, used for ChartNum; the two agree, `cmp_prof.py`), step 1/16, to x=80. Existence of the ray solution near the approximate (k0, D) by an own Krawczyk step with a cone argument at the far end.
  Signs fixed by the ODE and T(0) = -i: p(0) = -D, k(0) > 0.
  D = 2.500806276619851491669623783564578513, k(0) = 1.539820637871968101119078462353866994, sigma_tip = -2.249077651121063614293971635.
- Comparison only: D, k(0), sigma_tip lie in the step-1 ranges, and own k, m, p, q lie in the step-1 CAPD hulls in all 796 boxes looked at (every tenth box).
- **Slow functions, cutoffs, weights** (`base.py`): from the Lean definitions in `SDDef/`, `DefsCutoff`, `DefsEnergy` (coefficient lists read from the Lean files).
- **f3**: the f3 that step 4 uses (next section), so that Cert1, Cert2, Cert3 and Cert4Pi are about one and the same f3. A second run with an own, different adjoint solution (`adj.py`, round 1, `out_round1/`) had the same verdict on every row.

## One f3 for all four certificates (review item M-1)

- **What step 4 uses.** `step4/p2/t9h/h1.py` and `ift.py` import `agent_mod/ibp/ibp_boxes.py`, which reads the boxes ws0..3 of `step3/outA5.txt`. That file is the CAPD run of `step3/inA5.txt` (`gen_hs3.py`): one initial value problem W''''=-k^2W''+(km+q/4)W'+(1/2-lamt)W with lamt the exact double -0.2561532224577463 (= `slowLAMT`) and exact double data W^(j)/rho, j=0..3, at sigma=32, x=32-sigma_tip. Then F=W/rho and f3 is F with the cut-off and the two bump corrections. (Original files read for this: list in `LOG.md`.)
- **Consequence.** Given S and lamt, W is the unique solution of a linear initial value problem. There is no free scale: the data fix it.
- **Computed here** (`f3orig.py`): the same problem with an own Taylor integrator from those data, over my S1 enclosure. All rows with f3 use this enclosure and not the CAPD boxes.
- **Proved** (`f3cmp.py`): in all 3425 CAPD rows the range of my W^(j)/rho, j=0..3, over the whole x-interval lies in the box that step 4 reads. So the interval results of step 4, which hold for every solution in those boxes, hold for this f3. <g0,f3> = 0.0323553920625 lies in Lean's [g33Plo, g33Phi].
- **IsF3Def.** Needed: F is C^4 on an open interval around [0, xChi1], and f3 = f3Of S F. [hand] The coefficients of the linear equation are smooth on R, so W and F=W/rho are smooth on R; take any eps. f3Of is evaluated here as written in Lean (cF, LF, aOf, bOf, eta1, eta3).
- **Read only:** that the step-4 code combines these boxes with the same cut-off and bumps as the Lean definition (this was compared in the project's F3DEF record, not again here).

## My S1 is the step-1 curve (review item M-4)

`s1link.py` proves: a solution of the profile system which starts in the step-1 box (k0 in [1.539789, 1.539858], D in [2.500798, 2.500813]) and has k, m, p -> 0 starts in the box of `prof.pkl` (radius 1.4e-103). `proflink.py` shows that it also lies in the box of `prof2.pkl` (used for `ChartNum`). All rows of this checker hold for every start value in the box used. Step 1 gives such a solution in the step-1 box, so the checked S is the step-1 curve, and it is unique there.
The computation is a chain of interval Newton steps at growing x with the condition "the solution lies in the cone of decaying solutions".

Hand steps:
1. The cone lemma (docstring of `s1link.py`): a decaying solution satisfies |v| <= e|u| at every x with sigma >= 8 where (C1), (C2) hold. The two conditions are checked in arb at each X used; their monotonicity in q is by hand.
2. Used from the step-1 theorem (`s1_cap/s1_proof.tex`, read, not checked again): existence in the step-1 box; |p| <= 1.01e-3, q >= 7.9999, |kp| <= 1e-3 for sigma >= 8; k, m, p -> 0.
3. The dictionary p(0) = -D, T(0) = -i, x = sigma - sigma_tip.

## Methods that differ from a rerun of the certificates

- `NumSpectral.theta` (`theta.py`): a Riccati matrix inequality for the constrained quadratic form on [0, xChi1], with the three constraints as extra states; checked positive definite on 2193 cells. No spectral data, no Galerkin space. The integration by parts is hand work; `theta_selftest.py` confirms the identity on one test function.
- `CellsCert`, `HJWCertN` (`cells.py`): frozen coefficient sups, tangent planes, interval LDL^T; own scaling argument for the outer region.
- `NumNl0` (`nl0.py`): own reduction of the second-order remainder to low-degree polynomials in the jet variables (hand derivation, compared with the literal Lean definitions by high-precision differences).
- `NumUCanonOL` (`numu.py`): own kernel recursion, compared with the literal Lean definitions at random points; sweeps by a two-level sup.
- `ChartNum` (`chart.py`): own deviation series, compared with a literal port of the Lean `CE` derivation for k <= 4.
- `scripts/coverage.py` compares the field lists of the Lean structures with the rows.

## Typed literals

`litcheck.py` parses 34 row literals and 12 constants that are typed in the scripts out of the Lean text and compares them exactly. It also compares 625 Lean definitions with a snapshot, so a later change in Lean gives FAIL. All other literals are read from the Lean files directly. `negtest.py` shows that a false upper and a false lower bound are reported as FAIL.

## Not covered by a computed row

- `QLinkL.int_W_integrable` is marked HAND: integrability by explicit exponential bounds, no computation.
- `NumMod.EA*, EB*, SU*`: consequences of the checked `NumModFF` integrals by the Lean lemmas `Ge_fields_of_FF`, `SU_of_FF`.
- `NumMod.SR0-2`: the `kapR` integrals (checked) plus one integration by parts (checked by hand here).
- Regularity and measurability clauses (`NumModFF.f3c1`, integrability parts, `IsF3Def`, smoothness of the profile): by construction, not computed.
- Kernel-checked arithmetic in Lean was not repeated.
- `NumUHair` rows whose defining quantity is the literal itself (136 rows) are trivially true; their content is in `QLinkL`, `QLinkOuter` and the sweeps, which are checked.

## Hand steps used

1. Cone and uniqueness argument for the profile beyond x = 64 and at x = 80 (`prof.py`, `base.py`).
2. Reduction formulas of `nl0.py`; the Riccati argument of `theta.py`; W <= e^{1.2}(y/Y)^4 in the sweep tails.
3. The hand steps named in the two sections above.
4. Monotonicity in |alpha| or a Taylor bound in alpha for the tables with |alpha| <= 2.5e-4 (or 5e-4).

## Own tool errors found and fixed

- A first run labelled 23 `NumE0T.cf` rows FAIL. This was a wrong reading of mine (each coefficient taken as a separate claim); see below.
- `arb**int` returns nan for balls containing 0; the Taylor form of |f| at a sign change; one Newton step per X in `adj.py`; an iteration cap in `sup1`. All affected runs were repeated. No PASS turned into another status.

## How to read the rooms

- Rooms near 1e-8 or smaller come from literals that were rounded up in the last digits; here two independent evaluations agree to that accuracy.
- Other small rooms can be the own refinement stop and not the true room (`ZB_B1`, `q_2_2`).
- In the `NumE0T.cf` rows the Lean field is one inequality for a sum of monomials. The own Taylor split differs from the split of the certificate; in 17 of 140 rows the own coefficient is larger than the literal (up to a factor 2.2), and the excess is absorbed by the room of a lower monomial, using |h0|, |h1| <= 0.01. So the Lean inequality holds, but these literals are not bounds of the single Taylor coefficients.

Files: `SCOPE.md`, `LOG.md`, `scripts/`, `out/` (`SUMMARY.json` merges all rows). Profile data: `/home/claude/s1spec/indep_check_scratch/prof2.pkl`.
`PIN_LIST.json` has the hashes of scripts, outputs and inputs, the rerun order, and the regeneration commands of the large data files. A full rerun takes about 3 h in one process.
