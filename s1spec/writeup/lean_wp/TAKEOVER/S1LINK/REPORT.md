# S1LINK: the S1 rows of the independent checker, certified from `S1Facts` alone

Labels: [cert] = arb enclosure (python-flint, outward); [hand] = hand argument; [read] = read, not computed. Nothing outside this folder was changed.

## Result

Every numerical row that uses S1 was recomputed with a profile enclosure derived only from the Lean structure `S1Facts` (`S1Ex/Main.lean`):
**1062 PASS, 0 UNDECIDED, 0 FAIL, 1 HAND** (`QLinkL.int_W_integrable`, not about S1). No Lean literal and no status differs from INDEP_CHECK.
Its two former link rows (`s1link`, `proflink`) are gone. The cone lemma, the step-1 theorem and the old Newton link are not used any more.

## Route

- **Route A** (use the exported tube, radii 0.96e-13, 1.3e-13, 8.4e-13, 8.9e-13, as the profile) is not enough. See "Thin rows".
- **Route B', chosen.** `scripts/chain.py`: let z* = (k(0), p(0)). `S1Facts` gives a box for z*, the ODE, m(0) = q(0) = 0, and by the field `mem` with the Lean theorems `tube_of_mem`, `abs_le_eb`, `Tube.bd`, `Tube.r`, `mu_cube` the tail bounds
  |k| <= HH en, |m| <= (15/8) HH en, |q - sigma| <= vr en^2, en = exp(-(3 mu^4 - 3 (15/8)^4)), sigma = 4 mu^3 >= 3375/128.
  At X = 29, 33, ..., 81 the value (k, m)(X) is known up to these bounds, so an interval Newton step for z -> (k, m)(X; z) shrinks the box. No other property of solutions is used.
- Final radii [cert]: k(0) 3.1e-105, p(0) 4.2e-104, sigma_tip 3.6e-104, theta_inf 1.8e-70.
- This box, sigma_tip and theta_inf also lie inside the balls used by INDEP_CHECK, for `prof.pkl` and `prof2.pkl` (`out/contain.json`). So the old rows hold for the Lean S1 as well; the rerun is a second confirmation.
- Lean data: `s1facts.py` parses all fields and the 115 x 4 integer polynomials from the Lean files, asserts the exact text of the statements used, and stores the file hashes.

What stays outside Lean in this link: a certified computation (Taylor enclosure and interval Newton step, whose validity is the mean value theorem). There is no lemma about S1 left.

## Thin rows on route A (`outA/`)

| rows | exported tube | radii x 1e-7 | radii x 1e-8 | radii x 1e-16 |
|---|---|---|---|---|
| Cert1 (51), drift CA1, IR_d300, FluxShellNum.z4 | PASS | | | |
| f3 rows (`NumMod`, `NumSpectral`, `NumModE0`, `NumModFF`) | fail: F has radius 0.7 at x = 0 | 2 undecided | all PASS | all PASS |
| `NumSpectral.theta` | not proved | (PASS at x 1e-6) | | |
| `NumNl0.gq2.22` and the other 17 gq rows | tool stops | tool stops | tool stops | all PASS, room 1.6e-6 |
| `ChartNum` incl. `shell.EQ4` | tool stops in its self-test | | | |
| 9 far rows: `NumEIT.ZB_EA0, ZB_DQ0, ZB_DQ1, ZB_kU`, `FluxShellNum.k2, c0p, t_A0, t_EA1, t_kU` | undecided | | | |

- Required radius with this tool: about 1e-21 for the f3 rows, and between 1e-25 (fails) and 1e-29 (passes) for the gq rows. The limit there is a self-test of the tool, so the true need may be weaker. The scaled tubes are a study around the refined centre, not a proof. For `ChartNum` no radius was determined.
- The 9 far rows need more than a sharper tube: beyond sigma = 3375/128 route A has only symmetric bounds such as |k| <= HH en, and the products of k, m, p lose their signs.
- Route B' makes a sharper Lean tube unnecessary.
- Most rows with room below 1e-9 (`KWIR`, `I_int`, `U_350`, `Gamma1_Theta`) are about weights or cutoffs, not about the profile.

## Table by structure

"Profile not evaluated": the checker had not evaluated k, m, p, q or theta before the row was written (counter), or the script does not load the profile (`cells.py`). These 456 rows do not depend on the profile functions; `TipEncl` and 11 `FluxShellNum` rows still use the number sigma_tip.
"In an f3 file": the row comes from a script that loads f3.

| structure | PASS | other | profile not evaluated | in an f3 file | smallest rel. room |
|---|---|---|---|---|---|
| `ArmCoreS` | 4 | 0 | 0 | 0 | 1.0e+00 (`ArmCoreS.|rayY(Gamma)-(x-yShift)|`) |
| `ArmEndS` | 2 | 0 | 0 | 0 | 1.3e-02 (`ArmEndS.rayY(Gamma 60)`) |
| `ArmRampS` | 3 | 0 | 0 | 0 | 1.0e-02 (`ArmRampS.rayY(T)>=0.99`) |
| `CellsCert` | 21 | 0 | 21 | 0 |  |
| `ChartNum` | 56 | 0 | 0 | 0 | 4.4e-06 (`ChartNum.shell.EQ4`) |
| `DProfFacts` | 12 | 0 | 0 | 0 | 3.2e-06 (`DProfFacts.core[2]`) |
| `DProfFactsC(-sigmaTip)` | 12 | 0 | 0 | 0 | 3.2e-06 (`DProfFactsC(-sigmaTip).core[2]`) |
| `FluxShellNum` | 41 | 0 | 11 | 0 | 8.3e-07 (`FluxShellNum.z4`) |
| `GS2Cells` | 1 | 0 | 0 | 0 | 1.4e-03 (`GS2Cells`) |
| `GS2Sups` | 8 | 0 | 0 | 0 | 9.8e-04 (`GS2Sups.|psi3'|`) |
| `HJWCertN` | 4 | 0 | 4 | 0 |  |
| `LaunchLink` | 36 | 0 | 36 | 0 | 1.4e-08 (`LaunchLink.c2_c200_220`) |
| `M-1:` | 2 | 0 | 0 | 2 | 1.9e-02 (`M-1: normalisation, <g0,f3> in [g33Plo,g33Phi]`) |
| `NumE02T` | 16 | 0 | 0 | 0 | 6.0e-06 (`NumE02T.far NF6 (d300)`) |
| `NumE0N` | 4 | 0 | 0 | 0 | 2.1e-05 (`NumE0N.gabn GABN`) |
| `NumE0T` | 178 | 0 | 0 | 0 | 1.7e-13 (`NumE0T.drift CA1`) |
| `NumEIT` | 99 | 0 | 0 | 0 | 1.1e-08 (`NumEIT.IR_d300`) |
| `NumEIW` | 43 | 0 | 0 | 0 | 4.3e-16 (`NumEIW.KWIR`) |
| `NumFab` | 32 | 0 | 32 | 0 | 1.8e-08 (`NumFab.ramp_a0`) |
| `NumFabL2` | 24 | 0 | 24 | 0 | 1.8e-07 (`NumFabL2.ramp_a4`) |
| `NumForc` | 3 | 0 | 3 | 0 | 3.5e-14 (`NumForc.I_int`) |
| `NumForc2` | 1 | 0 | 1 | 0 | 3.5e-05 (`NumForc2.Feps2_2`) |
| `NumGard` | 3 | 0 | 0 | 0 | 2.2e-05 (`NumGard.R143`) |
| `NumMod` | 16 | 0 | 0 | 16 | 3.4e-09 (`NumMod.m00`) |
| `NumModE0` | 2 | 0 | 0 | 2 | 3.2e-02 (`NumModE0.qfull`) |
| `NumModFF` | 35 | 0 | 0 | 33 | 1.9e-04 (`NumModFF.agC`) |
| `NumNl0` | 61 | 0 | 0 | 61 | 1.1e-06 (`NumNl0.gq0.22`) |
| `NumOuter` | 2 | 0 | 2 | 0 | 1.0e-03 (`NumOuter.sup_rho`) |
| `NumOuter0` | 2 | 0 | 2 | 0 | 3.5e-04 (`NumOuter0.cls01_sup_w`) |
| `NumOuter1` | 5 | 0 | 5 | 0 | 1.7e-04 (`NumOuter1.cls12_sup_w`) |
| `NumOuter2` | 14 | 0 | 14 | 0 | 3.6e-08 (`NumOuter2.sup_e2_over_theta`) |
| `NumRamp0` | 8 | 0 | 8 | 0 | 2.2e-05 (`NumRamp0.q_0_0`) |
| `NumRamp1` | 12 | 0 | 12 | 0 | 2.7e-06 (`NumRamp1.cls13_data_3_2`) |
| `NumRamp2` | 25 | 0 | 25 | 0 | 2.7e-06 (`NumRamp2.cls24_data_2_2`) |
| `NumRampAux` | 5 | 0 | 5 | 0 | 5.0e-05 (`NumRampAux.infl_0_0`) |
| `NumRampAux2` | 3 | 0 | 3 | 0 | 2.5e-04 (`NumRampAux2.infl_tab_2_1`) |
| `NumSliver` | 4 | 0 | 4 | 0 | 6.2e-06 (`NumSliver.G0`) |
| `NumSpectral` | 6 | 0 | 0 | 6 | 5.1e-07 (`NumSpectral.nf12`) |
| `NumUHair` | 144 | 0 | 144 | 0 | 1.2e-04 (`NumUHair.ST_X`) |
| `NumUprof` | 3 | 0 | 3 | 0 | 2.7e-15 (`NumUprof.U_350`) |
| `NumZone` | 1 | 0 | 1 | 0 | 2.9e-03 (`NumZone.Ycoef_250_350_lvl1`) |
| `NumZone2` | 1 | 0 | 1 | 0 | 7.8e-03 (`NumZone2.Ycoef_250_350_lvl2`) |
| `QLinkL` | 71 | 1 | 72 | 0 | 1.3e-22 (`QLinkL.Gamma1_Theta`) |
| `QLinkOuter` | 21 | 0 | 21 | 0 | 3.1e-08 (`QLinkOuter.Ko_22`) |
| `ShellProfNum` | 9 | 0 | 0 | 0 | 3.9e-03 (`ShellProfNum.Pint[0]`) |
| `TipEncl` | 2 | 0 | 2 | 0 | 1.8e-10 (`TipEncl.hi`) |
| `TipS` | 5 | 0 | 0 | 0 | 2.2e-06 (`TipS.X0_le`) |

(`M-1` is the comparison with the CAPD rows of step 4; it is not needed for the premises.) Rows of `NumUHair` with room about 1e-30 are literals compared with themselves; they are left out of the last column.

## f3 rows: about exactly `F3 S1` of `F3Ex/Adj.lean`

- Definition used: W'''' = -k^2 W'' + (k m + q/4) W' + (1/2 - lamt) W; W^(j)(x0) = rho(x0) ws_j at x0 = 32 - sigma_tip; lamt = -576805778605229/2^51 (`slowLAMT`);
  ws = 7672120421526703/2^55, -2183222378806619/2^50, 6564310492207823/2^51, 4495853612601463/2^51; F = W/rho; f3 = f3Of S F (cF, LF, aOf, bOf, eta1, eta3, T0 = 2884857583980813/281474976710656). No renormalisation.
- `scripts/f3lean.py` reads the numbers from the Lean text, asserts the text of the definitions, and integrates from x0 to 0 with the S1Facts enclosure. It opens no CAPD file. Radius of W at x = 0: 6.6e-79 [cert].
- Its output is byte-identical to `adj4.pkl`, the file used by all f3 rows. So all f3 rows hold for `F3 S1`, with no assumption on F and no stored record.
- Rows: `NumMod` 16, `NumSpectral` 6, `NumModE0` 2, `NumModFF` 33 of 35, `NumNl0` 61. Some of them (index f1 or f2 only) do not involve f3 but come from the same scripts.
- Extra: this F lies in all 3425 CAPD rows that step 4 reads (`f3cmp`). This matters for Cert4 only.

## Tool checks

- Chain run twice: profile file and results identical. Rows run twice: all 42 result files equal apart from time and argv fields (`scripts/cmp_runs.py`).
- Negative tests: k(0) shifted by 1e-12 or p(0) by 1e-11: the box becomes empty at X = 29. Tail constant x 1000: the box at X = 49 is 1000 times wider. Tail constant x 1e12: the integration stops with an error. One tube coefficient changed: the refined profile leaves the tube (16 points).
- The refined profile lies in the Lean tube at 1832 points (at most 0.0103 of the radius) and satisfies the tail bounds for k, m, p at x = 29..62 (at most 0.998 of the bound) and for q - sigma at x = 29..45. A first version of this check gave a ratio of 4.8e11; that was rounding at 200 bits in q - sigma and disappears at 700 bits.
- Repaired in the copies (small gap in INDEP_CHECK): evaluation balls may reach 1e-6 beyond a Taylor piece, where the remainder coefficient was not certified. The remainder now covers the neighbour pieces. No row changed status; 47 stored bounds changed in late digits.
- `litcheck.py`: typed literals and 625 Lean definitions unchanged. `negtest.py` passes.

## Hand steps left (none is about the existence or the identity of S1)

1. The reductions already listed in INDEP_CHECK: `nl0.py`, the Riccati argument and integration by parts of `theta.py`, sweep tails, monotonicity in alpha, `NumMod.SR0-2`, `int_W_integrable`.
2. The transcription of the Lean statements into the scripts (reviewed in R_INDEP for the old ones; `s1facts.py`, `chain.py`, `f3lean.py` are new and not reviewed).

## Not checked

- Cert4: that the curve S of step 4 is this S1. Step 4 uses CAPD boxes for S1; they were not compared with the new enclosure here, except for F (`f3cmp`).
- Regularity and integrability clauses.
- This folder has had no independent review.
- The Lean files were read as they are now; no Lean was compiled. Hashes are in `out/chain.json` and `out/chain_f3lean.json`.

## Rerun

`master.sh` (chain, negative tests, containment, route A, full queue), then `f3lean.py`, `summary.py`, `pairs.py`, `litcheck.py`; about 3 h, one process. `run2/` = second run. `data/` is 240 MB and can be regenerated: do not commit it (nor `run2/data`).
