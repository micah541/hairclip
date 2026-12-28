# R_WITN5: adversarial review of P2W5 (`BaseCertG`, `hairclip_blowup_finiteG`, `hairclip_blowup_finiteFG`), Dec 27, 2026

**Verdict: SOUND. Nothing blocking.** Every clause of `PosD` (both chains), `TipG`, `RayG`, `CylG`, `UCert`, `StartCert` holds for the stored files with my own parser and evaluators: finite clauses in exact rationals, function clauses in arb on whole cells, 0 failures.
The one clause that still quantifies over functions (`LamG.foot`) is true as typed, and it can be removed cheaply (M-1).

"certified" = ball arithmetic of my scripts; not a Lean proof. The numbers of the base are the ball centres of the loader (see L-1).

## 1. New clauses against the programs
- `PosD.jc`: b.ft j on the WHOLE cell J k, j <= 2 (tip), j <= 3 (ray). Evaluated through every spline element met by J k (at most 2), x < 0 by element 0 as in Lean, joints attached on both sides: 1005 + 807 cells, all pass; smallest room 1.0010000 (= the pad). `rem`, `x0`, `start`, `step`, `eg`, `h0` pass. Same function, index, range.
- Position: gP against an independent integral of the Lean base (`acb.integral`): at the 1005 cell centres X(m) of the tip and at 189 + 189 points of the two chains |gP - g| <= 6e-7 eg. (`PosD.pos` is a Lean theorem; this is a consistency test of the data.)
- `LamG.foot`, truth: the family g is unique on a nondegenerate closed cell, g_0 is prescribed, psi3 and h2 are C^4 globally and all their 21 breaks are EXACT cell ends (checked in rationals), u is smooth through the two equations because thP is a polynomial. So "all solutions, all families" costs nothing and there is no junk case.
  Existence of (x, u) is not claimed by the clause; Lean proves it (`footFam`).
- `LamG.foot`, program: the a priori box and the order-8 Taylor bound are a valid enclosure. My check does not use them: x(s) in X(s) +- sx comes from `near`, u from `foot`, the centre value from the foot equations by the mean value theorem, coefficients < 12 from the equations, coefficient 12 from that box. All 4020 values W0 confirmed (true sup / printed = 0.99900, i.e. the pad only). All q of the cube at once.
- `RayG.val`: thP with p_j <= d_j + eps_j, y within eg/(L0-R): 2664 values confirmed, ratio 0.99900. The program uses 2 eg/(L0-R), safe.
- `YUp`, `YLo`, `CylG.yK/yC/yF`, `xJ`, `oN`: confirmed.

## 2. Tables (sha of what I read: tip 2e97e60c, ray 57cb570e, cyl 3dd1fa41, C7 78b4ff0a, U fc3720cb)
| table | clauses | failures | thinnest non-pad rooms |
|---|---|---|---|
| tip, 1005 cells, 0..60 without gaps | 77 kinds, 107295 comparisons, incl. chain | 0 | start 7.147, contr 1.4e5, lam 164.86 |
| ray, 666 cells, overlap checked | all | 0 | yL 1.00027869, h3_3 2.4108, h2f_2 8.61 |
| cylinders, U | all | 0 | y 1.00124 .. 1.00163, reach 1.00168, K4 3.12 |
| C7, 7100 cells, 0..19/10 l | all | 0 | lam 1.0000202, l1 1.00153, t0 1.0087691, t4 1.0254252, c4 1.110 |

## 3. Padding
Works: all printed sups now have room 1.0010 against my enclosures (round 4: 9 cells needed special care, now none). Rows still at equality, on purpose or not:
- exact rational rows (Dx, Du, D, sx, s, C, Q, r1, kap): fine, they are number comparisons.
- C7 V0, V4 (room 1 + 4e-15), U table win.m, win.v (1 + 2e-16), cylinder k, m: contain exp/log of the weight. Any checker with fewer digits fails. See L-2.
- The thin rows lam 1.00002, yL 1.00028, t0 1.0088 are true margins, not rounding: certified and far above any ball radius (1e-20). lam is thin because 0.05246 is a rounded number; nothing depends on more.

## 4. Premise
- `BaseCertG -> BaseCertD` is a theorem without further premise; `F`, `baseReg`, `g0`, `DF3.f3_cont` are proved. `CertForG` differs from `CertForE` in the clause `fin` only [compared line by line]; `time` is still `TimeE` with the dO closed form and goes through `toM`. Nothing dropped.
- Satisfiable on the evidence of item 2 (C6, C7) and of R_WITN3/R_WITN4 (time clauses; not redone).
- `finiteFG` has exactly the six premises Cert1F, Cert2FS, Cert3_PointwiseTablesLM, P1CertF, BaseCertG, SignsF. The conclusion is token for token that of `hairclip_blowupF3S`, with the same `open` lines.

## 5. Premise clauses that are not yet "explicit expression on a cell, or number"
**(a) quantifier over functions, universal:** only `LamG.foot` (c6tip4.py, class Tip). (`RayG.val` has "for all p : N -> R", but only p 0..p 3 enter: a real box.)
**(b) existential functions that the prover must supply (harmless, but the certificate must name them):** `Tay`/`TaySup`/`TayInt` families g (c6tip4: jets of S1 and f3 by ODE recursion); `ChartNum.ramp_chi` M (n1_chart.py, chart addendum); `NumEIT.hd_A0, hd_B0, hd_EA1` f (c4_hardy.py + sliver stage); `NumNl0`/`RemL1` K1..K3 (ibp_run.py); base D (polynomials, slabc loader).
**(c) integrals:**
- Cert1F: `ChartNum.ramp_chi` (int W M^2), `DProfFacts`, `DProfFactsC` (b0_dprof).
- Cert2FS: `SpecCert` (34 integrals of rho f g, THETA7), `NumNl0` (25 integrals, ibp_run.py). `ThetaCert`: cells, no integral.
- Cert3: `NumEIT` (Hardy integrals; C0P, NP3, NH2, NP12, NAB, FNW, FNWd: int_constants), `NumE0T.strip` and norms RA2, RB2 (e0 lemma constants), `NumModFFR` (8 integrals, unit M certificates), `ShellProfNum` (chart4_shell / W3P), `FluxShellNum.omW2`, `NumD1` F6 and I_int, `NumD1L2` Feps2_2 (d1_export, L2c), `QLinkLR` T_int_W_em2s and Delta^in (u_export). All recertified, according to their reports, by INDEP_CHECK / S1LINK.
- BaseCertG: `clock` (int lam^4 dtau, C5), `TimeE` CellInt and e2 (int over a cell of base expressions, for every tau: c1/c4 programs), `TayInt` is finite (moments).
- P1CertF, SignsF: none.
**(d) sup over a continuous range (cell, box or time interval) of explicit expressions:** all sup rows of Cert1F, Cert3; `CellsCert`, `HJWCertN` (branch and bound over unbounded nonnegative states on a level set); `QLinkLR` PwLe (some unbounded domains); `CoerCert` (466 x 70 cells, 4x4 matrices), `WtCert`, `TimeE`, `the`, `rate`, `lamLow`, `mesh`, `JointCert`, `StartCert.d0/d4` (2800 modes), `CylCell.kb`, `RayG.psi/hK/hu/val`, `PosD.jc`, `TipCellG`, `RowG`, `LamG.tb/BoxG/M`. `UCert`, `CylNum`, `FamNum`, sums h2/h2f/h3, P1CertF, SignsF: finite sums and numbers only.
**(e) ODE enclosure.** Besides `LamG.foot`, every clause that mentions S1 or f3 (all of Cert1F, Cert2FS except `HJWCertN`, most of Cert3, `TipG`, `RayG.dir`). `S1` is a chosen element: Lean knows it only through `S1Facts` (tube of about 1e-13); the rows use finer values from an interval Newton chain (S1LINK/chain.py, S1FINE/prof_A, adj_A for f3). **This is now the largest piece of mathematics executed by a program and not by a Lean lemma.** P1CertF, SignsF, CoerCert, WtCert, TimeE, JointCert, StartCert, CylG do not need it.
**(f)** Transcription Lean text -> program, for every row (two independent programs for most rows).

## 6. Hygiene
- P2W5 sources = snap5, SHA256SUMS match; compile logs rc=0 for all seven files with matching source hashes; `#print axioms` guards: propext, Classical.choice, Quot.sound. No sorry, admit, axiom, native_decide, set_option, unsafe in P2W3, P2W4, P2W5, P1F. Script hashes = scripts_round3.sha256.
- NaN: `up`/`dn` assert finiteness, a comparison with NaN is False and is reported as failure; my first run of a test hit exactly this and reported a failure, not a pass.
- My negative tests: 17 changes (tip 11, ray 6). 16 reported, each at the right cell. The 17th (350.Dr - 0.2 %) stays true: that printed number is 3 times the true sup.

## Findings
**Medium (goal, not correctness)**
- **M-1. `LamG.foot` can become an explicit clause without an ODE.** Replace it by: for q in the cube, s in the cell, j <= 3: | UJ_j(s; tan(thP(X s) - thS s), q1 thP'(X s), q1^2 thP''(X s), V s) - q2 psi3^(j)(s) - q2^2 h2^(j)(s) | <= W0, with the printed polynomials X, V; and move |x - X| <= sx into the box P (P + DL).
  I tested it on all 1005 cells [certified]: the STORED W0 already cover it (ratio 0.99900). With P enlarged, W grows by at most 1.25 / 1.10 / 1.04 / 1.02 and the lam clause keeps room >= 105 (now 164.9) [the G were enlarged by 1 %, not recomputed on the larger box: estimated].
  Lean: `footFam` and `uJ_within` stay as they are; new are one mean value step from (x, u) to (X, V) and the new structure; my estimate 150 to 350 lines, half a day of program work (P, G, W, M reprinted). The route "recursion for 8 Taylor coefficients of the solution" would be 400 to 900 lines and is not needed.
  Then no premise clause of finiteFG quantifies universally over functions.
- **M-2.** Item 5(e): S1 and f3 enclosures finer than `S1Facts`. If "nothing on trust except certified computation" is to be read strictly, the interval Newton step from S1Facts to the 1e-105 chain needs a Lean lemma (or be described as part of the certified computation).

**Low**
- **L-1.** The loader (t6/base.py) forms the base at 128 bits; its coefficients are balls. With these balls my enclosure of thB is 2e-31 wide at x = 56 and `jc` (eps down to 2e-33) cannot be confirmed; with the centres it can (all 1005 cells). Since `D` is existential this is legitimate, but the certificate should state the exact numbers of D (dyadic centres) once, and all programs C0-C7 should be said to refer to them. All stored enclosures contain the centres, so no result changes.
- **L-2.** C7 V0, V4 and the U table windows are printed at the last digit. Pad them by 1e-6 at the next rerun (t0 has 0.9 %, t4 2.5 %, U feeds rows with > 0.1 %).
- **L-3.** `Face` in the header of c6tip4 speaks of an a priori box obtained by Picard iteration; the box is already given by `near`. A root of fF outside X is excluded by `near`, which should be said.
- **L-4.** negG7.log contains a case that stays true (6th digit of a padded number); say so in the LOG next to "must all fail".

## Not checked
Lean compilation (not run; logs read), a full lake build; the time clauses, C2, C3, C4, C5, joints (R_WITN3, R_WITN4, R_P2CERT); the rows of Cert1F, Cert2FS, Cert3 and P1CertF themselves (here only their form was read, partly by a script that lists integrals, derivatives, function quantifiers); that S1 of the series files is the S1 of Lean beyond S1LINK; psi3, h2, f3 readers shared with S1FINE/scripts/base.py; my evaluator of the base uses the common loader (lean_link.lean_data).
