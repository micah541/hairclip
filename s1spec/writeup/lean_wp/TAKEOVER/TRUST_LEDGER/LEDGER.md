# Trust ledger for `hairclip_blowupPi`

Dec 23, 2026. Read-only audit at repo commit 9d83dea. Nothing was compiled or recomputed.
R = `/mnt/c/Users/micahw/hairclip`, L = `R/lean/CWFlow/Hairclip`, T = `R/s1spec/writeup/lean_wp/TAKEOVER`.

Labels. **(N)** interval inequality about explicit functions. **(H)** needs a hand proof. **(Q)** qualitative clause.
**[read]** I read the file named. **[inf]** I inferred it. **All line counts are my estimates [inf]** unless a source is named; the basis is given. They are guesses, good to a factor of about 2.

## 0. What the theorem says, and how it can be empty

`R/lean/CWFlow/HairclipMainPi.lean` [read]: for every `S : Shrinker` and `f3`, IF `TipEncl S`, `IsF3Def S f3` and `Cert1L`, `Cert2L`, `Cert3L`, `Cert4Pi` hold at `D = slowData6F S slowLAMT f3`, THEN the maximal flow from Gamma0 is singular at a finite T, with a scale law, a curvature lower bound and one limit point.

- `S` and `f3` are variables. If no pair satisfies the premises, the theorem is true and says nothing.
- `hTE` and `hdef` occur twice (as arguments and as fields of `Cert1L`). Harmless.
- Not in the conclusion: Gamma0 embedded, b2 unique, a value of t1, trapping near S1, smooth convergence away from the point.
- Lean axioms: `propext`, `Classical.choice`, `Quot.sound` (guards in the file). A grep of all of `lean/CWFlow` for `sorry`, `axiom`, `native_decide` finds them only in comments.

## 1. Counts

Unit: one field of a leaf structure (a field may contain several inequalities). Counted by script, checked against the text.

| record | fields | N | H | Q | proved by definition |
|---|---|---|---|---|---|
| Cert1L | 22 | 21 | 0 | 1 | 0 |
| Cert2L | 58 | 38 | 19 | 0 | 1 (`lamt`) |
| Cert3L | 449 | 447 | 0 | 2 | 0 |
| Cert4Pi | 2 | 1 | 1 (= N inside a hand proof) | 0 | 0 |
| **sum** | **531** | **507** | **20** | **3** | **1** |

Plus two objects assumed to exist: **S** (H on top of N) and **f3** (Q, once S is given).
Eight more fields mix N with a qualitative part: `hd_A0`, `hd_B0`, `hd_EA1`, `ChartNum.ramp_chi`, `NumNl0.sm0-2` ("there is an integrable majorant") and `NumMod.u3` (measurability; already counted in H).
I left out 136 fields of `NumUHair` that only compare a literal with itself, because `QHair` is defined by those literals.
Twelve reductions (section 4) and eleven items outside the premises (section 6) come on top.

## 2. Field by field

"2nd program" = `T/INDEP_CHECK` (own arb code written from the Lean text, reviewed in `T/R_INDEP`): 1064 rows pass, 1 is by hand. R1-R12 refer to section 4.

### Cert1L (`L/Main/StatementL.lean`)
| field | content | class | first program | 2nd | reduction |
|---|---|---|---|---|---|
| hTE `TipEncl` (`SAD1/ChartTrue.lean:41`) | sigma_tip in a 1e-9 box | N | `s1_tight` + CAPD | yes | R1 |
| hN `TipS` x5 (`M1Tip.lean:29`) | turning, X0, k(0), D | N | `s1_tight`, `step3nl_v4c_premises` | yes | R1 |
| hA, hR, hCore `Arm*S` | arm position and slope | N | `step3nl_v4c_premises` | yes | R1, R2 |
| hGC, hGP `GS2Cells`, `GS2Sups` | tube data, k and derivatives | N | same | yes | R1 |
| hCN `ChartNum` x4 (`TipRay/ChartNum.lean:109`) | tip chart against ray chart | N; `ramp_chi` has a Q part | `n1_chart`, `chart4_shell`, addendum | yes | R3, R4 |
| hDP, hDPC `DProfFacts(C)` x6 | sups and weighted L2 integrals, all abs(alpha) <= alpha1 | N | `b0_dprof` | yes | R5 |
| hF3def `IsF3Def` (`F3Def/Def.lean`) | f3 is the explicit construction from SOME C^4 function F | **Q** | none | hand | section 5 |

`IsF3Def` puts no differential equation on F. The equation enters only through the numbers in Cert2L and Cert3L. That is sound, but a reader must know it.

### Cert2L
| field | content | class |
|---|---|---|
| `NumSpectral.theta` (`E02S/Spectral.lean:42`) | coercivity of L for **every** v orthogonal to f1, f2, f3 | **H** over N (R6) |
| `proj123`, `q2lead`; `NumMod.gb`; `NumModE0.qfull` | functionals of **every** v bounded by its norm | **H** over N (R7) |
| `u3res`, `NumMod.u3` | there is u3 with `<Lv,f3> = <v,u3> + lamt <v,f3>` for **every** v | **H** over N (R8), Q part |
| `EA0-2`, `EB0-2`, `SU0-2` | pairing bounds for **every** w | **H**, but already proved in Lean from `NumModFF` (below) |
| `SR0-2` | same after one integration by parts | **H** (R9) |
| `g0norm`, `nf12`, 12 Gram numbers, `h2c` (15) | integrals of explicit functions | N, 2nd program yes |
| `NumNl0` x19 (`ModM/NlPairNum0.lean:29`) | second-order remainder boxes, abs(alpha) <= 5e-4 | N, 2nd program yes, R10 |
| `HJWCertN` x4 (`HJWN/Defs.lean:92`) | box bounds in 7 variables | N, 2nd program yes, R11 |
| `lamt` | true by definition for `slowData6F` | free |

These 19 (H) fields are the weak point of Cert2L. `R/paper/hairclip.tex` (trust list) labels all of `NumSpectral`, `NumMod`, `NumModE0` as [N] "fixed-number" claims. That is wrong for 19 fields. `T/R_INDEP/REVIEW.md` section 5 does list `EA/EB/SU/SR` and the theta reduction; it does not list `proj123`, `q2lead`, `gb`, `qfull` as needing a hand reduction. `T/PREMISE_AUDIT/OVERVIEW.md` mentions "for all v" facts in one line (theta and `gb`).

### Cert3L
| field | number of fields | class | 2nd | reduction |
|---|---|---|---|---|
| `NumEIW` (`EIS/NumW.lean`) | 43 (14 mention S) | N | yes | R5 |
| `NumEIT` (`EIS/NumT.lean`) | 87 | N; `hd_*` x3 have a Q part; `FN`, `FNW`, `FNWd` need the forcing identity | yes | R3, R12 |
| `E02Num` (`NumE0T` 8, `NumE0N` 4, `NumGard` 1, `NumE02T` 2) | 15 | N | yes | R5; sum argument for 17 `cf` rows |
| `NumModFF` (`ModM/FFields.lean:79`) | 11 | 10 N, **Q** `f3c1` (f3 is C^1 near the strip) | yes, `f3c1` by hand | R8 |
| `ShellProfNum`, `FluxShellNum` | 3 + 41 | N | yes | R3, R4 |
| `NumD1`, `NumD1L2` | 77 + 68 | N, no S1 | yes | R5 |
| `NumUCanonOL` (`QLinkL` 73, `QLinkOuter` 21, sweeps 8) | 102 | 101 N, **Q** `int_W_integrable`; no S1 | yes; that one by hand | R5 (y_c monotone, W unimodal, geometric tails) |
| `CellsCert` | 2 (table of cells + anchor) | N, no S1 | yes | R11 |

### Cert4Pi
| field | class | state |
|---|---|---|
| `signs` | N | C(lo) = +1.62e-23, C(hi) = -1.63e-23, `step4/t2/gamma0_final.json`; re-evaluated by a DFT in `T/PREMISE_AUDIT` (alias error not bounded in what I read) |
| `handoff` | H + N | the whole evolution from Gamma0 to t1. Section 3 |

## 3. The hand proofs

| id | hand proof | where, size | reviewed | had an error? | Lean route | lines | risk |
|---|---|---|---|---|---|---|---|
| H-S | S1 exists | `R/s1_cap/s1_proof.tex`: Prop. 2 (tail contraction, 1.5 p.) and shooting (0.5 p.) | cone lemma and link re-derived by `R_INDEP`; I found no separate review of Prop. 2 | none recorded | 5.1 | 2.3-4.9k | medium |
| H-A2 | the flow in step 4's gauge (`GaugeLink`) | `R/s1spec/writeup/c1_v45/C1_identification_v45.tex` Lemma gauge | C1_AUDIT, R_TEXT45 | no | gauge change; `pt_cTan`, `pt_cSpd`, `pt_cKap`, `kinematic_angle_eq_P1RHS` exist | 1.2-2.2k (CERT4S) | low |
| H-A3 | first exit: a smooth solution stays in the P1 enclosure (`EnclosureCert`) | same file, Lemma exit, Prop. P1 (1-2 p.) | yes | no | Fourier coefficients, Duhamel, tails | 2-4k (C1_AUDIT) | medium |
| H-B1 | Theorem P2 as an a-priori statement (P2-a), curvature bound, base switch, exact zero of the constraints, clause table | same file and `step4_proof_v4.tex` | yes | **yes**: tip parameter 0 for pi made Cert4 false until Dec 21; base switch, cone centres and Brouwer step were missing | foot-point map, implicit functions, continuation | 4-8k (C1_AUDIT) | high |
| H-B2 | Theorem P2, Steps 2-6, and hand-off error transfer | `step4_proof_v4.tex` sections 5-6, `LEMMA_F.md`, `T7_REPORT.md`, `P2_REPAIR.tex`; about 37,000 words in all with much bookkeeping | P2_INDEP, R_P2V43 | **yes**: a box for e''' used for y < 28 but checked only for y >= 28; several linear terms omitted. Repaired as v43 | section 3.1 | 20-50k (C1_AUDIT) | very high |
| H-V | the 19 "for every v" fields | no single text; in program comments and `E0_LEMMA`, `mod_forms` | `R_INDEP` re-read them | literals had a C^3/C^4 mix-up, repaired | section 4, R6-R9 | 2.3-4.7k | low to medium |

`T/CERT4S` (another worker, read only, **not reviewed**) has already split Cert4: `cert4Pi_of_links` is compiled. After it, Cert4Pi follows from `GaugeLink` (H-A2), `ClosureSigns` (N), `EnclosureCert` (H-A3 + N) and `Cert4P2` (H-B1 + H-B2 + N). Continuation to t1 and the transfer of symmetry are now Lean theorems.

### 3.1 Lemmas of Theorem P2 (list only; names from `step4_proof_v4.tex`)
Sizes are mine [inf], by comparison with the step-3 modules that prove the analogous statement; they add to about 23-45k, inside the 20-50k of C1_AUDIT.

| piece | analogue in Lean (actual lines) | lines |
|---|---|---|
| moving base, normal graph, remainder structure (Step 1; Lemmas id, str, 4a, 4b) | `GraphOp*`, `Lift` 1.2k, `EIS` 2.2k | 4-7k |
| modulation (Step 2, (M), trace constants) and clock (Step 3) | `ModM` 24.0k (half generated) | 3-7k |
| (E0), (E2): strip terms, Lemma gaps | `E02S` 8.6k | 4-7k |
| (I0), (I2), residual pairing (Lemma res) | `EI` 6.1k, `EI2` 3.7k | 4-7k |
| 55 nonlinear terms (Lemma 4c), closure, comparison (Lemma Y) | `Cells` 6.1k, comparison lemmas in `Toolkit2` | 2-4k |
| far field: (I_j) j = 0..3, Lemmas B, J, N3', ramp (Lemma L4, sliver, Prop. ramp), symmetry at the far end | `FluxM`, `Flux3`, `LemmaO` 2-5k each | 5-10k |
| closing (Step 7), switch, change of base | `Glue` | 1-3k |

(C1)+(C2) coercivity on 179 slabs is a "for every v" statement again. The lemma for R6 would serve both.

## 4. Reductions between a computation and its Lean statement

| id | reduction | used for | written | Lean route | lines | risk |
|---|---|---|---|---|---|---|
| R1 | S is in the tiny box: cone lemma for decaying solutions; the conditions are monotone in q | every row with S1 | `T/INDEP_CHECK/scripts/s1link.py`, docstring | differential inequality; pattern `HJWN/Radial.lean`, `Toolkit2/Comparison.lean` | 200-500 | low |
| R2 | values at x = 60 or beyond from the tail bounds | `Arm*S`, tail rows | `s1_proof.tex` (d) | falls out of 5.1 | in 5.1 | low |
| R3 | cell-wise sup function is an integrable majorant | `hd_*`, `ramp_chi`, `sm*` | nowhere in full | majorant := finite step function; one general lemma, statement by cells | 200-500 | low |
| R4 | chart identity, k = 3, 4: "derivations that agree on generators agree on the ring" | `ChartNum`, shell | `T/W3P/W3P_REPORT.md` 1 | 2nd program evaluates a port of the Lean form for k <= 4, so it matters only for the first program; else `ring` in the jet algebra of `TipRay/Jets*.lean` | 0-500 | low |
| R5 | monotone in alpha, monotone or unimodal in y, exponential tails | `DProfFacts`, `cf` rows, sweeps, D1 | program comments; R_QH F-2 | one-variable calculus | 400-900 | low |
| R6 | **theta**: integrate by parts, then a symmetric matrix function W(x) with a pointwise matrix inequality proves the bound for every v | `theta` | `T/INDEP_CHECK/scripts/theta.py` header, 10 lines | Lean lemma "matrix inequality implies coercivity"; the premise becomes finitely many cells of a 5x5 matrix (2193 cells). `E02S/Gard2.lean` (413 lines) already does half-line integration by parts for `SpecClass` | 700-1300 | medium-low |
| R7 | move L to f1, f2 by parts; then Cauchy-Schwarz with a Gram matrix | `proj123`, `q2lead`, `gb`, `qfull` | `mod_forms.py`, `bloop_forms.py` comments [inf: not read again] | adjoint identity once, 2x2 and 3x3 projection algebra, `ModM/Iv.lean` tools; premises become true integrals | 800-1800 | medium-low |
| R8 | adjoint equation of f3 plus cutoff and bump terms gives u3 | `u3res`, `u3`, `f3c1` | program comments | needs F to solve its equation (5.2); same integration by parts | 500-1000 | low-medium |
| R9 | EA, EB, SU from `NumModFF`; SR by one integration by parts | 12 fields | `ModM/FFields.lean:19-20` says the SR step is not done | EA, EB, SU: **theorems exist** (`EA_of_FF`, `EB_of_FF`, `Ge_fields_of_FF`, `SU_of_FF` in `ModM/FFDerive.lean`); only a wrapper structure. SR: one integration by parts | 60-150 + 200-400 | very low |
| R10 | second-order remainder of the nonlinear pairing as low-degree polynomials | `NumNl0` | `nl0.py` header, hand | polynomial identity by `ring`; jets as in `ModM/NlPair*` | 500-1200 | medium |
| R11 | outer region of the cells by scaling (2nd program); radial cut at q* (first program) | `CellsCert`, `HJWCertN` | docstrings | `HJWN/{XScale,Radial,Assemble}.lean` do it for HJW; adapt for the cells, then state the premise on a bounded box | 300-700 | low |
| R12 | forcing = alpha R_psi + alpha^2 R_h + (N0(u0) - alpha^2 Q2) | `FN`, `FNW`, `FNWd` | RC1 review: not written in the v44 texts | one algebraic identity, triangle inequality | 200-500 | low |

## 5. The objects S and f3

### 5.1 S as a theorem
`L/Shrinker.lean` [read]: fields are Gamma, C-infinity, unit speed, mirror symmetry, tangent -i at the tip, `k'' = <Gamma, i Gamma'>/4`, `q - x -> sigmaTip`, `Gamma' -> rayDir`.

**CAPD can be replaced.** None of the fields needs CAPD as such. It is enough to have one symmetric solution of the 4-dimensional polynomial system `k' = m, m' = p/4, p' = -kq, q' = 1 + kp` with a conical end.

Plan:
1. *Algebra, 150-300 lines.* System <-> Shrinker: `Gamma = e^{i theta}(q + ip)`; reversing symmetry; a solution through q = m = 0 is even. `ShrinkerSanity.lean` shows the pattern. The definition must match the sign conventions (-i at the tip).
2. *Regularity, 100-250 lines.* The right side is polynomial, so solutions are C-infinity (`U1P/ODE.lean`: `ode_unique`, `ode_local`, `ode_maximal`; Mathlib `PicardLindelof`, `ExistUnique`; `Interp/OdeTower.lean`). This gives every smoothness and evenness clause about S.
3. *Tail, 900-1800 lines.* Contraction on [8, infinity) from `s1_proof.tex` Prop. 2, with Mathlib `ContractingWith` on bounded continuous functions. All constants are closed forms except the one integral gamma^(1). Continuity in epsilon comes from uniform contraction.
4. *Finite certificate, 900-2000 lines.* A Taylor step with remainder for this one polynomial field, on rational intervals, and a soundness theorem. Data: about 170 steps of 1/16 (that is the step of `prof.py`), order 20-30, checked by `decide +kernel`. Then signs of m at q = 0 for two values of epsilon and the intermediate value theorem. [inf] Naive intervals may blow up through wrapping; then carry the 4x4 variational matrix.
5. *Tight box, 200-500 lines.* Cone lemma R1. Step 1's box is relative 5e-5 in epsilon; the certificates use a much smaller one. The interval Newton steps of `s1link.py` stay (N), or are repeated in the kernel.

Total 2.3-4.9k lines, medium risk (item 4). A Newton-Kantorovich proof around a polynomial approximation is an alternative. It avoids wrapping but needs a bound for the inverse of the linearised boundary problem; I would not start there.

Gain: "S exists" becomes a theorem, S is a definite object, and the CAPD shooting leaves the trust base. The step-4 programs still read CAPD boxes for the S1 profile; the second program shows they contain the right solution.

### 5.2 f3
F solves a linear fourth-order equation with smooth coefficients and exact data at sigma = 32. Global existence for a linear equation plus smoothness: 600-1200 lines (`SCOPE_CERTA`, route F-b). Then `IsF3Def`, `f3c1` and the measurability part of `u3` are theorems and f3 is not a premise. Note that the theorem must then define f3 with exactly those data, since Cert4 uses this f3 in its constraints.

### 5.3 The other (Q) items
`int_W_integrable`: two exponential tails, 30-80 lines. `f3c1`: from 5.2, or now from `F3Def` (`contDiffAt3_f3Of` gives C^3 everywhere, so **it already follows from `IsF3Def`** and `TipEncl`): 10-30 lines [inf: not compiled]. psi3 and h2 are already closed (`SDDef/`).

## 6. Trust outside the premises

1. **Lean kernel.** One kernel, one machine for the final build. A search of the repo texts for `lean4checker`, `nanoda`, `lean4lean` found nothing, so I found no replay by a second checker. Cost: hours of machine time, no lines (or a memory problem on this machine).
2. **Libraries.** Mathlib, CWFlow, ShortTime, DifferentialGeometry are kernel-checked. Only their *definitions* need trust.
3. **Definitions a reader must check.** Gamma0 (`C1/Gamma0.lean`, `C1/Gamma0Data.lean`: 3761 dyadic modes, b2, X0, L0); `F0`; `flowVel` and `flowVel_eq_neg_kss` (`Curve/N1Basic.lean:278`: this is the link to "normal velocity = -k_ss"); `IsFlow`; `IsMaximalCDF`; `EndgameConclusion`; `curv`. For satisfiability also `Shrinker`, `psi3C`, `h2C`, `f3Of`.
4. **arb / python-flint**: every (N) field, both programs. A bug there would hit both.
5. **CAPD 6.1**: step-1 shooting, the S1 profile boxes, the f3 boxes (3425) and inputs of the first theta certificate. For Cert1L-3L the second program does not need it.
6. **Floating point used inside certified bounds.** P1 (`step4/t3/slab.py`) forms some bounds with numpy sums and products and then inflates by 1 + 1e-12; T7 does the same with a counting argument. The argument is by hand. A related surprise did occur: numpy powers gave different tip knots on another machine (fixed in manifest v42).
7. **No second certified run of P1** (96 slabs). There is an independent float solver (`T/STEP4_INDEP`) and a run of the same code on a second machine. H1, windows, shells and residual norms of P2 were rechecked only in floating point; the 55 terms of Lemma 4c and the N3' sups only for room (`T/STEP4_RECHECK`, itself not reviewed as far as I found).
8. **sympy identities**: (I_j), Lemma id, Lemma str, gauge identities Y1-Y10, chart identity. Each disappears when the lemma that uses it is in Lean.
9. **Certificate to literal.** A tag checker compares numbers with JSON files. It cannot see whether the JSON is about the Lean object; this did fail once (C^3 against C^4 slow functions passed all tags). The second program written from the Lean text is the real safeguard, and its transcription rests on reading.
10. **Pins that are not reruns.** Manifest v44 pins the C^4 re-pad, INDEP_CHECK and STEP4_RECHECK as files.
11. **Same S and same f3 in Cert1-3 and Cert4.** Shown for the second program by R1 and a comparison of f3 boxes. Not a Lean statement. 5.1 and 5.2 reduce it to "the programs' boxes contain this S and this f3".

## 7. Which (N) fields could move into the kernel

| group | fields | verdict | cost |
|---|---|---|---|
| rows without S1: 29 of `NumEIW`, `NumD1`, `NumD1L2`, `NumUCanonOL` | 275 | **yes, moderate.** One or two variables, rational functions, exp, log, powers 2/3. Generic interval evaluator with soundness, then subdivision by `decide +kernel`. `Flux3/W57*`, `LemmaU/ConvSweep*`, `LemmaU/QHGhat.lean` (`PE.eval`) show it works on small cases | 3-7k lines + data; kernel time is the risk (W57 alone took about 5 min to compile) |
| `CellsCert`, `HJWCertN` | 6 | **possible later.** Seven variables, 18,879 leaves, roots; needs R11 first | 2-4k lines; many hours of kernel time |
| rows with S1 or f3 | 225 | **only after 5.1.** The Taylor pieces of S1 are then verified data; the expressions are large | 5-15k lines, very long checks; not moderate |
| `ClosureSigns` | 1 | hard for its size: 23 digits of an integral with 3761 modes needs thousands of high-precision evaluations with a proved alias bound | 1-2k lines, heavy |
| P1 slabs | inside Cert4 | **no.** 96 slabs, 1000-3200 modes, 128-bit data, time degree 16-24 (C1_AUDIT calls it infeasible) | - |
| P2 constants (179 slabs) | inside Cert4 | **no**, same reason | - |

## 8. What the existing trust lists miss

Compared with the trust section of `R/paper/hairclip.tex`, `T/PREMISE_AUDIT`, `T/R_INDEP` section 5.
1. **19 fields labelled "fixed-number" are statements about all functions** (H-V). In particular I found `proj123`, `q2lead`, `qfull` in no list as hand reductions, and `gb` only in one line of the PREMISE_AUDIT overview.
2. **12 of the 19 are avoidable**; 9 of them have a finished Lean proof that the main theorem does not use.
3. Existential integrable majorants in `ramp_chi` and `sm0-2` are mixed into numeric fields (PREMISE_AUDIT names only `hd_*`; R_INDEP names them in one line; the paper none).
4. The forcing identity behind `FN`, `FNW`, `FNWd` is not in the paper's list.
5. Hand-justified float inflation inside "certified" step-4 bounds (6.6).
6. No replay by a second Lean kernel (6.1).
7. `f3c1` is assumed although it seems to follow from `IsF3Def`.
8. `F` in `IsF3Def` has no equation; the paper's phrase "the adjoint profile" hides this.

## 9. Order of attack

| # | step | removes | lines | depends on | parallel with |
|---|---|---|---|---|---|
| 1 | Wrapper `Cert2`/`Cert3` without EA, EB, SU, `f3c1`, `int_W_integrable`; SR by parts | 14 of 23 H/Q fields | 0.3-0.7k | - | all |
| 2 | Second kernel replay; correct the paper's labels | item 6.1; wrong claims | 0 | - | all |
| 3 | R6 theta lemma | the largest single analytic premise | 0.7-1.3k | - | 4, 5, 6 |
| 4 | `GaugeLink` | first link of C-1 | 1.2-2.2k | review of CERT4S | 3, 5, 6 |
| 5 | S as a theorem (5.1), then f3 (5.2), then R8 | possible emptiness; CAPD shooting; `u3`, `IsF3Def` | 3.4-7.1k | f3 after S | 3, 4, 6 |
| 6 | R7, R3, R12, R5, R10, R11 | rest of the hand reductions in Cert1-3 | 2.4-5.6k | - | 3, 4, 5 |
| 7 | First exit (H-A3) | P1 becomes pure data | 2-4k | 4 | 8, 9 |
| 8 | Rows without S1 into the kernel | 275 of 507 N fields | 3-7k | R5 | 7, 9 |
| 9 | (P2-a), switch, constraint zero, clause table | H-B1 | 4-8k | 4 | 7, 8 |
| 10 | Theorem P2, Steps 2-6 | H-B2 | 20-50k | 9; use lemma of 3 | - |

After 1-6 (about 8-17k lines), **no hand proof is left in Cert1-3**. After 7, none before t96. Step 10 alone is larger than everything else together. No existing theorem states P2 in general form; if step 10 is refused, "no hand proof as a premise" is not reached.

The Brouwer step in 9: a file-name search of the installed Mathlib found no Brouwer fixed point theorem. Either prove it, or show the perturbation is Lipschitz with a small constant and use a contraction (300-800 lines, new bound needed).

A cheaper protection for 7-10 is a second certified P1 integrator and certified reruns of the float-only rows. This does not remove hand proof, but it covers the place where errors were actually found.

## 10. What remains at the very end

Even with all ten steps done:
- the Lean kernel and the definitions in 6.3;
- arb for P1, the P2 constants, `ClosureSigns`, the rows with S1 and probably the cell table;
- the reading that each program computes the Lean statement it is cited for (Lean cannot see this);
- the float-inflation arguments inside those programs, unless they are rewritten in ball arithmetic.
So the honest best statement is: "every mathematical step is checked by Lean; the finite computations are done outside Lean by interval arithmetic."

## 11. Not checked
I did not verify any inequality, run any program or compile Lean. I read step-4 texts for structure and lemma lists, not for correctness. I did not read all of CWFlow. CERT4S and STEP4_RECHECK are taken from their reports. Mathlib was searched by file and word, not completely.
