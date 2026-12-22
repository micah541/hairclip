# R_C4PI: adversarial review of the C^4 re-pad, the premise certificates, and hairclip_blowupPi (Dec 21, 2026)

**Verdicts.** A (C^4 re-pad): **SOUND**, records items only. B (premises): **SOUND for the S1/slow-function rows; the step-4 rows are conditional on step 4.**
C (`hairclip_blowupPi`): **right statement for the clip.** Nothing blocking, no false literal found.
Labels: [cert] own arb/exact computation, given the CAPD row files, the step-1 tail theorem and the outA5 hull of F; [read] code reading; [est] float.

## A. step3nl_v4c_c4repad
| check | result |
|---|---|
| Lean `SDDef.psi3C, h2C` = c4fun | [cert] own evaluator from the Lean text: jets 0..4 at 26 points incl. next to the joins agree to 6e-51; jumps at the 19 joins <= 6e-52 |
| shim replaces all jets | [read] all access paths (`MOD.Hcorr`, `P.Hd`, `h2res.jets`) covered; no chain step reads another one |
| producers complete | [read] outside the 36-step chain every script using psi3/h2 imports c4fun. One file cited outside it, `UNITM_G0/out/mod_replay_run1.json` (gp00, gp01, gp11), does not depend on psi3: the values are the Gram of L*f1, L*f2 on f1,f2-perp ([cert] 174.1944, -89.5920, 46.1434, consistent with the boxes) |
| new literals cover the Lean fields | [cert] 40 constants or box ends recomputed from the Lean definitions, all pass; 28 of them are among the changed literals (`check.log`, `nlin_far.log`, `gs2_own.log` is B) |
| Qfull at the PADDED c13, c23 boxes | [cert] 6.02881 <= 6.19418. Needed: the producer ran at the raw boxes, Lean quantifies over the padded ones. Tested at the 4 vertices (the form is affine in c13, c23), on f1,f2-perp (larger class) |
| 482 derived ModC values | ModArith is a list of `norm_num` facts on those same literals, so consistency is proved when it compiles; exact-rational gate passes. c23 is only compared with the box chain (`ex23_l`) and used in Qfull. H33 and the other kept composites are ModArith facts |
| E0/E2/E_I right side of the B&B = Lean `totS` | [read] term by term; [est] `tots.py` translates `totS` mechanically from the Lean text with the NEW literals: own maxima of (totS+F0)/Lambda on all 21 A15/A125 rows agree with the B&B point values within 2e-6 and stay below U by about 5.0e-4 |
| rounding of constants fed to the B&B | [read] each JSON double is the nearest double on the safe side of the Lean rational; targets U rounded down |

Recomputed fields (relative room): GABN 2.1e-5, NH2R 3.2e-3, RA2 6.2e-3, RB2 0.71, AG_MIN 1.3e-7, CD1 4.2e-4, CD0 8.8e-4, CA1 1.1e-11 absolute (sup is 32 at sigma = 32; `ca1.log`),
CA0 6.2e-4, CB0 3.9e-4, e1_0..2, e2_0..2 (4.7e-3 to 2.3e-2), r0, r1 boxes (1e-2), g33L (3e-2), gA, gB (2e-2), h2chi 4.4e-2, N3E2 1.06e-5, N3P 2.1e-3, N3Pi 8.8e-4, Qfull 2.7e-2,
NF1 3.4e-3, NF2 1.0e-3, NF3 1.8e-2, NF4 1.3e-3, NF5 5.7e-3, NF6 6.0e-3, NF7 (A0, A1) 0.115, ND7 5.2e-4. NumE0N is covered: GABN, NH2R, RA2, RB2 are its four fields.
(`check.log` prints CA1 as FAIL: a coarse last cell of 1/200; `ca1.log` settles it.)

**A-1 (records).** `K6/NumericsK6C.lean:37,40,44`: three wildcard `TQ[...][*]` tags are not read by the re-pad tool. eiC did not change, so no number is affected.
**A-2 (records).** State in the report that `modsups`/rate consumers rely only on the cell tables, which were re-certified, not on the old point outputs.
**A-3 (wording).** The report's "0 provably false" is correctly qualified there; do not quote it as "all old literals were true".
Not pinned yet.

## B. step3nl_v4c_premises
`s1_arms.py`, `step4_clock.py`, `misc_checks.py` read in full: Lean text asserted verbatim, contiguous exact covers, S1 enclosure and the sigma_tip bracket included, tail theorem beyond sigma = 13
(bounds decrease), directions right. Own recheck [cert]: all 9 GS2 rows (GS2Cells 5.39187e-4 <= 5.40e-4; psi3' 83.344 <= 83.4; h2' 1691.3 <= 1700; k, psi3, h2 rows), the bound behind agC (AG_MIN);
k(0) and |S1(0)| from the last CAPD row.
**B-1 (should state).** lambda1 <= 6.75e-5 (room 0.147%), t1 > 0 and lambda1 > 0 come from pinned step-4 outputs (`t1clock.json`, `h1slab`). They inherit step 4. A repair of the step-4 closure (`step4/p2/v43`) is in progress;
rerun `step4_clock.py` on its final outputs before pinning.
**B-2 (records).** launch room 1e-11 is an artefact of stopping the bisection, as the report says.

## C. Main/StatementPi.lean, HairclipMainPi.lean
* **Conclusion.** Phi 0 is the explicit curve for a root b2 of the closure integral in the tiny certified bracket; `IsMaximalCDF`; `EndgameConclusion` gives Tstar = T finite, `not_extendable`, |kappa| >= c (T-t)^(-1/4) near pstar, energy to infinity, bounded curvature off pstar. So it does say: finite-time blow-up of that curve's own flow.
* **Orientation.** S1 has tangent -i and k(0) > 0; the clip has tangent +i at pi and phi0'(pi) = -40 [est], so traversed with decreasing theta it has tangent -i and positive curvature. The charts allow a decreasing theta; `far_end` then forces thetaend = 0, the far end; `farCentres = uIcc (theta(490)) 0` is the right arm.
* **Existentials.** The hand-off is asked for every root in the bracket and every maximal flow from it. b2 and the flow are unique in fact, so this is harmless. The H6 antecedent is discharged in the proof, so the implication hides nothing.
* **Bf/f3.** Bf is fixed to `BfOf S`; f3 is tied by `IsF3Def`; D is fixed by S and f3. S is a hypothesis (no existence form).
* **Vacuity.** I found no premise that is false for the real data. This is not a proof of joint satisfiability: Cert4 contains the whole step-4 link C-1 by hand.
* Paper and STATUS_TAKEOVER already point to `hairclip_blowupPi` and mark the tip-0 theorems as not applying.
**C-1 (minor).** The four tip-0 theorems remain in the tree with a premise false for the clip. Keep the warnings, or remove them before release.

## Repo state (added after HK15)
`strip_diff.py`, comment-stripped (nested comments and strings handled) against HEAD 5a4fc78: of 13 tracked Lean files that differ, only `E02S/Const` (58 numerals), `ModM/Const` (571), `ModM/Arith` (3447) change in code,
and there only numerals change (identical after masking numbers). The other 10 differ in comments only. The three files equal the stage's `final/` up to line endings.
HK15 build logs (read, not rerun): All15 and HairclipMain, L, C, Pi all "Build completed successfully", no sorry warning. So the ModArith facts are now kernel-checked on the new literals.

## Not checked
I did not compile Lean myself (HK15 logs read only); the B&B itself was not rerun and the float maxima prove nothing; the other ~100 changed literals (cubic table CF*, NumNl0, forcing FN*, XU3/EPS1, Garding, M_STRIP, C3S) only by tag and code;
the outA5 hull, the bump bound, CAPD rows and tail theorem were taken as given; ArmEnd/Ramp/Core, launch and hd rows by reading only; step 4 and C-1; whether eiC literals are right (unchanged, already C^4).
