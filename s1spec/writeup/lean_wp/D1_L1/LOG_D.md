# LOG_D (fork D: PW1CutNum, PW1CutPt, PW1Cut, PW1Out)
2026-11-27T10:21:45-08:00 start; tools/d_check.py (symbolic listing), tools/d_lits.py (19 exact checks, ALL OK, rooms 3.9e-14..1.8e-13).
## Compiles (all via tools/compile.sh -> lq.sh 4000; logs/raw_<file>_d<n>.log)
- PW1CutNum (generated, tools/gen_d_num.py): d1 rc=0 sha c5fc29fd. 19 dclit_* literal lemmas (norm_num, exact) + dc_nonneg.
- PW1CutPt: d1 rc=1 (abs_add name, nlinarith timeouts), d2/d3 rc=1, d4 rc=0, d5 rc=0 (guards added) sha b283df15. kbound, ramp1_pt.
- PW1OutPt: d1 rc=0 sha 006b39e5. out1_pt.
- PW1CutYoung: d1 rc=0 sha 9391e20e. ramp1_young_pt, out1_young_pt, dlO13.
- PW1Cut (imports PW1Coef after COEF READY): d1 rc=0, d2 rc=0 (omit + guards) sha 55d6edf9. Gr1/Grd1/Gr1_ends/Gr1_hasDerivAt,
  K0_R3 (εωR3 = ε(Ξ3+Ξ)), cQ1_int_on (any [p,q] ⊆ [lo,hi]), cutRamp_at, **cutRampSpec_holds : CutRampSpec**.
- PW1Out: d1 rc=0, d2 rc=0 sha 6023f5f0. Th_out, cutOut_at, **cutOutSpec_holds : CutOutSpec**.
## Checks
- int_lint 0, int_plus_lint 0, token scan 0, no bare import Mathlib (6 files, 1013 lines); 11 #guard_msgs std axioms
  (dclit_q11_10, dclit_o12_10, kbound, ramp1_pt, out1_pt, ramp1_young_pt, out1_young_pt, cutRampSpec_holds, cQ1_int_on,
  Gr1_hasDerivAt, cutOutSpec_holds). numerics_table --strict SAD1: 81 OK 0 FAIL (D files carry no @cert tags: literals are
  NumD1Comps/NumOuter1 field literals). Snapshots snap/ + SHA256SUMS. No existing file edited; no lean.exe of mine left.
## Report
CutRampSpec and CutOutSpec PROVED (no extra hypotheses beyond SAHypT, NumD1). Rooms of the coefficient literals 3.9e-14..1.8e-13
(tools/d_lits.py = tools/pw1_comps.py). Ramp: one IBP of pair (1,2) m<=2 (Gr1 vanishes at ln14, ln28; no point term),
m=3 monomial direct into class (1,2) data (entry (3,0)), jets of A0'', A1', A1'' folded (|z0|<=1/50, |z1|<=9/10) into classes
(1,2) data / (1,3) Young (delta13 aminR Th z3^2), top pair route J. Outer: direct, T2 classes with NumOuter1 sups, T3 (1,3)
with delta = 249750000/10^9 (folds 331/500, 583/500; jet of A1' in pair (1,2) folded into class (2,2) as in outer_L2).
Note: cQ1_int_on gives interval integrability of cQ1 on any [p,q] ⊆ [ln14, ln700] (may be useful to the assembly).
