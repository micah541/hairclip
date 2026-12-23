# LOG (resumable) - independent recheck of step-4 constants
Plan: A coercivity C1+C2 (coer.py: own hp-Legendre Galerkin + explicit tail + verified Cholesky, per slab sub-ball), B Garding mu1/mu2 and E2/ramp constants,
C Lemma 4c dominant terms + n3far, D cconst, E P1 norms/switch, F H1/shells, G level 4.175e-14.

## Progress
- mybase.py (own reader of tip base) agrees with t6/base.py to 5.4e-32 (slabs 2,100,180). PASS.
- coer.py: own coercivity certificate (coer_sym.py: identities exact). run_coer.py 2 180 -> scratch/coer.jsonl (resumable), target c = pinned c_I + 2e-8 on the whole slab. First slabs True.
- outer.py (own whole-curve reader), garding.py: E2 G22/G12/G02, strip, ramp, mu1, mu2; run_gard.py queued after coer (scratch/gard.jsonl). Tests slabs 2, 100: all pinned constants confirmed (own <= pinned).
- outer.py/garding.py/c3.py/farg.py/far.py/gam.py written and tested; queue.sh runs coer -> c3 -> farg -> far -> gard one after another (scratch/queue.log, *.jsonl resumable). nan guard in up/lo added before the final coer run.
- clos.py: own S-procedure closure + exact rational LDL: all 25 intervals, own rho_c >= pinned on all (min 0.0451 vs 0.04492). Lemma 4c terms x10: still certified, min 0.04493. x100 fails.
- level.py: level formula recomputed on all 179 slabs: 4.174167e-14 (slab 2), ratio 1.0000000. With the tex's own wording of S_r (rho(17.25)^(-1/2) Rs) it is 5.378e-14 (tex: S_r<=2.5e-16 uses the local ||r||): wording item.
- resid.py: float residual norms (own march). h1own.py: float H1 at 33 labels. winown.py: float windows/shells. tipjets.py: Lemma 4a sups. atp.py: A~+, kappa e. sw.py/swmod.py: P1 norms and switch.
- N3' data x2: camp43.py (their program, scaled input, output in scratch) still closes; x5 fails (theta_3<0).
- RESULTS so far (Dec 22): switch: own Y_raw 2.088e-14, modulated 3.413e-13, F=(1.11e-25,2.0e-23,3.69e-20,2.13e-15), all below inputs. P1 ball norms ratio 1-1e-10. Windows own/pinned .42-.49, shells <=.026, H1 sqrtLam 7.6e-10 vs 2.01e-9. Residual norms float: R2 .94-.99, Rs .99, RIs .94 of pinned (8 slabs); R1 only on x<=255.
- queue restarted 08:02: coer 41-180, c3, farg, far, gard (rest), tip (all slabs), coer2 2-40 (rerun with the nan guard). Then fill REPORT.md and hand back.

## Dec 22 22:40 (session 3)
- coer.py slabs 167-175 "False" = MY enclosure limit, not an unsafe constant: exact point tc=-.3682 of slab 167 passes with c up to .069 (pinned .0530257). Cause: first-order Taylor on subcells in the tc-difference of A_j lost the cancellation in V. New coer2.py (order-6 Taylor, separate second-order error scalars; also adds a missing second-order e2*r term of coer.py): 1-10 balls per slab. ALL slabs 2-180 rerun (coer2.jsonl); coer.jsonl results are superseded.
- garding G22 excess on slabs 63+: spatial cell width at x=0 (true sup at x=0, slab 180: 14.34389 <= pinned 14.34457). garding2.py = finer cells there and on the ramp; all slabs rerun (gard2.jsonl).
- queue2.sh: coer2, gard2, tip, far, farg, c3 (one after another).

## Dec 23 00:10 (session 3, cont.)
- coer2, gard2, tip, farg: all 179 slabs True. c3 running (queue2).
- far.py "False" on slabs 2-5,10,20 for re (j=3): MY ramp cell width (.02). Exact point tc=-1 of slab 10: own/pinned 1.32, 1.03, .978 at cells .02, .005, .002. run_re2.py (cells .002) confirms re, all j, on these slabs (max ratio .991). Not unsafe.
- queue3.sh (waits for queue2): atp all slabs, re2 all slabs, gam all slabs (4 balls), far3 (far constants except re) on all remaining slabs. Outputs atp.log, re2.jsonl, gam.log, far3.jsonl. Then fill REPORT.md, hand back.

## Dec 23 05:15
- queue3 done: far3, re2, c3 all True on all remaining slabs. gam.py with 4 balls gave gamma_1 up to +1.5% over pinned: MY ball width; 16 balls give -7.7% (slabs 13-16). Rerun of all affected slabs (gam_fine.log), then atp.log with more digits. Then fill @@GAM@@, @@ATP@@ in REPORT.md and hand back.
- Wed Dec 23 05:54:22 PST 2026: gam_fine/atp evaluated, REPORT.md final. DONE.
