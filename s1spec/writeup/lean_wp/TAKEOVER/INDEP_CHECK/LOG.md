# INDEP_CHECK log
- `leanx.py`: Lean text to Python evaluator. Load test on Cells, EIS, E02S, HJWN files.
- Original verifier scripts read so far: none.
- `prof.py`: S1 profile; own Krawczyk at x=80, order 100, step 1/16, 1000 bits. Sign found from the ODE: p(0) = -D (Gamma(0) on the negative axis) with k(0) > 0 and T(0) = -i.
- `cells.py`: first run used the box D4,V4 <= 16 scales; the outer-region test failed there (own test too crude), replaced by 256 scales with the degree-2 scaling argument. No Lean number involved.
- (session 2, after usage reset) `arb**int` returns nan for balls containing 0 (python-flint); all powers now go through `pw`. That was the only cause of the nan values of `tm`.
- `eiw.py` (NumEIW, all clauses): 43 rows, all PASS -> out/eiw.json. 44 s.
- `cert1.py` (TipEncl, TipS, ArmEndS/RampS/CoreS, GS2Cells, GS2Sups, DProfFacts, DProfFactsC, NumModFF.agC/agS): all PASS -> out/cert1.json. 61 s.
- `cells.py --all` (CellsCert A15 + A125, HJWCertN 4 facts): all PASS -> out/cells.json. 48 min.
- `eit.py` (NumEIT): in work (needs K6/CLinkDefs.lean for cQ).

## Session 2 (Dec 22, ~12:00 PT on)
- runner: `indep_check_scratch/runner.sh` takes lines `name script args` from `queue.txt`; to resume, start it again and requeue what is missing in `log/runner.log`.
- eit (NumEIT BU1 box sups): all rows through ZB_A1 PASS (`out/eit_part1.json`); ZB_B1, ZB_EA0, ZB_DQ0/1, ZB_kU queued as `eit_part2`.
- eit2: C0P, NP3, NH2, NP12, C0Hb, NAB, FNW*, FNWd* PASS; hd_ envelopes (A0,B0,EA1) slow, queued as `eitenv`.
- e02: NumGard, strip/comm, NumE0N, drift, C3S PASS. alin ALIN_W1B / ALIN_BB were UNDECIDED with a first-order alpha bound; second evaluation (float secants) below the literals; new second-order Taylor form `alin2` gives PASS (7.0406 <= 7.8967, 6.2019 <= 6.2199).
- shell_one 17 PASS, shell_prof 9 PASS.
- Own tool bug found and fixed: `sabs` on a cell where the argument changes sign returned a union enclosure of the higher coefficients, which is not valid in a Taylor form (|f| is not smooth). Now only the order-0 enclosure is used there. Affected runs (drift, shell_prof, nd1) are rerun; the other modules do not use it.
- nd1.py (NumD1, NumD1L2), numu.py (NumUCanonOL) written; numu's kernel formulas agree with the literal Lean definitions (iterated derivatives) at random points to 1e-20 (`selftest`).
- Still no original verifier script read.
- chart.py (ChartNum): core PASS (6 rows; both zones), selftest: own deviation series equals a literal port of the CE derivation (k<=4). ramp queued; shell needs more digits near x=60, so `prof2.pkl` (order 165, 1200 bits) is made first.
- Note on prof.pkl: coefficients are stored with 110 digits and the radius is not enlarged for that rounding (effect <= 1e-110, radii >= 1e-106 with a factor-4 slack in k0,p0); prof2 includes it.
- ChartNum ramp: 8 ramp_chi rows + 10 ramp_jet rows PASS (tightest beta33 room 1.2e-3 with parameter-box splitting; first run without splitting was UNDECIDED). `chart_ramp.json`, `chart_ramp_jet.json`... see out/.
- numu.py fixed (own tool bugs: splitting rule when an enclosure is not finite; `^[j]` iteration; c'_j now by exact rational coefficients). link + launch (36 rows) PASS.
- nd1L2: 63 PASS, 4 UNDECIDED (own |.| at sign changes too wide), 1 ERROR (`if` in Yz2); sharper |.| makes q_2_1, top2_2, Ycoef_250_350_lvl2 PASS; rest requeued (nd1Lx).
- adj.py fixed (Newton must be iterated to convergence at each X; first version stopped after one step and gave a wrong W): own adjoint eigenvalue lam = -0.25615322053588316 (X=60), 1.9e-9 above slowLAMT = -0.2561532224577463 (allowed: the premise only bounds the residual u3).
- nl0.py (NumNl0) written; selftest: own QR/Lam formulas agree with the literal Lean definitions by high-precision differences.
- f3.py: NumMod (16 rows), NumModE0 (2), NumSpectral without theta (6), NumModFF integrals (33) all PASS with own profile and own f3 (tool bug fixed: eigenvalue test by congruence instead of a matrix inverse).
- numu ints: only int_W_em2s undecided (own cells too coarse, refined); hair rows are literal identities (trivial).
- nd1 full: 76 PASS (75 in log + earlier), sliver G1, G2 undecided (iteration cap; queued with a higher cap); nd1Lx: q_2_1, top2_1, top2_2, Ycoef PASS, q_2_2 undecided (iteration cap; point values stay 0.4% below the literal; queued).
- base.py: theta_inf radius sharpened by the cone argument on [64,oo) (7.7e-35 -> 6.7e-52), needed for the shell chart.
- queue order: chart_s, nl0 lin/strip, e02 drift, shell prof/tabs, e02t, sweeps, envelopes, cf, nl0 gam, nl0 rem.
- theta.py: NumSpectral.theta PASS by an own Riccati matrix-inequality proof on [0,xChi1] (2192 cells, 6x6 form, constraints as states z_i). Integration by parts checked by theta_selftest.py. No operator theory or spectral data used.
- ChartNum shell: all 32 rows PASS (tightest EQ4 room 4.4e-6, B33 2.2e-4). ChartNum complete.
- cmp_capd.py (comparison only): own p,q,k,m lie inside the step-1 CAPD hulls (curve_br2.txt) in all 796 boxes sampled; own D, k0, sigma_tip inside the step-1 ranges.
- ShellProfNum.P2sq now with the exact quartic (room 4.6e-3): PASS. e02 drift PASS (6).
- nl0: lin0-2, off PASS; sl, sg, sm need a finer grid (requeued with 1/1024).
- FluxShellNum tables (24 rows) and NumE02T (16 rows) all PASS; numu ints 6, hair 136 PASS.
- NumUCanonOL complete: link 66, launch 36, ints 6, hair 136, outer kernels 22 rows, sweeps 4 x 2817 entries + 4 tails: all PASS (sweeps by a two-level sup: f on t-cells in arb, W unimodal in z=(y/Y)^4; 6 s instead of an estimated 3 h).
- coverage.py: every field of every premise structure has a row, except: NumMod EA/EB/SU (Lean consequences of NumModFF: Ge_fields_of_FF, SU_of_FF), NumMod SR0-2 (kapR rows + one integration by parts; checked by hand: -4 int rho f chi' w''' -> coefficient -(2 f chi'' - 4 f' chi' + 4 phi' f chi')), NumModFF.f3c1 (regularity), NumSpectral.lamt (exact identity), hd_A0/B0/EA1, NumE0T.cf, NumNl0 gq/mc (queued).
- queue order now: eitenv (running), nl0s, nd1G, e02cf, eitb1, nd1Lx, nl0g, nl0r.
- NumEIT hd_A0, hd_B0, hd_EA1 (6 rows) PASS (envelope now with factor 4; first version asked for 0.3% and was needlessly slow).
- Resolved: NumSliver.G1, G2 PASS (termwise Taylor form near x=16.25); NumEIT.ZB_B1 PASS (room 1.8e-5 is only the refinement stop; point max 0.42 of literal); NumRamp2.q_2_2 PASS (smooth majorant of |.| for terms with a sign change; actual sup 0.39% below literal).
- NumNl0 sl/sg/sm: first strip runs UNDECIDED (step function too coarse); new `strip2` (Taylor in alpha, x-integrals of g0,g1 with sign), `strip3` (sm, 8 sub-boxes, 1/2048), `sl` (second-order part on 1/1024 grid) queued; then gam, rem.
- READ (after own result): step3nl/cubic_E0fine.py, to understand why own Taylor coefficients CF_122, CF_302 are about twice the Lean literals. Reason: the certificate uses R3 = int (1-t) T2(u0+tw) dt with box sups, i.e. another (also valid) split among the monomials. The Lean field is an inequality for the SUM, and the excess of my split is absorbed by the room of the lower monomials (|h| <= 0.01). First run labelled these rows FAIL because it treated each coefficient as a separate claim; that was a wrong label of mine, not a false premise. Also the Lagrange remainder now uses the weight 3(1-t)^2.
- NumE0T.cf complete: 140 rows PASS (17 of them with the excess absorbed as above). Running: nl0 strip3 (x-Taylor), strip2, gam, rem, sl.
- NumNl0 sm0-2 all PASS; sg all PASS except sg*.11 (third order in alpha, strip5, running).
- NumNl0 sg0-2 all PASS (strip5). Total now 1031 PASS, 3 UNDECIDED (sl0-2, queued), 0 FAIL; gam running, then rem, sl.
- NumNl0 gq0-2 finished (see out/nl0_gam.json); rem running, then sl.
- rem: rewritten (x-Taylor forms on [28,xChi0], adaptive boxes on [0,28]); the plain boxes did not converge near x=30.5.
- NumNl0 mc0-2 and sl0-2 PASS. FINAL: summary.py 1061 PASS, 0 UNDECIDED, 0 FAIL. REPORT.md written by fill_report.py. Runner stopped.

## Round 2 (after TAKEOVER/R_INDEP/REVIEW.md): M-1, M-4, minor items
- Read original f3 code (allowed for M-1): step3/gen_hs3.py, step3/run_lyap.py, step3/inA5.txt (header, initial data), step3/outA5.txt, step3/wstar_refined.json,
  step3nl_v4c/agent_mod/lemma/lyap_copy.py, agent_mod/ibp/ibp_boxes.py, step4/p2/t9h/{h1,ift}.py (import ibp_boxes). FINDING: step 4 takes f3 from ibp_boxes = the hulls of
  outA5.txt = one initial value problem: L^T w = lamt w backward from sigma=32 (x0 = 32-sigma_tip) with exact double data ws_j(x0) (columns ws0..3 of inA5.txt, zero box), lamt = -0.2561532224577463 (exact double = slowLAMT).
- f3cmp.py: 3425/3425 CAPD rows contain the recomputed ws0..3 over the whole row interval (first run used wide Taylor ranges and was UNDECIDED; ranges now by monotonicity or sub-cells).
- litcheck.py + lean_snapshot.json: 34 typed row literals, 12 constants, 625 definitions. negtest.py: false upper and false lower bound both FAIL.
- numu: int_W_integrable now HAND. prof.py: the rounding of the stored 110-digit coefficients is now added to the radius for every digit setting.
- s1link: chain with adaptive X (jump 64->72 was too large at |C|=2.7).
- Final regeneration: old outputs are in out_round1/; order in PIN_LIST.json (`run_order`).
- FREEZE 2026-12-22 18:40:08: full regeneration queued (runner). s1link PASS: final radius 7.6e-105 in k0 inside the prof.pkl box 1.4e-103.
- 19:29:31 regen: prof, prof2, f3orig, f3cmp, f3, theta, s1link, cert1, eiw, numu, shell done, all PASS (1 HAND). proflink.py added (prof2 box).
- 20:08:40 regen: nl0 (all parts) done with step-4's f3; every f3 row PASS as in round 1. e02 next.
- 2026-12-22 21:24:07 FINAL: regeneration complete, one code version (4b74fc03ccb2), 1064 PASS, 1 HAND, 0 UNDECIDED, 0 FAIL. proflink PASS. REPORT.md and PIN_LIST.json written. Runner stopped.
