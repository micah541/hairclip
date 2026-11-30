# D1_ASM log: SA_level_atT at level 0 (assembly of (D1) along d1_tree)
2026-11-27T07:44:05-08:00 start. New Lean files only in Hairclip/SAD1/ (Asm0*.lean). Compile via tools/compile.sh (lint + lq.sh 4000).
Pre-existing SAD1 + SA hashes: logs/pre_existing_SHA256SUMS.txt.

## Lean compiles
- 07:47 SAD1/Asm0Forc.lean run 1: rc=1 (simp order in continuous_nonEps; exp_add rewrite). run 2: rc=0, 0 warn, sha 9e43ca88... (forc/0/F2 node: forcing0_le). logs/raw_Asm0Forc_{1,2}.log
- 07:56 SAD1/Asm0Main.lean runs 1-4: rc=1 (nlinarith/linarith; run 4 exposed a SIGN ERROR in my first PW0: base rate written as -e28*Gh00*E, i.e. dissipative; corrected to +e28*Gh00*E, the chain's growth term). run 5: rc=0, 0 warn, sha 058b8813 (gp0_arith, PW0, Src0, d1_level0, SA_level_atT_0_of).
- 08:02 SAD1/Asm0Time.lean runs 1-3: rc=1 (namespaces Conv/TR; convWg simp normal forms; Glit match). run 4: rc=0, 0 warn, sha 00783d27 (hjw_tr, tr_sq2, convWg_zero/one, convW_tr0/1, rampG_continuousOn, ramp_tr, ramp_tr0, ramp_tr1).
- 08:10 SAD1/Asm0Src.lean runs 1-2: rc=1 (prof nil simp; parse; IntervalIntegrable measure metavariable). run 3: rc=0, 0 warn, sha d88fe777 (Finf/Fq/Ftop/F01/Fy, tables from NumD1 fields, rampCS_le, src0, src0_tr).
- 08:14 SAD1/Asm0Lit.lean (generated, tools/gen_asm0lit_lean.py from tools/Asm0Lit_head.lean + tools/gen_asm0lit.py) run 1: rc=1 (rho0 not unfolded in norm_num set). run 2: rc=0, 0 warn, sha 53989fa0 (cv0/cv1_bound, lit_*, tot0_lit, src0_Src0, SA_level_atT_0_of_PW0).

All final compiles: rc=0, 0 errors, 0 warnings; heavy=[] (closure <= 2917 MB); int_lint 0, int_plus_lint 0, token scan 0 (5 files);
25 #guard_msgs, all [propext, Classical.choice, Quot.sound]. numerics_table --strict --lean-dir SAD1: 81 OK, 0 FAIL, 0 UNREADABLE
(logs/numerics_table_SAD1.log; the Asm0 files carry no @cert tags, their literals are field/Consts literals or d1_tree node values).
Pre-existing SAD1 + SA hashes verify (logs/pre_existing_SHA256SUMS.txt); `find -newer .t0` lists only the 5 Asm0 files. No lean.exe left
(tasklist). No lake build, no commit. Python: tools/dump_asm0.py (read-only exec of d1_replay_v3.py prefix, writes out/asm0_trace.json,
<800 MB, nice 19); tools/gen_asm0lit.py (exact rationals); tools/gen_asm0lit_lean.py (writes Asm0Lit.lean; refuses non-generated files).
snap/ + snap/SHA256SUMS = final tree.

## Fidelity table (Lean ↔ d1_tree node ↔ text)
| Lean | d1_tree node / chain | text |
|---|---|---|
| Asm0Forc.r0F, forcing0_le | forc/0/F2 = (r0'·sqrt(I_int)+sqrt(Feps2_0))^2, R3.r0_honest(betabar, alpha1, abar, abar) | SA:281-290 (Step 6) |
| Asm0Forc.forc0_arith (room 1.0027e-9) | target F2_0 | SA:124 |
| Asm0Main.gp0_arith (room 6.4e-8: Lean loss abar/14 vs chain 2abar/14, L-5) | asm/0/gp, w/0/Ghat_core/0 = 4347.6556357949 | SA:121 |
| Asm0Main.PW0 (OPEN) | Steps 2-5: base pairs/Young, Lemma L(ii), zones, ramp classes pointwise, outer T2, kappa^o | SA:205-277 |
| Asm0Main.Src0, d1_level0, SA_level_atT_0_of | Step 7 / Lemma A:lem:int inputs | SA:114-127, 301, 318 |
| Asm0Time.hjw_tr, hjw_tr_e | J^e_m = J_m(1+kJ)+s_m/gp, window (J, s) | SA:183-188 (Lemma HJ, Cor. exp) |
| Asm0Time.tr_sq2, int_sq_comb | convk with G applied to J^e (Minkowski in time) | SA:181-183 |
| Asm0Time.ramp_tr (= trq ∘ conv_true_of_SAHypT) | cv(k, tab) = trq(cvw, cvd, gp, rho) | assembly_rep.py:144-147 |
| Asm0Src.Finf + infl_0_0 | asm/0/inflow = cbar·cv(0, infl_tab(0)) (trace rec 0-2) | SA:206 |
| Asm0Src.Fq + q_0_0 (Ghat_ramp 2258.95..., YC 83.7046569825..) | asm/0/ramp_comm = cv(0, q0) (rec 3-5) | SA:236-240 |
| Asm0Src.Ftop + topJ_1, tab1 (a0 = a1/196) | asm/0/top = cv(1, topJ) (rec 32-34) | SA:241-243 |
| Asm0Src.F01, rampCS_le, Time.tr_prod (l = 31.70980987593) | class (0,1) data: trp(cv0, cv1) (rec 14-20) | SA:246-249 |
| Asm0Src.Fy, Ky = 1/(4 aminR 0.3034) | class (0,2) young, delta 0.3034 (rec 29-31) | SA:244-249 |
| Asm0Lit.tot0_lit (rooms 9.77e-10 / 2.03e-2 / 9.94e-10) | asm/0/D, D_window_const, D_window_slope vs Dsrc0, Ds0 | SA:301, 318 |

## Findings
- A-1 (fixed during this run, recorded): my first PW0 had the base rate with the wrong sign (dissipative); the compile exposed it;
  PW0 now has +28^-4·Gh00·E^A_0 (the chain's growth term). No PW0 version was ever used to prove anything false.
- A-2 (for the PW0 proof, chain record): the chain's ramp q-table uses YC_{j+1} (weights_t2 coefficient) in the interpolation
  remainder (ramp_rep.py:197), the text says Ytilde = Y_c (SA:236-240). NumRamp0.q_0_0 carries YC = 8.3704656982539e1 < the replay's
  Yc node 83.704656982606. So Lean's PW0 must take Ytilde|[14,40] <= 8.3704656982539e1 (admissible iff Lean's exact YC_core[1] is
  below it, which lit_coef asserts), not the Yc node; Gh00, Ghat_ramp (computed with the larger Yc) stay valid upper bounds.
  Relative size 7.4e-13.
- A-3: rampG/src0 are stated with the two-sided sDer (as conv_true needs); PW0 uses zJ = zeta (Jets). They agree on the open
  s-interval (zeta_eqR), so the PW0 proof must transfer integrals with integral_congr_Ioo (as rampCS_le does).
- A-4: SAlit.gp 0 is used as the rate of 𝔰 (not the chain's gp point 0.2429264248821); the literal tree absorbs it.

## Owed (next units), in order
1. PW0 B τ' N2 (src0 B) under SAHypT + NumD1 (level 0): U3 coefficient boxes (A-jets from NumFab, Faa di Bruno r <= 2,
   A0 via dqA_eq_integral), U6 base classification of the 26 monomials + Young (delta = a_min/10) + Lemma L(ii) with a Lean
   Ytilde (constant <= 8.3704656982539e1 on [14,40], quintic rises, plateaus 85.630858328634 / 121.01244111945) + zone
   domination (crude route), ramp class pointwise bounds (true coefficient <= NumD1 profile: prof_major), outer T2 with
   NumOuter0/NumOuter (κ00, κ01 nodes, Ytilde_O·sup_rho) and the box hypotheses. Then SA_level_atT SAlit 0 is closed by
   Asm0Lit.SA_level_atT_0_of_PW0.
2. Level 1 (L4 class, foot, Young pairs, F3 zone field, cv(2,·) at k = 2 needs convWg_two with beta terms).
3. Gate G2 (Fable) on: PW0 statement, src0 weights, the trace-derived point values (e0p, e1p, l01, delta02, rho0).
4. Pinning of the d1_export stage and of this trace (out/asm0_trace.json) in a later manifest stage.

## Final report (also the agent's reply)
1. Level 0 is NOT closed: SA_level_atT SAlit 0 is proved only modulo one open statement, PW0 (the pointwise Steps 2-5: base classes, Lemma L(ii), zones, ramp class coefficients, outer T2). Step 3 is not closed.
2. Proved (5 new files in SAD1/, all compiled via lq.sh 4000, rc=0, 0 warnings; 25 guards, all std axioms): Asm0Lit.SA_level_atT_0_of_PW0 : NumD1 → (∀ SAHypT instance, PW0 B τ' N2 (src0 B)) → SA_level_atT SAlit 0.
3. Asm0Forc: node forc/0/F2 (Minkowski + non-ε bound + NumForc), room 1.0027e-9. Asm0Main: gp0 node (room 6.4e-8) and the Step-7 assembly via level_bound_0T.
4. Asm0Time: H-J-W/exp-window triples, Minkowski in time, convWg at k = 0, 1, ramp_tr = trq ∘ conv_true_of_SAHypT (the chain's cv(k,tab)).
5. Asm0Src + Asm0Lit: explicit src0 (inflow, q0, topJ, class (0,1) by CS/trp, class (0,2) Young δ=0.3034), tables from NumD1 fields; tot0_lit: D ≤ Dsrc0 (room 9.77e-10), window const ≤ Dsrc0, slope ≤ Ds0 (9.94e-10), uniform in σ_tip.
6. Finding A-1: my first PW0 had a sign error in the base rate; the compile exposed it; corrected before any use.
7. Finding A-2: chain ramp q-table uses YC_{j+1}, not Ỹ = Y_c (ramp_rep.py:197 vs text); the PW0 proof must take Ỹ|[14,40] ≤ 8.3704656982539e1 (7.4e-13 rel.).
8. Checks: int_lint 0, int_plus_lint 0, token scan 0, heavy=[] (≤ 2917 MB), numerics_table --strict SAD1 81 OK / 0 FAIL; pre-existing files unchanged; no lake build, no commit, no lean.exe left.
9. Records: lean_wp/D1_ASM/ (LOG.md with fidelity table and owed list, logs/, snap/ + SHA256SUMS, tools/, out/asm0_trace.json).
10. Next: PW0 at level 0, then level 1; Fable gate G2 on PW0's statement, src0's weights and the trace point values.
