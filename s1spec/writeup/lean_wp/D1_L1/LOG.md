# D1_L1 log: (D1) level 1 (SA_level_atT SAlit 1)
2026-11-27T09:53:15-08:00 start. New files only in Hairclip/SAD1/ (Asm1*, PW1*). Compile via lean_bridge/tools/lq.sh <file> 4000.

## Pre-check (exact rationals, BEFORE any Lean): ALL PASS
- tools/dump_lvl1.py, dump_asm1.py: read-only replay/trace dumps (out/lvl1_dump.json, out/asm1_trace.json).
- tools/pw1_base.py (d9 = Real.log_two_gt_d9 lower bound of ln 2; Lean formulas = chain weights_t2 formulas, Fractions; fixed one
  sympy nsimplify bug in my own first version, now exact Rational): out/pw1_base_d9.json, 39 checks, 0 fail.
  Tight: YC_core[2] = 87.3364846419557 <= Ya = 87.336484641982 (literal of NumRamp1.q_1_1; A-2 at level 1) room 3.0e-13;
  Ghat_core11(Ya) = 5492.07005002795 <= Gh11 = 5492.0700500394 room 2.1e-12; Ghat_ramp11(Ya) <= 2428.951457826 room 1.9e-12;
  YC_core[0] <= 0.59177781334618 (q_1_0) room 2.4e-13, <= G10 room 1.0e-9; gp1 room 6.4e-8; forcing F2_1 room 9.98e-10;
  footw (d9) <= 1.9406565552703 room 2.0e-13; YC_seg[2] <= Y1 = 107.89867354518 room 1.5e-12; retained 8.0e-4; ramp slack
  (3/2 + 0.2054) a_r + used_c <= 2 a_r room 1.3e-4; [28,40] plateau room 0 (equality, core Ghat itself); other crude zones x1.17..;
  [250,350] Y-check via F3 field 858.527 <= Y2 = 928.450026813 (8.1e-2); O budget 1.4e-6, seg budget 7.5e-7;
  kap10/kap11/kap12 rooms 1.000e-9/1.001e-9/1.000e-9 (mu01 = double sqrt 2, mu12 = 5, T3 delta 0.24975, outer foot mu = double).
- tools/pw1_comps.py: the 12 level-1 NumD1Comps lists (ramp q_0_0, q_1_1, topJ_1/2, cls12, cls13 young; outer 01,11,12,22,13)
  recomputed exactly from Lean's F1 literals with the chain enumerators: true <= literal, rooms 3.9e-14 .. 1.8e-13. F3 field
  coefficients (Yz, sides a/b) >= Lean's exact zone coefficients, rooms 1.0e-13 .. 9.1e-11. out/pw1_comps.json.
- tools/asm1_arith.py: level-1 source tree (7 parts: inflow k=1, q0 k=0, q1 k=1, top k=2, cls12 trp(k=1,k=2), cls13 Young k=1
  delta 0.2054, foot = footw * cv(2, frm)) with trace point values: D room 9.92e-10 (Dsrc1), window const 2.2e-3, slope 9.96e-10
  (Ds1). out/asm1_arith.json.
## Finding F-1 (chain, level 1, small; Lean route covers it)
weights_t2.py adds the outer-foot AM-GM base half Z1/2·mu_o·W_o^2 (P2 piece) only to YC_O (O region), but the
Cauchy-Schwarz product ||W z2||_{phi2}·||h_f z2|| runs over all of P2 = [250,700], so on [250,350] the coefficient of
Theta z2^2 must also contain chi_b·Z1/2·mu_o·W^2. With the chain's O data on side b this would give sup ~ 941.6 > Ytilde_O =
928.45 (float scan). Lean route: side b of [250,350] uses SEGMENT data (box_seg covers [60,350]): then the true coefficient
incl. that half is termwise <= the NumZone field function Yz (rooms x1.8..x2.65, tools/pw1_comps.py), field <= 858.53 <= Y2.
No certified number changes. Text/chain: one sentence + assert at the next chain touch.

## Compiles (main)
- 10:0x SAD1/Asm1Stmt.lean run 1 rc=0 sha a628ca27 (Gh11, gp1_arith, coup1_eq, PW1, Src1, src1 + weights).
- 10:15 SAD1/PW1Spec.lean run 1 rc=0 sha 2f12a1e1 (baseQ1, cutQ1 (tools/gen_q1.py sympy), bQ1/cQ1/Qs1, WC1/WS1/WO1, W1f,
  SumSpec, BaseSpec, L4Spec, CutRampSpec, CutOutSpec).
## Work split (forks; logs LOG_ASM1.md, LOG_B.md, LOG_C.md, LOG_D.md)
- Asm1 fork: Asm1Forc (forcing1_le), Asm1Main (d1_level1, SA_level_atT_1_of), Asm1Time (k=2), Asm1Src, Asm1Lit
  (tot1_lit, src1_Src1, SA_level_atT_1_of_PW1).
- B: PW1Coef (coef_bounds1 with A_1''), PW1Base (CZ1_decomp, base_pt1, baseSpec_C/S/O), PW1Sum (sumSpec_holds).
- C: PW1L4* (l4Spec_holds, L4Yf/L4Uf/ofoot1 + region lemmas).
- D: PW1Cut* (cutRampSpec_holds), PW1Out* (cutOutSpec_holds).
- main: PW1Ytil (level-1 Ytilde), PW1Split (Lemma L(ii) on z1,z2,z3), PW1Rate, PW1Final (pw1_of_specs, then pw1_holds,
  SA_level_atT_1).
- 10:56 PW1Asm (run 3 rc=0), PW1Main (run 1 rc=0), PW1Main2 run 16 rc=0: pw1_of_specs (PW1 from the unit specs + Nums; split into group lemmas g_base/g_Y/g_L/g_rate/g_diss/g_out because a single declaration exceeded the default heartbeats).
- 11:00 CORRECTION (main agent): the outer-foot AM-GM point muo given to fork C (15097880810776733/10^15) came from my pre-fix pre-check run (sympy nsimplify bug, fixed before any Lean); the correct double is 15097908824347929/10^15 (out/pw1_base_d9.json mu_outer_foot). With the old value ofoot1 is 1.9e-6 rel larger and kap12 fails (pad 1e-9). Edited the new file PW1L4Defs.lean (def muo only) and recompiled PW1L4Defs, PW1L4, PW1L4Main.
- 10:4x-11:xx forks finished: Asm1 (LOG_ASM1.md; SA_level_atT_1_of_PW1), B (LOG_B.md; coef_bounds1, baseSpec_C/S/O,
  sumSpec_holds; note: Ab12 has 2·b0·p³U — my brief had a typo, the chain formula is used), C (LOG_C.md; l4Spec_holds,
  L4_int, region lemmas; L4_mix_Y takes two exact hypotheses discharged in PW1Final), D (LOG_D.md; cutRampSpec_holds,
  cutOutSpec_holds).
- PW1Final run 2: everything except nums1.k2 compiled; k2 failed because of the wrong muo (see CORRECTION above).
- 11:0x an external `lake build CWFlow.Hairclip.All3` (not started by this unit; started 10:44) rewrote oleans while my
  PW1L4 compile ran (transient "Integrate.olean does not exist"); waiting for it to finish, then a full recompile pass of
  all 27 files in dependency order (tools/order.py).

## Final report (draft; finalised after the recompile pass)
1. PROVED (modulo the final recompile pass recorded below): `PW1.SA_level_atT_1 : NumD1.NumD1 → SA_level_atT SAlit 1`
   (SAD1/PW1Final.lean), via `PW1.pw1_holds : NumD1 → SAHypT S D B τ' N2 → Asm1.PW1 B τ' N2 (Asm1.src1 B)` and
   `Asm1.SA_level_atT_1_of_PW1` (Asm1Lit). Hypotheses: exactly NumD1 (+ SAHypT inside). Targets (`SA_level_atT`,
   `LevelAtT.lean`) unchanged; no existing file edited (pre-existing hashes verify).
2. Structure: PW1Spec (interface Props) → units B (PW1Coef/Base/Sum), C (PW1L4Gen/Defs/L4/Main), D (PW1CutNum/CutPt/
   CutYoung/Cut, PW1OutPt/Out); main: PW1Ytil (Ỹ₁), PW1Split (Lemma L(ii) on z1,z2,z3, 8 pieces, piecewise c), PW1Rate,
   PW1Asm/PW1Main/PW1Main2 (pw1_of_specs, split into group lemmas), PW1Final (nums1 by exact norm_num, ln 2 via
   Real.log_two_gt_d9). Asm1Stmt/Forc/Time/Main/Src/Lit: statements, forcing F2_1, k = 2 conversion, src1 triple.
3. Tightest rooms (exact rationals; Lean = norm_num on the same formulas): comps literals 3.9e-14..1.8e-13;
   footw 2.0e-13; YC_core[2] + L4 ≤ Ỹa = 87.336484641982 (A-2 at level 1) 3.0e-13; F3 side a 3.0e-13;
   YC_core[0] ≤ q_1_0 Ĝ 2.4e-13; Ĝ^ramp_11 1.9e-12; Ĝ^core_11 ≤ Gh11 2.1e-12; YC_seg[2] + L4 ≤ Y1 1.5e-12;
   Dsrc1 9.92e-10, Ds1 9.96e-10, F2_1 9.98e-10, kap10/11/12 1.000e-9/1.001e-9/1.000e-9, G10 1.0e-9; gp1 6.4e-8;
   seg budget 7.5e-7, O budget 1.4e-6, retained 8.0e-4, ramp slack 1.3e-4; [28,40] rate = equality (core Ĝ itself).
4. Findings: F-1 (chain): outer-foot base half missing on [250,350] in weights_t2.py (Lean uses segment data there;
   covered by the field, rooms x1.8..x2.65). Records: my brief's Ab12 typo (B used the chain formula), my muo error
   (corrected, see CORRECTION), Asm1 fork's first qF1 witness too small (corrected before any rc=0).
5. Open: no lake build / aggregator / commit of the 27 files; d1_export + traces unpinned; level 2 of (D1) not done;
   SAHypT discharge for the actual flow as before; review (fresh eyes) owed; text: F-1 sentence + level-1 wording of
   Ỹ on [14,40] (= YC_{j+1} literal of q_1_1).

## Final recompile pass (11:2x-11:39, tools/pass2.sh, logs/final_pass2.log)
After the external lake build and the coordinator's switch of rawlean.py to -DautoImplicit=false: all 27 files
recompiled in dependency order (tools/order.py) via lq.sh 4000: 27/27 rc=0, 0 errors, 0 sorry, no guard mismatch;
63 #guard_msgs all [propext, Classical.choice, Quot.sound]; PW1Final prints `SA_level_atT_1 : NumD1.NumD1 →
(SA_level_atT SAlit 1)`. No binder fixes were needed. tools/checks.sh: int_lint 0, int_plus_lint 0, token scan 0, no bare
import Mathlib, heavy=[] (closure 2982 MB), 5354 lines. numerics_table --strict SAD1: 81 OK / 0 FAIL (no new @cert tags).
Pre-existing hashes: all verify except SAD1/PW0Coef.lean (changed by the coordinator, one binder; not by this unit).
Snapshot: snap/*.lean + snap/SHA256SUMS_final.txt (27 files). No lake build, no commit, no lean.exe left by this unit.
The draft final report above is final (item 1 holds without qualification).
