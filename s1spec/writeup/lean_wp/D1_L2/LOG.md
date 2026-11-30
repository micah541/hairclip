# D1_L2 log: (D1) level 2 (SA_level_atT SAlit 2) — coordinator
2026-11-28T00:51:13-08:00 start. New files only in Hairclip/SAD1/ (Asm2*, PW2*). Compile via tools/compile.sh (lq.sh 4000). git HEAD 85ddbf8 (a489cee + Micah's Tier 2 commit; no Hairclip file there).
Pre-existing SAD1 hashes: logs/pre_existing_SHA256SUMS.txt.
2026-11-28T00:54:54-08:00 COORD.md written; 8 forks launched (A, D2, B, C1, C2, D1, D3, M), logs LOG_<X>.md. M phase 1 then resume by message.
2026-11-28T01:03:33-08:00 D3 STOP: outer_L2.level_classes (rigor/outer_L2.py:100) uses c0 = A(v*mult*co), ramp_rep.py:132 uses 4**p (eps = e^{-4s} derivative in Leibniz); coordinator confirmed the code difference by reading. D3 estimate [est]: true kappa_2 = 6.7222e-9 / 4.2237e-8 / 1.24464e-5 = x1.0788/x1.0790/x1.0025 SAlit kap20/21/22 (pad 1e-9) -> CutOutSpec2 cannot fit SAlit. Point term at ln 350: sign OK (sympy). Coordinator decision: STOP per rules; asked running forks to wrap up at a safe point (no new proof work), keep logs resumable.

## STOPPED (coordinator, 2026-11-28) — level 2 NOT proved
Cause: D3 pre-check. outer_L2.level_classes (fix13_v37chain/t2_A/rigor/outer_L2.py:100) builds c0 = A(v*mult*co), while
ramp_rep.py:132 uses 4**p*co: the Leibniz factor of eps = e^{-4s} is dropped in the outer IBP routes (T4, P(i) top pair, P(i) (2,3)).
Export c_F4_outer_2_* comps / NumOuter2 fields / kappa nodes = the coded values (D3 checked 8 classes to 13 digits).
Patched estimate [est, chain rerun into D1_L2/out]: kappa_2 = 6.7222e-9 / 4.2237e-8 / 1.24464e-5 = x1.0788/x1.0790/x1.0025 of SAlit
kap20/21/22 (pad 1e-9). CutOutSpec2 cannot be fitted under SAlit -> needs Micah (fix outer_L2.py + re-export, new kap literals/SAlit, downstream).
R-6 settled: point term at ln 350 = -120 εω(350) A2(350)/ln2^3 z2(350)^2 <= 0 (sympy); D1: point term at ln 28 = -K a2_0 (120/ln2^3) z2(28)^2 <= 0 (sympy; Lean eval of BR endpoint values owed).
Fork states (all paused, resumable from LOG_<X>.md "## PAUSED"):
- A: Asm2LBDiv, Asm2LBId compiled (energy_id_2R incl. c_ss term); forcing pre-check room 1.0006e-9; Asm2LB, Asm2Forc not started. transport_le never uses |k|<=1.
- D2: pre-check only. Chain Φ route reproduced (5e-10), room on Φ ~2.9e-9 rel with d9; a w/d split at quadratic level FAILS (Dsrc2, Ds2 exceeded) -> must follow chain's cube split; planned route est cost 6e-10 rel, not yet exactly pre-checked. Needs conv_core3 internals + k=3 time conversion lemma.
- B: pre-check 112/0 (b_consts.json); PW2Coef.lean written, NOT compiled (no COEF READY marker yet).
- C1: pre-check pass (c1_consts.json; Lean ≥ chain ≤2.5e-14); PW2L4Gen, PW2L4Defs compiled; LU = 0; fw 1052.54, of 4.3039e-10.
- C2: pre-check pass (c2_consts.json): footw sum 3119.4216376324 ≤ 3119.4216376337 (4e-13), WsS/WsO links rooms 2.8e-13/1.0e-12; no Lean yet.
- D1: pre-check pass (25 ramp comps lists, tightest 2.28e-15); no Lean yet; needs B's PW2Coef.
- D3: STOP (above); no Lean.
- M: PW2Ytil, PW2Split, PW2Rate compiled; Nums2 pre-check not started.
Checks at stop: no tracked file modified (git status), all 92 pre-existing SAD1 hashes verify, no lean.exe running, no lake build, no commit.

## RESUMED 2026-11-28T07:50:31-08:00
Micah approved ROUTE_OUT2 option 1. Addendum /home/claude/s1spec/step3nl_v4c_outer2_addendum/ (4^p restored, mu02 131/20, mu12 463/100, delta24 423/10000, chain mu 131/1000, delta_T5 93/10^7, T5 combined sup): kappa_2 = 0.999304/0.999159/0.983784 of pinned [cert], reserve 0.249523. Export L2c (d1_export_L2c.json 0d1b59a4, 68 fields); NumD1L2* regenerated; 18 level-2 files recompiled rc=0 (R_OUT2/lean/); fc_l2_L2c 304 checks pass. SAlit, PW2Spec unchanged. All forks resumed from '## PAUSED'.
2026-11-28T08:00:05-08:00 A READY: levelBound2Spec_holds (Asm2LB c8b8ad36), forcing2Spec_holds (Asm2Forc 6d26880d); forcing room 1.0006e-9.
2026-11-28T08:03:58-08:00 C1 READY: l4Spec2_holds (PW2L4Main f76c560e), fw<=1052.5357185, of=4.3038528782636e-10, LU=0.
2026-11-28T08:30:14-08:00 D1 READY: cutRampSpec2_holds (PW2Cut 347888dc), point term at 28 proved in Lean (rr_one, Bd2_l28_nonpos); comps room 2.28e-15, pt 3.68e-14.
2026-11-28T08:35:22-08:00 C2 READY: s33Spec_holds (PW2S33), WsS_le, dW_le, KG2_le; footw sum 3119.4216376324 <= 3119.4216376337. Note: LSU on O includes a_O/100 (O reserve).
2026-11-28T08:50:16-08:00 D3 READY: cutOutSpec2_holds (PW2OutInt); k0 6.226823411952e-9 (x0.999304), k1 3.91118867114e-8 (x0.999159), k2 1.190776324362e-5, dl 0.2395231476647; point term at 350 proved in Lean (cQ2_out_le).
2026-11-28T08:54:24-08:00 D2 READY: S.src2_Src2_all (no extra hyps), D2.phiSpec_holds; Dsrc2 0.7232 pad (d9), Ds2 1.4854 pad; cube split route.
2026-11-28T08:57:36-08:00 B READY (see LOG_B.md). M continues to phase 2.
2026-11-28T09:07:34-08:00 M READY: PW2.M.SA_level_atT_2 : NumD1.NumD1 -> NumD1L2.NumD1L2 -> SA_level_atT SAlit 2 (SAD1/PW2Final.lean), pw2_holds; axioms std.
## LEVEL 2 PROVED (per-file compiles). checks.sh: 61 level-2 files, 14558 lines, 168 guards, int_lint 0, int_plus_lint 0, token scan 0, heavy=[] 3097 MB; pre-existing hash mismatches only NumD1L2/Basis/Comps (L2c regeneration by R_OUT2); no tracked file modified; no lean.exe. Owed: review, aggregator + lake build, commit (Micah), pin L2c export + addendum, text items.
