# WP-20P log (WP-20 fix-and-proof round: F-1, F-2, F-3, proofs)
## 2026-11-28 22:53 start
- Read R_WP20S2 (F-1..F-3), WP20S2 report/log, R_WP20S. Pre-copies of 17 E02S files in pre/ (= WP20S2/snap, checked).
## 22:56 F-1, F-3 edits
- numerics_table.py: backup numerics_table_pre_exact.py (+ test_numerics_table_pre_exact.py). New exact_value(): dir=exact compares lit with the exact rational of the certificate double (JSON number, or regex match inside a .json file); string inputs / non-JSON text stay exact decimals. 4 new tests (24 pass). Whole-tree run before edit: only new FAIL = E02S/Const LAMTabs (the F-3 defect). Diagnostic: only 1 regex-on-JSON row exists (LAMTabs), so the up/down semantics are unaffected.
- F-1: NumE0T.drift [0,S.xChi1], NumGard.gard [0,S.xChi1], NumE02T.far [12,S.xChi1] (Hyp.lean) + docstrings.
- F-3: Const.lean LAMTabs := 52-digit exact double (tag lit updated). New E02S/LamtLink.lean: LAMTabs_eq_exact, lamtRes_eq_neg_LAMTabs, neg_LAMTabs_le_lamtAbs.
- NOTE: Cells/E02SLink.lean:21 LAMTabs_eq (rfl to old literal) will break; not edited (Cells/ off limits) -> owner.
## 23:05 F-2 edits + compiles
- F-2(a): NumEIW S CE added to E0_comm_statement, E0_block_statement (and NumEIW S eiC to E02_hair_statement); E0_block_of_pieces passes it. E2 statements do not use PHX (unchanged).
- F-2(b): chosen route = add signs to E02Arith (keeps all eight piece statements generic over CE, C — stronger than stating them at (eiC, e02C) only). New def Hyp.E02Signs C (149 conjuncts 0 ≤ CFr_abc, C3S_abc; generated), last conjunct of E02Arith; e02Arith_hair proves it by norm_num (unfold E02Arith E02Signs).
- run A (Const..ProofsA) and run B (ProofsSpec Drho ProofsSups Sanity) rc=0.
- Split.lean (new): GA predicate, piece integrability, split_generic, E0_split, E2_split PROVED (run C rc=0).
## 23:14 E2_comm
- Pre-check tools/precheck_e2comm.py (exact rationals): t22=2.2, t12=1.2, strip x0 in [31.249,31.25] > 30.25, strip ⊂ (16.25,57), 3(1+30.25^2)^-2 <= 6(1+31.25^2)^-2 (ratio 0.569): ALL PASS (logs/precheck_e2comm.log).
- E02Arith gains 2.2 ≤ C.t22 ∧ 1.2 ≤ C.t12 (generic-C meaning of the D_q factor; drho hypotheses). Records: "claim matches certified": t22/t12 are literal 2.2/1.2 in e02C.
- E2Comm.lean (new): pComm_eq (Leibniz), pComm_zero, ga_comCoef, wW_le_3025, commT, E2_comm. Compiling (run D: Hyp..E2Comm).
## 23:34 E2_comm, E0_comm PROVED
- E2Comm.lean rc=0 (run E): E2_comm.
- tools/e0comm_flux.py (sympy exact, logs/e0comm_flux.log): flux G with (Σ coef f)c0 f0 = A f0² + B f1² + Dw(G); G free of c4,P3,f3; G=0 at c1=c2=c3=0. tools/gen_e0comm.py -> E02S/E0CommDefs.lean (e0G, e0DG, hasDerivAt_e0G, comA_eq_form, ga_comA_form, e0comm_identity). rc=0 (run I).
- E0Comm.lean: chi_jet_zero_left, wl2_deriv_le_V0, strip lemmas, e0comm_hasDerivAt, e0comm_cont, e0Gf_left/right, e0comm_eq, e0comm_B, e0comm_hardy, e0comm_A, e0comm_w16, E0_comm. First version timed out (one 200k-heartbeat declaration) -> split into lemmas; rc=0 (run L).
- All.lean imports LamtLink, Split, E2Comm, E0CommDefs, E0Comm.
## 23:42 run Z (22 files, clean, dependency order) all rc=0; sources unchanged during run; snap/ written; report WP20P_REPORT.md. STOP.
