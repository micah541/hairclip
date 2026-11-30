# UNITM_S2 log (unit M stage 2, M-S2: NlPair)

- 2026-11-29 11:22 start. Read R_UNITM_S1b, R_UNITM_S1, UNITM_S1b/S1 reports, DESIGN_NUMMOD §2 G-g / §5, ibp/ scripts
  (step3nl_v4c/agent_mod/ibp/: ibp_sym.py, ibp_codegen.py -> ibp_gen.py, ibp_boxes.py, ibp_consts.py, ibp_run.py, simplex.py,
  ibp_final.py, MOD_IBP.md), ModM/Core.lean (NlPairV), Statement.lean (NlBox, NlPair), Const.lean (NlPair literals).
- 2026-11-29 11:22 coordinator note: E02S/Hyp.lean got conjunct `0 ≤ C.IRW` in E02Arith (accessors re-indexed).
  grep: no use of `E02Arith` at all in ModM/*.lean (so no positional use). Olean times: E02S/Hyp.olean 01:44:54, all E02S deps of
  ModM (Statement 01:45, B1c16, ProofsSpec, E2Comm, E0Comm, Split ≤ 01:48:50) are older than the ModM oleans that import them
  (Statement.olean 02:04 … All.olean 02:07), so those were already built against the new Hyp. Recompiling anyway, in dependency
  order, the ModM files whose closure contains E02S.Hyp: Statement, Exports, Pieces, Bridges, E0Facts, FromHyp, E02Hair,
  ContSetM, FFields, FFDerive, All (Arith/Const/Chain/HDefs/Iv/Solve/Core/Assemble/Final do not import it). Log logs/recompile_hyp.log.
- 2026-11-29 11:28 recompile after Hyp change: all 11 files rc=0 (lq.sh 4000; logs/recompile_hyp.log, 11:20–11:27).
- 2026-11-29 11:28 G1 part B (numeric replay) written: tools/g1_replay.py (replays ibp_run.py n8 box loop with the same imports/
  precision, exact upper endpoints, compares to modC literals, checks reproduction of pinned JSON floats). Smoke (40 boxes):
  106 MB RSS. Full double run launched in background (tools/run_g1.sh -> out/g1_replay_run{1,2}.json, logs/g1_run{1,2}.log).
- 2026-11-29 11:35 G1 part B run1 done (11:27:36–11:32:27): all 61 nodes ok, all reproduce the pinned JSON floats bit for bit,
  min rel room 7.47e-17 (strip.b.M2); prec after the ibp_run import chain = 100 (as the original run).
- 2026-11-29 11:35 Lean: ModM/NlPairDefs.lean (defs by derivatives) rc=0 (logs/c_NlPairDefs_1.log, 20 s);
  ModM/NlPairStmt.lean (NumNl, NlIBP (M6b), QRAt/QRAlg (M6c), nlPair_reduction_statement) rc=0 (logs/c_NlPairStmt_1.log).
  g1_defs.py first smoke failed on a float bound in rnd() (script bug, fixed: Fractions only); rerunning.
- 2026-11-29 11:39 g1_defs smoke (1 state) PASS: L0 (Lean Fgr = graph_struct.pkl, 7 coefficients residual 0), L1 (dF_i(0) = Lop),
  a5 absent from Λ, gam/t-families/QR/Λ/LamA agree with ibp_gen (rel diff 0 at 60 digits), QR vanishing, both function-level
  identities 0. Added negative controls. Attempt-0 replay double run differed only in argv (output name) -> moved to out/attempt0/;
  final double run (same relative argv, out/run1, out/run2; replay + defs with 6 states) launched: tools/run_g1_final.sh.
- 2026-11-29 11:39 ModM/NlPairTaylor.lean rc=0 (3rd compile; logs/c_NlPairTaylor_{1,2,3}.log): taylor_ball (sharp Lagrange
  bound on a ball), pd2', Slices, taylor2_gen (two-step 2-variable expansion, remainder M·Σ|z0|^(N−j)|z1|^j/((N−j)!j!)).
- 2026-11-29 11:49 ModM/NlPairPt.lean rc=0 (5th compile): pd2 = pd2' (rfl), taylor3_van / taylor2_van / taylor1_val, remBox_nonneg,
  **qr_taylor** (QR minus its Taylor quadratic ≤ M3(|z0|+|z1|)^3/6 + |z2|M2(..)^2/2 + z2^2 M1(..)) and **qr_abs_le** (|QR| ≤ quadratic form
  with exactly the coefficients of Core.Jq*: |γ_kl| + 0.02·C_kl(M)), from QRAt + RemBox.
- 2026-11-29 11:49 ModM/NlPairLin.lean rc=0 (3rd compile): sq_integral_le (CS with weight ρ), **lam_gram** (B-1 Gram clause from the
  lin/off fields, t = ∫Λ0Λ1/(ρα²); needs 0 ≤ off), **lam_one** (|∫wΛ| ≤ m|α|A).
- 2026-11-29 11:49 lints: int_lint 0, int_plus_lint 0 on the 6 new files; no forbidden tokens; numerics_table --strict on ModM:
  148 OK / 0 FAIL (no new literal: NumNl reads the existing tagged ModC fields). ModM/NlPairAll.lean (guards + #prints) compiling.
- 2026-11-29 11:50 ModM/NlPairAll.lean rc=0 (185 s; logs/c_NlPairAll_1.log): 14 std axiom guards pass; #prints of 45 defs/statements.

## Successor plan (M6, after statement review of NlPairDefs/NlPairStmt)

1. **M6a-1 norms** (~80 lines): from EIReg + tip box, `∫_0^{xχ0} ρ (w^(k))² ≤ N_k²` for k = 0,1,2 (N = A, W1, B), pattern of
   FFDerive.wl2_dw_le_W1 / E02S NlHyp.wTilde_core (iteratedDeriv_wTilde_of_ltL0 + endpoint continuity).
2. **M6a-2 core integral** (~120 lines): integrate qr_abs_le with RemBox at Mc·ρ and GamPt at gq·ρ: pointwise
   `|QR| ≤ ρ·qf(p)(|w|,|w'|,|w''|)` with p = (gq + 0.02 C(Mc)), then E02S.NlJ.int_qf_le (or Toolkit CS) ⇒ ≤ Jq_i(A,W1,B).
3. **M6a-3 strip** (~120 lines): on [xχ0, xχ1] with |w|≤S0, |w'|≤S1, |w''|≤S2 ≤ 0.02, K-majorants of RemL1 and GamL1:
   ∫|QR| ≤ Σ_r nlS_ir S_r (the Core.nlS* algebra: S_k S_l ≤ 0.02 S_k, (S0+S1) ≤ 0.04); linear strip |∫ wΛ| ≤ S0·sl|α|.
4. **M6a-4 assembly** (~150 lines): λ_i := ∫_0^{xχ0} wΛ_i; NlIBP ⇒ Ψ_i − λ_i = ∫_strip wΛ_i + ∫_0^{xχ1} QR_i (split at xχ0,
   integrability from NlIBP); lam_gram/lam_one (0 ≤ offab, mI2 by norm_num at modC) ⇒ NlPairV; then nlPair_reduction.
5. **M6c QRAlg** (sympy-generated, ~400–800 lines): shape (degree 2 in z2, the w''³ cancellation) by unfolding Fgr/Fcurv with the
   explicit c-coefficients + field_simp/ring at al ≠ 0; vanishing (Rr and P vanish to 2nd order); slice smoothness (ContDiff of
   Jinv = (al²+u1²)^(-1/2) on the box, al ≥ 1 − |k|(|u0|+1/40) > 0: needs a fixed-function |k|·|u0| bound, from NumE0T/AG data).
6. **M6b NlIBP** (~800–1500 lines): function-level identities ΨLin − wΛ = (B_lin)', ΨR − QR = (ΨD4w''' + P)' (checked numerically in
   g1_defs (I)); FTC on [0,xχ1] off the finite set B (K6.integral_eq_of_flux), tip parity (needs f3 even + C⁴ pieces: new
   fixed-function hypotheses), χ flat at xχ1.
7. Review (Fable) of the statements before 5–6; pin-stage record of the G1 replay (Micah's OK).
- 2026-11-29 12:11 G1 final double run done (11:39–12:10): g1_replay.json IDENTICAL, g1_defs.json IDENTICAL (out/run1, out/run2).
  **G1 PASS**: 61/61 nodes close, min rel room 7.47e-17 (strip.b.M2), all reproduce the pinned floats; defs agree with ibp_gen
  (6 states, worst rel 0 at 60 digits, negctl min 0.40). No export stage needed. Snapshot snap/ (+SHA256SUMS); pre-existing ModM files
  unchanged vs pre/SHA256SUMS_ModM_start.txt. Report UNITM_S2_REPORT.md written.
