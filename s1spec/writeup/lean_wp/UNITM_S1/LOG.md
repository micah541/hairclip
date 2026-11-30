# UNITM_S1 log (unit M stage 1, M-S1)

Agent: Opus. Records only in this directory; Lean only in `CWFlow/Hairclip/ModM/` (new files). Python nice 19, < 800 MB.
Compile: `lean_bridge/tools/lq.sh <file> 4000`, one file at a time. Resume: read the last entry.

## 2026-11-28
- start. Read DESIGN_NUMMOD.md, G0_REPORT.md, mod_replay.py/ivq.py/simplexq.py, run1.json nodes, R_WP22 D-2;
  Lean: EIS/Hyp (ModBounds), EIS/Expr (AB, BTx, BTc, Qs, BTs, ABs), E02S/{Defs,Hyp,Spectral,Statement,Expr,Split,
  E0CommDefs,E2Comm}, Cells/{Defs,Table,BSBridge,Statement}, U1P/ContSetMod, BSMembers.ValidityBox.
- plan: (1) tools/gen_modm.py: literals (outward) + Lean-shaped exact-rational precheck of every node;
  (2) ModM/Iv (rational interval toolkit + real soundness), Const (generated ModC), Defs (G,E,R,H), NumMod,
  Arith (closed nodes, decide/norm_num), Sys (x = H(R - E^T x)), Statement (NlPair, 5 exports, bridges), Core
  (assembly), proofs as far as they go.
- 2026-11-29 00:40 precheck `tools/gen_modm.py` (+ `modm_dsl.py`): exact-rational, Lean-shaped (20-digit outward
  checkpoints). All 1424 closed facts hold. Route: H from intersected G33; G-b box form; N3Pi; Qfull box excess in N(α);
  dlead with τ_A0 + τ_A1 α (chain used τ_A0 only: strip × τ_A1|α|A was in no constant), feedback on Q via the full
  γ_i (chain's sQ omitted the strip n3, n4 parts); QAB by componentwise copositivity + Minkowski (q^T 32.7203,
  39.0539); copositivity certificates = LDLᵀ + entrywise-nonneg residual (Diananda form). Smallest rooms:
  qbl 5.09e-5, SF_ab_al 9.0e-4, SF_beta_al 9.2e-4, FNEED 9.5e-4, NEEDE 1.36e-3 (with Qfull excess), q_joint 1.98e-3,
  HOB 4.4e-3, CAB0 4.8e-3, QAB 7.6e-3, QB 9.0e-3; all others >= 9.4e-3. Matches the gate (QB 9.03e-3, q_joint
  1.98e-3, CAB0 2.7e-3 gate (maj) vs 4.8e-3 here (box form), qbl 5.095e-5).
- 2026-11-29 01:30 Lean (all `lq.sh … 4000`, rc=0): `ModM/Iv.lean` (Mem calculus, λ_max 2×2, LDLᵀ copositivity,
  2-vector Minkowski), generated `ModM/Const.lean` (748 fields, split in parents ModC0..3 for the recursion depth),
  `ModM/Arith.lean` (1424 facts in 10 parent structures, `modArith_hair` by `show …; norm_num`, 30 s),
  `ModM/HDefs.lean` (GV, block-formula defs), `ModM/Solve.lean` (G·G⁻¹ = I entrywise by `linear_combination`,
  `solve3`), `ModM/Chain.lean` (214-step interval chain, 42 outputs `ChainOut`). Next: Core assembly.
- 2026-11-29 03:10 `ModM/Core.lean` (MS record, MPieces, MStripU/R, NlPairV (abstract), GramMem, neumann3) and
  generated `ModM/Assemble.lean` (`tools/gen_assemble.py`: lin/forc/E-row lemmas, fb_expand, `tb_f_i`, `neumann_f`,
  `rest_f_i` for f ∈ {U, R}, i ∈ {a, b, β}) compile rc=0 (lq.sh 4000). Lessons: no `set`/`nlinarith` in big
  contexts (timeouts); `rw [hx]` rewrote both sides → `linear_combination`. Next: Final.lean (EIC forms).
- 2026-11-29 04:20 generated `ModM/Final.lean` (`tools/gen_final.py`, `gen_final_ab.py`) compiles rc=0: `beta_U`,
  `betaFine_U`, `ab_U`, `abFine_U`, `beta_R`, `betaFine_R`, `ab_R`, `abFine_R` — the four numeric forms of the
  modulation bounds in both strip forms, from MPieces + MStrip + NlPairV + GramMem + ModArith (abstract state).
  Next: Statement.lean (NumMod, NlPair state form, the 5 export statements, bridges), qbl lemma, piece lemmas.
- 2026-11-29 06:00 Statement.lean (gvOf, msOf, NumMod, NlBox, NlPair, ModHyp, 3 export statements), Exports.lean
  (StatePieces; modBounds/modBoundsR2/modFine_of_pieces; qbl_le), Pieces.lean (gramMem_of, lin_of, eA/eB/eH_of,
  stripU/R_of, ipRho_cs), Bridges.lean (cells_literals, beta_cells, contSet_modBound_statement), E0Facts.lean
  (NumModE0 Qfull gate-sign form + h2c, Nneed_mono/E/step, H33_thm, OFFD_thm), All.lean (47 guards). All rc=0.
- tags: official numerics_table --strict 133 OK / 14 FAIL (all: negative def literals unreadable by its regex);
  copy tools/numerics_table_signed.py (one-char regex change) 147/147 OK. Lints 0/15. No sorry/axiom/native_decide/
  maxHeartbeats. Generators double-run byte-identical. Snapshot snap/ + SHA256SUMS. STOP for review (RM1).
