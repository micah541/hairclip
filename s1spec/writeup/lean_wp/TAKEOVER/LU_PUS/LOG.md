# LU_PUS log (unit PU-S of LU_PLAN)

- Dec 10: read LU_PLAN §2/§4, u_exact.py (UX), replay_v2.py (RP), LU:40-400, Spec.lean (patched), NumUHair, QHDefs, QHLink,
  QOuterDelta, LaunchDefs/Launch, Toolkit2/Comparison (cmp), SAD1 Asm2Stmt (D1 spec style).
- Coordinator notes from G-PU applied: s2 < 0 (proved `surp_two_neg`; never divided; `retS 2 = 0`); Φ_j = RP:98 verbatim
  (`PhiOf`); Ĝ, D28φ28, Γ₁ (and φ28) fixed literals (`GhL`, `D28pL`, `Gam1L`, `phi28L`), so s0, s1, b_den are fixed
  positive literals (`surp_zero_pos`, `surp_one_pos`, `bden_pos`).
- PUForm.lean: first compile failed (field notation on `bT` without a UData argument) -> added dummy `_U : UData`; rc=0.
- PUSpec.lean: rc=0 first try (10 unused-variable linter warnings: uniform signatures of the split specs).
- PUAssembly.lean: first compile: 2 linarith failures in `int_colD_le` (atom mismatch) -> `this.trans (le_of_eq (by ring))`; rc=0.
- Final compiles via lq_hc.sh, one at a time: logs/compile_{PUForm,PUSpec,PUAssembly}.log, all rc=0; guards std;
  no sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats (grep). Snapshots snap/ + SHA256SUMS.
- STOPPED after statements + propU_of_specs (no step proofs started). No commits; no existing file edited.
