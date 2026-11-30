# LOG_A (fork A: LevelBound2Spec, Forcing2Spec)
- start 2026-11-28. Plan: Asm2LBDiv (tInt_2_i, divCut_2_i, czSplit_2_2), Asm2LBId (P3 derivative, Gj4, zetaT2_eq, transport_id_2,
  energy_id_2), Asm2LB (transport_le without |k|≤1, level_bound_2, levelBound2Spec_holds), Asm2Forc (forcing2_le, forcing2Spec_holds).
- Pre-check tools/a_forc2.py (exact rationals): (p² r0F qI + qF2)² ≤ F2_2 with qF2 = 1.7565568892e-8 (qF2² ≥ Feps2_2 = 3.0854921048677e-16):
  rel room 1.0006e-9 (logs/a_forc2_run1.log); |p−1|² ≤ p². LevelBound: only abar + abar/14 ≤ 1/4 (existing abar_small).
- Asm2LBDiv.lean: run a1 rc=1 (fun_prop: XiC 3 continuity missing), a2 rc=0, sha be3cedcc…: tInt_2_i, czSplit_2_2, divCut_2_i (3 guards std).
- Asm2LBId.lean: a1/a2 rc=1 (ambiguous `open Cut`; Pi-apply leftovers; `2 ≤ ∞` cast), a3 rc=0, sha fef33525…: P4, hasDerivAt_P3,
  Gj4, hasDerivAt_Gj3, hasDerivAt_c1Of, zetaT2_eqR, transport_id_2, **energy_id_2R** (level-2 energy identity incl. the cross term
  ∫Ξ·2c_s z₁z₂ = −2∫Ξc_ss z₁z₂), guards std.

## PAUSED (2026-11-28, coordinator STOP: D3 found outer_L2.py:100 omits 4**p, so the kappa nodes are about 7.9% low; Micah decides)
Compiled (rc=0, per-file via lq.sh; snapshots snap/Asm2LBDiv.lean, snap/Asm2LBId.lean, snap/SHA256SUMS_A.txt):
  SAD1/Asm2LBDiv.lean be3cedcc22125a81829a6c23ae88597f88281ae0ace2f303ff37788e38887275
  SAD1/Asm2LBId.lean  fef3352562984388da17980a38827fa8fcf827c70f743c2f59348fa73106083f
Remaining (not started; none depends on the kappa issue):
  1. SAD1/Asm2LB.lean: copy Cut.transport_le without the unused hypothesis |k| ≤ 1 (the proof does not use it) and apply it at
     k = −3; cross term ∫wA·2c_s z₁z₂ ≤ xterm2 (|c_s| ≤ ā e^{−s}); forcing_le with R = iteratedDeriv 2 Rforc; then
     level_bound_2R (SARegAB) and levelBound2Spec_holds := fun … h … => level_bound_2R h.toRegAB …
  2. SAD1/Asm2Forc.lean: mirror Asm1Forc at order 2 (|NonEps''| ≤ p² r0F e^{ps}, |p−1|² ≤ p², deriv² split of Rforc),
     qF2 = 1.7565568892e-8, forc2_arith (p² r0F qI + qF2)² ≤ F2_2 (pre-checked, room 1.0006e-9 rel), forcing2Spec_holds.
No lean.exe left running by this fork; no lake build, no commit; no existing file edited.

## RESUMED (2026-11-28, coordinator: ROUTE_OUT2 option 1 approved; export L2c; Feps2_2 unchanged)
- snap hashes of Asm2LBDiv/Asm2LBId verified OK after the L2c regeneration.
- Asm2LB.lean a1 rc=0 (sha c8b8ad36…): transport_le' (Cut.transport_le without the unused |k| ≤ 1), cross_le, level_bound_2R,
  levelBound2Spec_holds. 4 guards std.
- Asm2Forc.lean a1 rc=0 (sha 6d26880d…): hasDerivAt_nA/nB, d2nonEps_eq, d2nonEps_abs_le (|NonEps''| ≤ p² r0F e^{ps}),
  rforc_d2, qF2 = 1.7565568892e-8, forc2_arith, forcing2_le_lit, forcing2Spec_holds. 4 guards std. (The ⊤ in ContDiff was
  corrected to ∞ before the first compile.)
- Lints: int_lint 0, int_plus_lint 0, token scan 0 (all 4 files); numerics_table --strict SAD1: 149 OK / 0 FAIL / 0 UNREADABLE
  (no new @cert tags; qF2 is a sqrt witness, as Asm1.qF1). Snapshots snap/ + SHA256SUMS_A.txt (4 files).

## READY (fork A)
- `CWFlow.Hairclip.Step3.SA.D1.Asm2.A.levelBound2Spec_holds : Asm2.LevelBound2Spec` (SAD1/Asm2LB.lean)
- `CWFlow.Hairclip.Step3.SA.D1.Asm2.A.forcing2Spec_holds : Asm2.Forcing2Spec` (SAD1/Asm2Forc.lean)
- also: `A.energy_id_2R` (level-2 energy identity, SARegAB/SAReg), `A.level_bound_2R`, `A.transport_le'` (any k), `A.cross_le`,
  `A.divCut_2_i`, `A.tInt_2_i`.
- Files (sha256): Asm2LBDiv be3cedcc…, Asm2LBId fef33525…, Asm2LB c8b8ad36…, Asm2Forc 6d26880d… (dependency order). All rc=0
  under lq.sh 4000 (autoImplicit=false), 15 #guard_msgs = [propext, Classical.choice, Quot.sound].
- Rooms: forc/2/F2 (p² r0F qI + qF2)² ≤ F2_2 = 4.1572066869e-13, rel room 1.0006e-9 (exact, tools/a_forc2.py); level bound needs
  only abar + abar/14 ≤ 1/4 (abar_small).
- Findings: Cut.transport_le's |k| ≤ 1 hypothesis is unused by its proof (copied as transport_le'; Asm2Stmt needs no edit).
  The level-2 identity matches LevelBound2Spec exactly (transport k = −3, cross term = ∫Ξ·2c_s z₁z₂ ≤ xterm2, forcing with
  iteratedDeriv 2 Rforc). No chain/text omission found in this unit.
- Open: none for fork A. Not done here: lake build, aggregator entry, commit, review.
