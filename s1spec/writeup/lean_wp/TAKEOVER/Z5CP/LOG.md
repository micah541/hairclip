# Z5CP log (unit Z5c, far regime of h6GeomFar_v2_statement)

- Dec 9: read R_LNZ §4, Z5AP report, GZ_H6, R_ZS, Cover.lean, cone proof files.
- Coordinator: author decision — hfar stays as an explicit premise (step-4 hand-off hypothesis); optionally a
  `HandOffFar` def in a new file.
- pre/z5c_pre.py (exact Fractions, nice 19, RLIMIT_AS 800 MB): 28/28 PASS (pre/z5c_pre.json).
  Lean-route lengths: rate ψ' ≥ 107 (true 107.052); P300 ≤ 89.80 (≤100), P380 ≤ 84.49 (≤85, room 0.51),
  P490 ≤ 116.06 (≤120), own 226 (≤232), side 113 (≤120). farK3_2 ≤ farK3Lit already proved with the literal
  lengths (Numbers.farK3_2_le), so it closes with these bounds.
- FarHandOff.lean (HandOffFar def), FarGeom.lean: rc=0.
- FarMk (mkMemberHypF, side_angle, mkSideHyp), FarSide (t1_order_ray, side_mem, fullFam), FarPsi, FarR2 (R2Data.pt/l2), FarBranch (branchF_pos/neg): rc=0.
- FarR1 (R1Data, psiProps, chartSeg/chartPt), FarR1b (R1Data.pt/l2), FarThm: rc=0.
  `h6GeomFar_v2_holds : h6GeomFar_v2_statement` PROVED (statement as typed, Statements.lean unchanged, sha 3a0ccfcb…);
  `h6GeomFar_v2_handOff` (same with `HandOffFar`). Axiom guards [propext, Classical.choice, Quot.sound].
  No v2c / hϑc needed (all far-regime arc identification is at t₁ or via meet_of_overlap_H).
- Final in-order rebuild of the 10 new files: final_*.log; SOURCES_SHA256.txt.
