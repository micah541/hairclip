# Z5AP log (unit Z5a, cone regime of h6GeomCone_v2_statement)

- Dec 9: read R_ZS, ZV2B, ZS, Z0 §2, GZ_H6 (via ZS), Z4P report. Decision: the cone part does NOT need hϑc
  (no ray chart at t > t1 is used): covering is by plane geometry (hand-off ray coordinate Yh, linear) +
  meet of B4 arcs from a common t1 point (fork of meet_and_mem_of_handoff_overlap with a height premise) +
  monotonicity of Yh along the union of two meeting arcs. Statement Statements.lean unchanged.
- z5a_pre.py (exact Fractions): 25 checks PASS (z5a_pre.json).
- ConeT1.lean (t1 geometry: Yh, dCyl, axis_sign (global orientation sign), chart_mem_arc): rc=0.
- ConeDev.lean (memberDev_cone'/far' from F2, member_C0, member_h_le, meet_of_overlap_H fork): rc=0.
- ConeLocal.lean (pt_on_arc, arc_pt, slope_tq, slice_smooth, slice_lip, curv_local local frame change): rc=0.
- ConeCover.lean (posE_on_arc, cover_mem, qpm_exists, xiE_sub, xiE_range, eta_at, covered): rc=0.
- ConePoint.lean (ang_mul, arctan_lip, abs_le_tan, slope_transfer, abs_curv_le, abs_g2_le, drift_real, deriv_lip, deriv_cs): rc=0.
- ConeMember.lean (member_point: slope/curvature at a covered point incl. end-face drift): rc=0.
- ConePiece.lean (iDW_Icc_sub, add_le_tanAdd, piece_scale, segment_L2 via frameChange_holds, member_n): rc=0.
- ConeCase.lean (MemberHyp, memberCase, memberSegment): rc=0.
- ConeL2.lean, ConeMk.lean (mkMemberHyp): rc=0.
- ConeMain.lean, ConeFinal.lean (cone_pt, cone_l2 split into psiProps/seg*/branch_pos/neg): rc=0.
- ConeThm.lean: h6GeomCone_v2_holds PROVED, axioms [propext, Classical.choice, Quot.sound]. Final in-order rebuild of 13 files all rc=0 (final_*.log); 6 unused-variable lint warnings only; 3165 lines. SOURCES_SHA256.txt.
