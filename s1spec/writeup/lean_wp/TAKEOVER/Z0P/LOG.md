# Z0P log (frameChange_statement proof)
- Wed Dec  9 10:29:22 PST 2026: start; read REVIEW_ZS 1.2, statement Statements.lean:87.
- 10:34: FrameChangeCore.lean (jets: G'D=cu-s, (c-sG')D=1, G''D^3=lam g'', G'''D^5=lam^2(g'''D-3s g''^2)) compiled rc=0 first try (25 s).
- 10:38: FrameChangeL2.lean (angle_facts, slope_bound, rpow32, q_id, curv_id, g3_bound, l2_add_const (CS via discriminant + Minkowski w/ const), cov_bound (integral_comp_mul_deriv'')) rc=0 after 2 trivial fixes.
- FrameChange.lean (FC.frame_change_core + frameChange_holds : frameChange_statement): first compile 3 errors (rewrite order in K1^2 M identity; simp of R=(z0C-z0M)conj eM expanded -> generalized R first; zero-simp lemmas added); second compile rc=0, 30 s, no warnings, both #guard_msgs [propext, Classical.choice, Quot.sound] pass.
- Statements.lean sha 3a0ccfcb = ZV2B POST (unchanged). Token scan (sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats): 0 hits. Snapshot snap/, hashes SOURCES_SHA256.txt.
