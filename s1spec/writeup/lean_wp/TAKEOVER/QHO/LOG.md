# QHO log: Lemma U outer-ramp Delta_j link (B-1 of REVIEW_QH)

Real timestamps from `date`.

- 2026-12-10 12:36:54 Start. Read ADDENDUM_REPORT.md, QH_REPORT.md, REVIEW_QH.md, QHDefs/QHGhat/QHFold/QHLink, Spec.lean (rampN2 unpatched; Spec_lean.patch unapplied), outer_fn.py, g_K.outer_geom/target.
- 2026-12-10 12:36:54 Installed generated NumUOuter.lean, QHOuter.lean verbatim as NEW files LemmaU/{NumUOuter,QHOuter}.lean (source copies in gen/).
- 2026-12-10 12:40:11 NumUOuter compile 1 FAILED: unterminated comment ('+/-' in enclosure docstrings opens a nested comment). Fix: '+/-' -> '+/ -' (same convention as NumUHair.lean) in both files; docstrings only.
- 2026-12-10 12:42:07 QHOuter compiled rc=0 (35 s) as generated; then removed the unused sign hyps h0 of sqN2_le/sqN3_le/sob_le (statements stronger), rewrote that docstring, added 6 axiom guards; recompiled rc=0, no warnings.
- 2026-12-10 12:48:31 QLinkOuter.lean (generated, tools/gen_qho.py) compiled rc=0 after 2 rounds (add_le_add_right argument order; chiArg_eq rewrite target; positivity binder). Kernels kerKO/kCxi, OuterDom, QLinkOuter (21 PwLe), QoHair, numUOuter_QoHair, QoTrue, qoTrue_bounds, kKO_mono (comps monotonicity), OuterFrame + outerDom_of_frame, centre_eq, chiArg_eq, dphi_le_253, DU_253, phiU_253_le all PROVED.
- 2026-12-10 13:01:30 QOuterDelta.lean (generated) compiled rc=0 after 1 fix (index-50 nonneg proof needed simp of xTrueO before positivity) and removal of unused simp args. DeltaOTrue_j_eq (formula = DAG at true inputs), xTrueO_bnd, DeltaOTrue_j_le, QLinkDelta, qLinkDelta_QHair, NumUCanonO, numUCanonO_link, tcomps_*_le / pwLe_tcomps_* PROVED.
- 2026-12-10 13:01:30 Added kKO_mono_Y (kernel monotone in Y) to QLinkOuter; regenerated (gen1 = gen2 byte-identical), final sequential compile of the 4 files rc=0, 0 warnings (compile_seq_final.log). Hashes SOURCES_SHA256.txt.
- 2026-12-10 13:01:30 numerics_table --strict: in repo 1217 OK / 3 FAIL / 174 UNREADABLE (my 27 rows UNREADABLE only because the uexport/uexport_outer stages are not in the repo, same as the 140 NumUHair rows); with s1spec from /home/claude (scratch root, symlinks; numerics_table_homeroot.txt) all 27 new rows OK; the 3 FAIL are pre-existing TipRay/RampBoxDefs wR0-wR2 (U12 finding), 14 UNREADABLE pre-existing (M1Tip, Numerics, SAD1/TipCert, RampBoxDefs). No existing repo file changed (git status; QH hashes equal QH/SOURCES_SHA256.txt).

## Fix round (REVIEW_QHO, OK WITH FIXES)
- 2026-12-10 13:12:52 pre-fix sha256:
  - 5d5bbba901f434e079d3b75531737366cd7995468a6188427c6c055d1a785f7c  NumUOuter.lean
  - 5fa02aa0d7128c18cc6a950116ed807b5355877a27f64ab6d8020630ee09a89a  QHOuter.lean
  - c44f03f541578b820bb297c599a489e302bc3d71f76a5fd31331fc6ab14e3b66  QLinkOuter.lean
  - c6981cfd82f21cd5b86662cf2960816990257116df7e995e08474dd7d0b79e67  QOuterDelta.lean
- 2026-12-10 13:12:52 F-1: tools/gen_lean_qho.py = copy of the stage gen_lean.py with fixes (+/- escape, header 'compiled', h0 removed, guards); runs gl1 = gl2 byte-identical; output differs from the previously installed files only in the header lines; installed gl1/NumUOuter.lean, gl1/QHOuter.lean. Stage dir untouched.
- 2026-12-10 13:21:35 F-3: OuterPad tags now 'HYPOTHESIS value ... dir=exact kind=hyp' (generator gen_qho.py); numerics_table reads all 6 (OK, exact).
- 2026-12-10 13:21:35 F-2: new hand-written LemmaU/QOuterConsumer.lean: (a) thPhiOut_le_DPO, (b) chiC + hasDerivAt_chiC + abs_deriv_chiC_le, (e) chiC_eventuallyEq / iteratedDeriv_chi(Sq)C_eq / ramp_ends_null, OuterFrame' (rho_ge56, s_open) + outerDom_of_frame', tOpen_of_frame', dchiSq_frame', wtDom_of_frame' (c), (d) pU1_mono, pU1_3795_le, z1_abs_le_pad, z1_abs_le_head, OuterPad.z1_le_M1; (f) docstring hand step; (g) docstrings of cRO/module (gen_qho.py). QLinkOuter docstring points to the consumer file.
- 2026-12-10 13:21:35 Compiles (lq_hc.sh, sequential, waited by PID-free file polling of the tool output): NumUOuter, QHOuter, QLinkOuter, QOuterDelta rc=0; QOuterConsumer rc=1 (convert/ring no progress; long name wraps guard) -> fixed (congr_deriv; renamed dchiSq_frame') -> rc=0, 0 warnings. Token scan clean; 30 guards. numerics_table (homeroot) 1378 OK / 3 FAIL (pre-existing RampBoxDefs) / 14 UNREADABLE (pre-existing); all 28 QHO rows OK. git: no tracked file changed.
- post-fix sha256: see SOURCES_SHA256.txt
