# QH log (Lemma U true-quantity definitions, QLink, QHair)

- Read U12_REPORT, UEXPORT_REPORT, U_GATE_REPORT, lemmaU_v44.tex (LU:50-380), u_export.py, base/g_K.py, g_weight.py, g_prim.py, g_ghat.py.
- Design: sup fields as `supOn k D` with the link stated pointwise (`PwLe k D field`), since several domains are unbounded (w >= 0, s >= ln 28):
  pointwise never vacuous, implies BddAbove and `supOn <= field`. Closed forms as expressions. Canonical record QHair = literals.
- QHDefs.lean written; compiled rc=0 (25 s, first try).
- tools/gen_qhlink.py -> QHLink.lean (QLink, QHair, SweepCert, numUHair_QHair, NumUCanon, numUCanon_iff, 61 T_*_le, 2 trivial Fa_0 links);
  double generation byte-identical. First compile: parenthesisation bug in the icc_nonempty argument; fixed in generator; rc=0 (25 s), 4 guards.
- outer_0..2 NOT linked (ambiguous composite; see report).
- float_check_qh.py under wd.py (nice 19, 800 MB): 97 fields, all grid max <= literal (peak RSS 177 MB, 5.5 s). float_check_qh.txt/json.
- (resumed after usage-limit reset)
- gen_ghat_pe.py: symbolic replay of u_export.py:197-262 as a +/x DAG with nonneg rational constants over 25 inputs.
  Exact values at the literal inputs reproduce the export enclosures to 1e-30 rel (1e-10..1e-11 where etap/chip upper bounds enter);
  all 12 outputs <= their NumUHair derived literals (tightest Ghat_22/Ghat_21/W33, room ~2e-10 rel). 726 reachable nodes.
  First compile: only error Real.log_two_gt_d9 unknown (import Mathlib.Analysis.Complex.ExponentialBounds added); unused xLit simp args removed.
- QHFold.lean written (K_jk, c223, c33 fold from notes.K_fold).
- Final sequential compile (QHDefs, QHLink, QHFold, QHGhat): all rc=0; forbidden-token scan 0; hashes in SOURCES_SHA256.txt. Report QH_REPORT.md.
