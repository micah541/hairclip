# WP-4 log (Lemma O: mean bound, interpolation, Theorem O)
- 2026-11-24 19:39 PST start: read PLAN §1/M2/WP-4, lemmaO.tex l.134-168, v2, v32 l.10-13, WP1/2/3/5 reports, R1 2.1/2.3.
- finding: E1.lean (+E1Core) and E3.lean (via E3Ibp, E3L2) declare the same public names (contDiff_coefA, contDiff_coefB,
  continuous_coefA, continuous_coefC2, C1On.sub) -> E1 and E3 cannot be imported together. Probe to confirm.
- 21:20 probe (W4Probe.lean, deleted after): importing E1 and E3 together works (no clash error; ⟨E1_holds,E3_holds⟩ typechecks; deliberate rfl error shows messages are reported). No copy needed.
- wrote OCoreStatement.lean, Interp.lean (interp_core, fixed-time interpolation).
- 21:37 Interp v1 timed out (monolithic, 200k heartbeats) -> split into sq_le_cutoff, y2_bound, sq_le_avg_bound + slimmer interp_core; Interp compiles rc=0, no warnings.
- 21:38 OCore, OCoreHolds compile rc=0 (lemmaO_core_holds, lemmaO_cone, lemmaO_far).
- 21:41 Mean compiles rc=0 (mean_holds; linEnergy_*; l2_Gop_le).
- 21:44 OFull compiles rc=0 (C0_bound, lemmaO_holds). All.lean: imports all 27 LemmaO files, 5 examples + 17 axiom guards pass rc=0. Snapshot + SHA256SUMS (= compile-log hashes). Defs/OStatement sha unchanged (3904efce/60dce330 = WP-1). DONE, nothing committed.
