# WP-27 log ((P3') interior regularity in Lean)

- 2026-11-26 21:28 start. Source author_items/author_items.tex l.37-120 (Prop 1 = label P, Cor 2 = Pcor). Repo HEAD 40142fe. Plan: P3Statement.lean, then proof files under CWFlow/Hairclip/P3/.
- 2026-11-26 21:38 P3Statement.lean compiled rc=0 (30 s); #print in logs/P3Statement.log. Fields.lean, Evolution.lean written.
- 2026-11-26 21:43 Fields.lean, Evolution.lean compiled rc=0 (Step 1: pdt_Phi for all j, Qs list, Qs_deg).
- 2026-11-26 21:58 Energy.lean (flux identity, energy derivative, pointwise EI), Gronwall.lean compiled rc=0.
- 2026-11-26 22:08 EIInt.lean, Sob.lean compiled rc=0. StepsPt.lean (step4/5 pointwise, monomial bound) written.
- 2026-11-26 22:25 StepsPt (step4/5/6 pointwise, mono_sorted/any, qsum_le), Close (close_step via Gronwall), Steps (step4 rect) compiled rc=0.
- 2026-11-26 22:44 StepsAlg (step5_alg, step6_algA/B), Steps (step4/5/6 on rectangle) compiled rc=0. Next: Glue (statement <-> rectangle, cutoff), Induction, Step 7, Main.
- 2026-11-26 22:52 Glue, InductionA (close_S, uniform class), InductionB (Steps 4-6 statement-level, good_all: P(m) all m>=1) compiled rc=0. Next: Step 7 (bounds, Poly closure, convergence), shift t0, Main.
- 2026-11-26 23:01 Step7 (phi_bound0 uniform, shift), Step7Poly (PolyF closure; dxk_bdd, dth_bdd) compiled rc=0.
- 2026-11-26 23:04 Step7Conv (lip_unif, dxk_lip, dxk_conv) compiled rc=0. Writing Main (P3_holds, P3_uniform_holds, P3_corA_holds).
- 2026-11-26 23:14 Main.lean: P3_holds, P3_uniform_holds, P3_corA_holds proved; axioms [propext, Classical.choice, Quot.sound] (#guard_msgs). All.lean written.
- 2026-11-26 23:14 Clean sequential rebuild of all 19 files in dependency order (tools/rebuild_all.sh, lq.sh 4000): all rc=0, 0 errors (logs/final_*.log, logs/rebuild_summary.txt). int_lint 0 hits / 19 files. import_closure: all P3 modules LIGHT, max 2894 MB. Scan: no sorry/axiom/native_decide/implemented_by/maxHeartbeats. Snapshot snap/ + SHA256SUMS. FIDELITY.md, WP27_REPORT.md written. Not committed. No review yet.
