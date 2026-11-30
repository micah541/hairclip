# WP-22-S log (cells => B1, tail lemma, reflected integral: statements)

Resumable. Times PT (machine clock). Records dir: this directory. Lean dir: CWFlow/Hairclip/Cells/.

## 2026-11-28 start
- Read: PLAN_CORE_v2 row WP-22, TAIL_LEMMA.tex (identical sha c4ba1739 in all verifier versions v3.1..v4c),
  closure.py, tail_cert.py, t_tail_alpha.py, flux2_lemma_v44.tex:150-195, ei_lemma_v4c_v44.tex:120-124,
  bootstrap_v44.tex, BootstrapStatement.lean, BSMembers.lean, DefsEnergy.lean (Lam).
- Production tables runs/P: a=1.5e-4: 10 march steps, 21 oracle rows; a=1.25e-4: 9 steps, 19 rows.
Sat Nov 28 17:15:43 PST 2026

## 2026-11-28 17:29 cell table
- tools/gen_cells.py (+gen_lean.py): exact-Fraction chain over both tables, Taylor n=8 exp bounds, extension step
  D=1/20 on the last cell; all checks pass (a15: 110, a125: 101). out/cells_table.json.
- FINDING (design D-3): without the extension step the Lean march end alpha (3.6845983e-5) exceeds the anchor box
  a* = 3.6845925e-5 (rel 1.6e-6: alpha fixed point at cell level aup instead of verifier's a_up, roundings); the
  extension (decay e^{-0.256/20}) gives a = 3.6377e-5 < a*.
- Cells/ExpQ.lean, Defs.lean, Table.lean (GENERATED, 599 lines), TableCheck.lean compiled rc=0;
  tableCheck_A15/A125 by decide +kernel (seconds), axioms std.

## 2026-11-28 17:35 statements
- Cells/Statement.lean rc=0: MarchCellBound, AnchorBound, CellsCert, JointScaling, reflZ,
  reflected_integral_statement, reflected_Y_statement, Traj, TrajHyp, march_step_statement, ellTail,
  tail_statement, cells_B1_statement; short facts reflZ_self, B1b_twoC, lyap_smul, Nonneg.smul, lyap_nonneg.
  #print (pp.parens) output saved: logs/print_Statement.txt.
- Cells/BSBridge.lean rc=0: stateOf, lyap_stateOf (proved), bsConsts, trajOf, MemOthers, TrajObligation,
  firstTouch_of_cells (proved from cells_B1_statement; WP-10 first_touch form). Guards std.
- numerics_table --strict on Cells/: 98 OK, 0 FAIL, 0 UNREADABLE; 2 files unpinned (r2_strip_ibp.json,
  own cells_table.json for qblSup).

## 2026-11-28 17:44 sanity, recompile, report
- Cells/Sanity.lean rc=0: toy totS = -F0 - Lyap satisfies CellsCert + JointScaling (both tables, decide +kernel for
  the side conditions); constant trajectory satisfies TrajHyp -> cells_B1 hypotheses consistent (non-vacuity).
- Cells/All.lean aggregator. Full dependency-order recompile after last edit: logs/compile_seq.txt, all rc=0.
- Lints: int_lint 0, int_plus_lint 0 (9 files). Forbidden-token scan clean. Guards std.
- gen_cells.py rerun: Table.lean and out/cells_table.json byte-identical.
- Cell table (sizes, leaves, margins): see WP22S_REPORT.md "Cell family"; per-cell rows in out/cells_table.json
  (tables.*.cells[*].raw / nleaf / qstar, anchor, checks with ratios).
- Hand truth check of the four generic statements (first-touch cases) done; see report D-9 / "Not done".
- WP22S_REPORT.md written. STOP for independent review (task instruction). Next (WP-22 proper, after review):
  proofs of reflected_integral/Y, march_step, tail, Q->R transfer of tableCheck, cells_B1 for A15/A125.

## 2026-11-28 17:59 review R_WP22S: GO WITH FIXES. Start R-1 (remove extension step), R-5, R-3, then proofs.
- Pre-copies: pre_R1/ (all Cells/*.lean as of the WP-22-S report, cells_table.json, SHA256SUMS);
  tools/gen_cells_pre_R1.py, tools/gen_lean_pre_R1.py.

## 2026-11-28 18:02 R-1 + R-5 done
- gen_cells.py: no extension step; au = a0 (fixed point at the barrier value), bb = beta(au)(1+1e-12) rounded up 24 dig,
  rp = verifier double rr, D = verifier double (exact), NEXP 12, DIG 24, N = max(L_end, anchor lo) = anchor lo.
  a15: 152 checks, a125: 138 checks, all pass; each step end <= verifier alpha_next / sqrtL_next^2;
  a_end/a* - 1 = -1.166e-12 / -1.156e-12, N/L* - 1 = -2.626e-16 / -2.778e-16, kappa/kappa_v - 1 = -2.9e-17 / +8.5e-17,
  tail starts at the verifier tau_t (5.481316940282387 / 4.881316940282386). Matches R_WP22S noext_variant.out.
- Defs.lean: Step.au; stepCheck: 0 < L0, max a0 c <= au, au <= aup, betaQ au < bb (replaces max a0 c < aup, betaQ aup).
  Statement.lean march_step_statement: param au, hyps max a0 cc <= au, au <= aup, beta au hi < bb.
  closure.py line refs corrected to v4c (+2).  Table.lean regenerated, byte-identical on rerun.
- Recompiled Defs..All rc=0; tableCheck_A15/A125 still by decide +kernel.

## 2026-11-28 18:10 R-3 done
- Table.lean (generator): AEq.lamtRes = exact double -0.2561532224577463, tag e2_consts.json a_LAMT.lamt_residual_double
  dir=exact (e2_consts.json: not pinned in manifest_v38, finding F-8).
- BSBridge.lean: lamtRes_le (decide +kernel), alpha_ode_of_modulation (proved: alpha' = lamt alpha + beta,
  lamt <= -lamtAbs, |beta| <= bnd  =>  right derivative of |alpha| <= -lamtAbs |alpha| + bnd where alpha /= 0),
  handoffAlpha 1.1739e-4 / handoffSqrtL 2.29e-8 tagged on step4 p2/out/h1slab/summary.json (base values; Ybar
  correction from STEP4_RESULT.md:31-32), handoff_fits (both tables). rc=0.
- Plan for proofs: Cells/Reflected.lean (rsup, domination by F = int |f| for continuity), Cells/Compare.lean
  (closed-set induction IsClosed.Icc_subset_of_forall_mem_nhdsWithin, nonpos_of_pos_deriv_neg), MarchStep.lean,
  Tail.lean, Transfer.lean, CellsB1.lean.

## 2026-11-28 18:47 proofs (part) and STOP
- Cells/Reflected.lean rc=0: reflected_integral : reflected_integral_statement, reflected_Y : reflected_Y_statement
  (rsup; continuity by domination |rsup t' - rsup t| <= int_t^t' |f|). Guard std.
- Cells/Compare.lean rc=0: nonpos_of_pos_deriv_neg (alpha engine, no derivative needed where h <= 0),
  AlphaEq.nonnegB_spec, Fn_mono, beta_mono, beta_nonneg, beta_continuous.
- Cells/MarchStep.lean rc=0: march_step : march_step_statement (new R-1 form), continuous induction; guard std.
- All.lean imports the 3 new files; rc=0. Lints 0/0 (11 files), forbidden scan clean, numerics_table 101 OK 0 FAIL.
- STOP (stop rule "statement unprovable"): tail_statement is FALSE as written: it assumes kappa^2 N <= astar^2
  but not 0 <= astar.  For astar < 0 the AnchorBound hypothesis is vacuous (needs 0 <= a <= astar), and no other
  hypothesis bounds totS, so Y <= ell cannot follow.  Same gap in tailCheck (no decide (0 <= astar)), so
  cells_B1_statement T is false for such a pathological T (generic statement); for A15/A125 (astar = 3.68e-5,
  3.58e-5 > 0) it is still provable.  Proposed fix (needs OK, changes a reviewed statement): add 0 <= tl.astar to
  tail_statement and decide (0 <= t.astar) to tailCheck (both tables pass), or state cells_B1 only for the two tables.
  Not done: tail proof, Q->R transfer, cells_B1 for A15/A125.

## 2026-11-28 18:47 astar fix (coordinator approved)
- tail_statement: added hypothesis 0 <= tl.astar; tailCheck: added decide (0 <= t.astar). Reason: without it
  AnchorBound can be vacuous (a* < 0) and tail_statement / generic cells_B1_statement are false. A15/A125 pass.
  Pre-copies: pre_astar/Defs.lean, pre_astar/Statement.lean.

## 2026-11-28 19:15 WP-22 proofs complete
- Cells/Tail.lean: tail_lemma : tail_statement (with 0 <= astar), scaled_anchor, VState.smul_smul_inv.
- Cells/Transfer.lean: exp_between, betaQ_ge, stepCheck_real, whole_tail_real, tailCheck_real, startCheck_real,
  tableCheck_parts (Q -> R transfer of tableCheck).
- Cells/CellsB1.lean: cells_B1 : forall T, cells_B1_statement T (induction over steps; march_step per step, cut at
  sigma; tail_lemma); cells_B1_A15, cells_B1_A125; B1_of_cells_A15/A125 (table check discharged). Guards std.
- gen_cells.py: added check tail:astar>=0 (passes); Table.lean regenerated byte-identical.
- Full dependency-order recompile: logs/compile_seq_final.txt, all rc=0 (14 files). Lints 0/0, forbidden scan clean,
  numerics_table 101 OK 0 FAIL (3 unpinned: r2_strip_ibp.json, e2_consts.json, own cells_table.json).
- Snapshot: snap_final/ (14 files, 2737 lines, SHA256SUMS). No commit.

## 2026-11-28 19:27 review R_WP22 fixes
- F-1 TrajObligation + B.τ₁ ≤ σ; firstTouch_of_cells derives it from τ ∈ Icc. D-3 generator max(own, eiC) (beta0dlead,
  qb raised), Table regenerated. X-1 + D-3 lemmas in new Cells/E02SLink.lean (not in All: depends on E02S/Const).
  F-2 Transfer warnings 12 -> 0; sequential run with sha256 -> logs/compile_seq_final2.txt. F-3 guards added.
  D-1 doc notes; D-1/D-2/D-4/D-5 owed (report addendum 3). Pre-copies pre_wp22rev/.
- 2026-11-28 22:53:01 snap_final2 written (15 files); numerics/lints rerun.
