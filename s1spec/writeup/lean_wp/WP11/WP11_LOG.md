# WP-11 log (M1 obligations from BS), resumable

Plan: lean_plan/PLAN.md WP-11 (M3 table); M1_REPORT_v2.md "Hypotheses that remain"; REVIEW_M1.md §5;
author_items.tex Thm 9 (b); continuation_v44.tex:57-112. Repo /mnt/c/Users/micahw/agents/lean/CWFlow, new files
only in CWFlow/Hairclip/, no commits. Build: lint import_closure.py (heavy=[]), lq.sh <f> 4000, one at a time.

Design (24 Nov):
- M1FrameLaw.lean: (a)+(e). Modulation path on J=[tau1, tau1+Dm) with t'=lam^4, lam'=-(1/4-a)lam, xi'=-lam b
  (HasDerivWithinAt on J), |a|<=abar, |b|<=bbar. Physical lamP, pP by invFunOn; Tf := sup ofReal t(J).
  Prove frameDom t1 Tf = t''J, TrappedL.scale/centre (monotone combos, no inverse derivative needed),
  lam_pos, axis, t1_lt, Tf_le (from t(J) < Tmax), frame_end (Dm=top: lam<=lam1 e^{-(1/4-abar)(tau-tau1)};
  Dm<top: hypothesis P2'(c)+BS closure).
- M1Angle.lean: exp-ODE lemma, continuous-lift uniqueness, k even for Shrinker.
- M1Tip.lean: (b) from GS-2 (5.40e-4, 0.0410) + Num tip numbers -> turning >= 6.782, length <= 20.53,
  radius <= 13.2, b-a <= 2pi (from a far point, e.g. from G's ray chart).
- M1Far.lean: (c) covering hypothesis -> far field.
- M1Assemble.lean: TrappedL from BS-level hypotheses; endgame.
- 21:48 M1FrameLaw.lean rc=0 (raw_M1FrameLaw_3.log, sha 6748f89e...), guards pass. 3 attempts (field_simp goal, nlinarith in centre, omit placement).
- 21:59 M1Angle.lean rc=0 (raw_M1Angle_3.log); M1TipArc.lean rc=0 (raw_M1TipArc_3.log, sha 83f429a2...): tipArc_of_GS
  (general constants) proved, axioms clean. Note: integral notation needs parentheses `(∫ ...) ≤ L`.
- 22:05 M1Tip.lean rc=0 first try (raw_M1Tip_1.log, 4f034f00...): Num.TipS, tipArc_hairclip, exists_far_of_GRay, tip_phys.
- 22:07 M1Regions.lean rc=0 (raw_M1Regions_2.log, 12dee047...): FarCover/far_phys (c), EnergyRegions/energy_of_regions (d).
- 22:09 M1Assemble.lean rc=0 first try (raw_M1Assemble_1.log, 3eba7981...): trappedL_of_BS, endgame_of_BS.
  Lint all heavy=[], max 2885 MB. snap/SHA256SUMS written. DONE; report WP11_REPORT.md.
