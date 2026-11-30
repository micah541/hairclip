# WP-0 log (resumable)

Package: PLAN.md WP-0 (Prelude, MaxCDF, EndgameCore light port, glue OfFlow uncompiled).
Repo: /mnt/c/Users/micahw/agents/lean/CWFlow (HEAD 7dd55a8), new files only, no commits.
Compile helper: `WP0/compile.sh X` (lq.sh 4000, 1 thread; log raw/raw_X_<n>.log with source sha256 at start and end).

## Status: DONE (light part); glue awaits heavy batch H1
- [x] Prelude.lean: lint 4131 modules / 2874 MB, heavy=[]; compiled rc=0, 185 s, sha256 838ec45e (raw/raw_Prelude_1.log)
- [x] MaxCDF.lean: lint 2874 MB heavy=[]; compiled rc=0, 20 s, no messages, sha256 ac8ae48f (raw/raw_MaxCDF_1.log)
- [x] EndgameCore.lean: lint 2874 MB heavy=[]; v1 rc=0 with 2 push_neg deprecation warnings (attempts/EndgameCore_v1.lean,
      raw/raw_EndgameCore_1.log); v2 (push_neg -> not_lt) rc=0, 25 s, no messages, sha256 264ec8aa (raw/raw_EndgameCore_2.log)
- [x] HairclipGlue/OfFlow.lean: written, NOT compiled (heavy: 12,017 modules, 8,087 MB). sha256 33e27a9b.
      Pre-check: light mock (attempts/WP0GlueMock_1.lean; heavy names replaced by an opaque IsFlow and sorry'd copies of
      isCDF_of_forall_isFlow / cdf_maximal_shift / endgame with verbatim statements; structures of Endgame.lean:37-146
      verbatim) compiled with only the expected errors: the two #guard_msgs show sorryAx from the mock stubs
      (raw/raw_WP0GlueMock_1.log). Mock file and its olean deleted afterwards.
- [x] snapshot snap/ + SHA256SUMS; report WP0_REPORT.md

## Entries
- Nov 24 18:00: read PLAN, M1_REPORT_v2, Endgame.lean; design: light conclusion = EndgameConclusion minus `not_extendable`
  (quantifies over IsFlow; re-derived in glue from IsMaximalCDF.maximal).
- 18:05-18:14: Prelude, MaxCDF, EndgameCore compiled (see status).
- 18:15: glue: dot-notation names (`h.toL` would resolve in CWFlow.Curve) replaced by plain names
  maxCDF_of_isMaximalCDF, constsL, trappedL_of_trapped; mock check passed.
