# EI_L0 log (WP-21 join, level 0)

- 2026-11-26T17:03:50-08:00 start. Read reports WP21a/b/d, K6, EIS statement. Plan: files EI/JoinCalc, JoinReg, JoinT123, JoinSplit, Level0 (namespace EIJoin).
- 2026-11-26T18:07:39-08:00 JoinReg r1: 2 small errors (differentiableAt arg, implicit M); nlow_reg/phiF_reg otherwise OK. r2 started.
- 2026-11-26T18:10:01-08:00 JoinReg r2 rc=0 (nlow_reg, phiF_reg: WP-21b open item 1 closed). JoinT123 r1 started.
- 2026-11-26T18:15:05-08:00 JoinT123 r2 rc=0 (t1_C, t3_C, t2_C; AF,BF>=0 derived from fields at 10.25).
- 2026-11-26T18:17:50-08:00 JoinSplit r1: 4 errors (rfl closings, Pi-apply before ring in pointwise). r2 started.
- 2026-11-26T18:20:47-08:00 JoinSplit r2 rc=0. Level0 r1 started.
- 2026-11-26T18:22:16-08:00 Level0 r1 rc=0 first try: ei_level0 : EIS.EI_level0_statement, ei_hair_level0, ei_hair_of_level2; guards clean.
- 2026-11-26T18:22:16-08:00 checks: int_lint 0/4 files; token scan 0; import_closure all 4 LIGHT (2918-2921 MB), heavy=[]; numerics_table --strict --require-pin: 413 OK, 0 FAIL, 19 UNREADABLE (pre-existing legacy rows, none in my files; rc=1 from those), 0 unpinned. My files: 0 @cert tags. Snapshot snap/ + SHA256SUMS. No edits outside my 4 new files; scratch file JoinScratch.lean (+olean) deleted. No commits.
