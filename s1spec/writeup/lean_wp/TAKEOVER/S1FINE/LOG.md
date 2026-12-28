# S1FINE log (resumable)
- Dec 26: idea that replaces "finer data, Sx = 40": the existing polynomials P- (em) and P+ (ep) are already accurate to about 1e-38 at Sx; the exported radius 1e-13 comes only from
  the unknown position delta in [0,1] of eps* = em + delta (ep-em). So u = P- + delta (P+ - P-) + e with e small; the two tip equations m = q = 0 fix delta. No new polynomials, no new tail.
Sat Dec 26 15:45:21 PST 2026 resumed: Final.lean names fixed; queue done, chart/chartj/e02/eit2 rc=1
Sat Dec 26 15:51:04 PST 2026 Final.lean rc=0: S1_fine : Fine S1 PROVED, std axioms. queue2 running
Sat Dec 26 15:55:36 PST 2026 base.py: psi_ang/qdev from the far end; full queue3 started (one parameter set, sha in log/sha_start.txt); leancheck OK; Tip.lean
Sat Dec 26 16:00:00 PST 2026 Lean complete: 8 files rc=0 (Tip, All too). Waiting for queue3; then DESIGN.md
Sat Dec 26 16:22:22 PST 2026 chart rows all PASS with far-end summation; queue3 continues; compare with scripts/compare.py at the end
Sat Dec 26 17:00:00 PST 2026 DONE. 1035 PASS + 1 HAND; DESIGN.md complete
Sat Dec 26 20:09:03 PST 2026 fix round (R_S1FINE F-2,F-3,F-4): scripts changed (old in tmp/pre_fix), adj_A.pkl rebuilt, negnan/tubecheck ok; queue5 -> out5 started
Sat Dec 26 21:53:51 PST 2026 fix round DONE: out5 1035 PASS 1 HAND 0 FAIL, cells 25 PASS; DESIGN 5a
