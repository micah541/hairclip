# R_GROUPB log
- 1. Read: Lean diff ed9d04f -> now (P2, P2A, P2T, Redux, Main/Final), programs c1*, c3, c4a, c4l, c5, c6*, c7, w4, check, lean_link, leaneval. No statement weakened found so far.
- Scratch incident: overwrote a pre-existing file `ds.txt` in the shared scratchpad (a diff; regenerable). No repo file touched.
- 2. Next: own recomputation (scripts/), then REVIEW.md.
- 3. scripts/r1_exact.py (out/r1.txt): exact re-evaluation of Arith4 on 179 slabs from printed decimals, end sums, chains: all hold.
- 4. scripts/r2_norms.py + r3_cmp.py (gk, kk2, gx, q1, R2, zone integrals at single s, 5 slabs): all below the program values. r4_more.py part 1, 2 (Arith0, FullNum on 179 slabs; the+pi, jumps): hold. r5_wt_joint.py: WtN on slab 180 cert, 4 joints. First versions of r4/r5 had bugs of mine (clamp nan; element matching over the inserted knot at joint 50; ball radii), fixed.
- 5. r6 (est), r7, REVIEW.md written. Done.
