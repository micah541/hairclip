# UNITM_G0 log

28 Nov 2026. Agent: Opus, Python only, nice 19, under 800 MB (peak about 25 MB). Only new files, all in this directory.

1. Read `R_WP20S2/DESIGN_NUMMOD.md` and `REVIEW_WP20S2.md`, with their tools and logs (`mod_replay_mini`, `qbl_route`). Read the
   verifier sources:
   - `ibp_final.py`, `ibp_consts.py`, `ibp_run.py`, `simplex.py`;
   - `e0_lemma_consts.py`, `e0_A2_budget_v4c.py`, `e2_consts.py`;
   - `r2_strip_ibp.py`, `u3_strip_form.py`, `c5_constants.py`;
   - `constants.py`, `mod_sups.py`, `mod_forms.py`, `bloop_forms.py`.

   The Lean literals are taken from `EIS/Const.lean` (`eiC`), `E02S/Const.lean` (`e02C`) and `Cells/Table.lean`. Read the Lean
   conventions too: `E02S/Defs.lean` (`ModEq`), `GraphOpDefs.lean` (`MAt`, `A1`, `B1`) and `NumE0T` (`gA`, `gB`).
2. Pin collector `tools/pins.py` (manifest_v39 + v38): 794 paths. Of the inputs, 4 are pinned (constants_v4, e0v4b, e2v4b, A2 budget);
   their sha256 were asserted. The other inputs are unpinned.
3. `tools/ivq.py`: rational interval arithmetic, outward rounded to a 2^-224 relative grid. `tools/simplexq.py`: exact simplex B&B.
4. First runs hung. The exact rationals grew too large (1/(1−ν) etc. were not rounded). Fix: round every upper quantity up to the
   dyadic grid (`ru`). The proof-mode B&B is also too slow for QB. Fix: replace it by the exact 3×3 copositivity criterion (Hadeler),
   validated against the B&B witnesses to 1e-12. QAB keeps the cell B&B (2121 cells).
5. Findings while replaying (details in G0_REPORT §2–4):
   - With Lean's current literals, 12 nodes fail at the 1e-17 to 6e-6 level. The causes are EPS1 = 6.6452e-5 (3.6e-6 above ε₁),
     NH2R and N3E2 (coarser by 5.6e-11 and 2.5e-11), and the G-b majorant (lead_b is 1.2e-4 above the box value).
   - Route of every node with ≥ 2.2e-4 room: the intersected G₃₃ (pair_f3 g0 box) in H, plus N3Pi in the E0 composites.
   - Qfull: the design's sign is wrong. The chain's coefficient box misses the true 1/s loop coefficient by 4.8e-5. This is absorbed by
     one extra Nneed term (1.18e-3).
6. Added nodes OFFD/H33 (intersected G₃₃), the variants, the recommended-route summary and `tools/qfull_sign.py`.
7. Fixed the line citations in the comments, then ran the final double run: the JSON is identical apart from `args.argv` and the logs
   are identical apart from timing. `out/SHA256SUMS` was written.
