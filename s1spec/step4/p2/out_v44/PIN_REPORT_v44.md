# PIN_REPORT v44: the independent checks

**Result.** `p2/out_v44/FINAL_manifest_v44.json`, sha256 `c83b6e211c3c9aa5eb4d97aceae5255fbb6b97fccf37990269ddc9acc6fcc80e`, 86 stages: 0-82 are the v42 stages carried by hash (nothing rerun), 83-85 are new. Driver `p2/v44/final_tail_v44.py` + `stages44.py` (about 90 s). Two passes are identical apart from timing and logs. Pins: 2943, plus 383 repo files in the new stages (308 not yet committed at pin time). There is no manifest v43: that name is the P2 repair, pinned in v42.

**Start/end checks.** v3.2 to v42 re-verified. Files that were untracked when v42 pinned them are checked against the working tree or commit b6fb860.

| stage | content | what the driver checks |
|---|---|---|
| 83 indep_check | checker of Cert1L-Cert3L: 1065 rows, 1064 PASS, 1 HAND | Lean literals and definitions (`litcheck.py`); 162 pinned hashes; status counts |
| 84 r_indep | its review | files only |
| 85 step4_recheck | partial recheck of step 4 | pass/fail per slab from the raw outputs, 179/179 for coer2, gard2, c3, farg, far, re2, gam, tip, atp |

**Not reproduced by the driver.** All three stages are pinned as files. The checker needs about 3 h, the step-4 recheck several hours. H1, windows, shells and residual norms in stage 85 are floating point only. Stage 85 was not reviewed.

**Not pinned.** The texts (step4_proof_v4, c1_v45, paper, STATUS).
