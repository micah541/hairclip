# PIN_REPORT v42: stored tip knots, certified reruns, and step-4 manifest stage

**Result.** `p2/out_v42/FINAL_manifest_v42.json`, sha256 `efe4719e293792cbdc3bcbc29ae77f536a80d325c9b73fd88d1d9659167174c3`, 83 stages: 0-69 are the v41 stages carried by hash (nothing rerun), 70-82 are new. Driver `p2/v42/final_tail_v42.py` + `stages42.py` (about 3 min; the long runs were made before it and are pinned as `recorded`). Two driver passes are identical apart from timing (`double_run_v42.json`). Pins: 2899 (2547 stage paths, 262 reused v3.2, 90 scripts; v41: 1407), plus 142 repo files.

**Start/end checks.** v3.2, v3.3, v38, v39, v40, v41 manifests re-verified. Only the three known exceptions (check_outA5.json; e2v4b_constants; the F34 circular pin). No earlier file was changed. Superseded outputs keep their bytes and pins; `superseded.json` lists them and points to the current values.

Labels: every number below is certified (arb, outward) unless marked otherwise. "Identical" = equal value for value in the JSON, with args blocks, hashes and timing ignored.

## 1. B-1 confirmed, and closed by stored knots
- `t1/rep.py` recomputes the 41 tip knots with numpy `pow`. This machine gives knot 1 18 ulp and knot 23 1 ulp away from the original machine.
- The original knots are recorded in `t7/fixed_coarse.json` (made on the original machine) and equal the review's fit bit for bit. They are stored as hex doubles in `tip_knots.json`; one mesh serves all 181 slabs.
- With the stored knots t6c reproduces the pinned residuals and jets **bit for bit on all of slabs 2-180** (179/179). Slabs 0-1 have no t6c record (the P1 stage covers them). Without the stored knots the control slab 40 gives R1 2.59e-14 instead of 3.59e-17.
- Closed-manifest store-loading stages (switch, clam, Lemma O x2, axis crossing, 16 H1 points): 5/5 and 16/16 outputs identical. The closed manifest was therefore made with the right knots.

## 2. Stages that had used the recomputed knots (`store_loaders.json`)
v41 indices 1 (H2f balls), 7 and 17 (Lemma O v33), 12 (M9 balls), 23 (GS_tau1); v43 `nlterms43` and `clam_wide` and the v43 Lemma O / axis reruns; C1_AUDIT `cone_ray`; step4_proof_v4 `graph_factor` and `lambda_factor`. **Not** affected directly: `se_switch`, `step4_clock`, `hfar_assert`, `base_change`, `lin43`; `audit_h4` only through its inputs.

## 3. Reruns with the stored knots (scripts unmodified, private overlay)
| pass | compared with | json files | identical | changed | largest relative change |
|---|---|---|---|---|---|
| pin (pinned amplification) | pinned outputs | 114 | 65 | 45 numeric | 2.4e-9 (Lemma O H8_dist) |
| v43, terms off and full | v43/out | 11 | 11 | 0 | 0 |
| final (v43 amplification) | v43/down/final | 134 | 83 | 48 numeric | 4.6e-7 (Lemma O H8_dist); win files <= 1.6e-9 |
| final, second run | final | 134 | 134 | 0 | 0 |

The remaining file(s) of each row are new outputs without a reference, plus `iface_compare` (next point).
- **Flags.** The only flag that flips is `iface_compare_v38` (v41 stage 27, rc 1): it tests exact equality of C1_ke and GS_tau1 with their old reference files, which cannot hold after a knot change. The certificates themselves pass. No other check flips.
- **step4_clock** passes in the pin pass (lambda1 <= 6.74007e-5). In the final pass it stops at its own pin check, because the v43 amplification changes `t9_cone_kch.json`, whose new hash is not in the manifests the script reads. The script was not altered; `clock_carry.json` checks that every field it reads is unchanged, so its result carries over.
- **First attempt corrected.** `h2f_balls.py` and `m9_balls.py` skip balls whose output exists; the first passes had silently kept the old balls. The overlay copies are now removed first; all figures here are from the corrected passes.
- **M-1.** Y with the flattened switch weight <= 6.2031092281e-13 (pinned 6.2031091844e-13), room x1.00111 to 6.21e-13.

## 4. Current hand-off data (`final/`)
H2f margins x3.19 / 4.98 / 4.106; Lemma T8 H4 x3.876 (cone), x5.256 (far); far v32 slope x1.926, h2 x1.965, h4 x14.18; cone slope x1.398; GZ_H6 78 checks ok, far H4 minimum x14.41; Ybar 1e-12 against 1.498e-11. The 23 Lean literals tagged to a file that changed (`leantags42.json`, all GZ_H6) hold with unchanged values.

**One Lean literal is not covered.** `Numerics.lean:108` (HandOffH2f, `NHThreeErrTwo`) has G2 <= 2.4351e-6; the v43 value is 2.43518e-6. This comes from the v43 repair, not from the knots. Proposed: 2.4352e-6 (threshold 1e-5). Lean was not edited. Its tag still reads OK in numerics_table because it cites the v33 manifest, i.e. the superseded value.

## 5. New stages
| # | name | kind | content |
|---|---|---|---|
| 70 | knots | rerun | tip_knots.json, equality checks, t6c comparison (t6c itself 66 min, recorded) |
| 71 | loaders | rerun | store_loaders.json, superseded.json |
| 72 | cloud | recorded | closed-manifest store-loading stages, reproduced |
| 73 | pin | recorded | affected stages, pinned amplification |
| 74 | v43 | recorded | P2 repair (scripts, tex, report, outputs) and rerun |
| 75 | final | recorded | current hand-off data, double run, C1_AUDIT checks |
| 76 | switch_flat | rerun | M-1 |
| 77 | c4transfer | files | C^4 transfer stage: its result is FAIL on 73 literals, superseded by 78 |
| 78 | c4repad | files | C^4 re-pad certificates; hashes of out/cert re-checked, computation **not** rerun here |
| 79 | premises | rerun | 4/4 outputs byte-identical, run against the Lean bytes the stage recorded; the 7 Lean files edited since differ in comments only |
| 80 | SDDEF | rerun | check_sddef output identical |
| 81 | doc_checks | rerun | step4_proof_v4 checks base_change, graph_factor, lambda_factor, alpha_shift with the stored knots, all ok |
| 82 | records | files | R_C4PI, R_P2V43, STEP4_INDEP, P2_INDEP |

`recorded`: the driver pins scripts, inputs and outputs and repeats the comparisons, not the run. `files`: pinned by hash only.

## 6. Limits
- cloud, h1, t6c and pin passes were run once (their check is reproduction of the pins). v43 and final were run twice.
- 56 of the 142 repo files were untracked or changed at pin time (R_P2V43, STEP4_INDEP and others); they are pinned by their working-tree bytes, not by a commit.
- The step-4 texts v4 / c1_v45 are under review and not pinned, nor is `check_numbers`, which reads them. Later edits of the pinned `checks/*.py` would show as mismatches.
- Nothing here checks the hand arguments of Theorem P2 or C-1.

## 7. numerics_table
From the repo, `numerics_table.py --strict --require-pin --manifest .../out_v42/FINAL_manifest_v42.json`: 1566 rows, **1566 OK, 0 FAIL, 0 UNREADABLE, 0 files not pinned** (376 files were unpinned before this stage).

## 8. Repo copies
Untracked, not committed: `s1spec/step4/p2/{v42,v43,out_v42}` (0.1 / 2.3 / 6.7 MB; without logs of v42 and v43, and without pass1.json).
