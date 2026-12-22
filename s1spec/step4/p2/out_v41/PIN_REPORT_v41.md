# PIN_REPORT v41: step-4 manifest stage pinning files flagged unpinned by the Dec 11-18 reviews

**Result.** `p2/out_v41/FINAL_manifest_v41.json`, sha256 `b8458501d1fbd4d92895a1b89777e4161137b657bcd03a67276903b39bb87513`, 70 stages: stages 0-61 are the v40 stages carried by hash (every input/output re-hashed, nothing rerun); stages 62-69 are 8 new stages. Driver `p2/v41/final_tail_v41.py`, harness `p2/v41/repro_v41.py` (+ trace_run.py). Double run (pass A / pass B) identical apart from timing (`out_v41/double_run_v41.json`). Run time about 140 s. Nothing in the proof tree outside p2/v41 and p2/out_v41 was changed; nothing committed.

**Start/end checks.** v3.2 (through the B8 exception), v3.3 (F34 known pin), v38, v39 and v40 manifests re-verified at start and end: v40 = 1396 pins + 46 logs + 114 repo inputs (git blobs). Only the 3 known exceptions; no new one.

**Pins (v38-v40 convention: stage paths at last write + reused_v32 + script_sha256).** 1078 + 262 + 67 = **1407** (v40: 1396); repo-side pins counted separately: 87 distinct (path, sha256) pairs of the hairclip repo at commit 5a4fc786 (14 code, 23 inputs, 18 reproduced outputs, 37 files-only; the Spec.lean read by LU_PU is pinned at its 079a8ad blob).

## New stages (all reproduce; repo scratch = git archive of 5a4fc78, repo path substituted, outputs compared with the committed blobs)
| # | stage | result |
|---|---|---|
| 62 | tk_LU_PU | gpu_gate x2 (gpu_gate_run{1,2}[_cells].json, byte-identical to the committed files) + gen_puarith (GEN_SUMMARY, PUArith, PUArithLit, PUArithCells1-4: byte-identical). Inputs Spec.lean at 079a8ad (the gate asserts its sha aeded4f6; HEAD Spec.lean was edited later in 1089a00 by tag fixes), u_export.json, u_exact/u_sweeps tools. Files-only: reports, logs, snap/*, SHA256SUMS, gen_puarith_pre_emit.py. |
| 63 | tk_LU_GK | gk_gate.json byte-identical (adba0ba9...); tables_exact.pkl (861e3ac8) pinned through the proof tree. |
| 64 | tk_LU_GK3 | gk3_ghat_inputs.json byte-identical (6ced1e38...), tables_exact.pkl copy + .sha256 pinned files-only. |
| 65 | tk_LU_U0B | u0b_replay.json reproduces (timing keys only); u0b_replay.log (UTC stamps) pinned files-only. |
| 66 | tk_F3DEF | jet_check.py: no stored output; two runs byte-identical, stdout sha pinned. |
| 67 | tk_R_CERTLH | w57.py, leaf.py (mpmath): two runs byte-identical, stdout shas pinned; REVIEW.md and rcert.log (Lean axiom print) files-only. |
| 68 | tk_CERTL | gen_qlinkl -> PUQLinkL.lean and tools_gen1/2/3 (from B_data.pkl) -> W57Alg/W57Dpsi/W57Final.lean, all byte-identical to the committed Lean files. B_data.pkl, key_template.lean, tools_pre.py, tools_leaf_pre.py files-only. |
| 69 | tk_HJWN | reports only. hjw_stage.py / tail_cert.py / hjw_export.json (the q*=256 certificate) were already pinned in v40 (stages 40, 44). |

## Not reproduced (files only)
- CERTL/tools_pre.py and tools_leaf_pre.py: scratch derivations (tools_pre.py writes B.pkl to another session's scratchpad); B_data.pkl is pinned as the data, and the three generators that consume it reproduce.
- LU_U0B/out/u0b_replay.log, rcert.log (Lean print), LU_PU logs/snap files, reports.
- Caveat: tools_pre.py's derivation of B_data.pkl is therefore pinned, not rerun.

## numerics_table
`python3 -I s1spec/writeup/lean_plan/tools/numerics_table.py --strict --require-pin --manifest out_v41/FINAL_manifest_v41.json` (from the repo): 1548 cert rows (1440 tags), **1548 OK, 0 FAIL, 0 UNREADABLE, 0 legacy, 0 files not pinned**. (The 152 LU_PU rows flagged in PIN_REPORT_v40 are already pinned in the repo's certificates/MANIFEST_addendum.json; v41 additionally pins their generator, gate and outputs in the step-4 chain.)
