#!/usr/bin/env python3
"""G-PU generator for `LemmaU/PUArith.lean` (LU_PLAN G-PU row).  PREPARED, NOT EMITTED: Lean emission waits until PU-S fixes
`PUForm.lean` (`CellData`, `centreB j : CellData → ℝ`, late launch, Φ_j).  Until then this script only runs in --plan mode.

Input: the data model written by gpu_gate.py (`out/gpu_gate_run1_cells.json`, the cellLit route: cell data rounded UP to 15
significant digits, square-root witnesses at 18 digits, all exact decimals; the gate checked that this route closes every node).

Planned Lean content (one theorem per item, each `norm_num`-checkable on decimal literals; no native_decide, no maxHeartbeats):
  * `cellLit c : CellData` for the 19 cells (late + 18 present): Sigma_in, Sigma_E, Sigma_X, Sigma_rs2, S_X, Phi_0..2, launch_0..2
    as decimal literals (the values in the data model);
  * global witness lemmas: `Real.sqrt (Eh_j * dU_j) ≤ r` (via `Real.sqrt_le_sqrt`/`Real.sqrt_le_left` with `r^2 ≥ x` by norm_num),
    `r ≤ Real.sqrt 0.6931471803` (from below; with Real.log_two_gt_d9 gives 1/sqrt(log 2) ≤ 1/r), `sqrt 2 ≤ r`, late-launch sqrt;
  * per cell: witnesses x2b, X3, P2, q34a, q34b (the 4th root as sqrt∘sqrt), JFJG, T1, sX3, tot0..2, and the X2 `min` branch;
  * `centreB_le_<c>_<j> : centreB j (cellLit c) ≤ Bh_j` (57 lemmas) and `centreB_le_fine_<c>_<j> : … ≤ BhFine_j` (6 lemmas);
  * fixed-number side conditions: (R<2) surp_0, surp_1 > 0; (R2); theta(28) ≤ 3/5; b-absorber ≥ 71; budgets (levels 0, 1, 2) and the
    level-2 reserve ≥ 1/25; Φ_j per y_c (formula of replay_v2.py:98).
`centreB_mono` (true data ≤ cellLit data ⇒ centreB ≤) is a hand-written lemma in PUArith (or PUForm): centreB is built from
+, ×, sqrt, min and the divisions by surp_k, bden whose data enter only through GH_kk, D28p, Gam1 (denominators decrease when the data
increase, so B increases), see GPU_REPORT.md §4.

Usage now:   python3 gen_puarith.py --cells ../out/gpu_gate_run1_cells.json --plan
Later:       python3 gen_puarith.py --cells ... --puform <path to PUForm.lean> --emit ../out/PUArith.lean   (NOT before PU-S is fixed
             and the main session says so; the NAMES table below must then be filled from PUForm)."""
import json, argparse, os, sys, hashlib

# to be filled from PUForm.lean once fixed (field / def names of the Lean statement layer)
NAMES = dict(namespace=None, CellData=None, centreB=None, fields=None, Bh='hairK.Bh', BhFine='LemmaU.BhFine')

ap = argparse.ArgumentParser()
ap.add_argument('--cells', required=True); ap.add_argument('--plan', action='store_true')
ap.add_argument('--puform'); ap.add_argument('--emit')
A = ap.parse_args()
D = json.load(open(A.cells))
cells = D['cells']; glob = D['globals']
nwit_g = len(glob['witnesses']); nwit_c = sum(len(c['witnesses']) for c in cells.values())
nlem_K2 = 3 * len(cells); nlem_uf = 3 * sum(1 for c in cells.values() if c['room_ufine'])
minK2 = min((r, n, j) for n, c in cells.items() for j, r in enumerate(c['room_K2']))
minUF = min((r, n, j) for n, c in cells.items() for j, r in enumerate(c['room_ufine']))
digits = max(len(w['r'].replace('/', '').lstrip('0')) for c in cells.values() for w in c['witnesses'].values())
plan = dict(cells=len(cells), global_witnesses=nwit_g, cell_witnesses=nwit_c, K2_lemmas=nlem_K2, ufine_lemmas=nlem_uf,
            side_lemmas=['R<2 s0', 'R<2 s1', 'R2', 'theta28', 'b-absorber', 'budget0', 'budget1', 'budget2', 'reserve2', 'Phi x 18 y_c'],
            min_room_K2=minK2, min_room_ufine=minUF, X2branches=sorted(set(c['X2branch'] for c in cells.values())),
            est_lines='%d-%d' % (40 * len(cells) + 8 * nwit_c, 60 * len(cells) + 12 * nwit_c))
if A.plan or not A.emit:
    print(json.dumps(plan, indent=1)); sys.exit(0)
if not (A.puform and os.path.exists(A.puform)) or any(v is None for v in NAMES.values()):
    sys.exit('gen_puarith: emission is held until PUForm.lean is fixed and NAMES is filled from it (LU_PLAN G-PU; main session go)')
raise SystemExit('emission template not written yet: fill after PU-S (record the PUForm sha256 here)')
