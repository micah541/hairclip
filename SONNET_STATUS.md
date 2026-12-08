# SONNET_STATUS.md — Standalone Sonnet Task Tracker

Updated exclusively by standalone Claude Sonnet sessions working from **[SONNET_TASKS.md](SONNET_TASKS.md)**.

| Task ID | Status | Output File(s) | Notes |
|---|---|---|---|
| **S1** | `[DONE]` | `certificates/sonnet_checks/verify_cells_bnb.py`, `cells_a15_summary.json` | Replay of all 10 march cells + tail anchor reproduces certified U bit-for-bit (margin 0.0, `ALL CELLS OK`, ~10 min). The script cannot write the JSON itself under the sandbox, so run with `--json` and save stdout. |
| **S2** | `[DONE]` | `lean/CWFlow/Hairclip/Sonnet/RampBoxProof.lean` | `SA_rampBoxT_holds : SA_rampBoxT_statement` built; no `sorry`, axiom guard `[propext, Classical.choice, Quot.sound]` matched. Interior `y ∈ (14,28]` via `ChartIdC` levels 0/1; `y = 14` by closure/continuity; strict gaps from `SA_leaf_holds`. No statements or other files changed. |
| **S3** | `[DONE]` | `lean/CWFlow/Hairclip/Sonnet/Gamma0Checks.lean` | Built OK. `IsChain` is proved through a zip-based `decide +kernel` check (plain `decide` on `IsChain` hits deep recursion). Axiom guards in file. |
| **S4** | `[DONE]` | `lean/CWFlow/Hairclip/Sonnet/EndgameNumbers.lean` | Built OK (guard `[propext, Classical.choice, Quot.sound]` matched). |
| **S5** | `[DONE]` | `certificates/sonnet_checks/check_paper_refs.py`, `paper_audit_report.json` | Braces, environments and refs balance; only `lean/CWFlow/HairclipMain.lean` is missing (not yet written). |
| **S6** | `[IN_PROGRESS — HANDOFF]` | Unbuilt light modules: `LemmaU.Closure`, `Cells.TotS`, `Cells.TotSMono` | 6/9 priority modules already have `.olean`. See handoff notes below. |

## S6 Handoff Notes (for next session)

- **Environment:** No `lake` or `lean` processes running. Build single-threaded (`$env:LEAN_NUM_THREADS = '1'`), one module at a time.
- **Already built (6/9 S6 priority modules):**
  - `CWFlow.Hairclip.SAD1.CoreChartProof`
  - `CWFlow.Hairclip.C1.Uniqueness`
  - `CWFlow.Hairclip.Flux2.Consts`
  - `CWFlow.Hairclip.Flux2.U1cKGuarded`
  - `CWFlow.Hairclip.Flux2.Flux2`
  - `CWFlow.Hairclip.ModM.CoreBoxesClosed`
- **Remaining unbuilt light modules (3/9):**
  1. `CWFlow.Hairclip.LemmaU.Closure` (`lean/CWFlow/Hairclip/LemmaU/Closure.lean`, **untouched**) — dry build found 4 local tactic errors only:
     - Line 97: factor order in `hlin.rpow_const (Or.inl ht_pos.ne')` (needs `.congr_deriv (by ring)`).
     - Line 190: `rw [deriv.neg]` didn't match `deriv (fun u ↦ -g u) u` (use `deriv.fun_neg`).
     - Line 204: `rw [hΨ_val]` needs `dsimp [ψ]` first.
     - Line 269: `by norm_num` left `0 ≤ pExp` (use `by norm_num [pExp]`).
  2. `CWFlow.Hairclip.Cells.TotS` (`lean/CWFlow/Hairclip/Cells/TotS.lean`, not yet attempted).
  3. `CWFlow.Hairclip.Cells.TotSMono` (`lean/CWFlow/Hairclip/Cells/TotSMono.lean`, not yet attempted).
- **Rule reminder:** Fix only local tactics inside `:= by ...`; do not alter any `def`, `structure`, or `theorem` signature.
