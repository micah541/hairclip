# SONNET_TASKS.md — Zero-Interference Standalone Task Queue for Claude Sonnet

**Purpose:** You (Claude Sonnet) have been pointed at this file so you can make direct, high-value progress on `C:\agy\hairclip-main` **without ever colliding with another agent team** that may be running concurrently or paused mid-process on an API rate limit.

Always read **`SONNET_STATUS.md`** first to see which tasks below are still `[OPEN]`, claim the task you start as `[IN_PROGRESS]`, and mark it `[DONE]` in `SONNET_STATUS.md` when finished.

---

## Mandatory Non-Interference & Safety Rules

1. **Strict File Isolation (Tasks S1–S5):**
   - For **Tasks S1–S5**, ONLY create or edit files inside:
     - `C:\agy\hairclip-main\lean\CWFlow\Hairclip\Sonnet\`
     - `C:\agy\hairclip-main\certificates\sonnet_checks\`
     - `C:\agy\hairclip-main\SONNET_STATUS.md`
   - **NEVER edit** `ROADMAP.md`, `PROGRESS_LOG.md`, `paper/hairclip.tex`, `s1spec/**`, `certificates/verify_all.py`, or any Lean file outside `CWFlow/Hairclip/Sonnet/` during Tasks S1–S5. Those paths are reserved so concurrent processes never experience merge/write conflicts.
2. **Single-Threaded Lean Lock Check (17 GB RAM Windows Host):**
   - **Before** running ANY `lake.exe` or `lean.exe` command, ALWAYS run:
     ```powershell
     Get-Process lake, lean -ErrorAction SilentlyContinue
     ```
   - **If `lake` or `lean` is currently running:** Do **NOT** start another `lake.exe` or `lean.exe` process! Work on **Task S1** or **Task S5** (pure Python, zero `lake` usage), or draft Lean code for **Tasks S2–S4** without compiling until `Get-Process lake, lean` returns empty.
   - **When `Get-Process lake, lean` is empty:** Always compile single-threaded:
     ```powershell
     Set-Location C:\agy\hairclip-main\lean
     $env:LEAN_NUM_THREADS = '1'
     C:\Users\micahw\.elan\bin\lake.exe build <Module.Name>
     ```
   - **Never** run `lake update`.
3. **Soundness Rules for All Lean Files:**
   - **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`** (use `decide +kernel` for decidable rational/list checks).
   - End every Lean file with `#guard_msgs in #print axioms <thm>` verifying `[propext, Classical.choice, Quot.sound]`.

---

## Tasks Safe Anytime (Zero File Overlap With Main Pipeline)

### Task S1 — Independent `arb` Replay & Leaf Exporter for Step-3 Cell Table (`[NO LAKE NEEDED]`)
- **Output files:**
  - `C:\agy\hairclip-main\certificates\sonnet_checks\verify_cells_bnb.py`
  - `C:\agy\hairclip-main\certificates\sonnet_checks\cells_a15_summary.json`
- **What to do:**
  1. Read `C:\agy\hairclip-main\s1spec\step3nl_v4c\runs\P\rate_table_fin13v4c_a0.00015.json` and inspect `s1spec/step3nl_v4c/verifier/{bb.py, closure.py, rhs_iv.py, constants.py}` (read-only — **never modify `s1spec/`**).
  2. Write a standalone script `certificates/sonnet_checks/verify_cells_bnb.py` that loads the exact environment dictionary `tab["args"]["env"]` (`NEW=1, THETA=0.05, ADD=abcd, FIX=1, S0V=0.0153, S1V=0.6, DELTA=0.2, MOD=ibp, MODA=25, ETA=0.01, FLUX0=1.64e-20, FLUX2=8.0e-20, V4B=1, V4C=1`) BEFORE importing `verifier`, and replays `bb.bound_cell` across all **10 march steps** (`floors=True`) and the **tail anchor** (`floors=False`).
  3. Record for each cell: `(step_idx, aup, lo, hi, certified_U, recomputed_ub, margin, leaf_count)` into `certificates/sonnet_checks/cells_a15_summary.json` and assert `recomputed_ub <= certified_U` for all 11 cells (`exit 0`).

### Task S2 — Prove `SA_rampBoxT_statement` in Lean (`CWFlow.Hairclip.Sonnet.RampBoxProof`)
- **Output file:** `C:\agy\hairclip-main\lean\CWFlow\Hairclip\Sonnet\RampBoxProof.lean`
- **Target signature:** Prove `SA_rampBoxT_holds : CWFlow.Hairclip.Step3.SA.D1.SA_rampBoxT_statement` (`CWFlow/Hairclip/SAD1/TheoremT.lean:73`).
- **Proof recipe:**
  1. Read `CWFlow/Hairclip/SAD1/TheoremT.lean` (lines 70–82), `CWFlow/Hairclip/SAD1/ChartTrue.lean` (`RampChartC`, `DProfFactsC`), `CWFlow/Hairclip/SAD1/CoreChartProof.lean` (for how `ChartIdC` + `sDer_one` unpacks `z^A_0` and `z^A_1`), and `CWFlow/Hairclip/SAProof/Leaf.lean` (`SA_leaf_holds`, conjuncts 9–12 for the strict ramp box numerical margins `< 1/20`, `< 1/50`, `< 52/100`).
  2. Given `y ∈ Icc 14 28`, obtain `σ ∈ Icc (14 - ws19) (28 + ws19)` with `W.Y σ = y` from `RampChartC (-S.sigmaTip)`.
  3. Use `ChartIdC (-S.sigmaTip)` at levels `0` and `1` (`14 < y = W.Y σ`? Handle `y = 14` by continuity on `Icc 14 28` from `Ioc 14 28` via `ContDiffOn ℝ 2 (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700))` — wait: check `BoxAtStrict` needs strict `<` on `[14, 28]`! Check whether `ChartIdC` requires `14 < W.Y σ`: at `y = 14`, obtain the non-strict bound `≤ sI1 + dRamp 0 + chiRamp 0` on `(14, 28]` first, pass to `y = 14` by continuity of `B.vA τ` and `sDer 1 (B.vA τ) ∘ log` on `[14, 28]`, and THEN use the strict numerical gap `sI1 + dRamp 0 + chiRamp 0 < 1/50` from `SA_leaf_holds`! That avoids needing `ChartIdC` at `W.Y σ = 14`!).
  4. Check `Get-Process lake, lean` is empty, then compile `CWFlow.Hairclip.Sonnet.RampBoxProof` with `$env:LEAN_NUM_THREADS = '1'`.

### Task S3 — Kernel-Checked Properties of Explicit $\Gamma_0$ (`CWFlow.Hairclip.Sonnet.Gamma0Checks`)
- **Output file:** `C:\agy\hairclip-main\lean\CWFlow\Hairclip\Sonnet\Gamma0Checks.lean`
- **What to do:**
  1. Import `CWFlow.Hairclip.C1.Gamma0Data` (already compiled: `.olean` exists!).
  2. Prove via `decide +kernel` (and `norm_num` where appropriate, **never** `native_decide`):
     - `gamma0Modes_length : gamma0Modes.length = 3761`
     - `gamma0Modes_no_mode2 : gamma0Modes.all (fun t => t.1 != 2) = true`
     - `gamma0Modes_pos_bounded : gamma0Modes.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 3762)) = true`
     - `gamma0Modes_pairwise_strict : List.Chain' (fun a b => a.1 < b.1) gamma0Modes` (decidable!)
     - `L0_q_bounds : (10365 : ℚ) / 100 < L0_q ∧ L0_q < (10366 : ℚ) / 100`
     - `b2_bracket_ordered : b2_lo_q < b2_hi_q ∧ b2_hi_q - b2_lo_q < (1 : ℚ) / 10 ^ 21`
  3. Check `Get-Process lake, lean` is empty, then compile `CWFlow.Hairclip.Sonnet.Gamma0Checks` with `$env:LEAN_NUM_THREADS = '1'`.

### Task S4 — Concrete Headline Endgame Inequalities (`CWFlow.Hairclip.Sonnet.EndgameNumbers`)
- **Output file:** `C:\agy\hairclip-main\lean\CWFlow\Hairclip\Sonnet\EndgameNumbers.lean`
- **What to do:**
  1. Import `CWFlow.Hairclip.M1Assemble`.
  2. Prove concrete human-readable bounds on `M1.hairclipConsts Cray Kfar` (`abar = 1e-6`, `Cp = 1e-6 / (1/4 - 1e-6)`, `Θ = 6.782`, `ℓ = 20.53`, `ρtip = 13.2`):
     - `Cp_le : (M1.hairclipConsts Cray Kfar).Cp ≤ 4.000017e-6`
     - `tip_radius_le : 13.2 + (M1.hairclipConsts Cray Kfar).Cp ≤ 13.200005`
     - `blowup_window_le : ∀ {lam1 : ℝ}, 0 ≤ lam1 → lam1 ≤ 6.75e-5 → lam1 ^ 4 / (1 - 4 * (1e-6 : ℝ)) ≤ 2.1e-17`
     - `tip_energy_coeff_ge : (6.782 : ℝ) ^ 2 / 20.53 ≥ 2.24`
     - `curv_rate_coeff_ge : (6.782 : ℝ) / (20.53 * (1 + 4 * (1e-6 : ℝ)) ^ (1 / 4 : ℝ)) ≥ 0.33`
  3. Check `Get-Process lake, lean` is empty, then compile `CWFlow.Hairclip.Sonnet.EndgameNumbers` with `$env:LEAN_NUM_THREADS = '1'`.

### Task S5 — Non-Destructive LaTeX & Proof-to-Code Reference Checker (`[NO LAKE NEEDED]`)
- **Output files:**
  - `C:\agy\hairclip-main\certificates\sonnet_checks\check_paper_refs.py`
  - `C:\agy\hairclip-main\certificates\sonnet_checks\paper_audit_report.json`
- **What to do:**
  1. Read `C:\agy\hairclip-main\paper\hairclip.tex` (**read-only** — do not edit `paper/hairclip.tex`).
  2. Write `certificates/sonnet_checks/check_paper_refs.py` to check:
     - All `\begin{...}` / `\end{...}` environments and `{` / `}` braces balance cleanly.
     - Every `\ref{...}` / `\eqref{...}` matches a `\label{...}` and vice versa.
     - Every `CWFlow/...` Lean file path or `certificates/...` path cited in `paper/hairclip.tex` exists on disk (reporting which ones already exist vs. are still pending creation).
     - No references to dropped Step 2 (Evans function) as a required proof dependency.
  3. Run `python C:\agy\hairclip-main\certificates\sonnet_checks\check_paper_refs.py` and write structured findings to `certificates/sonnet_checks/paper_audit_report.json`.

---

## Task S6 — Rate-Limit Fallback Compilation Mode (`[ONLY WHEN MAIN TEAM IS PAUSED]`)

**Run Task S6 ONLY IF ALL THREE conditions hold:**
1. The user tells you Antigravity hit a rate limit (or no `.lean` file under `lean/CWFlow/` has been modified in the last **10 minutes**),
2. `Get-Process lake, lean -ErrorAction SilentlyContinue` returns **empty**, AND
3. Tasks S1–S5 are already `[DONE]` (or the user specifically asks you to compile pending Lean modules).

**Protocol for Task S6:**
1. Find light `.lean` modules under `lean/CWFlow/Hairclip/` that exist on disk (`LastWriteTime` > 10 minutes ago) whose `.olean` under `lean/.lake/build/lib/lean/CWFlow/Hairclip/` does **not** yet exist:
   - Priority order (light modules, ~20–45s each with `$env:LEAN_NUM_THREADS = '1'`):
     1. `CWFlow.Hairclip.SAD1.CoreChartProof`
     2. `CWFlow.Hairclip.C1.Uniqueness`
     3. `CWFlow.Hairclip.Flux2.Consts`
     4. `CWFlow.Hairclip.Flux2.U1cKGuarded`
     5. `CWFlow.Hairclip.Flux2.Flux2`
     6. `CWFlow.Hairclip.LemmaU.Closure`
     7. `CWFlow.Hairclip.ModM.CoreBoxesClosed`
     8. `CWFlow.Hairclip.Cells.TotS`
     9. `CWFlow.Hairclip.Cells.TotSMono`
2. Compile **one module at a time** (`$env:LEAN_NUM_THREADS = '1'`).
3. If a module fails to compile due to minor tactic / lemma-name issues, fix **only local proof tactics inside `:= by ...`** without changing any `def`, `structure`, or `theorem` type signature! Re-compile until exit `0`, verify `#print axioms`, and log the built `.olean` in `SONNET_STATUS.md`.
