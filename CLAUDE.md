# CLAUDE.md — Operational Guide & Handoff Context

**START HERE:** Read **[HANDOFF_OPUS_FABLE.md](HANDOFF_OPUS_FABLE.md)** first! It gives the clean, self-contained 2026-12-01 takeover snapshot (exact `.olean` build status of every module, 4-step linear completion recipe to `CWFlow/HairclipMain.lean`, and verification gates). See also **[ROADMAP.md](ROADMAP.md)** and **[PROGRESS_LOG.md](PROGRESS_LOG.md)** for full chronological history, and **[SONNET_TASKS.md](SONNET_TASKS.md)** / **[SONNET_STATUS.md](SONNET_STATUS.md)** for isolated helper tasks.

**THEN READ [GAPS.md](GAPS.md):** it corrects the handoff — `HairclipMain.lean` is blocked on real unproved Step-3 pieces (G1–G6), listed there with a recommended order. Rule: hypotheses about the solution/trajectory are never "certificates"; only fixed numeric/table facts go in `Cert1`–`Cert4`.

## 1. Local Environment (Windows Host)
- **Repository root:** `C:\agy\hairclip-main`
- **Lean 4 project:** `C:\agy\hairclip-main\lean` (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` rev `0df444a3`)
- **Lake binary:** `C:\Users\micahw\.elan\bin\lake.exe`
- **Python packages installed:** `sympy 1.14.0`, `python-flint 0.9.0` (`arb` / `acb` arbitrary-precision ball arithmetic), `numpy`

## 2. Critical Build & Memory Rules (17 GB RAM Host)
1. **Single-threaded Lean builds ONLY:** Always set `$env:LEAN_NUM_THREADS = '1'` before invoking `lake.exe`, and **never** run two `lake build` processes concurrently.
   - Light `CWFlow.Hairclip.*` modules use ~3 GB RAM (~20–30s incremental build once `All6` is cached).
   - Heavy `CWFlow.Curve.*` and `CWFlow.HairclipGlue.*` modules import the full manifold/Weinstein `IsFlow` closure and use ~8–11 GB RAM.
   - Standard build command from PowerShell:
     ```powershell
     Set-Location C:\agy\hairclip-main\lean
     $env:LEAN_NUM_THREADS = '1'
     C:\Users\micahw\.elan\bin\lake.exe build <Module.Name>
     ```
2. **Never run `lake update`:** All 11 git package revisions are pinned in `lean/lake-manifest.json` (`ShortTime` points to `https://github.com/micah541/parabolic-short-time-lean` at rev `7b15b01b2d957ffa977396b3d555ad37b27cb515`).

## 3. Strict Soundness & Provenance Rules
1. **Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`:**
   - Every main theorem must carry `#guard_msgs in #print axioms <thm>` equal to `[propext, Classical.choice, Quot.sound]`.
   - For finite rational/boolean kernel checks in Lean, use `by decide +kernel` (never `native_decide`).
2. **Preserve historical SHA-256 pins in `s1spec/`:**
   - Existing JSON certificates in `s1spec/` record input script SHA-256 hashes (checked by `s1spec/writeup/lean_plan/tools/numerics_table.py`). Do **not** mutate pinned source files under `s1spec/` in place if their SHA-256 is referenced by a manifest or `constants_v4.json`.
   - Put consolidated, bug-fixed, self-contained certificate verifiers under `certificates/{cert1_s1, cert2_coercivity, cert3_tables, cert4_step4}/` with `certificates/MANIFEST.sha256` and `certificates/verify_all.py`.
3. **Numerics `@cert` audit gate:**
   - Run after any numeric literal or manifest change:
     ```powershell
     python C:\agy\hairclip-main\s1spec\writeup\lean_plan\tools\numerics_table.py --strict
     ```
   - Must report `0 FAIL, 0 UNREADABLE, 0 legacy` (and `0 UNPINNED` once `certificates/MANIFEST.sha256` is wired in with `--require-pin`).

## 4. Division of Labor (Three-Tier Model Discipline)
- **`[OPUS / PRO]` — High-level reasoning & cross-module interfaces:**
  - Cross-package theorem signatures, PDE/geometric definitions, and soundness-critical reductions (`HairclipMain.lean`, `C1Main.lean`, `ModM` `cMod_chain_eq_wtTau` reduction for `bridgeM`/`subM`, `Step3Close.lean`, and `paper/hairclip.tex`).
- **`[SONNET]` — Basic & self-contained Lean 4 proofs (fixed signatures):**
  - Routine Lean 4 tactic repair when compiling newly written light modules (`EndFace.lean`, `Gamma0.lean`, `GaugePDE.lean`, `Uniqueness.lean`, `CoreChartProof.lean`).
  - Homogeneous degree-$\ge 2$ scaling lemmas (`JointScaling totS` in `CWFlow/Hairclip/Cells/TotS.lean`).
  - Rational-denominator continuity on compact rectangles (guarded `U1cK` continuity in `CWFlow/Hairclip/Flux2/U1cKGuarded.lean` using `EIS.kuZero_of` and `EIS.kuBox_of`).
  - Pointwise box slab-closedness (`CoreBoxes` closedness on slabs in `CWFlow/Hairclip/ModM/CoreBoxesClosed.lean`, following `U1P/BmodC.lean`).
  - Monotonicity of `E02S`/`EIS` polynomials in `(W₁, W₃, V₁, V₃)` and `(P, R)` (`CWFlow/Hairclip/Cells/TotSMono.lean`).
- **`[FLASH / HAIKU]` — Mechanical codegen, scripts, manifests, & archiving:**
  - Data generation (`Gamma0Data.lean`), standalone Python `arb` verifiers (`certificates/`), SHA-256 manifest generation (`MANIFEST_addendum.json`), and archiving superseded `v3.1`–`v43` drafts.
- **Zero-Interference Standalone Sonnet Queue:** If running a standalone Claude Sonnet session alongside (or during a rate-limit pause of) Antigravity, point Sonnet directly at **[SONNET_TASKS.md](SONNET_TASKS.md)** and **[SONNET_STATUS.md](SONNET_STATUS.md)**. Those tasks write exclusively to `lean/CWFlow/Hairclip/Sonnet/` and `certificates/sonnet_checks/` so they never conflict with active main-pipeline files.
- **Always update `PROGRESS_LOG.md` and `ROADMAP.md`** after completing any milestone or changing any interface.
