# HANDOFF_OPUS_FABLE.md — Clean Takeover Guide for Opus / Fable

**Date:** 2026-12-01  
**Active Processes:** **NONE** (all Antigravity subagents and `lake`/`lean` processes have been cleanly terminated; the workspace is 100% quiet and unlocked).

> **CORRECTION (2026-12-01, later session): read [GAPS.md](GAPS.md) first.** The "~90%" figure and
> §4 Step 3 below overstate readiness. `HairclipMain.lean` is **not** a wiring job: the concrete
> bootstrap instance, the Lemma U / Lemma W energy estimates, `FrameLaw`, `TrajObligation` and the
> modulation→endgame glue are not yet proved in Lean (they appear only as hypothesis structures).
> Several names in §4 are also wrong; corrections are in GAPS.md. §2 (build rules) and §3 (inventory)
> remain accurate. Verbatim interfaces: [HAIRCLIP_MAIN_DIGEST.md](HAIRCLIP_MAIN_DIGEST.md).

---

## 1. Executive Summary (Where Things Stand Right Now)

The repository (`C:\agy\hairclip-main`) is ~90% of the way to the finished, refereeable deliverable:
- **Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`** across **all 755 `.lean` files** in `lean/CWFlow/`.
- **All 547 baseline `CWFlow.Hairclip.All6` modules (`3343/3343` jobs) + 13 new Phase 1/2/3 light modules are ALREADY COMPILED** (`.olean` cached on disk, `0 errors`).
- **All 6 remaining Step-3 / C-1 bridge modules are ALREADY WRITTEN (`0 sorry`)** on disk and only need single-threaded `lake.exe build` + minor local tactic fixes if any arise.
- **All external computer-assisted certificates (`certificates/`) are consolidated, bug-fixed, 256-bit `arb` re-verified, and SHA-256-pinned:**
  - `python C:\agy\hairclip-main\s1spec\writeup\lean_plan\tools\numerics_table.py --strict --require-pin` -> **`1079/1079 OK, 0 FAIL, 0 legacy, 0 unpinned`**.
  - `python C:\agy\hairclip-main\certificates\verify_all.py` -> **ALL PASS (`exit 0`)**.
  - `certificates/sonnet_checks/verify_cells_bnb.py` -> independently replayed all 10 march cells + tail anchor of `A15.table` in `arb`, reproducing certified `U` bit-for-bit (`ALL CELLS OK`).
- **Superseded `v3.1`–`v43` drafts (`4,864` files) are archived** under `archive/` (`archive/ARCHIVE_INDEX.md`) with zero broken `@cert` or manifest paths.
- **Paper draft (`paper/hairclip.tex`, 492 lines, ~12–14 pp)** is written with Proof-to-Code Audit Table and balanced braces/environments/refs (`certificates/sonnet_checks/paper_audit_report.json` -> `overall_pass: true`).

**What is left to finish the project:**
1. Compile the **6 authored-but-unbuilt light bridge modules** + **heavy `Curve`/`HairclipGlue` modules** (`$env:LEAN_NUM_THREADS = '1'`, one at a time).
2. Write and compile the top-level ~150–250 line assembly file **`lean/CWFlow/HairclipMain.lean`** (`theorem hairclip_blowup`).
3. Run `python certificates/ast_polarity_audit.py --run-lean` + `python certificates/verify_all.py`, and sync exact theorem/certificate names in `paper/hairclip.tex`, `ROADMAP.md`, and `STATUS.md`.

---

## 2. Critical Build & Soundness Rules (17 GB RAM Windows Host)

1. **NEVER run two `lake.exe` / `lean.exe` processes concurrently, and ALWAYS set `LEAN_NUM_THREADS=1`:**
   ```powershell
   Set-Location C:\agy\hairclip-main\lean
   $env:LEAN_NUM_THREADS = '1'
   C:\Users\micahw\.elan\bin\lake.exe build <Module.Name>
   ```
   - Light `CWFlow.Hairclip.*` modules use ~3 GB RAM (~35–70s per module).
   - Heavy `CWFlow.Curve.*` and `CWFlow.HairclipGlue.*` modules import the manifold/Weinstein `IsFlow` closure and use ~8–11 GB RAM (~2–5 min per module).
2. **Never run `lake update`:** `lean/lake-manifest.json` pins all 11 dependencies (`leanprover/lean4:v4.33.1`, `ShortTime` @ `7b15b01b`).
3. **Never modify SHA-256-pinned files in `s1spec/`:** Add any new verifiers/pins under `certificates/` and `certificates/MANIFEST_addendum.json`.
4. **Strict Lean soundness:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide` (use `decide +kernel`). Every main theorem must end with `#guard_msgs in #print axioms <thm>` = `[propext, Classical.choice, Quot.sound]`.

---

## 3. Exact Inventory of New Modules (`lean/CWFlow/`)

### A. Already Compiled & Kernel-Verified (`olean_fresh = True`, `0 sorry`)

| Module | File (`lean/...`) | Lines | Key Proved Declarations |
|---|---|---:|---|
| `CWFlow.Hairclip.All6` | `CWFlow/Hairclip/All6.lean` | 12 | Baseline aggregator: all **547** pre-existing `Hairclip` modules (`3343/3343` jobs) |
| `CWFlow.Hairclip.H6.EndFace` | `CWFlow/Hairclip/H6/EndFace.lean` | 963 | `endFaces_disjoint_of_common_pt` (closes `>700λ₁` purely in Lean), `h6_strict_drift`, `meet_and_mem_of_handoff_overlap` |
| `CWFlow.Hairclip.C1.Gamma0Data` | `CWFlow/Hairclip/C1/Gamma0Data.lean` | 1,033 | `gamma0Modes` (all 3,761 exact IEEE-754 dyadic modes), `L0_q`, `X0_re_q`, `b2_lo_q`, `b2_hi_q` |
| `CWFlow.Hairclip.C1.Gamma0` | `CWFlow/Hairclip/C1/Gamma0.lean` | 299 | `exists_b2_closure_zero` (IVT), `contDiff_X0Curve`, `norm_deriv_X0Curve`, `X0Curve_symm`, `X0Curve_periodic`, `X0Curve_H6` |
| `CWFlow.Hairclip.C1.GaugePDE` | `CWFlow/Hairclip/C1/GaugePDE.lean` | 254 | `antiZeroMean_eq_integral_of_even_zero_mean` (all continuous periodic `g`), `kinematic_angle_eq_P1RHS` |
| `CWFlow.Hairclip.C1.Uniqueness` | `CWFlow/Hairclip/C1/Uniqueness.lean` | 749 | `p1_uniqueness` (unconditional periodic $L^2$-Grönwall uniqueness), `Tstar_gt_of_bendingEnergy_bdd` |
| `CWFlow.Hairclip.SAD1.CoreChartProof` | `CWFlow/Hairclip/SAD1/CoreChartProof.lean` | 201 | `SA_coreChartT_holds`, `SA_level_holdsT` (levels 0,1,2), `SA_theorem_holdsT` (full `A:thm:A`), `SA_F1_holds` |
| `CWFlow.Hairclip.ModM.E02Block2` | `CWFlow/Hairclip/ModM/E02Block2.lean` | 238 | `E02_hair_block2` + `B1cBox16` / `H8Box` core-only variant (drops unused `(31.25, 34.25]` conjunct) |
| `CWFlow.Hairclip.ModM.CoreBoxesClosed` | `CWFlow/Hairclip/ModM/CoreBoxesClosed.lean` | 248 | `bmodM_closed_zero`, `bmodM_closed_zero_Iend` (slab-closedness of `CoreBoxes` on `BmodM`) |
| `CWFlow.Hairclip.Flux2.Consts` | `CWFlow/Hairclip/Flux2/Consts.lean` | 176 | 22 `@cert`-tagged literals from `flux2_cert.json` & `flux2_data.json` (`1079/1079` `@cert` OK) |
| `CWFlow.Hairclip.Flux2.U1cKGuarded` | `CWFlow/Hairclip/Flux2/U1cKGuarded.lean` | 1,063 | Guarded continuity of `K0OR` & `K2OR` on `[τ₁, τ']` under `|α| ≤ 2.5e-4` + `EIBox` (`kuZero_of`, `kuBox_of`) |
| `CWFlow.Hairclip.Flux2.Flux2` | `CWFlow/Hairclip/Flux2/Flux2.lean` | 302 | Flux v2 window bound delivering `EIS.I3p` and `Cells.TrajHyp.flux_win` (`2C' ≤ 5.304e-26`) |
| `CWFlow.Hairclip.Sonnet.Gamma0Checks` | `CWFlow/Hairclip/Sonnet/Gamma0Checks.lean` | 58 | Kernel-decided (`decide +kernel`) checks on `gamma0Modes` (`length = 3761`, `n ≠ 2`, strictly increasing) |
| `CWFlow.Hairclip.Sonnet.EndgameNumbers` | `CWFlow/Hairclip/Sonnet/EndgameNumbers.lean` | 50 | Concrete headline endgame inequalities (`0.33`, `2.24`, `2.1e-17`, `Cp`) |

### B. Authored on Disk (`0 sorry`), Ready for Sequential Compilation (`olean_fresh = False`)

| Build Order | Module | File (`lean/...`) | Lines | Role & Key Declarations |
|---:|---|---|---:|---|
| **1 (light)** | `CWFlow.Hairclip.Cells.TotS` | `CWFlow/Hairclip/Cells/TotS.lean` | 2,239 | Concrete `totS : Cells.Rhs` matching `rhs_iv.py` (`floors=False`) + full Lean proof of `JointScaling totS` |
| **2 (light)** | `CWFlow.Hairclip.Cells.TotSMono` | `CWFlow/Hairclip/Cells/TotSMono.lean` | 1,015 | Monotonicity in `(al, N, P, R)` + `totSOf_normsOf_le_totS` + `pairings_le_totS` (`E02_hair_block2` + `EI2.ei_hair`) |
| **3 (light)** | `CWFlow.Hairclip.LemmaU.Closure` | `CWFlow/Hairclip/LemmaU/Closure.lean` | 353 | `lemmaU_closure` (`MemB3Ua`, `MemB3Ubc`, `UFine`) + `ufineStrip_of_ufine` (`H6.UFineStrip`) |
| **4 (light)** | `CWFlow.Hairclip.Zone3.Assemble` | `CWFlow/Hairclip/Zone3/Assemble.lean` | 505 | `horizon_of_frameLaw`, `anchor_le_65`, `h6GeomDrift_holds`, `memB4_closure_of_bs`, `buildM1Inputs_of_BS` |
| **5 (light)** | `CWFlow.Hairclip.ModM.ContSetComplete` | `CWFlow/Hairclip/ModM/ContSetComplete.lean` | 910 | `modSystem_eq_wtTau`, `bridgeM_holds`, `subM_holds` (`det mMod ≠ 0`), `contSet_BmodM`, `contSet_BmodM_Iend` |
| **6 (opt. light)** | `CWFlow.Hairclip.Sonnet.RampBoxProof` | `CWFlow/Hairclip/Sonnet/RampBoxProof.lean` | 130 | `SA_rampBoxT_holds : SA_rampBoxT_statement` (Theorem `A:thm:A`(d) true reading) |
| **7 (heavy)** | `CWFlow.Curve.All` & `EndgameAll` | `CWFlow/Curve/{All,EndgameAll}.lean` | — | Heavy circle/Weinstein CDF existence, uniqueness, symmetry, maximal shift, endgame |
| **8 (heavy)** | `CWFlow.HairclipGlue.OfFlow` | `CWFlow/HairclipGlue/OfFlow.lean` | 113 | `maxCDF_of_isMaximalCDF`, `endgame_via_core` |
| **9 (heavy)** | `CWFlow.HairclipGlue.SymInst` | `CWFlow/HairclipGlue/SymInst.lean` | 34 | `symAbout_of_isFlow` (`cdf_symmetric` -> `U1.SymAbout`) |
| **10 (heavy)** | `CWFlow.HairclipGlue.C1Main` | `CWFlow/HairclipGlue/C1Main.lean` | 122 | Lifts `X0Curve` to `F0 : Circle → ℂ`, `exists_maximal_from_gamma0`, `H6_at_time_of_maximal`, `shifted_maximalCDF` |

---

## 4. Step-by-Step Execution Plan for Opus / Fable to Finish

### Step 1 — Compile the 5 Core Unbuilt Light Modules (and Fix Any Local Tactic Mismatches)
Run one by one with `$env:LEAN_NUM_THREADS = '1'`:
1. `lake.exe build CWFlow.Hairclip.Cells.TotS`
2. `lake.exe build CWFlow.Hairclip.Cells.TotSMono`
3. `lake.exe build CWFlow.Hairclip.LemmaU.Closure`
4. `lake.exe build CWFlow.Hairclip.Zone3.Assemble`
5. `lake.exe build CWFlow.Hairclip.ModM.ContSetComplete`
6. *(Optional)* `lake.exe build CWFlow.Hairclip.Sonnet.RampBoxProof`

*(Tip: use Sonnet for routine local tactic/elaboration fixes inside `:= by ...`, keeping all theorem signatures intact.)*

### Step 2 — Compile the Heavy `Curve` & `HairclipGlue` Modules (Serialized, One at a Time)
Run one by one with `$env:LEAN_NUM_THREADS = '1'`:
1. `lake.exe build CWFlow.Curve.All`
2. `lake.exe build CWFlow.Curve.EndgameAll`
3. `lake.exe build CWFlow.HairclipGlue.OfFlow`
4. `lake.exe build CWFlow.HairclipGlue.SymInst`
5. `lake.exe build CWFlow.HairclipGlue.C1Main`

### Step 3 — Write & Compile `lean/CWFlow/HairclipMain.lean` (`hairclip_blowup`)

> **DO NOT FOLLOW THE `Cert3` LIST BELOW AS WRITTEN (2026-12-08 audit, `lean_wp/TAKEOVER/AUDIT/AUDIT.md`).** It names `Flux2.NumFlux2` (confirmed FALSE: oscillating counterexample, see `CHECK_TRAJ_DEFECTS.md`) and the LemmaW step-2 bounds (`LemmaWStep2Hyp`, wrong K₃ literal; `LemmaU/Closure.lean` is do-not-use) as certificates. Assuming either would make `hairclip_blowup` vacuous. Trajectory/solution facts are never certificates; see `GAPS.md`.
Create `C:\agy\hairclip-main\lean\CWFlow\HairclipMain.lean` (note: **Step 2 Evans spectrum is omitted** from the dependency graph!):
1. Group external computer-assisted assumptions cleanly into 4 auditable certificate structures matching `paper/hairclip.tex`:
   - `Cert1_ShrinkerS1 S D`: `Shrinker` existence/profile enclosures (`TipEncl S`, `SigmaTipBox S`, `Num.TipS S`, slow-manifold profile `SlowData6` / `DProfFactsC (-S.sigmaTip)`).
   - `Cert2_LinearCoercivity S D`: Self-adjoint Sturm/Gerschgorin + $\theta$-certificate (`NumSpectral`), Gårding (`NumGard`), and $3\times 3$ Gram / `ModM` linear enclosures (`NumMod`, `NumModE0`, `NumModFF`).
   - `Cert3_PointwiseTables S D B Bf`: Rigorous `arb` tables (`NumEI`, `E02Num`, `NumNl0`, `NumD1`, `NumD1L2`, `RampChartC` / `CoreChartT`, `Flux2` data/pointwise certificate, `LemmaU` / `LemmaW` step-2 bounds, and `CellsCert Cells.totS Cells.A15.table` — note `tableCheck_A15` is already `decide +kernel`-proved in `Cells/TableCheck.lean` and `JointScaling Cells.totS` is proved in `Cells/TotS.lean`!).
   - `Cert4_Step4Handoff`: $\Gamma_0$ closure bracket `closureInt b2_lo_q ≥ 0 ≥ closureInt b2_hi_q` + validated P1/P2 evolution from `X0Curve b2` to $t_1 > 0$ (`λ₁ ≤ 6.75e-5`, `(H1)`–`(H5)`, `(H2f)`, `(GS)` at $t_1$, bounded energy on `[0, t₁]` discharging `T_* > t₁` via `C1Main` + `Tstar_gt_of_bendingEnergy_bdd`, while `(H6)` at $t_1$ is discharged automatically in Lean by `C1Main.H6_at_time_of_maximal`!).
2. Wire:
   - `C1Main.exists_maximal_from_gamma0` + `Tstar_gt_of_bendingEnergy_bdd` + `H6_at_time_of_maximal` + `SymInst.symAbout_of_isFlow` + `OfFlow.maxCDF_of_isMaximalCDF`,
   - `U1P.modulation_bc` + `ModM.ContSetComplete.contSet_BmodM_Iend` (giving the maximal modulation trajectory `P` on `[τ₁, τm)` and `P2cEnd`),
   - `Bootstrap.bootstrap_closure` on `[τ₁, τm)` (using `Cells.firstTouch_of_cells` with `Cells.B1_of_cells_A15`, `TotS.jointScaling_totS`, `TotSMono.pairings_le_totS`, `Flux2`, `CoreChartProof.SA_theorem_holdsT`, `LemmaU.lemmaU_closure`, and `Zone3.memB4_closure_of_bs`),
   - `Zone3.buildM1Inputs_of_BS` + `M1.endgame_of_BS` -> `hairclip_blowup`!
3. Compile `lake.exe build CWFlow.HairclipMain` (`$env:LEAN_NUM_THREADS = '1'`) and verify:
   ```lean
   /-- info: 'CWFlow.hairclip_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
   #guard_msgs in #print axioms hairclip_blowup
   ```

### Step 4 — Final Certificate & AST Polarity Gate + Paper/Docs Sync
1. Run the full Lean `Expr` AST polarity audit (now that no `lake` build is running):
   ```powershell
   python C:\agy\hairclip-main\certificates\ast_polarity_audit.py --run-lean
   ```
   (Optionally add this step to `certificates/verify_all.py` so `verify_all.py` runs it end-to-end.)
2. Run the master certificate verifier:
   ```powershell
   python C:\agy\hairclip-main\certificates\verify_all.py
   ```
3. Check `paper/hairclip.tex` (`python certificates/sonnet_checks/check_paper_refs.py`) to confirm every Lean file/theorem/structure name in the Proof-to-Code Audit Table matches `CWFlow/HairclipMain.lean` verbatim, and update `ROADMAP.md`, `PROGRESS_LOG.md`, `README.md`, and `STATUS.md` to mark the project complete.
