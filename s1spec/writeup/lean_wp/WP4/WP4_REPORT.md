# WP-4 report: Lemma O mean bound, interpolation, Theorem O

24 Nov 2026. Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`. I added 7 new files in `CWFlow/Hairclip/LemmaO/` and edited no existing file. `Defs.lean` (3904efce…) and `OStatement.lean` (60dce330…) have the same hashes as the WP-1 snapshot. Nothing was committed.

## Result
Every file passes the lint (`heavy=[]`, at most 2889 MB). Each compiles through `lq.sh … 4000` with rc=0 and no warnings; the logs are in `logs/compile_*.log` with the source sha256. None of the files contains sorry, axiom, native_decide, implemented_by or maxHeartbeats. `All.lean` imports all 27 LemmaO files. It contains `example`s for the five statements and 17 `#guard_msgs` axiom checks, all giving `[propext, Classical.choice, Quot.sound]`.

| Theorem | Statement |
|---|---|
| `lemmaO_core_holds` | `lemmaO_core_statement` (new, R1 item 2.1): what step 3 consumes, i.e. `|g_x| ≤ C₁√t` and `|g_xx| ≤ C₂√t` on [-1,1], and `∫_{-1}^1 g_xxx² ≤ C₃t`. No `C₀`; the constants do not depend on `t₁`. |
| `lemmaO_holds` | WP-1's `lemmaO_statement` unchanged (all four conclusions, including `C₀√t`) |
| `mean_holds` | WP-1's `mean_statement` (Lemma 4) |
| `lemmaO_cone`, `lemmaO_far` | Hair-clip instances under `OHyp coneP` / `OHyp farP`. Cone constants: 18.70√t, 98.87√t, 3574t. Far constants: 55.83√t, 486.39√t, 134945t. They come from WP-5's `lemmaO_numbers_cone/far` through `lemmaO_core_numeric`. |
| `lemmaO_core_of_lemmaO` | full statement ⟹ core (the core is a sub-conjunction) |
| `Params.CsBound.mono` | `CsBound` is upward closed |

| File | Lines | Content |
|---|---|---|
| `OCoreStatement.lean` | 48 | `lemmaO_core_statement`, plus the R1 item 2.3 docstring (closed sub-intervals; `t₁` is a duration in cylinder units; `C₁`–`C₃` are independent of `t₁`) |
| `Interp.lean` | 243 | `interp_core` at a fixed time: (Y₂) from WP-1's general (Y); `‖g₃‖` on [-r_E, r_E] bounded by √(C_s t) through `ζ_E = 1`; (S) and (S′) give both alternatives of the min in `C₁` and in `C₂` |
| `OCore.lean` | 44 | `lemmaO_core_of_E1_E3` (slices are smooth, then a `C1On` chain) |
| `OCoreHolds.lean` | 64 | `lemmaO_core_holds` from `E1_holds` and `E3_holds`; numeric and hair-clip corollaries |
| `Mean.lean` | 278 | `linEnergy_*` (linear analogue of WP-2's cutoffEnergy), `l2_Gop_le` (‖G‖ ≤ Γ), `mean_holds` |
| `OFull.lean` | 158 | `C0_bound` (oscillation bound √(2+w)·√E₁, average against ζ_p with ∫ζ_p ≥ 2, then Lemma 4, then t ≤ √t₁√t); `lemmaO_holds` |
| `All.lean` | 103 | imports and guards |

## Notes
- WP-1's list of what WP-4 owed: (Y) was combined into (Y₂) (`y2_bound`). `‖g₃‖ ≤ κ` was already proved in WP-2/3. Monotonicity in `Cs` is handled by `CsBound.mono`, and `lemmaO_core_numeric` replaces the constants by upper bounds. **Not done:** monotonicity in `κ`, which would give v1 (X = 2, κ = K₃+2M) as a corollary. Step 3 does not need it.
- The source has no errata. The proof follows `lemmaO.tex` l.141–161 and v2 l.21–43 term by term; the Lean constants are WP-1's `def`s exactly.
- Possible duplicate names: E1 and E3 both declare `contDiff_coefA`, `C1On.sub` and others. A probe that imports both and checks `⟨E1_holds, E3_holds⟩` compiles fine; the probe file was deleted afterwards. `All.lean` imports both.
- Calibration: 938 lines against an estimate of 400–800. It took about 2.5 agent-hours of wall time, much of it spent waiting for the compile lock or memory. The first `Interp` attempt timed out at 200k heartbeats because it was one monolithic proof; I split it into helper lemmas rather than raising the heartbeat limit.
- Not yet done: a review by someone who did not write the code (the PLAN AT step).

Records: `WP4_LOG.md`, `logs/`, `snapshot/` (with `SHA256SUMS`, matching the compile-log hashes), `compile.sh`. `logs/Interp_v1_failed.lean.txt` keeps the version that timed out.
