# W3A report: TipRay box links, F-1 corollary, bsCanon chart wrappers, C-1, C-2

2026-12-09. Spec: `R_W2A/REVIEW_W2A.md` §4.1–4.3, C-1, C-2. Repo `/mnt/c/Users/micahw/hairclip` (HEAD 2e66bc2), new
untracked files only, none committed. Compiled per file via `hc_tools/lq_hc.sh` (1 thread, autoImplicit=false):
all rc=0, no warnings, all `#guard_msgs` axiom checks = [propext, Classical.choice, Quot.sound].
Logs `compile_*.log`, hashes `SOURCES_SHA256.txt`.

## Files (lean/CWFlow/Hairclip/TipRay/)
| file | lines | sha256 | content |
|---|---|---|---|
| CanonBox.lean | 154 | f071cea0… | G1 `rampBox_wj`, G2 `coreBox_wj`, G3 `shellBox_of_be`, F-1 `wR_le_SA`, `rampSups_of_Lam` (+ `rampX_mem`, `iteratedDeriv2_congr_XS`) |
| CanonBS.lean | 304 | 98ebafc6… | one-time: `rampChartC_of_Lam`, `coreChartT_of_members`, `ShellData` (incl. C-1), `shellData_of_P0`; window: `rampChartC_window`, `coreChartT_window`, `shellChart_window`; `bsCanon`: `rampChartC_bsCanon`, `coreChartT_bsCanon`, `shellChart_bsCanon`, `t_mem_bsCanon` |
| ShellCont.lean | 306 | c5978b2e… | C-2, namespace `TipRay.J2`: joint (τ,σ) continuity on `[τ₁,τ′]×ℝ` |

## Statements vs. the review design
- G1, G2, G3, `wR_le_SA` as in §4.1/4.2. G2 split on `x ≤ 34.25` as prescribed; members read through
  `Traj.deriv_eq_wD1_rep`/`iteratedDeriv2_eq_wD2_rep`; `y = x − yShift ≥ 31` for `x > 34.25`. G2 drops the unused `hub`.
- `rampSups_of_Lam`: as §4.2 minus the unused `hub` (only `heq`, `EIReg`, `Λ` used); range check
  `14 − 2⁻¹⁹ + tipLo ≥ 16.249` uses `TipEncl`.
- Wrappers: three layers (one time / window with U-1 chart hypotheses / `bsCanon`). Fewer premises than §4.3 throughout:
  no `SigmaTipBox` (from `TipEncl`, review C-3), no `hGS` (from `MemReg`), no `hub` (slice smoothness from `U1ConclX`),
  shell wrapper has no `|α| ≤ 2.5e-4` premise (it is `FluxPtHyp0.box.Ba`). `|w| ≤ ½` on [57,60] is `FluxPtHyp0.box.Bd.2`.
  `rampChartC_bsCanon`/`coreChartT_bsCanon` take the U-1 chart internally from `Traj.pathChart_bsCanon` (needs `τ₁ < σ`).
  `shellChart_bsCanon` takes `(hU, hu, hαe)` (the outputs of `pathChart_bsCanon`) as hypotheses because its conclusion names
  `uC` — consumers should pass the same window chart they use for `FluxPtHyp0` (DESIGN1 D2).
- `ShellData` = review §4.3 verbatim (HasDerivAt Y, 0 < dY, identity k ≤ 4, `ShellBounds`); C-1 from `chartIdC_of_charts`.
- C-2: `continuousOn_iteratedDeriv_slice` (all k), `continuousOn_wjJ` (i ≤ 4), `continuousOn_cvJ_atom` (every atom),
  `continuousOn_Ek_setB_cvJ`, `continuousOn_coef_cvJ` (EA, EB2, EB3, EB4, EQ, Ak + U-term, Bk2, Bk3, Bk4; k ≤ 4, on any
  `s ⊆ Ω` with `Y′ ≠ 0`), `continuousOn_chartW_YdY`; `_U1X` forms; `alpha_continuousOn_of_sol` (α continuity from the
  windowed solution clause). Hypothesis: `ContinuousOn α (Icc τ₁ τ′)`. `cvJ q = cv … (α q.1) (uC(q.1,·)) q.2`.

## Not done (by instruction / out of scope)
- `fluxMData_of_shell`, `ShellProfNum`, `MDataArith` (parallel W3P gate).
- Aggregator / `lake build` / commit; review N-1..N-4 records items.
- No independent review of these statements yet.

## Findings
- Nothing false found. No statement weakened. No new fixed-number fact (only `norm_num` comparisons of existing literals:
  wR0 ≤ ½, wR1 ≤ 0.02, wR2 ≤ 0.6/31, wR1 ≤ sI1, wR2 ≤ M1ver/28).
