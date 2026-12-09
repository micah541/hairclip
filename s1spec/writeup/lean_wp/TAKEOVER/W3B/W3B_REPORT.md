# W3B report: ShellProfNum, MDataArith, fluxMData_of_shell, FluxCanon, EndgameCanon4 (Dec 9, 2026)

Repo `/mnt/c/Users/micahw/hairclip` (HEAD 2e66bc2 + the untracked W2A/W3A TipRay files). **New files only**, none
committed, no aggregator edited. Compiled per file with `hc_tools/lq_hc.sh` (1 thread, `autoImplicit=false`), final
sequential pass in dependency order: all rc=0 (`logs/final_*.log`). 13 `#guard_msgs` axiom checks, all
`[propext, Classical.choice, Quot.sound]`. No sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats.
`numerics_table.py --strict` on `FluxM/`: 3 OK, 0 FAIL, 0 unreadable, all pinned (`logs/numerics_table_FluxM.log`).
Hashes: `SOURCES_SHA256.txt`.

**Nothing false was found and no existing statement had to change.**

## Files (`lean/CWFlow/Hairclip/`)

| file | lines | content |
|---|---|---|
| `FluxM/Num.lean` | 236 | (1) `ShellProfNum` (W3P §2 text verbatim; `dShI`, `PShI`, `P2sqSh` with the W3P cert tags), `MDataWit`, `MDataWit.ok`, `MDataArith` (7 nodes, W3P §3 exact form: `M0, M1, M2, m3c, m3s, m4c, m4s`, window lists `L3w/L3a/L3b`, `L4w/L4a/L4b`, θ of `flux2_data.json`), `hairWit` (the 12-digit `pf1_exact.json` witnesses), `hairWit_ok`, **`mDataArith_hair : MDataArith hairK flux2Consts_hairR hairWit` (norm_num)** |
| `FluxM/Norm.lean` | 297 | shell norm `Nn c f = ‖f‖_{L²([57,60]; dx/(x+c))}`; Minkowski for finite sums (`Nn_le_sum`), domination on `(57,60)`, `‖1‖ ≤ rS`, `M_l² ≤ K‖H‖²`, `‖g⁽ˡ⁾‖ ≤ isq M_l`; jets of `C^∞`-on-open functions; `Dat_add`; inverse Stirling `σˡg⁽ˡ⁾ = Σ s(l,j)Dʲg`; `win_cs` (fixed-θ Cauchy–Schwarz integrated over a window) |
| `FluxM/OneTime.lean` | 522 | `OneHyp` (abstract one-time data: chart identity in jet form with the `ChartNum.shell` majorant `chiB`, the norms) → `lvl0..lvl2` (`M₀,M₁,M₂` nodes, absorption `d₂₂`), `lvl3` (`M₃ ≤ s₃R₃`, absorption `d₃₃`), `lvl4` (`M₄ ≤ s₄R₄`, absorption `d₄₄`, level-3 bound and `s₂` inside) |
| `FluxM/Bridge.lean` | 574 | `oneHyp_of_shell`: `OneHyp` at one time from `ShellData` (W3A): `sDer_split` (`Dᵏ(g+d) = Dat(g-jets) + Dᵏd`, `sDer_of_jets`), `chi_le` (`ShellBounds` + `EB*_eq_zero`), `cov_le` (change of variables `y = Y(σ)`, factor `1+ρ`, `|Y−σ| ≤ e` on the closed shell by continuity), then `core_energy_leR` (`k ≤ 2`) and the (BΦ) integrand `XA` (`k = 3, 4`); `ShellProfNum` for `d`, `P` |
| `FluxM/Producer.lean` | 269 | (2) **`fluxMData_of_shell`**, order m₃ → s₂ (`win_s2'`, Agmon) → m₄; `win_X` ((BΦ) window from `MemF1`) |
| `FluxM/Canon.lean` | 155 | (3) **`fluxObligation_bsCanon : Traj.FluxObligation … (bsCanon …) (bsConsts A15 τ₁ hairK) (toWithTop τm) hairFlux`**; `ptHyp0_window` (FluxPtHyp0 from `stateBoxes_of_mem`, `Be0`, (F2), `U1ConclX`); `MDataWit.ok_congr`, `MDataArith.congr`, `hairWit_ok_bs`, `mDataArith_hair_bs` |
| `Glue/EndgameCanon4.lean` | 78 | (4) **`endgame_handOff'''`** = `endgame_handOff''` with the `FluxObligation` antecedent removed |

## Statements vs. the designs (REVIEW_W2A §4.4, W3P §3, DESIGN1 F7)

- `ShellProfNum`: W3P §2 text verbatim (`D : U1.SlowData5`, fields `dDint`, `Pint`, `P2sq`).
- `MDataArith K FC r`: W3P's nine nodes minus the two `s₂` nodes, which are `Flux3.DataArith` (already a premise of
  `fluxTraj_of_MData`); written as a structure with the window sums over `Fin 4`/`Fin 15` in θ order.
- `fluxMData_of_shell` (conclusion `Flux3.FluxMData τ₁ τ' (wSl D α uC)`, unchanged). Premises against the review
  design: `SAReg B τ'` instead of the single `hsm` (needs also `alpha_smooth` for the `XA` continuity of the
  (BΦ) windows); slice smoothness `hsl` instead of `huC`; `MemF1` only at `τ'` (weaker premise); the witnesses
  `r.ok K`, `hD : DataArith FC`; `hR : FluxWinReg` (U-1 (c), supplies continuity of `M₃², M₄², s₂²` and Agmon);
  `hTE : TipEncl S`; `hB1 : B.τ₁ = τ₁`. Proof uses the pointwise (in `x`) chart identity only on `(57, 60)`.
- Minkowski form (`F:sec:impl` (i)) is kept: Minkowski per time in the shell norm, then fixed-θ Cauchy–Schwarz per
  time, then the window integral — this gives exactly `Σ w²(a + bT)/θ` of PF1. `b₂² ≤ 2g″² + 2P″²` (the `2B₄₂₂` of
  `c₄` and the `4B₄₂₂²M̄₂²/σ_min` s₂ entry). `σ_max = 57.76 ≥ 60 + σ_tip`, `y_max = 57.76 + e` are used as in W3P.
- `fluxObligation_bsCanon`: all trajectory inputs come from the window hypotheses of `FluxObligation`
  (`MemOthers ∧ Jet810 ∧ Be0`) and the given chart; identifications from `pathChart_bsCanon`; `SAHypT.smooth` from
  `sa_smooth_of_modulation` (its first use); `SigmaTipBox` from `TipEncl`.

## Final list of remaining premises of `Glue.endgame_handOff'''`

Fixed-number / certificate premises (statements about `S`, `D` or tables only):
1. `Num.TipS S`, `ArmEndS S`, `ArmRampS S`, `ArmCoreS S`
2. `SA.DProfFacts D`
3. `Cells.CellsCert Cells.totS Cells.A15.table`
4. `NumU` (free Prop: the Lemma U numbers; must be instantiated)
5. `NumEIW S eiC`, `ModM.ModNum S D (BU1 S)`, `E02Num S D e02C`, `ModM.ModHairNum2 S D (BU1 S) Bf`
6. `GS2Cells S D`, `GS2Sups S D`
7. **new:** `SA.D1.TR.TipEncl S`, `TipRay.ChartNum S D`, `FluxM.ShellProfNum S D`, `Flux3.FluxShellNumW S D (BU1 S)`

Flow / hand-off premises: `MaxCDF Tmax γ`, symmetry `hsymT`, `0 ≤ t₀ < P₁.t`, `ofReal P₁.t < Tmax`,
`HandOffWith S D γ θtip P₁ u θ h ϑ θend`, `P₁.lam ≤ 6.75e-5`.

Antecedents left inside the conclusion (open obligations for the produced `τm, P`):
`LemmaU.launch_statement NumU …`, `improve_statement …`, `late_open_statement …`.
(`FluxObligation` is gone.)

## Records / owed
- Pin stage owed for the W3P outputs (`n1_sym.json`, `spn_literals.json`, `pf1_exact.json`) and the GATES
  `flux_gate*.json` that the `FWL` tags cite; `chart_addendum.json` (ChartNum) still unpinned (pre-existing, N-2).
- Not done (by instruction): aggregator, `lake build`, commit, independent review of the new statements
  (`ShellProfNum`, `MDataArith`, `OneHyp`, `fluxMData_of_shell` premise list, `fluxObligation_bsCanon`).
- Linter warnings only (unused simp args / one unused binder); no messages of other kinds.
