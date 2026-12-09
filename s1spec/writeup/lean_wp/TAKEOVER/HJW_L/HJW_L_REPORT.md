# HJW_L: Lean unit for `SAHypT.hjw` / `hjw_int` (option U)

**Status:** done. Six new light files compile (rc=0) under `lean/CWFlow/Hairclip/HJW/`, each with `#guard_msgs` axiom
checks `[propext, Classical.choice, Quot.sound]`. No sorry/admit/axiom/native_decide/maxHeartbeats. Not committed.
Nothing false was found.

## Files (sha256 in `SOURCES_SHA256.txt`, copies in `snap/`)
| file | content |
|---|---|
| `HJW/Defs.lean` | `NEGV` (μ-bracket of `totS_NEG`), `hPart` = H − (1−δ)(NEG − θ·NEGV), `lPart`, the exact split `totS_add_theta`, and the premise **`HJWCert`** (option-U march cell + tail anchor; `HJWCellBound c`: ∀ 0 ≤ a ≤ aup, x ≥ 0, lyap x ≤ hi → hPart a x ≤ max(r1,0)·hi), with 6 `@cert` literals |
| `HJW/Phi.lean` | L-part proved in Lean: `totS_L_le` (AM-GM κ=(32,1,8)), `lPart_le` (L − δ(NEG−θNEGV) ≤ Φ(α)), `totS_add_theta_le`, `PhiL_scale` (a²Φ(α) ≤ α²Φ(a) for 0 ≤ α ≤ a) |
| `HJW/Num.lean` | `PhiL_aU_le`, `PhiL_aT_le` (norm_num on the closed form); A15 table facts by `decide +kernel`; `A15_sumD` (τ_M exact); `XcH`, `XsH`; `hjw_num024`, `hjw_num1` |
| `HJW/Window.lean` | barrier tail forms `A15_Lbar_tail`, `A15_abar_tail`; uniform bounds `A15_abar_le_aU`, `A15_Lbar_le_LU`; `march_pt`, `tail_pt`; **`negv_window`**: θ∫NEGV ≤ X_c + X_s·T on every window of a `TrajHyp A15.table totS` trajectory with B1(a,b) |
| `HJW/Bridge.lean` | **`hjw_of_trajHyp`** (the `hjw` field at τ′ = σ; a record-update `example` checks the exact `SAHypT.hjw` type); `hjw_degenerate`, `hjw_int_degenerate` (τ′ = τ₁); `VSq1_wSl_continuousOn` (new), `VSq_B_continuousOn`, **`hjw_int_of_chart`**; **`hjw_bsCanon`** (both fields at `bsCanon`) |
| `HJW/All.lean` | aggregator |

## Route (numbers checked in exact rationals before Lean: `tools/lean_arith.py`, `out/lean_arith.json`)
- Pointwise: tot + θ·NEGV = hPart + lPart ≤ hPart + Φ(|α|).
  - March (all τ ≥ τ₁; ᾱ ≤ α_U, L̄ + 2C′ ≤ L_U): ≤ C_M = max(r₁ᵁ,0)L_U + Φ_U.
  - Tail (τ ≥ τ₁ + τ_M; ᾱ = κ√ℓ, L̄ = ℓ ≤ N, so Λ ≤ N + 2C′ ≤ L_T and |α| ≤ κ√N ≤ a*; r₁* < 0): ≤ c_T ℓ, c_T = κ²Φ_T/a*².
- Window split at m = max(t_a, min(t_b, τ_t)); ∫e^{−ρ(τ−τ_t)} ≤ 1/ρ by FTC; energy (`TrajHyp.energy`, `flux_win`) gives −∫tot ≤ ½Λ(t_a) + F₀T + C′ ≤ ½L_U + F₀T + 2C′/2.
- X_c = L_U/2 + τ_M·C_M + c_T·N/ρ + 2C′/2. This is the stage's U_L1 with ½Λ(t₀) ≤ ½L_U, which is no larger than U_L1's term. X_s = c_T·L_F + F₀ (the Lean `A15.F0`).
- V_m: θ n_m I_m ≤ X for m = 0, 2, 4. V₁ uses `interp` at m = 1 and √(V₀²V₂²) ≤ (λV₀² + V₂²/λ)/2 with λ = 202448/363003.
- Exact checks:
  - The Lean l_k agree with the stage's l_k to within ≤ 6e-17 relative.
  - Φ_Lean(α_U)/Φ_U = 1 − 4.1e-11 and Φ_Lean(a*)/Φ_T = 1 − 1.6e-10.
  - κ²N ≤ a*² holds exactly, but the ratio is 1.0 in float: zero room, by the table's construction.
  - Room on the constants is ×1.3115 for every m. Room on the slopes is ×(1 + 1.6e-5 … 2.2e-5), coming only from the 5-digit rounding of the literals, as the gate said.
- `numerics_table`: 8 tags OK, 0 FAIL (unpinned).

## Remaining hypotheses (to be produced elsewhere)
1. **`HJWCert`**: the certified premise. Trust status is the same as `CellsCert`:
   - The march B&B ran with floors=True and the Lean `totS_H` is floors-off. This is the same D-6 convention as `CellsCert`.
   - The anchor is stated from lyap 0 via tail_cert mode s.
   - The independent `totS` evaluator (LU_SCOPE §6) is still owed.
   - `hjw_export.json`, `hjw_stage.py` and `tail_cert_log.txt` are still unpinned.
2. **`interp` at m = 1** on the window: this is the `SAHypT.interp` field itself. No Lean producer exists anywhere; the A5 assembler must supply it.
3. **At `bsCanon`:**
   - `TrajObligationJB` (from `Traj.trajObligationJB_bsCanon`, open via `FluxObligation`);
   - the window members `MemOthers ∧ Jet810 ∧ Be0` and `MemNoGap`, which the improve/BeBox context supplies.

`hjw_int` is fully discharged from the U-1 chart; m = 1 needed a new continuity proof. At σ = τ₁ both fields are trivial (`hjw_degenerate`).

## Notes for consumers
- `hjw_of_trajHyp` takes the B1 members in `MemNoGap … (bsConsts A15.table τ₁ K)` form, with Λ ≤ L̄ + twoC. It is generic in `S, D, B, K, φ`.
- The window producer `negv_window` is generic in the trajectory. Its only certificate is `HJWCert`, and it uses the A15 table, `Cells.totS` and the table's F₀.

## Erratum (added by track A4, Dec 9; review R_A F-3, F-5)
- "Remaining hypotheses 1", second bullet: the `floors=True` / floors-off difference is not a D-6 convention issue
  here. The `floors` flag only adds terms to `L` (`rhs_iv.py:228, 340-358`), and in drop-`L` mode `L` is multiplied by
  0 (`rhs_iv.py:308`), so the certified `H` and `NEG` are the same expressions with either flag. `HJWCert` also
  contains the below-shell scaling (mode `s`) and the radial lemma for unbounded `D4`, `V4` (see `HJW/Defs.lean`
  module docstring, items 1-3).
- "Remaining hypotheses 2" is outdated: `A3.interp_bsCanon` (`Glue/A3Base.lean`) produces `interp` for m = 1 and 3.
- `hjw`/`hjw_int` are now wired into improve by `Glue.A4.saHypT_bsCanon_wired` (`Glue/A4Wire.lean`).
