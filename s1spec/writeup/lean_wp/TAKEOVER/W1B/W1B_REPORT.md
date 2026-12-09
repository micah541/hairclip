# W1B REPORT — DESIGN1 units (ii), (iii), (iv)

Repo C:\Users\micahw\hairclip (main fa9efc4 + uncommitted new files). New files only; nothing existing edited; no commit.

## Files (lean/CWFlow/Hairclip/Traj/)
| file | lines | sha256 | compile (lq_hc.sh, 1 thread) |
|---|---|---|---|
| RepSlice.lean (ii) | 181 | 58859923b1416c5952ecf0dc5752e2899692a448a2ba87cdf8d73c143dfcfbff | rc=0, 30 s, no messages |
| ModState.lean (iii) | 243 | 168802f0903b105f0fbe41b4b32cb3ef67e0d0200d681b8a8d9674844104c81e | rc=0, 25 s, no messages |
| EnergyRate.lean (iv) | 114 | 30222383b4fbfe24480674b046f7bd6f894b4fa821298c4247503269d868a80b | rc=0, 25 s, no messages |

Imports are light (Traj.StateBoxes, Traj.JoinE02, U1P.U1CStatement, ModM.ContSetComplete, ModM.Exports2).
No sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats. 15 `#guard_msgs in #print axioms` (one per theorem),
all [propext, Classical.choice, Quot.sound]. Full `#check` statements: print_statements.txt. Compile logs: compile_*.log.

## Theorems (namespace CWFlow.Hairclip.Traj)
(ii) `pathChart_bsOfMod` (generic), `pathChart_bsCanon`, `wSl_eqOn`, `e02Tip_wSl`, `normsOf_congr_XS`, `lamOf_eq_Lam_wSl`.
(iii) `cMod_zero_path`, `constraints_wAt_of_cMod`, `wSl_eqOn_wAt` (helpers), `constraints_wSl`, `modEq_wSl`,
`modHyp2_wSl`, `modBounds_wSl`, `modBoundsR2_wSl` (conclusion = modBoundsR2_2_statement at the slice, for AlphaODE).
(iv) `lamRate_le`.

Conventions: α τ = (P τ).2.2.2; graph parameters (a, b, β) = (AMod (P τ) 0, −AMod (P τ) 1, AMod (P τ) 2); the slice
is `U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ`.

## Differences from the DESIGN1 text (none weakens a statement)
1. `VSq_congr_XS` is not restated: it already exists as `Glue.VSq_congr_XS` (Glue/TipBoxLam.lean:40), and a Traj
   copy would clash under `open Glue`.
2. `wSl_eqOn` is stated for any `SlowData`/`BSData` with the identifications `hu`, `hα` (it does not need U1Concl).
3. `MemOthers` is taken with arbitrary constants `K` (the design has `bsConsts A15 τ₁ K₀`). That is more general and
   instantiates directly.
4. The window premise is written `hτm` + `(σ : WithTop ℝ) < toWithTop τm`, as in `pathChart_bsCanon`. The (iii) and
   (iv) lemmas take `hP : toFP (P τ₁) = P₁` and `H : HandOffWith …`, which are needed for c_j = 0 at the start.
5. The `Be0` premise of `lamRate_le` is written out in full: `∀ x ∈ Icc 34.25 60, |wD1 (B.w D τ) x| ≤ 0.0153`.
   This is `Be0 (B.w D τ)` by definition. `Be0` itself belongs to unit (i)'s file, so TrajCanon can pass a `Be0` proof
   directly.
6. The rate is stated with the slice's K0OR/K2OR, and with totS at `|B.alpha τ|` and `normsOf (B.w D τ)`, as designed.
   Fixed-number premises: hNE (NumEIW), hNT (NumEIT … (BU1 S)), hE02, hSpec, and hMH (ModHairNum2 … (BU1 S) Bf).

## Open items / notes for later waves
- No design statement turned out false. Each proof is a direct assembly of existing lemmas: U1X_holds,
  cMod_const_of_sol + cMod_handOff, bridgeM_holds + modEq_congr_XS, stateBoxes_of_mem, modBounds2_holds /
  modBoundsR2_2_holds, lam_deriv_pairings, pairings_le_totS_d2a.
- Units (vi-a) TrajCont/AlphaODE (W3) can consume `modBoundsR2_wSl` and `lamRate_le` as compiled.
- Not added to any aggregator (no All*.lean edit), so not part of a lake target yet; build and commit await the
  main session.

## Follow-up: AlphaODE, TrajCont (DESIGN1 (vi-a))
| file | status |
|---|---|
| Traj/AlphaODE.lean | compiled rc=0, no messages (25 s); 2 guards; `beta_le_cells_of_R2`, `alphaODE_wSl` |
| Traj/TrajCont.lean | compiled rc=0, no messages (30 s); 7 guards std; sha256 4d7867ce02da6ca9b8b1169b3a7d844b4b7fa38fe38e7d0a3b081031f38f869c, 291 lines |

- AlphaODE was compiled while another agent's lake build was running (rule breach, noticed after launch); rc=0.
- `alphaODE_wSl`: the design statement, with `MemOthers ∧ Jet810` on the whole window (any K) as the window premise,
  constants `Cells.AEq.lamtAbs`, `Cells.AEq.ac.beta` (= `A15.table.ac` by definition).
- TrajCont contents: `totS_continuous` (full unfold + fun_prop; untested, the main risk), `chiPoly`,
  `shapeRhoSq4_wSl_continuousOn` (split at x_chi0 + contOn_param), `VSq4_wSl_continuousOn` (dominated convergence,
  v4_bdd, EIJoin.v4_formula, w_cont, w_d5_cont), `normsOf_wSl_continuousOn` (componentwise, six parts),
  `normsOf_B_continuousOn`, `G_int_wSl` (extra premise `τ₁ ≤ σ`), `Lam_al_cont`.
- Fixed per R_W1D review (3 name fixes) + 5 own repairs; `totS_continuous` by unfold + fun_prop worked (no fallback needed).
- AlphaODE sha256 6c93c039cac7d42e9d7989d37057a20daf0e885998a93dc0d2d32948df23f7e5 (137 lines).
