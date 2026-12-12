# LU_M9 report: Prop. U assembled in Lean (2026-12-12, Claude Code / Opus; nothing committed)

## Result
**`uCrude_holds : uCrudeHolds` and `uFine_holds : uFineHolds` are proved** (statements in `PUAssembly.lean` unchanged,
i.e. `uCrude_statement` / `uFine_statement NumUCanonO … B K` for every `K` with `HairKEq K`). Also, per R_W6LU Q-1,
`uCrude_holdsC` / `uFine_holdsC`: the same Spec statements at the reduced certificate premise `NumUCanonOC`
(no `R_ratio`, no `qD_summable` field). Each has `#guard_msgs in #print axioms` = [propext, Classical.choice, Quot.sound].

## Files (new, untracked; each compiled alone with `hc_tools/lq_hc.sh`, rc=0)
| file | lines | sha256 | content |
|---|---|---|---|
| LemmaU/PUQLinkC.lean | 334 | 878e361f… | generated (`tools/gen_qlinkc.py`): `QLinkC`, `QLinkC.toQLink`, `NumUCanonOC`, `numUCanonO_of_C` |
| LemmaU/PUM9Core.lean | 160 | 93559a5f… | `sdM`, `ConvProd`, `CellGood`, **`propU_cell`** (all fork specs → `propU_of_specs` → energy bound) |
| LemmaU/PUM9Cells.lean | 527 | 38e41c50… | generated (`tools/gen_cells.py`): `upos_lit`, `cellGood_<c>` + `centreB_<c>` for 19 cells, `cellGood_present` |
| LemmaU/PropU.lean | 131 | df268ae8… | `smooth_t1`, `launch_dispatch_in` (D-1), `uCrude_holds`, `uFine_holds`, `uCrude_holdsC`, `uFine_holdsC` |

Forbidden-token scan clean. No committed file edited. No new numeric literal (all numbers are existing PUArith /
NumUHair / ConvU facts), so no Python pre-check was needed.

## Route
`propU_cell` produces, at `U = uLit_<cell>`, `Tm = puTerms puLit B ρ cθ`, `Sd = edSide puLit … (oPU B) (phiPU B ρ)`:
UReg (Reg.uReg_of_inputs), EnergyIdSpec (energyIdSpec_EdSide, rfl), TransportSpec (transportSpec_puTerms), BaseSpec
(baseSpec_of_inputs + uBoxBh_of_hairKEq), InnerSpec (OC.innerSpec_puTerms + innerHyps_of_inputs), OuterPtSpec
(outerPtSpec_puTerms + outerPtHyp_of_inputs + OC.outerCoefPt_of_box + OC.outerBox_of_inputs), ForcPairSpec
(forcPairSpec_of), ConvSpec (ConvU.convSpec_<cell>), CubicSpec (cubicSpec_of + cubicHyp_of_inputs), CoupSpec
(coupSpec_holds), OuterSpec (outerSpec_oPU + outerTimeHyp_of_uInputs), ForcSpec (forcSpec_of + PhiOf_anti +
phi_le_<cell>_j), LaunchSpec (dispatcher), UPos (literal arithmetic); then propU_of_specs and
energyU_le_of_propULevel with PUArith `centreB_le_Bh_<cell>` / `centreB_le_BhFine_all`.
Cell assignment: crude = `LD.launch_dispatch` (late → `uLit_late`, ρ/λ(τρ) = 56; present → its `presentCells` member,
τρ = τ₁). Fine = direct split ρ/λ₁ ≤ 159 → c150_159, else c159_16867_100 (LaunchLink conjuncts 12/13); the dispatcher
is not used there because at the endpoints 150 / 168.67 it would pick a neighbouring cell with only (K2) bounds.

## Remaining premises of uCrude / uFine
Exactly those of the Spec statements: `NumUCanonO` (or `NumUCanonOC`), `BS S Ds γ θ₀ B K σ`, `UInputs B K σ`,
`HairKEq K` (rfl at `bsConsts … hairK`). No internal hypothesis survives.

## Review items closed / notes
- R_PUS N-3: no weakening needed (targets taken at NumUCanonO directly). SlopeOn from `slopeOn_of_input`.
  Cell assignment and CellPos: via dispatcher / fine split. Sweeps true ≤ closed sum: inside ConvU cell theorems.
- R_W6LU Q-1: done (`QLinkC`, `NumUCanonOC`, `*_holdsC`). D-1: done (`launch_dispatch_in`).
- Compiles were per-file against existing oleans; an aggregator + one `lake build` is still owed (not done by me).
  Downstream glue (M11: EndgameCanon6 / uFineObl with `NumUCanonO(C)` as certificate premise) not started.
- Not reviewed yet.
