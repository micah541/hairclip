# UNITM_M3b: E0_mod (M3 core) proved in the NumModFF form; E02 hair block proved

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` (uncommitted, **new files only**): `E0LeadFF`, `E0Row`, `E0Aux`,
`E0Num`, `E0State`, `E0Alg`, `E0Mod2`, `E02Block2`. The four files under review (Exports2, E02Block, M3Lemmas, E2Mod)
are byte-identical to the UNITM_M3 snapshot; U1P/, Cells/ untouched. Records: `LOG.md`, `logs/`, `tools/gate2.py`
→ `out/gate2.json`, `out/` lints and numerics table, `snap/` + `SHA256SUMS`. Nothing here says step 3 is closed.

## Gate 2 (exact rationals on the Lean literals, before any Lean)
Route of RM5 (F-1 NumModFF, F-2 Cauchy–Schwarz α² remainders `r′ = ‖f₃‖(R_A2 + R_B2)`, F-3 own `N_route` with the
Q_full box excess in `c₀`, final step to `PI3` directly). **All 16 nodes pass.** Relative rooms:
- β row: `γ′ ≤ γ₂` 0.70; `A²` cross term into `q_B` 0.98; `d_lead` = `dlead2_ub` with `n₄` dropped (exact inequality).
- E0 slots: LOOPC 1.64e-2, HOB 4.1e-3, H12AB / H12B 1.92e-2, FNEED′ vs `f572` 6.57e-2, `N3P ≤ 7.52` 0.124.
- `N_route(α_E) + C_DR = 38.78 ≥ MODA`; **`Π₃′ + (N_route(α_E) + C_DR − MODA)α_E ≤ PI3`: room 0.149** (2.40e-3 abs).
Every node is also a `norm_num` theorem in `E0Num.lean` (`g_*`). No constant changed, no new literal.

## Proved (all guards `[propext, Classical.choice, Quot.sound]`)
| file | content |
|---|---|
| `E0LeadFF` | `EAw_of_FF`, `EBw_of_FF`: `|⟨χA₁(u),f_j⟩ − ⟨χA₁(u₀),f_j⟩| ≤ Pq1_j W₁ + ISq_j S₁ + C_A0 A‖f_j‖` (and B with Pc1, ISc, C_B0), from `NumModFF` (`row_core` with zero u₀-part + pointwise cross term from `NumE0T.drift`). |
| `E0Row` | task 1: `rest_lead_U`, variant of `Assemble.rest_U_2` keeping the E-loop α-lead exact: `|β − Lin₂ − λ₂ + EL| ≤ β₀^d A + q_B Q + BT_s + β_F F_n`. |
| `E0Aux` | `specClass_g0`, `rank1` (rank-one symmetrisation, `u₃` from `NumMod.u3`, `X` moved over from `NumSpectral.u3res` at `v = g₀`), `y_norm_le` (`|y| ≤ Y_lead A`), `step_E0`. |
| `E0Num`, `E0State` | gate facts; `beta_state` (row at the true state, `EIC` form). |
| `E0Alg` | `alg_beta`, `alg_lead`, `alg_final` (the E0 lemma (i)–(v) as real algebra). |
| `E0Mod2` | **`E0_mod_hair2 : E0_mod_hair2_statement`**. |
| `E02Block2` | **`E02_hair_block2 : E02_hair_block2_statement`** (assembly with `E0_mod_hair2` and `E2_mod_hair`). |

Final theorem: `E02_hair_block2_statement` — for every state, under `E02Common` (incl. `NumSpectral`, `E02Arith`,
tip enclosure, `EIReg`, `E02Tip`, `Constraints`, `ModEq`, `ModBounds`, sups, `EIBox`), `NumEIW`, `E02Num`, the boxes
`E0Box`, `H8Box`, `E2Box`, `JetBox16`, and `ModHairNum2` (`NumMod`, `NumNl0`, `F3Reg`, `NumModE0`, `NumEIT`,
`Continuous D.f3`, `NumModFF`): the E0 and E2 block inequalities at `(e02C, eiC)`, unchanged from `E02_hair_statement`.

## Statements that need review
1. `E0_mod_hair2_statement` = `E0_mod_hair_statement` + `NumModFF S D modC` (as RM5 F-1 proposes); `ModHairNum2`,
   `E02_hair_block2_statement` (= block statement with `ModHairNum2`).
2. The term map in `alg_beta`/`alg_lead`/`alg_final` (which α·A terms go to `N_route` and which to `q_B Q`).
3. `EAw_of_FF`: the cross term `χu₀′q(1/α_g(u) − 1/α_g(u₀))` is charged `C_A0 A‖f_j‖` (not the chain's `Pq0 αA`).

## Open
- `E0_mod_hair_statement` itself (without `NumModFF`) is **not proved**: its hypotheses do not split the E-loop
  (RM5 F-1); I also checked the alternative (EA rows at α = 0 + cross term) — it needs a sup of `|k u₀|`, which no
  field of `ModHyp` gives.
- Task 5 (bridgeM, subM, ContSet for BmodM) not started; consumer `Cells/E02SLink`; aggregator, lake build, commit.
- `FFDerive` and `E2Mod` cannot be imported together (`ModM.cont_u0'`), so `E0LeadFF` carries a verbatim copy of the
  FFDerive helpers in `ModM.FFc` (cleanup after review).
