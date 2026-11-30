# WP-23a, second session (levels 0, 1): report

27 Nov 2026, 00:05–00:32 PT (about 0.5 agent-h). Continues `WP23a_L/L_REPORT.md` §4 ("Next"). Design `lean_wp/WP23a_DESIGN/DESIGN_D1.md`.

**(D1) is still not proved.** `SA_level_at SAlit 0` and `SA_level_at SAlit 1` remain open. Step 3 is not closed, in Lean or on paper.

Done in this session:
- Ξ₃, and `divForm` instantiated with the real cutoff;
- the level-j energy identity (j = 0, 1);
- Step 1 and Step 6 applied to that identity, with F2 left field-parametric;
- the generic time-integration algebra (`Tr`);
- the statement of the conversion lemma, for gate G1. Its proof is not started.

Nothing here uses the 77 certified `Num` fields; `d1_export` has not been approved.

Files: 7 new files in `CWFlow/Hairclip/SAD1/` (1530 lines).
- Existing files were not edited. The 8 earlier SAD1 files still match `WP23a_L/snap` hashes; SA/ and SAProof/ are unchanged.
- In the final pass F (dependency order), every file has rc=0, 0 errors and 0 warnings. `All2.lean`: heavy=[], 2901 MB.
- int_lint 0/7. Token scan (sorry / axiom / native_decide / implemented_by / maxHeartbeats / admit / bare Mathlib): 0.
- `#guard_msgs` axiom guards pass ([propext, Classical.choice, Quot.sound]).
- `numerics_table --strict --lean-dir SAD1`: 0 rows, 0 FAIL.
- New lint `tools/int_plus_lint.py` (L-4): 0 hits on SAD1 + SAProof (23 files) and 0 on all of Hairclip (250 files). It flags the test cases in a self-made bad file (see the log).
- Nothing was committed.

## 1. What is proved

| file | Lean | content |
|---|---|---|
| `Xi3` | `sstep3 = 1_{(0,1)}S‴`, `hasDerivAt_sstep2_off`; `brk = {ln14, ln28, ln350, ln700}`, `not_mem_brk`; `eta3`, `hasDerivAt_eta2`; `Xi3`, **`hasDerivAt_Xi2`** (off `brk`); **`integrableOn_Xi3`** | Ξ₃ = −Ξ₂ + ω(2ηη′ − 4η′² − 4ηη″ + 6η′η″ + 2ηη‴). It is integrable as continuous + continuous·`sstep3∘t` + continuous·`sstep3∘t′`, with `|sstep3| ≤ 60`. |
| `DivCut` (generated, `tools/gen_divcut.py`) | `XiJ`, `XiC`, `epsF`, `JetOn`; `XiJ_hasDerivAt`, `XiJ_lo/hi`; `tInt_j_i`, `czSplit_0_2/1_2`, **`divCut_j_i`** (6 cases) | `∫T_j_i = ∫CZ_j_i` on [ln 14, ln 700] with ε = e^{−4s} and Ξ = (wA, Xi1, Xi2, Xi3). The only remaining hypotheses are the a- and z-jets (`JetOn a 3`, `JetOn z 5`). Ξ₃ occurs only in CZ_0_2 and CZ_1_2 (not CZ_1_1, contrary to `WP23a_L` §4). |
| `EnergyId` | `jetOn_within`, `lop_of_jets`, `P`/`hasDerivAt_P` (Leibniz r ≤ 3); `A0W/A1W/A2W` (within-derivatives of V), `AW_smooth`, `aJ`, `zJ`, `Gj`; `calG_jets`; **`zetaT0_eq`**, **`zetaT1_eq`**; `Rforc_contDiff`; **`energy_id_0`**, **`energy_id_1`** | At every interior τ: `EAd B τ' j τ = ∫(−cΞ + cωrem₁ ± Ξc_s)z_j² + Σ_i ∫CZ_{j,i}(ε, XiJ, aJ i, zJ) + ∫Ξ·2z_j·∂_s^jR`, where ∂_s⁰R = `Rforc` and ∂_s¹R = `deriv Rforc`. Hypotheses: `SAHyp` and the slope equation with one cθ (the form `SAHyp.slope` gives). Closes the "within-jets of V" item of `WP23a_L` §4. |
| `LevelBound` | `eta_mem`, `wA_le_om`, **`forcing_le`**; `abar_small`; **`level_bound_0`**, **`level_bound_1`** | `forcing_le`: `∫Ξ·2zR ≤ 2√(∫Ξz²)√F2` for any F2 ≥ ∫ωR² (`SA:282`, field-parametric). `level_bound_j`: `EAd ≤ −(c_min − ā/14)E^A_j + c̄∫_{ln14}^{ln28} ω rem₁ z_j² + Σ_i∫CZ_{j,i} + 2√(E^A_j)√F2`. |
| `ConvStatement` | `stir`, `bell`, `convBase`, `convK`, `betaK`, `convW`, `dW`, `convD`, **`ConvRampStatement`** (a Prop; **no proof**) | A:lem:conv at one time τ, for **G1**. The `#print` (pp.parens) is in `logs/raw_ConvStatement_F.log`. |
| `TimeInt` | `TrBound`, **`tr_quad`**, **`tr_prod`**, **`tr_add`** | The chain's `trq`, `trp`, `Tr.__add__` (`assembly_rep.py:100–116`) as generic lemmas, for any e > 0 and l > 0. |

## 2. Fidelity table (Lean ↔ text ↔ script ↔ key)

`SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`; `C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`.

| Lean term | text | script / record | check |
|---|---|---|---|
| `Xi3`, `brk` | design §1 (Ξ‴ a.e., jumps at the 4 points), `SA:59` | `ramp_rep` `D[3,·]` (not replayed) | `hasDerivAt_Xi2`: proved, not assumed |
| `XiJ`, `epsF = e^{−4s}` | `SA:89, 91` (ε = y^{−4}) | `divform_L01.json` jet rules `Dε = −4ε`, `DΞ_m = Ξ_{m+1}` | `hasDerivAt_epsF`, `XiJ_hasDerivAt` |
| `divCut_j_i` | `SA:145–160` (A:lem:id) | `gen_divform.py` → `DivAlg.lean` (FC-1) | uses `Div.divForm_j_i` unchanged |
| `A1W` (derivWithin V), `A0W` (U_s = pU, U_ss = p²U) | `SA:92` | `weights_exact.build_At_sym` | `calG_jets`: equals `calG_decomp`'s two-sided form inside |
| `Gj r = Σ_i (A_i z_i)^{(r)}` | `SA:91` (𝒢 = A₂z₂ + A₁z₁ + A₀z₀) | – | `T_j_i(jets) = −2Ξz_j D^j(εL(A_i z_i))` is checked by `ring` inside `energy_id_j` (the generated `T_j_i` agree with the hand Leibniz forms) |
| `zetaT0_eq`, `zetaT1_eq` | `SA:89–92` (A:eq:u), `SA:282` | – | τ-derivative uniqueness against `u_equation`; mixed partials via `zetaT_hasDerivAt_s` |
| `energy_id_j` transport integrand | `SA:205–206` | – | exactly the LHS of `Cut.transport_id_j` |
| `forcing_le`: `F2 ≥ ∫ω R²` (weight **ω**, not ωη²) | `SA:124, 282` (F_j² = ∫ω\|∂_s^jR\|²) | `r3_forcing.py` (`feps2`), `assembly_rep.py:131` | uses `η_A² ≤ 1` |
| `level_bound_j`, damping `c_min − \|1−2j\|ā/14` | `SA:206` | `assembly_rep.py:141`: `gp = cmin − (\|1−2j\|+1)·ABAR/y0 − …` | L-5 still holds: Lean's loss (ā/14) is at most the chain's (2ā/14); the assembly must use the chain's weaker form |
| `convBase`, `convK` | `SA:181–183` | `assembly_arb.py:79–87` (`base`, `convk`, `STIR`, `BELL`) | same formula; the chain's `a0 = a[0] or a[1]/196` rule is supplied at instantiation |
| `convW`, `betaK` | `SA:183` + N1 chart (`ChartIdAt`) | `assembly_rep.py:95, 144–146` (`RHO`, `BK = {2:{2:β22}, 3:{2:β32, 3:β33}}`, same table) | `rhoR`, `b22R`, `b32R`, `b33R` from `SA/Consts` |
| `convD`, `dW = dWram`, `XRamp` | `SA:185` (no sliver factor on d) | `assembly_rep.py:136–139` (`cvd` with `_a0`, `X_W`) | – |
| `ConvRampStatement` table hypothesis `F y^{2m−1}/W(y + yShift) ≤ tab m`, y ∈ [14, 28] | `SA:181` | `ramp_rep` tables | W at the curve point (matches the weight transfer of `RampChart`) |
| `ConvRampStatement` G-hypothesis `\|D^i(1/ζ) − δ_{i0}\| ≤ G_i` on σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹] | `SA:183` | `sliver_G` (64 cells), step-4 `f12_sliver` | F5 field; ζ = `Step3.zeta` at x = σ + yShift |
| `tr_quad`, `tr_prod` | `SA:186`, `SA:300–308` | `assembly_rep.py:107–116` | same (d, c, s) triples |

## 3. Findings

- **L2-1 (G1 review owed).** `ConvRampStatement` is a new statement. The reviewer should check four readings:
  - the table weight (W at y + yShift, y = Y(σ) ∈ [14, 28]);
  - the domain of the G-hypothesis;
  - the regularity hypotheses (w(τ, ·) C^∞ on (xIR0, xOR1); d(α, ·) C^∞ on (13, 29)), which still have to be discharged from `SAHyp`/U-1;
  - that the time-pointwise form (V_m(τ)², not J^e) is the right object, given that U11 later integrates in time with Minkowski.

  FC-4 (the float test on a synthetic w) was **not** run.
- **L2-2 (elaboration trap).** Inlining `Coef.contDiff_dqB.comp_contDiffOn` hits an `isDefEq` timeout at the default heartbeats. Going through a lemma that is abstract in F (`comp2_contDiffOn`, with F given explicitly) avoids it. No maxHeartbeats was used.
- **L2-3.** Ξ₃ enters CZ_0_2 and CZ_1_2 only. `WP23a_L` §4 also listed `divForm_1_1`; CZ_1_1 contains Ξ₂, which is continuous.
- **L2-4 (L-5 confirmed in code).** The chain's damping uses (|1−2j|+1)ā/14 (`assembly_rep.py:141`); Lean proves the stronger |1−2j|ā/14. There is no deficit; the assembly takes the chain's constant.
- **L2-5 (lint).** `int_plus_lint.py` flags a `∫` whose left neighbour is `* + - / •` and whose body has a depth-0 binary `+`/`-`. It found 0 hits in all 250 Hairclip files, and the 105 occurrences of `* ∫` / `+ ∫` there all have product-only bodies.

## 4. Not done (next)

- **Num-dependent; waits for `d1_export`:**
  - U6, the base classes: pairs, Young, `interp_inst`, zone domination (F1, F3);
  - U8, the ramp classes and `srcJ` (F2, F5);
  - U9, outer T1–T3 (F4);
  - U10, the F2_j bound (F6);
  - the literal tree (U11/U13);
  - `SA_level_at SAlit 0/1`.
- **Proof of `ConvRampStatement`** (U7): after G1.
- **Can be done without fields:**
  - field-parametric versions of the base pointwise Young/AM–GM steps;
  - Lemma L(ii) instantiated with Ξ (the integration by parts needs `Xi2`/`Xi3`, now available);
  - the L⁴ identity at level 1.
- **Hypotheses still in force (R-9):** `SAHyp.slope` (used here in its cθ form), `RampChart`, `SAHyp.interp`, `hjw`.

## 5. Records

- `L2_LOG.md`: timestamps and the source sha256 per compile.
- `logs/raw_*_{n,F}.log`: compile logs, each with sha256 at start and end.
- `logs/int_plus_lint_SAD1_SAProof.log` and `logs/numerics_table_SAD1.log`.
- `snap/` + `SHA256SUMS`: the 7 Lean files, `gen_divcut.py` and `int_plus_lint.py`.
- `DivCut.lean` is regenerated with:
  ```
  nice -n 19 python3 -B tools/gen_divcut.py <SAD1>/DivCut.lean
  ```
  This is pure text generation with no inputs.
