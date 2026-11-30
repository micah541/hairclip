# Review of WP-22 (cells => B1: proofs), after R-1 / R-3 / R-5 and the `a* >= 0` change

28 Nov 2026. Independent review (Fable). Read-only except this directory. **No Lean compiled.**
Target: `WP22S/snap_final/` (14 files, 2,737 lines) = live `CWFlow/Hairclip/Cells/` (all 14 sha256 equal, checked).
Tools (exact `Fraction`, nice 19, < 60 MB, < 2 s each): `tools/recheck2.py` (-> `recheck2.out`), `tools/const_compare.py`,
`tools/qbl_gap.py` (mpmath, estimate only). Labels: [exact] exact rational recomputation, [read] read from code/text,
[hand] hand argument, [est] estimate, [mtime] inferred from file times.

## Verdict: OK WITH FIXES

The core result is sound as far as a read-only review can say: `cells_B1 : ∀ T, cells_B1_statement T`,
`cells_B1_A15`, `cells_B1_A125`, `B1_of_cells_A15/A125` are stated exactly as reviewed, with hypotheses exactly
`CellsCert`, `JointScaling`, `TrajHyp`; the tables pass an independent re-implementation of the new `tableCheck`.
One fix is needed before anything consumes the bridge (F-1: `TrajObligation` is unsatisfiable as written), and the
discharge of `TrajHyp.alpha_ode` has no source statement yet in WP-19/20/21 (D-2, D-3). Nothing found that changes a
number.

## 1. R-1 / R-3 / R-5 against the review; table recheck  [exact, `recheck2.out`]

Parsed from the snapshot `Table.lean`; `tableCheck` re-implemented from the snapshot `Defs.lean` (with `au`, `0 < L0`,
`a* >= 0`, `nexp = 12`): **A15 200 atomic checks, A125 182, 0 fail.**

| check | A15 | A125 |
|---|---|---|
| Lean steps = verifier steps (no extension) | 10 = 10 | 9 = 9 |
| `D`, `rp` = the verifier's doubles exactly (`rr = Rb + 1e-9 max(1,|Rb|)`) | yes | yes |
| cell + anchor literals safe side, rel < 2e-16 | 0 bad | 0 bad |
| every step end: Lean `L` / verifier `sqrtL_next²` − 1 (max) | −1.000e-12 | −1.000e-12 |
| every step end: Lean `a` / verifier `alpha_next` − 1 (max) | −1.001e-12 | −1.002e-12 |
| `a_end/a* − 1` | −1.1664e-12 | −1.1558e-12 |
| `N/L* − 1` (`N` = anchor `lo`) | −2.6261e-16 | −2.7783e-16 |
| `κ` Lean/verifier − 1 | −2.9e-17 | +8.5e-17 |
| tail start `Σ D` = verifier `tau_tail_start` | 5.481316940282387 | 4.881316940282386 |
| `au <= aup` min ratio | x1.00696 (cell 5) | x1.02695 (cell 7) |
| (C2) / (C3) / (C4) / (C5) | x1.0010098 / x1547.5 / x1.0099999 / x1554.46 | x1.0010011 / x2236.3 / x1.0099999 / x1512.16 |

All as required (step ends <= verifier's; `a_end` below `a*` by 1.17e-12 / 1.16e-12; `N/L* − 1 = −2.6e-16 / −2.8e-16`).
`au = a0` on every step. R-1 is the variant of `noext_variant.out`. R-5: `decide (0 < s.L0)` present. R-3:
`lamtRes` = the exact double of `e2_consts.json a_LAMT.lamt_residual_double`, `lamtRes <= −lamtAbs` (gap 2.2458e-8);
`alpha_ode_of_modulation` is correct [read] (one-sided derivative of `|α|`, both signs); `handoff_fits` true [exact].
R-3 asked for the link as a *field of the obligation*; it was done as a lemma (the link itself stays for WP-28). Acceptable.
`numerics_table --strict` on the snapshot: 101 OK, 0 FAIL, 3 files unpinned (rerun).

## 2. Statement diff against the reviewed versions (`pre_R1/` = `SHA256SUMS_lean.txt`, checked; `pre_astar/`)

Besides docstrings and `closure.py` line numbers, the only changes are:

| where | change | effect |
|---|---|---|
| `Step` | new field `au` | data |
| `stepCheck` | `max a0 c < aup`, `betaQ aup < bb`  ->  `max a0 c <= au`, `au <= aup`, `betaQ au < bb` | generalisation: an old table with `au := aup` passes |
| `stepCheck` | + `0 < L0` (R-5) | added conjunct (see below) |
| `march_step_statement` | parameter `au`, same replacement | generalisation (old = case `au = aup`) |
| `tailCheck` | + `0 <= a*` | added conjunct |
| `tail_statement` | + hypothesis `0 <= a*` | weaker statement |

`cells_B1_statement`, `TrajHyp`, `CellsCert`, `MarchCellBound`, `AnchorBound`, `JointScaling`, both reflected
statements, `Lbar/abar/LbarL/abarL`, `bsConsts` are textually unchanged.

**`a* >= 0` is justified.** `AnchorBound` quantifies over `0 <= a <= a*`; for `a* < 0` it is vacuous, `κ > 0` and
`κ²N <= a*²` do not exclude that, and nothing else bounds `totS`, so the old generic statement was false. Both tables
have `a* > 0` (3.68e-5, 3.58e-5); the verifier's `a* = fup(a) > 0`.
**It is not literally the only weakening of the generic `cells_B1_statement T`:** `0 < L0` (R-5, reviewer's own
suggestion) is also a new conjunct of `tableCheck`, and it is not implied by the other checks for a pathological table
(`expLoQ n x` can be negative for small `n`, e.g. `n = 1, x = −1`). Harmless: both are kernel-decided for A15/A125, so
the two production theorems are unchanged in strength.

## 3. `cells_B1_A15`, `cells_B1_A125`  [read]

`theorem cells_B1 (T : Table) : cells_B1_statement T`, `cells_B1_A15 : cells_B1_statement A15.table := cells_B1 _`,
same for A125; `B1_of_cells_A15/A125 (totS) (hC : CellsCert …) (hJ : JointScaling totS) (τ₁ σ s Cp Sp tr)
(h : TrajHyp …)` with the table check discharged by `tableCheck_A15/A125` (`decide +kernel`). No other hypothesis, no
`variable`, no local instance/notation/attribute in any of the 14 files. `march_step : march_step_statement`,
`tail_lemma : tail_statement`, `reflected_integral`, `reflected_Y` are typed by the statement constants themselves.
The proof calls the lemmas with `twoC := 2·Cp` (so the conclusion is `Λ <= L̄ + 2C′`), cuts each step at `σ`, and uses
only fields of `TrajHyp` (`s_pos`, `φ_nonneg` now used through `reflected_Y`; `s_pos` still unused).

## 4. Transfer lemmas  [read]

`stepCheck_real`, `tailCheck_real`, `whole_tail_real`, `startCheck_real`, `tableCheck_parts` are proved theorems whose
only consumers are `cells_B1`; their statements are the real forms the two first-touch statements take, for every
`tc ∈ [0, twoC]`. Directions: `expLoQ <= exp <= expUpQ` under `|x| <= 1`, `0 < nexp` (both in the checks; `ExpQ` remainder
= Mathlib `Real.exp_bound`); `exp` on a step between `1` and `e^x` (`exp_between`, both signs of `r′`); `√hi <= sqhi`
used with a nonnegative coefficient (`betaQ_ge`); in the tail `√l <= sqN`, `sqLF <= √l`, `√(l + tc) <= √l (1 + e)`,
`tc <= l·e`; junction of `a` by the sign split of `a0 − c`. No rounding in the wrong direction found.

## 5. Hygiene

| | |
|---|---|
| snapshot = live | 14/14 sha256 equal |
| forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `ofReduceBool`, `unsafe`, `opaque`, `extern`, `set_option` other than `pp.parens`) | none |
| `int_lint.py`, `int_plus_lint.py` | 0 hits / 14 files each |
| axiom guards | 12, all `[propext, Classical.choice, Quot.sound]`: `cells_B1`, `B1_of_cells_A15/A125`, `tail_lemma`, `march_step`, `reflected_Y`, `tableCheck_A15/A125`, `firstTouch_of_cells`, `alpha_ode_of_modulation`, `lyap_stateOf`, `toy_traj` |
| compile logs | `compile_seq_final.txt`: 11 files rc=0 (19:11–19:15). `Defs`, `Statement` rc=0 at 18:56 (`logs/Defs.log`, `Statement.log`), `ExpQ` rc=0 in `compile_seq.txt` (17:42); each after the file's last change [mtime]; `ExpQ` hash unchanged since then |

The logs do not record source hashes, so "rc=0 for the current hashes" rests on file times (consistent for all 14).

## 6. Will `TrajHyp` be dischargeable?  [read; WP-24 and WP-28 do not exist yet]

| field | source as it stands | status |
|---|---|---|
| `lyap_eq`, `x_nonneg` | `lyap_stateOf` (needs `sigmaTip <= 32`), `LamOf = Lam ∘ wOf` by definition | fine |
| `Λ_cont`, `al_cont` | `U1Concl.path_smooth`, `w_cont` (k <= 4) + a parametric-integral step (`U1P/PInt`) | fine; not yet a stated lemma for `Λ` |
| `G_int` | only for a concrete `totS` (WP-28): needs `τ ↦ (A, B, D₄, V₀, V₂, V₄)` continuous (D₄, V₄ from `w_cont` k = 4) and `totS` measurable/locally bounded | D-4 |
| `φ_*`, `flux_win`, `s_pos`, `Sp_le`, `Cp_*` | same shape as `EIS.I3p` on `I = [τ₁, σ]` (`0 <= Cp` follows from `σ′ = τ`) ; `2C′ <= 5.304e-26` from WP-24 | fine, with D-5 |
| `energy` | `U1Concl` energy identities + E_I (`EI2.ei_hair`) + E0/E2 blocks (`E02S`, `*_mod` still interface) + I3p; the sum must be `<= totS(|α|, x)` for the concrete `totS` | WP-28; D-4, D-5 |
| `alpha_ode` | ODE: `U1Concl`/`U1P` give `α′ = D.lamt·α + Aβ` within `Icc τ₁ τ′` (restricts to `Ici τ`, `τ < σ`); link: `E02S NumSpectral.lamt` | **bound on `|β|` has no source: D-2, D-3** |
| `init_L` | `HandOffWith.h1_Lam : LamOf … <= (5e-8)²` = `Ly1` | fine |
| `init_al` | `HandOffWith.h1_alpha : |α| <= 1.5e-4` | A15 fine; **A125 not** (D-1) |

## 7. Items

**F-1 (fix before any consumer; ~10 lines, `BSBridge.lean`). `TrajObligation` is false for every argument.**
It quantifies over all `σ` with `σ < τ_mod`; for `σ < τ₁` the member hypothesis is vacuous (`Icc τ₁ σ = ∅`) and the
conclusion `TrajHyp … τ₁ σ …` contains `le : τ₁ <= σ`. So no `B` satisfies it and `firstTouch_of_cells` cannot be
applied. (Already in the reviewed `pre_R1/BSBridge.lean`; R_WP22S missed it.) Fix: add `B.τ₁ <= σ →` to
`TrajObligation`; in `firstTouch_of_cells` split on `B.τ₁ <= σ` (the other case is `Icc = ∅`), which keeps WP-10's
`first_touch` shape. `Sanity.lean` does not test `TrajObligation`; add a non-vacuity example if cheap.

**D-1.** `HandOff.alpha1 = 1.5e-4`, so (H1) as stated in Lean feeds only the A15 table (the one the bootstrap uses).
A125 needs a hand-off field with `<= 1.25e-4` (certified 1.1739e-4, `handoff_fits`). Say so in the docstring of
`B1_of_cells_A125` or leave A125 as a spare.

**D-2 (unit M / WP-20 design input). No package states the `β` bound in the form `closure.py:22` needs.**
`alpha_ode` needs `|β| <= (β₀ + β₁|α|)√Λ + β_F F_n + QBL·Λ + STRIP_BETA_R2`. `EIS.ModBounds` is the *U-3 state form*
(`BTs` with `SF_beta_3·sup|v″|`); it implies the constant form only if `sup|w‴| <= 7.2e-3` on the strip, which is no
box member (R-2 removed that hypothesis) [exact, `const_compare.out`]. So the modulation package must export a second,
R-2-form bound: `|β| <= (β₀ + β₀^d + β₁|α|)A + Q_B (A + W₁ + B)² + β_F F_n(|α|) + STRIP_BETA_R2` under `ValidityBox`
(which *is* in `B1cBox.valid`: `|w|, |w′|, |w″| <= 0.02` on the strip, `|α| <= 5e-4`), i.e. `mod_sups.py:5`.
Then two small lemmas: `A <= √Λ`, and `(A + W₁ + B)² <= qblSup·Λ` from `W₁² <= A(B + c₁A)`. For the second, the true
sup is about 102631.870 against the literal 102637.0988: room 5.1e-5 relative [est, `qbl_gap.out`], enough for a Lean
proof. `qblSup` cannot be padded instead: `a_end` sits 1.17e-12 below `a*` and a 1e-6 change of `qblSup` moves it by
more [est].

**D-3 (literal alignment).** Of the eight shared α-equation constants, `beta0dlead` and `qb` in `Cells/Table.lean` are
*below* the `EIS.eiC` literals (7.1002839291731438e-10 vs 7.100283929173144e-10; rel 2.8e-17 and 5.4e-17; both above
the certificate double) [exact]. A bound proved with the `eiC` literals therefore does not give the `AEq.ac` form.
State the D-2 field with the `AEq` literals (or the raw doubles), or regenerate `Table.lean` with the `eiC` literals
(effect on `a_end` about 1e-21 relative [est]; needs `gen_cells` + `tableCheck` rerun).

**D-4 (WP-28).** `totS` concrete = `rhs_pn`: (i) measurability / local boundedness for `G_int`; (ii) the Lean
majorants take `W₁, W₃, V₁, V₃` and the sups as arguments, the verifier substitutes interpolation bounds, so the
identification needs monotonicity in those arguments (incl. any appearance in `NEG`); (iii) `JointScaling` as a
theorem (R-2 of R_WP22S, still open).

**D-5 (WP-24 interface).** `I3p` is stated with `μ(FLUX0 + ε_I FLUX2)` exactly, `TrajHyp.energy` with
`F0 = (1 − 1e-12)·` that. The bridge uses `s′ = s − 1.3122e-33` and needs `S′ <= s′`, which `I3p` (abstract `S′ <= s`)
does not give: WP-24 must export the numbers (`s = 1.039e-21`, `S′ = 1.055e-28`: large room), or `F0` drops the factor
(the reviewer's D-6: it is insurance only).

**X-1 (for the WP-20 review, not WP-22).** `E02S` `LAMTabs := 0.2561532224577463` (16-digit decimal, tagged
`dir=exact`) and `Cells` `lamtRes` (the exact double) are different reals, 9.4e-19 apart; `NumSpectral.lamt :
D.lamt = −LAMTabs`. Both satisfy `<= −lamtAbs`, so `alpha_ode_of_modulation` applies either way, but `lamtRes_le`
cannot be used with the E02S field as is, and only one of the two can be "the λ̃ the certificates were built for".

**F-2 (records).** One sequential run of all 14 files with source sha256 in the log (the final sequence has 11);
then `Cells/All` into an `All*.lean`, `lake build` (lakefile `autoImplicit=false`), commit (Micah). `Transfer.lean`
has 9 "push_cast does nothing" and 3 unused-variable warnings; clean up.

**F-3 (small).** Guards for `handoff_fits`, `lamtRes_le` (the only `decide +kernel` results not under a guarded
theorem). Unused `TrajHyp.s_pos` may stay.

**Carried over, still open (R_WP22S R-2, R-4):** `JointScaling` a hypothesis; pinning of `r2_strip_ibp.json`,
`e2_consts.json`, `tail_cert_log.txt`, `qbl_sup`; text items F-2, F-5, F-6 of the WP-22-S report.

Not checked: the Lean compile itself; the B&B claim (`CellsCert`, kind `b`); `gen_cells.py` line by line (its output
was checked); the proofs of `Reflected`, `MarchStep`, `Tail` line by line (kernel-checked per the logs; statements
read); E02S / U1P internals (both are still being edited).
