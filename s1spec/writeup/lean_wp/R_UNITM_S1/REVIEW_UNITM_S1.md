# REVIEW_UNITM_S1 (RM1): unit M stage 1, the modulation algebra in Lean

29 Nov 2026. Fable, independent review. Read-only on the proof tree, on Lean and on `UNITM_S1/`; files only in this
directory. No Lean was compiled. Python only (nice 19, < 800 MB). Labels: [cert] exact-rational or arb recheck of mine;
[read] read off code; [hand] derivation of mine, not machine-checked; [est]. Nothing here says step 3 is closed.

Target: `UNITM_S1/snap/` = live `CWFlow/Hairclip/ModM/` (15 files, all byte-identical, SHA256SUMS verifies).

## Verdict

**GO WITH FIXES.**

- **Continue stage 1: yes**, after M-1 and M-2 (two missing hypotheses in `ModHyp`; a few lines each).
- **Start stage 2 (`NlPair`): only after B-1** (one clause of `NlPairV` is not backed by the certificate and is probably
  false as written; the fix is small and does not change any number).
- The algebra itself is sound: every one of the 1656 `ModArith` facts holds in exact arithmetic [cert], the rooms equal
  the report's, the ingredient literals are outward of the certificates [cert], and the exports are proved against the
  real consumer types (`EIS.ModBounds`, `Cells.AEq.ac.beta`).
- F-E needs **no recertification of numbers**: the E-matrix certificate is valid verbatim with `|w| ≤ 0.02` on the strip
  [cert, this review]. A small recorded check and a restated box are owed.

## 1. Items

### Blocking for stage 2

**B-1. `NlPairV`, the (a, b) Gram clause has the wrong sign structure.** `Core.lean:121–122`:
`(y₁λ₀ + y₂λ₁)² ≤ (m_a² y₁² + 2·offab·(y₁y₂) + m_b² y₂²)(αA)²` for all `y₁, y₂`.
The certificate gives `offab = ∫ρ |κ_a||κ_b|` (`ibp_run.py:46`, magnitudes), i.e. only `|T₀₁| ≤ offab` for the true
cross term. For `y₁y₂ < 0` the clause claims more than is certified. It is true only if the true Gram of the two
α-linear densities is `⪯ [[m_a², off],[off, m_b²]]`, which needs `T₀₁ ≈ +off` (`off = 4676.9`, `m_a m_b = 4842.4`): at
`y = (m_b, −m_a)` the right side is `2 m_a m_b (m_a m_b − off) ≈ 1.6e6`, while the left side can reach `≈ 9.4e7` if the
correlation is negative [hand]. The chain itself uses only `λ_max`, which does not depend on the sign
(`ibp_final.py`, `lam`). Lean's only consumer is `Final.la_vec` (and `Assemble.la_bounds` at `y = e₁, e₂`).
Fix (either): `2 * C.offab * |y1 * y2|`, or `∃ t, |t| ≤ C.offab ∧ ∀ y1 y2, … 2 * t * (y1 * y2) …`. The second keeps
`la_vec` as it is (`quad2_le` with `q := t`). Three occurrences (`Core:122`, `Assemble:224`, `Final:62`); regenerate
and recompile from `Core`. No constant changes.

### Must fix inside stage 1

**M-1. `ModHyp` has no forcing-norm hypothesis.** The exports need `‖χΦ_F‖_ρ ≤ F_n(|α|)` (`hFn` in
`Exports.lean`). That is `EIS.NumEIT.FN` (`EIS/NumT.lean:297`); `ModHyp` contains `NumMod`, `NumSpectral`, `NumE0T`,
`NumE0N` only, and none of them has it. As written, `modBounds_statement`, `modBoundsR2_statement`,
`modFine_statement` are not provable. Add `numT : NumEIT S D B eiC` (or the one field).

**M-2. `ModHyp` has no core jet box for `w′`.** `NlBox` needs `|w′| ≤ 0.02` on `[0, x_χ0]`. `ModHyp` gives `w′` on
`[0, 16.25]` (`jet16`) and on the strip (`valid`), nothing on `(16.25, x_χ0)`. `SupHyp w P` does not help (`P` is
unbounded). Add `∀ x ∈ Icc 16.25 S.xChi0, |deriv w x| ≤ 0.02` (consumers have it: `EIBox.Bc`, `B1cBox.d1`).
With M-1 and M-2 I found no other missing hypothesis for `StatePieces` [read].

**M-3. F-E: restate `EBox` in two zones; the certificate already covers it.** `lem_integrals.py` uses one global
`α_g ≥ ag_min = 1 − kpsi − kmax·0.01`. On the 300 strip boxes of the same certificate, `sup|k| ≤ 1.09e-19`, so
`|k|(|u₀| + 0.02) ≤ 7.2e-20 ≪ 1 − ag_min = 0.016944` [cert, `tools/fe_strip_k.py`, `out/fe_strip_k.json`]. Every
integrand bound of the script therefore holds with `|w| ≤ 0.01` on the core and `|w| ≤ 0.02` on the strip. No constant
moves; the report's "×1.016 / ×1.032" is not needed.
- Restate: `EBox := |α| ≤ 1e-3 ∧ (∀ x ∈ [0, x_χ0], |w| ≤ 0.01) ∧ (∀ x ∈ [x_χ0, x_χ1], |w| ≤ 0.02)`. Consumers can
  supply this (`JetBox16`, `B1cBox.d2a` on `[16.25, 31.25] ⊇ [16.25, x_χ0]`, `valid.strip`).
- A Lean derivation from the present pairing-level fields is **not** possible (the field is opaque in `w`). With the
  fixed-function form of M-4 it is: one field `|k|(1e-3|ψ̂₃| + 1e-6|ĥ₂| + η(x)) ≤ 1 − ag_min`, `η = 0.01 / 0.02`.
- Owed record: the strip check as a small pinned addendum (seconds of compute; a new stage, so Micah's OK), or folded
  into the pin stage R-7.
- Until this is done the exports cannot be applied by any consumer (none has `|w| ≤ 0.01` on the strip).

**M-4. G-e and G-f as pairing-level fields: honest and true, but not certificate-shaped.**
- True [hand]: `A₁(u) + w = −u₀ + (u₀′ + w′)q/α_g`. The α-part is bounded pointwise by `|α|(u0a + |q|u1a/AGM)` (this is
  the integrand of `e1_j`), the `w′` part by Cauchy–Schwarz on the core (`Pq1_j·W₁`, `χ = 1` there) and by the sup on
  the strip (`ISq_j·S₁`). The `Pq0`, `ISqk` terms are nonnegative extras. Same for `B₁`. G-f is `Σ κ_{j,i}S_i` term by
  term; the R-2 form is one integration by parts (`r2_strip_ibp.py`, `κ′_{j,0}, κ′_{j,1}` unchanged, `κ′_{j,3} = 0`
  [cert: equal in the JSON]).
- Not acceptable as a final `Num` field: a field must be what a script certifies about fixed functions. These fields
  hide Cauchy–Schwarz, the core/strip split and integrability inside a hypothesis. Keep them as stage-1 interface;
  M1b must replace them by fixed-function integrals plus Lean proofs before stage 1 is called done. For the R-2 form
  M1b needs `f₃ ∈ C¹` on the strip (design R-5; `ModHyp` has only `Continuous D.f3`).
- G-b (`∃ G′` in the box) and G-c (with integrability): faithful, true, non-vacuous. Witness = the true projected
  Gram; box recomputed by me from `gram8_g1s4.json` with my own interval code, inside the Lean box [cert]. Same
  adjoint identity as `q2lead`.

**M-5. E0/E2: the target statements do not exist yet, and `ModFine` alone is not enough.**
- `E02S.E0_mod_statement` / `E2_mod_statement` are generic in `CE, C` and assume `E02Common` (with `ModBounds` as a
  hypothesis); they have no `NumMod`, `NumModE0`, `NlPair`. Unit M cannot prove them "unchanged". Write the hair-form
  statements under `ModHyp + NumModE0` and review them before M3.
- `modFine` lumps the E-loop into `BETA1|α|A` (`66.5·n₁₂₃ ≈ 437` against `N(α_E) = 38.67`). The E0 lemma needs the
  exact loop term, so M3 must work from `Assemble.xsys` and the piece bounds, not from the export. The pieces are
  there; say so in the plan.
- `NumModE0.h2c` is one-sided (`⟨χĥ₂, f₃⟩ ≤ h2chi`). The certificate gives `[0.01511, 0.01688]`; state `|·| ≤ h2chi`
  or the box.

**M-6. `contSet_modBound_statement` is a schema, not a statement.** For free `cbar` it is false (take `cbar = 0`).
Also `ModHyp` already contains `E0Box` (`|α| ≤ 2.5e-4`), so `amax` is idle. What is true:
- The design's claim (§9) that `modBoundsR2` holds under `ValidityBox` only is wrong: `NlPair` needs the core jet box
  and G-e needs `|w| ≤ 0.01` on the core. Weighted norms give no pointwise control near `x ≈ 31`. So the closed set
  `𝔅` must carry these boxes too.
- F-U: `ContSet` is generic in `𝔅, cbar, αmax` (`U1/ModStatement.lean:122`, `modulation_c_of6`). Use
  `𝔅 ∩ {|α| ≤ 2.5e-4} ∩ {boxes}` with `αmax = 2.5e-4`; the solution stays in it (`B1cBox.alpha`). No recertification
  of `F_n` to `5e-4` is needed. The three other consumers already have `|α| ≤ 2.5e-4` (`EIBox.Ba`, `E0Box`, `B1cBox`).
- Give `cbar` as an explicit expression in `Bbar`, and add `ContSet.sub` (`det ≠ 0`) and the `AMod ↔ ModEq` bridge to
  the list.

### Records

- **R-1. G-b box provenance.** The six tags point at `UNITM_G0/out/mod_replay_run1.json` with `kind=c`. A gate replay
  under `writeup/` is not a certificate. Make it a small export stage (exact Schur complement of `gram8`, args block)
  in the pin stage. Eight composite literals (`g13`, `g23`, `r0`, `r1`, `g33L` ends) are sums of two certificate values;
  `numerics_table` checks only the first. `tools/ingredients_recheck.py` checks them all [cert, 0 failures].
- **R-2. F-T: yes, apply upstream.** The copy differs from `numerics_table.py` by exactly the `-?` in the def-literal
  regex [diff]. The comparison code is sign-correct (signed Fractions, slack `1e-12·|b|`). Official: 14 FAIL, all
  negative literals; signed copy: 0 FAIL [run]. Add one unit test with a negative `dir=down` and `dir=up` row.
- **R-3. F-C1, F-C2 are real** [read]: `ibp_final.py:63` (`dlead` with `tauA0` only) and `:57` (`sQ` without `n3, n4`).
  The Lean fixes are correct by construction (the bounds are proved from the pieces). Sizes: F-C1 costs 1.04e-2 of the
  `BETA0_dlead` room (1.98e-2 → 9.4e-3), F-C2 is below 1e-6. No coded constant changes. Owed: an erratum line for the
  chain. The gate replicated the chain's formula and did not see this.
- **R-4. Small.** `LOG.md` times (01:30 … 06:00) are later than the file times (≤ 00:59) and than this review
  (01:12): they are not real. `E0Facts.lean` has no `rc=0` log line (its olean is newer than the source and `All`
  compiled after it). Stray `ArithTest.olean` in the build directory. `Pieces.lean:13` lists `lin3_of`, which does not
  exist. `LOG.md` says 1424 facts / 10 parents; the files have 1656 / 12.
- **R-5.** Pin stage R-7 (143 files unpinned).

## 2. The statements, one by one

| statement | faithful | true | non-vacuous | certificate | note |
|---|---|---|---|---|---|
| `NumMod` G-a | yes | yes | yes | gram8, psi3ip ± SP, pair_f3, lyap [cert] | `g33L` unused (harmless) |
| `NumMod` G-b (`∃ G′`) | yes | yes | yes | gram8 Schur box [cert]; R-1 | |
| `NumMod` G-c | yes | yes | yes | `eps1` | duplicates `NumSpectral.u3res`; merge later |
| `NumMod` G-e, G-f | as interface | yes [hand] | yes | lem_integrals, r2_strip_ibp | M-3, M-4 |
| `NlPairV` remainder clauses | yes | – (stage 2) | yes (`w = 0`) | run_n8, mod_ibp [cert literals] | cubic and strip linearisation = `r2_strip_ibp.py` / `ibp_final.forms_of` term by term |
| `NlPairV` Gram clause | **no** | doubtful | – | not backed | **B-1** |
| `NlPair`, `NlBox` | yes | – | yes | `final_5e-4.json hypotheses` [cert: equal] | true `H` is inside the certificate's `H` box (lemma `G₃₃`), and the run uses interval `H`, so the true `H` is covered |
| `NumModE0.qfull` | yes | yes | yes | bloop `Qfull` config `(−1, +1, c₁₃, c₂₃)`, box vertices | sign form re-derived by me from `MAt`, `A1`, `B1`, `msOf` [hand]; agrees with the gate |
| `msOf` signs | yes | – | – | – | checked against `ModEq`, `wRHS1`, `MAt`: `sys0..2` is exactly `ModEq` split [hand] |
| three export statements | forms yes | **not provable as written** | – | – | M-1, M-2 |
| `contSet_modBound_statement` | no | no (schema) | – | – | M-6 |

`NlPair` uses `gvOf S D (0,0,0)` and `msOf … 0 0 0 …`: fine, `Psi_i` and `H` do not read those fields
(`nlpairV_of` is a definitional transfer).

## 3. Numbers

- `tools/arith_recheck.py` (own parser, Fractions): all **1656** `ModArith` fields hold at `modC`, `eiC`, `e02C`;
  failures: none [cert]. Rooms: qbl 5.0946e-5, SF_ab_al 9.040e-4, SF_beta_al 9.165e-4, FNEED 9.461e-4, NEEDE 1.3614e-3,
  HOB 4.36e-3, CAB0 4.83e-3, QAB 7.61e-3, BETA0_dlead 9.42e-3, PI3T 1.57e-2, DAB 4.95e-2. Equal to `precheck.json`.
- QB and q_joint are LDLᵀ facts consumed by `copos_of_ldl`; they are among the 1656. Their rooms (9.03e-3, 1.98e-3)
  equal the gate's Hadeler values.
- Against the gate (`mod_replay_run1.json`): `H` boxes, `c_F`, qbl, QB, q_joint, SF_*, STRIP_*_R2 agree to the printed
  digits. The E0 nodes differ only because stage 1 uses the proved `s⁻¹ ≤ 31.5308` where the gate used the literal
  `H33 = 32.1486` (e.g. `c₂`: 41388.67 / 42199.64 = 0.98078 = ratio of the two) [cert]. `N(α_E) = 38.6704 ≤ 38.7232`.
- `tools/ingredients_recheck.py`: G-a composites, G-b box, E-matrix, κ and κ′, NlPair core and strip literals,
  `NlBox` = certificate hypotheses: 0 failures [cert].
- Generators: `gen_assemble.py`, `gen_final.py` rerun into this directory give files byte-identical to the snapshot
  (the stage's double run covered only `gen_modm.py`).

## 4. Consumers

| consumer | export | enough? |
|---|---|---|
| `EIS.ModBounds` | `modBounds_of_pieces` | yes (exact type). Still owed: `S_r := min(P.·, 0.02)`, `vOf w = w′` on the strip, M-1, M-2, M-3 |
| `Cells.alpha_ode` | `modBoundsR2` + `qbl_le` + `beta_cells` | yes (proved into `AEq.ac.beta`); `interp_statement_proof` and `energyE_le_Lam` exist for the two side hypotheses |
| E0 / E2 | `modFine` | no by itself; M-5 |
| `ContSet.modBound` | – | M-6; `|α| ≤ 2.5e-4` by shrinking `𝔅` |

## 5. "Left" list and the stage-2 plan

Missing from the report's list: B-1; M-1; M-2; the two-zone `EBox` and its recorded check; the strip-sup links from
`SupHyp` (`S₁..S₃` against `vOf`); hair-form E0/E2 statements; the corrected ContSet statement with `sub` and the
bridge; `f₃ ∈ C¹` on the strip for the R-2 derivation; the G-b box export; the chain erratum for F-C1/F-C2.

Stage 2 is sound after B-1. Points to keep [read]:
- the run evaluates with interval `H` and an α-ball, so fields may be stated with the true `H` and any `|α| ≤ 5e-4`;
- core norms are those of `w` where `χ = 1`, so `A, W₁, B` of `w̃` dominate them;
- `A, W₁ ≤ 1e-3` in `NlBox` are not used by the pairing (harmless);
- start with the Fable design M-S2 and a replay gate that compares the Lean-shaped G-g definitions with `ibp_gen`
  on random states (as WP-21-S did), and decide the export stage there (Micah's OK if needed). `E02S/NlIBP*.lean`
  can be reused.

## 6. Hygiene

| check | result |
|---|---|
| snapshot = live (15 files), `SHA256SUMS` | pass |
| `int_lint`, `int_plus_lint` | 0 hits / 15 files |
| forbidden tokens (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `set_option`, `unsafe`) | none |
| guards | 49, all `[propext, Classical.choice, Quot.sound]` |
| compile logs | `compile_all_final.log` rc=0 for 13 files, `All` rc=0; `E0Facts` no log line (R-4) |
| oleans | all newer than sources, in dependency order |
| generator double run | `gen_modm` recorded; `gen_assemble`, `gen_final` reproduced here |

## 7. Tools and outputs (this directory)

- `tools/arith_recheck.py` → `out/arith_recheck.json`
- `tools/ingredients_recheck.py` (stdout)
- `tools/fe_strip_k.py` → `out/fe_strip_k.json` (imports the certificate's own box generator read-only; 300 strip boxes)

Not checked: the Lean proofs line by line (compiled by the author, not by me); the parts list of `N(α)` against the
E0 lemma text (M3); the derivation behind the certificate scripts themselves beyond what is cited above.
