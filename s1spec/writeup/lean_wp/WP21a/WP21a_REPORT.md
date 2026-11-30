# WP-21a report: E_I level 0, the remaining terms (T4, T5 on Z1 and IR, T6)

Date: Nov 26, 2026. I resumed the agent that was stopped on Nov 25. The log is `WP21a_LOG.md`.
Plan row: `PLAN_CORE_v2.md` WP-21a. Text: `ei_lemma_v4c_v44.tex:132-135`.

## Result
Everything in this package is proved in Lean. There are no `sorry`s and no extra axioms; every main theorem depends only on `[propext, Classical.choice, Quot.sound]`, checked with `#guard_msgs`.

| theorem | statement (`EI/L0Statement.lean`) | file |
|---|---|---|
| `t4_level0` | `∫_IR W v (−cK₄ − c′K₃) ≤ V₀ R_Q` | `EI/L0T4.lean` |
| `t5IR_level0` | `−∫_IR (Wζv)′N_low ≤ rowIR` (the IR summand of `EIS.I0`) | `EI/L0T5IR.lean` |
| `t5Z1_level0` | `−∫_{Z₁} (Wζv)′N_low ≤ rowZ1` (the Z₁ summand of `EIS.I0`, under `BeBox`) | `EI/L0T5Z1.lean` |
| `t5_split` | (I10) with the zone rule: `⟨v, ζf₁⟩_W` = −(IR + Z₁ + OR integrals of `(Wζv)′f`) | `EI/L0T5Split.lean` |
| `t6_level0` | `⟨v, ζc₀′w⟩_{W,[10.25,57]} ≤ V₀ C_{0W}` (proved before the stop) | `EI/L0T6.lean` |
| `wp21a_level0` | the conjunction of all five | `EI/L0All.lean` |

- **Statements.** The piece statements were written by the previous agent in `L0Statement.lean` and were not changed. Their right sides are copied verbatim from `EIS.I0`. Nothing in `EIS/` was edited.
- **Constants.** All constants come from fields of `NumEIW`, `NumEIT` and `EIArith`. The L0 files add no numeric literals, so `numerics_table` has no rows to check for them.
- **Fidelity.**
  - **IR and Z₁ rows.** The proofs follow the text exactly, monomial by monomial:
    - on Z₁, `w′ = v`, `w″ = v′`, `w‴ = v″`;
    - `|w″| ≤ s_Z`, from `s_{I2}` on [16.25, 34.25] and from (B-e) with `y ≥ 32` on [34.25, 57];
    - `|d₀₀₀| ≤ A₀|w| + A₁|w′|` by the mean value theorem on the symmetric boxes;
    - the A₀ part uses the Hardy pair `hd_A0`;
    - on IR, `(W/ρ)^{1/2} ≤ RWR`.
  - **No text/verifier mismatch was found.**

## Files (new or mine)
All are in `C:\Users\micahw\agents\lean\CWFlow\CWFlow\Hairclip\EI\`, 15 files and 1889 lines in total:
- 646 lines are new in this session: `L0Nlow`, `L0T5Common`, `L0T5Split`, `L0T5IR`, `L0T5Z1`, `L0All`.
- `L0T4` and `L0Sum` were broken and are now fixed.

Snapshot: `snap/final/` with `SHA256SUMS`. Compile logs are in `logs/` (runs r4–r6 are the final ones).

## Changes to earlier L0 files
- **Mathlib API change.** `L0Sum` and `L0T4` did not compile because `add_le_add_right` changed in Mathlib. The final `gcongr` in `L0T4` was replaced by explicit bounds plus `linarith`.
- **Renamed four lemmas to avoid a name clash with WP-21d.** The `Sups*` files define lemmas in the same namespace `CWFlow.Hairclip.EI`, so the two packages could not have been imported together. Renamed:
  - `contDiff_zeta`, `hasDerivAt_zeta`, `iteratedDeriv_wTilde_of_lt` (in `L0Reg`);
  - `continuous_rho` (in `L0T4`).
  - Each now ends in `L0`. Backups are `snap/*_pre_rename.lean`.
  - Afterwards I recompiled the whole dependency chain: `L0Reg`, `L0Common`, `L0Coef`, `L0Sum`, `L0T4`, `L0T6`.

## Checks
- Every file: compiled with `lq.sh … 4000` one at a time, with source sha256 recorded before and after.
- Import lint: `heavy=[]` for every file.
- `int_lint.py`: 0 hits.
- Token scan: 0 hits, except `L0All`, where the only hit is the word "axiom" in a docstring.
- `numerics_table.py --strict --require-pin`:
  - `EI/`: 0 rows;
  - `EIS/`: 304 OK, 0 FAIL, 0 unpinned. The 3 UNREADABLE entries are prose tags that were already there.
- No commits were made.

## Notes for the reviewer and RC2
- **Effort.** About 1 agent-hour in this session, plus the earlier ~0.5 h, against the 5–10 h estimate.
- **Statement subsets.** The piece statements take a subset of the hypotheses of `EI_level0_statement`; `BeBox` is used only by the Z₁ piece.
- **Not assembled here.** Summing the pieces into `EIS.EI_level0` (adding T1–T3 from K6, T7–T12 from WP-21b, and the OR remainder `K₀^OR`) is left for a later step; `I0_split` is referenced in the `L0Statement` docstring.
- **V-1 sliver.** The V-1 sliver caveat (`R_K6` §5, RC1 §2.4) applies to the IR and ZA/ZB table fields used here. These are hypotheses (`NumEIT`), so it is a records item, not a Lean gap.
