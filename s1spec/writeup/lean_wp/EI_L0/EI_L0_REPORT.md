# EI_L0 report: the E_I lemma at level 0, assembled (WP-21 join)

Nov 26, 2026. Repo `C:\Users\micahw\agents\lean\CWFlow`. Everything is in 4 new files in `CWFlow/Hairclip/EI/`
(namespace `CWFlow.Hairclip.EIJoin`, 1025 lines). Nothing else was edited and nothing was committed.
Log: `EI_L0_LOG.md`. Compile logs: `logs/raw_*`, with the source sha256 at the start and end of each run.
Snapshot: `snap/` with `SHA256SUMS`.

## Result
**`EIJoin.ei_level0 : EIS.EI_level0_statement`** is proved. The statement is used exactly as written; no statement
was changed.

Also proved:
- **`ei_hair_level0`**: the first (level-0) conjunct of `EI_hair_statement`, at `eiC`. Its hypotheses are `NumEI`
  and `eiArith_eiC`.
- **`ei_hair_of_level2`**: any proof of the level-2 conjunct, combined with level 0, gives `EI_hair_statement`.
  Only level 2 (WP-21c) is still missing.

Axioms of all three are `[propext, Classical.choice, Quot.sound]`, checked with `#guard_msgs`.

| file | sha256 | content |
|---|---|---|
| JoinReg.lean | 2d0dc9c4… | `comp_reg`: a `C¹` function `G` of finitely many jets, each jet having a derivative bounded off `B`, gives `(G∘J)′` bounded and measurable, hence interval integrable. Applied to `nlow_reg` (`N_low`, 13 jets) and `phiF_reg` (`Φ_F`, 11 jets). The `u₀⁽⁵⁾` bound comes from `EIReg.s5b`. |
| JoinT123.lean | 64f83345… | `t1_C`, `t3_C`, `t2_C`: K6's generic `T₁`, `T₃`, `T₂(IR)` at a general `C` (the K6 hair theorems use `NumK6` literals). `coefC` bounds the `c` tables through the `kU` fields. `AF_nonneg` and `BF_nonneg` are derived from the fields at `x = 10.25`, where `A_z = B_z = 0`. |
| JoinSplit.lean | 7a649c68… | `pointwise`: `W v v_τ = pL − pC + p6 + p3 − p4 + pN + pP + pM` off `B`, using Leibniz `v‴` and `v⁗` (`(Lw)′ = L₁g + c₀′w`, `ζL₁g = L₁v − [L₁,ζ]g`, `N = cw⁗ + N_low`). Also: integrability of all 8 pieces and of `W v orMod`; `ζ^{(j)} = zP_j` on IR°; `ζ^{(j)} = 0` on `Z₁°`. |
| Level0.lean | d8adb887… | the zone bookkeeping, `I0_eq` (`I₀ = I0T23 + V₀R_Q + rowZ1 + rowIR + V₀C_{0W} + I0modB`, by `ring`), and the final `linarith`. |

## Pieces used (unchanged)
- K6: `t1_level0_mu`, `t3_level0`, `t2_IR_hair`, `rho_IR_le_half_line`.
- WP-21a: `t4_level0`, `t5_split`, `t5IR_level0`, `t5Z1_level0`, `t6_level0`, `hasDerivAt_cAt`, `dtot_cC`, `dU1_cC`.
- WP-21b: `mod_level0`, `orRest_split`, `mod_split`, `hasDerivAt_MAt`, `hasDerivAt_EAx`/`EBx`, `contOn_t*`.
- WP-21d: `sups_tier3` (`|w″| ≤ s_{g1}`), `reg_jet4_v`, `v1_formula`, `v2_formula`, `zeta_jet_bound`.

## WP-21b open items
- **Integrability of `ζΦ_F′`: closed** (`phiF_reg`, by the suggested route of bounded fifth derivatives).
- **`I0modB` = WP-21a's `EI.I0mod`: closed by `rfl`** (`I0modB_eq`).
- **Integrability of `N_low′`, the hypothesis `IntervalIntegrable f₁` of `T5_split_statement`: closed** (`nlow_reg`).

## Remaining hypotheses of `ei_level0` and where each is discharged
These are the hypotheses of `EI_level0_statement` as written. No hypothesis was added.

1. **`NumEIW S C`, `NumEIT S D B C`**: the certified pointwise fields (`@cert`, all pinned, `numerics_table` 0 FAIL).
   - Kept as hypotheses: kernel checks of the branch-and-bound certificates are not planned.
   - The V-1 sliver caveat (R_K6 §5, RC1 §2.4) applies to the IR, Gårding and ZA/ZB table fields. It is a records
     item, and Micah has not yet decided on the sliver stage.
2. **`EIArith C`**: discharged at `eiC` by `eiArith_eiC`, which `ei_hair_level0` uses.
3. **`σ_tip ∈ [−2.25, −2.249]`**: certified in `c1_cut_sups.py:21`. Still to be discharged as a profile numerics
   field of `Shrinker` (WP-13/Numerics).
4. **`EIReg D B w`**: U-1 regularity, minimal form. To be discharged from WP-19-S's U-1 class and WP-15b (chart
   regularity) at the bootstrap (WP-24/28).
5. **`SupHyp w P`**: the meaning of the base sups. It is discharged trivially by taking `P` to be the true sups;
   the bootstrap/verifier link is WP-20/22/24.
6. **`EIBox S α w`** (B-a)–(B-d), (B-f): bootstrap members (WP-9 `B1cBox`/`ValidityBox`), to be discharged in the
   bootstrap closure (WP-24).
7. **`BeBox C w`** (B-e): Lemma S(A) interface (I2), from WP-23 (`SA/`).
8. **`ModBounds`**: the modulation lemma, `|(a,b)| ≤ AB`, `|β| ≤ BT_x + BT_c` (WP-19/20, `Num.Mod`).

## Notes
- **Generic `C`.** K6's literal theorems (`NumK6.CTables`, `T2IR`) were not usable for a general `C`, so they were
  re-instantiated from K6's generic lemmas.
  - Signs needed for this: `cbar ≥ 0` comes from `|c| ≤ cbar`. `AF, BF ≥ 0` come from the fields at `10.25`. No new
    hypothesis was needed.
- **Cost.** About 1.5 agent-h, 10 compiles, `lq.sh` one at a time at 4000 MB.
- **Checks.**
  - `int_lint`: 0 hits in 4 files.
  - Token scan: 0 hits.
  - `import_closure`: all 4 files are LIGHT (≤ 2921 MB); heavy = [].
  - `numerics_table --strict --require-pin`: 413 OK, 0 FAIL, 0 unpinned. There are 19 UNREADABLE rows: the known
    legacy rows (`Numerics.lean` etc.), none of them in my files, which contain no `@cert` tags. They make the
    tool's exit code 1.
- **Not done.**
  - Level 2 (WP-21c).
  - Independent review of the new statements `EI_hair_level0_statement` and the helper theorems.
  - Adding the files to a `Hairclip/All*.lean` and running a `lake build`.
  - Commit (forbidden by the task).
