# WP-21d report: derived sups (Nov 25–26, 2026)

**Status: done.** Everything is compiled per file with `lq.sh` (1 thread), with no sorry, axiom, native_decide, implemented_by or maxHeartbeats. `int_lint` reports 0 hits, `import_closure` gives heavy=[], and every guard reads `[propext, Classical.choice, Quot.sound]`. Nothing was committed.

## Files
All are in `CWFlow/Hairclip/EI/` and all are new. They total 1281 lines; hashes are in `snap/SHA256SUMS`.

| file | content |
|---|---|
| SupsCalc | generic calculus: iterated derivatives, Leibniz bounds, integrability off a finite set |
| SupsCut | ζ, χ: C³, C^n off the breakpoints, jet bounds, edge zeros |
| SupsReg | `EIReg` ⇒ Jet4 of v = ζw′ on [10.25, 60]; W v⁗² integrable; w̃ jets and boundary zeros |
| SupsInterp | **`interp_statement_proof : interp_statement`** (W₁, W₃, V₁, V₃) |
| SupsDerived | **`derivedSups_statement_proof : derivedSups_statement`**, i.e. `SupHyp w (supsV C (normsOf S w))`. This covers S0r…S2r, sI1r, sI2r, sw16, S0s, supv2 and Sall34. |
| SupsTier3 | `sups_tier3`: s_Z, s_OR, s_g1, s_G, S1z, S2z (the defs in `EIS/Expr.lean`) bound the true sups, given SupHyp, BeBox and EIReg |
| SupsClose | `t3_state_of` and `t2_IR_shape_of`: the hypotheses of `K6.t3_state` and `K6.t2_IR_shape` are discharged at the state |

## The target statements were not changed
`EIS/DerivedSups.lean` (94792064), `Expr.lean` (fab46ca3) and `Hyp.lean` (f3b98ce9) are identical to `RC1_FIX/snap`.

## Review needed
These are new statements that have not been RC1-reviewed:
- **`sups_tier3`**, in SupsTier3.lean. Its conclusion form is new: sup regions Z₁ = [xIR1, xOR0], OR, [xIR0, xOR1] and IR. Its definitions come from Expr.lean, which RC1 did review.
- **`t3_state_of` and `t2_IR_shape_of`**, in SupsClose.lean. They are instantiations: w_j = w^{(j)}, v_j = (ζw′)^{(j)}, and s_g1 = sg1 C P. `t2_IR_shape_of` adds the σ_tip enclosure [-2.25, -2.249] as a hypothesis.

## Records
- Compile logs: `logs/raw_*_resume26.log`, with the source sha256 at start and end. The earlier runs are `logs/raw_*_{1,2,3}.log`.
- `numerics_table --strict --require-pin` was run on the Sups files plus EIS (`logs/numerics_table_strict_resume26.log`): 304 OK, 0 FAIL, 3 UNREADABLE. The 3 unreadable rows are prose docstring lines (ConstS:10, ConstT:10, NumW:12). The Sups files contain no @cert tags.
- `nt/` is the earlier agent's scratch copy for numerics_table and is stale.
