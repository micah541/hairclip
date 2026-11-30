# WP-21b report: the modulation terms T₇–T₁₂ at level 0 and the L list

Status: **done**, Nov 26, 2026. The first agent worked on Nov 25, 08:40–09:10. It was stopped while ModT7 still failed. A new agent resumed on Nov 26 and finished in about 0.5 agent-h. The total is about 1 agent-h, against a plan estimate of 6–12 h.

## Result

The headline theorem is `CWFlow.Hairclip.EIMod.mod_level0` in `Hairclip/EI/ModLevel0.lean`. It has the hypotheses of `EI_level0_statement`, except `BeBox`, which it does not need, and it uses `ModBounds`. It proves

`⟨v, ζΦ_F′⟩_W + ⟨v, ζM′⟩_W ≤ I0modB C |α| N P + L0 C |α| N + ∫_{57}^{60} W v · orMod`.

- `I0modB` is copied verbatim from the T₈–T₁₂ summands of `EIS.I0`. It is the same expression as WP-21a's `EI.I0mod` in `L0Statement.lean`.
- `L0` is `EIS.L0`, unchanged.
- `orMod` is the modulation part of the `K₀^OR` integrand. `orRest_split` (proved by `ring`) shows `orRest = (non-modulation part) + orMod`.

No statement in EIS/ was changed. `1 − ku ≠ 0` and `1 − ku₀ ≠ 0` come from `kuBox_of` and `kuZero_of`, through `al_ne` and `al0_ne`.

## Pieces (all in Hairclip/EI/)

| Part | Files | What it proves |
|---|---|---|
| Calculus and decomposition | ModCalc, ModTables, ModDecomp, ModCont | ζM′ = t8 + … + t12 (`mod_split`, checked first by sympy in `tools/sym_mod_identity.py`); continuity of all the pieces |
| T₇ | ModT7 | `F_nW(V₁ + κV₀)` via the (I10) flux |
| T₈, T₁₀, T₁₁ | ModBoundsA | `T0`, `NAB`, `NP3 + 2|α|NH2`, `NP12` bounds |
| Shape norms and T₉ | ModShape, ModBoundsB | IR part `TC0·QUF·W₁²`; OR part kept |
| T₁₂ | ModT12 | `DQ0`, `DQ1`, `EA0` (G), IR `EA1·RWR·A`, Z₁ Hardy pair `hEA1`, `HEA1`; OR part kept |
| Assembly | ModLevel0 | deriv `EAx` = `EA1x`, deriv `EBx` = `EB1x` (true derivatives of the zone-table forms); `or_kept_eq`; the split of `|(a,b)| ≤ AB_x + AB_c` and `|β| ≤ BT_x + BT_c` into the I₀ and L₀ entries; sign facts for 15 constants, derived from the Num fields and EIArith (no new hypotheses) |

There are 10 files and 1929 lines.

## Checks

- **Compiles:** every file compiles with `lq.sh`, rc=0. The final logs are `logs/raw_ModLevel0_3.log` and `raw_ModT7_3.log`. The other files compiled on Nov 25; their dependency sources are older than their oleans (checked).
- **Axioms:** three `#guard_msgs` guards, on `mod_level0`, `or_kept_eq` and `t7_bound`, each `[propext, Classical.choice, Quot.sound]`. `mod_level0` depends on every piece.
- **Forbidden constructs:** no sorry, axiom, native_decide, implemented_by or maxHeartbeats (grep).
- **Imports:** `import_closure.py` puts all ten Mod* modules in the LIGHT class (heavy = []).
- **Lint:** `int_lint`: 0 hits in 10 files. One false positive in ModT7 was fixed by parenthesising the integral body.
- **Numerics:** `numerics_table.py --strict --require-pin`: 0 FAIL. The 19 UNREADABLE rows are the known legacy rows; none is in EI/Mod*. The Mod* files add no `@cert` literals; every constant is an `EIC` field.
- **Snapshot:** `snap/` with `SHA256SUMS`. ModLevel0 is c03c1f18… and ModT7 is 8765fabf….

## Open items and notes for review

1. **Integrability of ζΦ_F′ is not proved.** `t7_bound` holds in both cases, because when the integral is not integrable its value is 0 and the right side is ≥ 0. Because of this, `mod_level0` keeps the Φ_F and M pairings as two separate integrals. Splitting `pair0` = ⟨v, ζ(Lw + Φ_F + N + M)′⟩ into them is the assembler's job (WP-21 join), and it needs that integrability. A route: Φ_F′ is continuous off B and bounded, because EIReg bounds w⁽⁵⁾, ψ̂₃⁽⁵⁾ and ĥ₂⁽⁵⁾.
2. **Hand-off to the join:** `I0modB` should be identified with WP-21a's `EI.I0mod` by `rfl`/`ring` at the join. I did not import 21a's file, to avoid depending on files another agent is changing. The OR remainder `∫_{57}^{60} W v·orMod` is the modulation part of `K0OR` (see `orRest_split`).
3. **Reviewer, fidelity:** check that the T₉ OR part uses `gj w 0 = w′` and `Qu`/`Cu` with u = u₀ + w (done in `or_kept_eq`), and that the T₁₂ zone-table derivative forms DEA/DEB are the actual x-derivatives (proved, `hasDerivAt_EAx`/`EBx`).
4. **No commits were made.** The files are not in `Hairclip/All.lean`.
