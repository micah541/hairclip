# RM5: review of unit M, round M3 (F-2 wiring, hair block, E2_mod proved, E0 gate)

29 Nov 2026, Fable. Read-only review; no Lean was compiled. Target: `lean_wp/UNITM_M3/snap/` (= live files, hashes
below). Own files: `tools/stmt_diff.py`, `tools/gate_e0_cs.py`, `out/`. Labels: [read] source read, [run] script run
here, [cert] exact rational arithmetic on the Lean literals, [est] float estimate, [log] taken from the writer's
compile logs.

## Verdict: OK WITH FIXES

- Everything this round claims as proved is sound as far as a read can tell: the three exports on `ModHyp2`,
  `modHyp2_of_E02`, `E02_hair_block_of_mod`, and `E2_mod_hair` (a real proof of the unchanged statement).
- Nothing is blocking for the M3 deliverables. **Two items block the E0 proof as planned** (F-1, F-2) and one
  changes how its last step must be written (F-3). They should be settled before more E0 Lean is written.
- Step 3 is not closed by this round, and the report does not say so.

## Items

**F-1 (before the E0 proof; statement level). The "exact α-lead" split of the E-loop is not available from the
hypotheses of `E0_mod_hair_statement`.**
- Plan 1a needs, for the `f₃` column, `e₀₂ = −α⟨g_A, f₃⟩ + (α² remainder) + (w-part)` with the w-part bounded by
  `Pq1_2·W₁ + Pq0_2·αA + ISq_2·S₁ + ISqk_2·αS₀` (and the same for `e₁₂`).
- `ModHyp.num : NumMod` has only the lumped pairing fields `EA2`, `EB2`:
  `|⟨χA₁(u), f₃⟩ + ⟨w̃, f₃⟩| ≤ e1_2·|α| + (w-part)` (`Statement.lean:155–165`, `eRow`). The lead and the w-part
  cannot be separated from that (subtracting the `w = 0` instance leaves `2·e1_2·|α|`). `NumModE0` has only
  `qfull`, `h2c` [read].
- The Cauchy–Schwarz substitute from `dAB_pt` gives `C_{A1}·‖f₃‖ = 32·0.01948 = 0.623` per unit `W₁` against the
  certified `Pq1_2 = 0.0935` (×6.7) [cert values, est product]. `QB` is fitted to the certified size by the
  copositive check `cpQB_*` (`Arith.lean:1065–1069`), so the crude bound will not fit [est].
- The sharp bound is derivable from the fixed-function fields `NumModFF.pq1/pc1/isq/isc` at `j = f₃`
  (`FFields.lean:79`), by a lead-exact variant of `FFDerive.EA_of_FF`/`EB_of_FF`. `NumModFF` is not a hypothesis of
  `E0_mod_hair_statement`, `ModHyp` or `ModHairNum`.
- So the writer's "all inputs exist" is not right. Fix (new files): either add `NumModFF S D modC` to a new
  `E0_mod_hair2_statement` and to `ModHairNum` (fits task 4, which puts `ModHyp` on `NumModFF` anyway), or add one
  pairing-level lead-exact field. Then `E02_hair_block_statement`/`E02_hair_block_of_mod` need a `2` version (a few
  lines). Decide this before the second gate.

**F-2 (before the E0 proof; gate). `rA1`, `rA2` have no meaning field.**
- The α² remainders `rA1 = 0.3082`, `rA2 = 0.0880` (`bloop.json alpha2_remainders`) occur only as `ModC` literals
  inside `ModArith` (`rn_sq`, `Nc1_ub`, `Nc2_ub`, `LOOPC_ub`). No `Num*` field says
  `|⟨χA₁(u₀) + αg_A, f₃⟩| ≤ rA1·α²` [read, grep].
- Lean-derivable substitute: `RA2·nf3 = 0.5240`, `RB2·nf3 = 0.1071` (`NumE0N.ra2/rb2`, `NumMod.nf3`).
- Gate rerun with these on the `N3P` route (`tools/gate_e0_cs.py`, `out/gate_e0_cs.json`) [cert]:
  - `LOOPC` passes, room 1.72e-2;
  - **`N(α_E) ≤ NEEDE` fails: 38.74900 > 38.72316** (−6.7e-4 relative);
  - `Π₃ᵀ + (N(α_E) − 25)α_E ≤ PI3` passes, room 0.1499 relative.
- Consequence: with the Cauchy–Schwarz remainders the E0 proof must go to `PI3` directly and must not pass through
  the literal `NEEDE` (so not through `E02Arith` conjunct 1 either). Alternative: a certified field for `rA1, rA2`
  (new Num hypothesis). Either works; the direct route needs no new hypothesis.

**F-3 (before the E0 proof; plan). The `Q_full` box term is a constant in `N(α)`, not an α-linear term.**
- `ModArith.Nc1_ub` carries it as `exn·Ylead·N3Pi/0.00025` inside `c₁`. The true cost is
  `n₃,₁₂₃·exn·Ylead·|α|A²`, i.e. a constant `1.181e-3` in `N(α)` (`UNITM_G0/G0_REPORT.md` §4) [read, cert value].
- So the literal polynomial `Nneed(α)` is below the true `N(α)` for `α < α_E`, and `E0Facts.Nneed_step` applied to
  `Nneed` does not bound the true term.
- The final inequality is still true: the true `N` is nondecreasing and equals `Nneed` at `α_E`, so
  `(N(α) − M_α)α ≤ (N(α_E) − M_α)α_E`. The successor needs its own `N_route(α) = c₀′ + c₁′α + c₂α²` with this term
  in `c₀′` and a monotonicity lemma for it (F-2 changes `c₁′`, `c₂` as well). Plan 1b's last line should say this.

**F-4 (gate, records).**
- The gate's nodes are the right ones for question G-E0-1: they are exactly `LOOPC_ub`, `HOB_ub`, `H12AB_ub`,
  `H12B_ub`, `Nc0/1/2_ub + NEEDE_ub`, `FNEED_ub`, `PI3T_ub` of `ModArith` (`Arith.lean:1198–1206, 1456–1462`) with
  `N3Pi → N3P`, read against the literals that stand in `rhsE0mod` [read]. Rerun here: identical nodes and input
  hashes (`out/gate_e0_rerun.json`) [run].
- `FNEED` is compared with `f572` (what `rhsE0mod` uses); it also fits the literal `FNEED` (5.343923 ≤ 5.343946).
- `PI3_direct` uses `kIshi` where `E02Arith` has `H33`; right for Lean (`H33_thm`).
- The N3P route leaves `NEEDE` only 4.5e-4; after F-2 that node is gone, so report the `PI3` room (0.15) as the
  real margin.
- Owed: `gate_e0.py` silently skips a literal it cannot find (then dies on a `KeyError`; make it an assert); pin of
  the gate output; the second gate (F-5).

**F-5 (plan 1a, opinion asked).** Sound in structure, and I expect it to close once F-1..F-3 are settled.
- It is the text's E0 lemma (iv)–(v): one exact resolvent step for the β row, then the lumped `ModBounds`/`ModFine`
  bounds for `(a, b, β)` on the right. No second Neumann step is needed.
- The budget in `rhsE0mod` has a slot for every class of term [read against `Expr.lean:303–331`, `Arith.lean`]:
  - `n·d_lead·A²` and the `ε₁n₃ + X` part → `PI3`;
  - `n·QB·Q·A` → `qbE0` (`N3P ≤ b752` [cert]);
  - `n·BT_s·A` → first term of `R0modAdd`;
  - `(a, b) − y` times `α(GABN + LOOPC)` → `c₀`, `c₁`, `c₂`, `R0modAdd` line 3, `FNEED`;
  - `E₃₃` feedback and `2αβ⟨χĥ₂, w̃⟩` → `HOB`; `H₂₀, H₂₁` columns → `H12AB`, `H12B`;
  - `la2` → `n·mI2` in `c₀` (`BETA1 = mI2 + dm2`, and `dm2` is exactly the lump being replaced).
- The second gate (`|R′| ≤ BETA0_dlead·A + QB·Q + BT_s + BETAF·F_n` plus an α-part charged to `N`) is the `ModFine`
  β chain with the `e·α` lump taken out, so it should pass on the same `ModArith` facts, **provided the w-parts of
  `E` enter at certificate size (F-1)**.
- Risks, in order: F-1; fidelity of which α·A terms go to `N` and which to `QB·Q` (the stop rule in 1a is right);
  `HOB` room is only 4.1e-3 (exact, so fine if nothing else is charged to it).

**F-6 (wiring, small).**
- `ContSetM.ModNum` (`ContSetM.lean:41`) still carries `nl : NlPair`; RM4 F-2 is done for the three exports only.
  Task 3 should use `NumNl0 + F3Reg` there (new file).
- `E02Common` contains `modB : ModBounds`. `modHyp2_of_E02` takes the whole `E02Common`, so it cannot be the way a
  consumer first obtains `ModBounds`. Not circular (it does not use `modB`, `sup`, `rsup`), but a constructor from
  the parts (`spec, tipLo, tipHi, reg, tip, cons, modEq, box, 0 < AG_MIN`) would make the order plain.
- RM1b F-1 (c), the consumer `Cells/E02SLink`, is not done (not claimed).

**F-7 (records).**
- Compile logs hold rc and time but no source hash; file mtimes precede the log times and the final compiles are in
  dependency order, so I accept them [log].
- Owed as the report says: aggregator, `lake build`, commit (Micah's go).
- Cosmetic: unused `c0'` in `ebox_of`; `ModM.xChi0_le/xChi1_le` duplicate `E02S.xChi1_le` (E2Mod has to qualify it).

## Checks asked

1. **Exports on `ModHyp2`: OK.** After the substitutions `(B Bf) → (B)`, `ModHyp2 … B Bf → ModHyp … B`, the three
   statements are character-identical to `Statement.lean` (`tools/stmt_diff.py`, `out/stmt_diff.json`) [run].
   `ModHyp2` differs from `ModHyp` in exactly `nl : NlPair` → `nl0 : NumNl0` + `f3r : F3Reg D Bf`
   (`NlPairGam.lean:342`) [read]. Proofs are one line through `ModHyp2.toModHyp`.
2. **`ModHairNum`, `modHyp2_of_E02`, `ebox_of`: OK.**
   - `Continuous D.f3` should stay. `F3Reg.c3` gives continuity only on `(−1, 61)`; `FromHyp` (`:176, 216, 359`) and
     `FFDerive.cont_fJ` use global continuity through `ga_cont_global`. Only `[0, x_χ₁]` is really needed, so it
     could be dropped later by editing those lemmas; not worth touching reviewed files now. It is true for the
     even extension of `f₃`, so it adds nothing to the ledger beyond the RM4 F-3 sentence.
   - `ebox_of` is correct: `|α| ≤ 2.5e-4 ≤ 1e-3`; core `[0, 16.25]` from `JetBox16` (1e-3), `[16.25, x_χ₀]` from
     `H8Box` first part (`x_χ₀ ≤ 31.25`); strip from `E0Box` (`x_χ₁ ≤ 34.25`).
   - `valid := EIBox.Bf` is the same type; `d1core` from `EIBox.Bc` on `[16.25, 60] ⊇ [16.25, x_χ₀]`, both in
     `deriv w`. `agmin` is conjunct 7 of `E02Arith`.
   - Availability: `E0Box`, `JetBox16`, `H8Box`, `EIBox` are already hypotheses of `E02_hair_statement`; the new
     ones are Num/structural (`NumMod`, `NumNl0`, `NumModE0`, `NumEIT`, `F3Reg`, `Continuous D.f3`).
   - "E2 only in the combined form" is acceptable: the consumer statement is the combined one, the E0 half needs
     `H8Box` anyway (`E0_nl_hair`), and the bootstrap has it (`B1cBox.d2a`). RM1b said the same.
3. **`E02_hair_block_statement`: OK.** Identical to `E02_hair_statement` plus `Bf` and `→ ModHairNum S D B Bf`
   (`stmt_diff.py`) [run]. The assembly uses, per half, `split`, `lin`, `comm`, `nl` (`E0_nl_hair` with `h8`, `E2_nl`
   with `E2Box`) and the hair mod statement at the `ModHyp` built by `modHyp_of_E02`, then `E0_rhs_sum`/`E2_rhs_sum`
   and `linarith` [read; rc=0 log]. It will need a `2` version if F-1 changes the E0 statement.
4. **`E2_mod_hair`: OK.** It proves `E2_mod_hair_statement` of `E02Hair.lean`, whose hash (15206ef1…) is the one in
   the RM1b snapshot [run]. `NumModE0` and `EIBox` are not used (statement stronger than needed, harmless).
   - `chiA0`, `chiB0` are proof-internal; they agree definitionally with the functions in `NumE0N.ra2/rb2`
     (`NumE0T.lean:314–318`).
   - `dAB_pt`: `ag = 1 − |k|(|u₀| + 0.02)` is the `drift` denominator; `|w| ≤ 0.02` on `[0, x_χ₁]` from `E0Box`;
     `a1_diff`/`b1_diff` are the exact differences of `A₁ = −u + u′q/α_g`, `B₁ = u′cos θ/α_g`; `1/ag ≤ 1/AG_MIN ≤
     CB1`.
   - `chiAB_norm` gives `|(a, b)|(u0pr + wprt)` with `u0pr`, `wprt` as in `Expr.lean:266–269` and
     `verifier/rhs_iv.py` (`wprt`, `u0pr` lines) [read].
   - The final `key` identity equals `rhsE2mod e02C eiC` by `ring`; the split `AB = ABx + ABc`, `BT = BTx + BTc`
     sends the forcing parts to `FE2`, as the verifier does [read].
5. **E0 gate: reproduced; nodes right; plan sound with F-1..F-3.** See F-2..F-5.
6. **Hygiene: OK.**
   - snapshot = live for the four files and `gate_e0.py` (sha256) [run];
   - dependencies unchanged since their reviewed snapshots (`E02Hair`, `Statement`, `FromHyp`, `Exports`, `Const`,
     `Arith`, `NlPairGam`, `E02S/Statement`, `E02S/Expr`, `EIS/Hyp`) [run];
   - 11 guards, all `[propext, Classical.choice, Quot.sound]`, one per `#print axioms` [run];
   - `int_lint`, `int_plus_lint`: 0 hits / 4 files [run];
   - forbidden tokens: none; the only `set_option` is `pp.parens` for a `#print` [run];
   - compile logs rc=0, `killed=False`, four files [log];
   - `numerics_table --strict` on `ModM/`: 148 OK, 0 FAIL, rc 0, same as the writer's log [run]; no new literal
     (only box radii and `2.5e-4`, `0.02`).

## Not checked
- No Lean compile; rc=0 and the axiom lists are from the writer's logs and guards.
- The `QB` slot estimate in F-1 is a float estimate, not a replay.
- Carried, not M3: who discharges `H8Box`'s strip clause on the sliver `[x_χ₁, 34.25]` (`|w″| ≤ 0.02`), where
  `ValidityBox.strip` stops at `x_χ₁`.

## Files
- `tools/stmt_diff.py` → `out/stmt_diff.json`
- `tools/gate_e0_cs.py` → `out/gate_e0_cs.json`
- `out/gate_e0_rerun.json`, `out/numerics_table_ModM.log`
