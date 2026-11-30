# RM6: review of unit M, round M3b (E0_mod in the NumModFF form, E02 hair block)

29 Nov 2026, Fable. Read-only review; no Lean was compiled. Target: `lean_wp/UNITM_M3b/snap/` (= live files).
Own files: `tools/stmt_diff2.py`, `tools/gate2_indep.py`, `tools/name_clash.py`, `out/`. Labels: [read] source read,
[run] script run here, [cert] exact rational arithmetic on the Lean literals, [log] taken from the writer's compile
logs. Nothing here says step 3 is closed.

## Verdict: OK WITH FIXES (nothing blocking for the M3b deliverables)

- `E0_mod_hair2` and `E02_hair_block2` prove what the report says, as far as a read and the compile logs can tell.
  The two statements are exactly the originals plus `NumModFF` [run]. The 13 closed facts hold exactly [cert].
- One item must be done before any aggregator or `lake build` of unit M (F-1): there are **two** name clashes, not
  one, and they keep `ModM/All.lean` and the M3/M3b files from being imported together.
- The original `E0_mod_hair_statement` and `E02_hair_block_statement` stay unproved; retire them (F-2).

## Items

**F-1 (before aggregator / build). Two name clashes; the report names one.**
- `ModM.cont_u0'`: `FFDerive.lean:43` (`Continuous (u0 D α)`) and `E2Mod.lean:46` (`Continuous (deriv (u0 D α))`).
- `ModM.ga_abs`: `FFDerive.lean:89` and `M3Lemmas.lean:89` (same statement) [run, `tools/name_clash.py`].
- `ModM/All.lean` imports `FFDerive`. So no file can import `ModM.All` together with `M3Lemmas`, `E2Mod` or any
  M3b file; a consumer that wants `FFDerive.Ge_fields_of_FF` next to `E02_hair_block2` cannot be written either.
- Fix (needs a go, since M3Lemmas/E2Mod are review-frozen; only helper names change, no statement): in `E2Mod`
  use `FFDerive.cont_du0` (it is the same fact) and delete the local `cont_u0'`; in `M3Lemmas` delete `ga_abs` and
  import `FFDerive`. Then `E0LeadFF` imports `FFDerive` and the `ModM.FFc` block goes.
- The `FFc` block is a verbatim copy of `FFDerive.lean` "Small facts" … `deriv_uOf_eq` (134 non-blank lines; the
  only differences are one repeated `variable` line and `end rows`) [run]. Safe meanwhile.
- After the change: recompile M3Lemmas, E2Mod and the 8 M3b files; new snapshot.

**F-2 (question 6). Retire `E0_mod_hair_statement`; do not put `NumModFF` into the existing `ModHyp`.**
- `ModHyp` lives in the reviewed `Statement.lean` and is the hypothesis of the proved exports; a new field there is
  an edit to a reviewed file and recompiles all of ModM.
- Better at task 4: a new structure (new file) in which `NumModFF` **replaces** the pairing fields `NumMod.EA*`,
  `EB*`, `SU*`. They are derived from it in `FFDerive` (`Ge_fields_of_FF`, `Gf_fields_of_FF`), so today the final
  theorem assumes the same certificate twice (`NumMod` pairing fields and `NumModFF`). This needs F-1 first.
- Until then: `E0_mod_hair_statement`, `E02_hair_block_statement` and `E02_hair_block_of_mod` are superseded and
  unproved. No file uses them outside `E02Block`/`E02Block2`/`E0Mod2` [run, grep]. Say so in the aggregator doc
  and give them no guard. I do not claim the original statement is false; it is not provable from its hypotheses at
  certificate size (RM5 F-1, and the writer's second attempt needs `sup|k u₀|`).

**F-3 (ledger; question 1, second half). `NumModFF`: certified, with two record items carried.**
- Fields used by this round: `agC`, `agS` (`alG_ge`), `pq1`, `isq` (`EAw_of_FF`), `pc1`, `isc` (`EBw_of_FF`)
  [run, grep]. Not used here: `e1`, `e2`, `kap`, `kapR`, `f3c1`.
- Certificates: `lem_integrals.py/json` and `r2_strip_ibp.json`, reviewed field by field in RM1b §3. All linked
  literals pass `numerics_table --strict` (148 OK, 0 FAIL) [run]. None of these files is pinned.
- Carried from RM1b F-2: `agC` holds in exact arithmetic by 6.67e-17 only and has no `@cert` tag; the exact check
  (`R_UNITM_S1b/tools/ag_exact.py`) is owed as a recorded stage, with tags on `agC`, `agS`.
- `f3c1` (`f₃ ∈ C¹` near the strip) is a structural [hand] field inside a `Num` structure. The report lists
  `NumModFF` under certified Num fields only; the ledger should list `f3c1` with `F3Reg` and `Continuous D.f3`.

**F-4 (gate records).**
- Gate node `E0:Nroute_ge_MODA` is not the fact Lean uses. Lean uses `g_c0 : 0 ≤ c₀ + C_DR − MODA` and
  `g_c1 : 0 ≤ c₁` (for `step_E0`). Both hold (36.5329 ≥ 25; c₁ = 8995.3) [cert]. Add them as nodes.
- Gate nodes `c13box`, `c23box`, `kIslo_pos`, `n2_nonneg`, `n0_n4_nonneg` have no `g_*` twin; Lean proves them
  inline or takes them from `ModArith`. Fine.
- Owed: pin of `gate2.json` (it has the `args` block with input hashes); `tools/__pycache__` should not be in a
  records directory.

**F-5 (text, final round).**
- E0 lemma (iv): the Lean route does not use the certified `r_{A1}, r_{A2}`. It uses
  `r′ = ‖f₃‖(R_{A2} + R_{B2}) = 0.6311` and gets `N_route(α_E) + C_dr = 38.7817` (text: 38.7232), total
  `0.013670 ≤ 0.01607` (text: 0.01382). The text numbers stay valid for the chain; one sentence should give the
  Lean values and say that the box excess of `Q_full` is a constant `1.181·10⁻³` in `N` (RM5 F-3).
- The cross term of the E rows is charged `C_{A0}A‖f_j‖` in Lean, not `Pq0·αA` (see check 4). One sentence.

**F-6 (carried, not M3b).** RM5 F-6 (`ContSetM.ModNum` still has `nl : NlPair`; `modB` inside `E02Common`); the
consumer `Cells/E02SLink` (no reference to any hair block statement yet [run]); task 5; the `H8Box` sliver
`[x_χ₁, 34.25]`. **No file of `ModM/` is tracked in git** (`git ls-files CWFlow/Hairclip/ModM` is empty) [run]:
aggregator, `lake build`, commit are owed for all of unit M (Micah's go).

**F-7 (cosmetic).** Linter warnings in the final logs: unused `hsn0`, `hdn0` (`alg_final`), `alp`, `hKA`, `hKB`
(`E0Row`), unused section variables (`FFc.row_setting`), unused `zero_mul`, and the deprecated
`structure … extends … : Prop` order in `ModHairNum2`. `EIBox` in `E0_mod_hair2_statement` is unused (kept so that
the statement is the original plus one hypothesis).

## Checks asked

1. **Statements: OK** [run, `tools/stmt_diff2.py`].
   - `E0_mod_hair2_statement` = `E0_mod_hair_statement` with ` → NumModFF S D modC →` inserted once; nothing else.
   - `E02_hair_block2_statement` = `E02_hair_block_statement` with `ModHairNum2` for `ModHairNum`; also
     = `E02S.E02_hair_statement` plus `Bf` and `→ ModHairNum2 S D B Bf`.
   - `ModHairNum2` = `ModHairNum` + `ff : NumModFF S D modC` (the `#print` in the final log shows the 7 fields).
   - `NumModFF` availability: F-3.
2. **Gate 2: reproduced; the nodes are right** [run, cert].
   - Rerun of `gate2.py`: 16 nodes, identical values and input hashes (`out/gate2_rerun.json`).
   - Independent recheck from `E0Num.lean` itself, own literal reader, every literal name asserted unique
     (`tools/gate2_indep.py`): all 13 `g_*` facts hold.
   - Route: F-1 enters through `KvA0`, `KvB0` (nodes `R:*`); F-2 through `rnP = nf3·(RA2 + RB2)` in `g_LOOPC`,
     `c1R`, `g_FNEED`; F-3 through `exn·Ylead·N3P` in `c0R`; the last step is `g_PI3` with `step_E0`, no `NEEDE`.
   - Tight nodes, exact: HOB 33.231631 ≤ 33.369078 (4.12e-3); LOOPC 5.558038 ≤ 5.650497 (1.64e-2);
     PI3 0.0136697 ≤ 0.01607 (0.1494; 2.400e-3 absolute). H12AB/H12B 1.92e-2; FNEED′ 5.343946 ≤ 5.72.
   - Nothing but the two intended terms is charged to `HOB` (`isc·β·e₂₂·q₀` and `2αβ⟨χĥ₂, w̃⟩`, `alg_beta` x6a, x6b),
     and nothing but `en` and `α_E r′` to `LOOPC` (`alg_lead` L4, L5′).
   - Against RM5's own gate: PI3 lhs 0.0136615 there, 0.0136697 here. The difference is the coarser `r′` (sum,
     not root of squares) and `Ylead` for the lead. Same room to three digits.
3. **Term map: complete, each term once** [read]. The three lemmas rest on exact identities (`eq` in `alg_beta`,
   `alg_lead`, `key` in `E0_mod_hair2`, all by `ring`) and on `ipRho_pMod`, so the kernel enforces "exactly once";
   what a read adds is that each piece lands in the slot the text gives it.
   - To `Π₃` (A²): `β₁₂` (`OFFD`), rank-one `½H₃₃(ε₁n₃ + X)`, `β₀^d` (`BETA0_dlead`, from the lead-exact row).
   - To `N_route`, constant part `c₀` (α·A²): `Q_full`; `n₁₂₃·mI2` (`λ_β`); `HOB·(BETA0 + BETA0_dlead)` (`ĥ₂` term and
     `E₃₃` feedback at the β lead); `(DAB + CAB0_dlead)(GABN + LOOPC)` (`(a,b) − y` at its lead); `exn·Ylead·n₁₂₃`.
   - To `N_route`, `c₁` (α²·A²): `MAB(GABN + LOOPC)`; `H₃₃·Ylead·r′·n₁₂₃` (loop remainder on the lead `y`).
   - To `7.52·q_β QA`: `n₁₂₃·QB·Q·A` from the β row. Inside `QB·Q` now also the cross term `nv·τ·fac·A²`
     (node `R:A2_cross_into_QB`, room 0.98).
   - To `n₁₂₃|β_S|A`: `BT_s`. To `f·F_n A`: the six `F_n` pieces of `g_FNEED`.
   - To `H₃`: `w`-parts `d_A, d_B`. `H₄`: `(a,b) − y` beyond its lead. `H₅`: α² remainders against `w̃`.
     `H₆`: β beyond its lead in the `HOB` terms. `H₇`: the `H₂₀, H₂₁` columns of the loop.
   - `C_dr` is not charged here; `rhsE0mod` carries `MODA − C_DR_CORE` and the drift sits in the nl part.
   - Text (iv) piece by piece [cert]: 6.19418, 29.5274, 0.0814 (= 0.0640 + 0.0174), 0.17938, 2.1284
     (text 1.2492 + 0.8765), 0.5493 agree; the loop remainder is 0.1204 + 0.0012 (text 0.0630) and the text's
     third-order piece 0.002641 sits in `LOOPC` here.
4. **Cross term: valid and covered** [read].
   - `χA₁(u) − χA₁(u₀) = −w̃ + χw′q/α_g(u) + χu₀′q(1/α_g(u) − 1/α_g(u₀))`. The first pairs to 0 with `f_j`
     (constraints, all three `j`); the second is `row_core` with zero `u₀`-part (`pq1`, `isq`, `α_g ≥ AGL`).
   - The third is `χu₀′q·k·w/(α_g(u)α_g(u₀))`, pointwise `≤ C_{A0}|w̃|` by the fifth conjunct of `NumE0T.drift`
     (`|q||u₀′||k|/ag² ≤ CA0`, `ag = 1 − |k|(|u₀| + 0.02)`), valid on `[0, x_χ₁]` for `|α| ≤ 2.5e-4`, `|w| ≤ 0.02`
     (`E0Box`); `cross_le` and `ag_both` are right. Then Cauchy–Schwarz. Row `b`: sixth conjunct, `|cos θ| ≤ 1`.
   - It is the same certified field that `E2Mod.dAB_pt` uses (RM5 check 4). No new number.
   - It is larger than the chain's term (`nv = 5.06e-4` against `n2·5e-4 = 1.58e-4`) and is constant in α. It
     does not fit the freed `n2` slot alone; the rest uses the slack `γ₂ − γ′` that taking the α-lead out of the
     loop leaves (`g_R1` room 0.70, `g_R2` room 0.98). Both are `norm_num` facts.
5. **`E02_hair_block2` proves `E02_hair_block2_statement`: yes** [read, log]. The theorem's type is the closed
   `Prop`; guard = standard axioms, which covers everything upstream. Hypotheses, all in the statement:
   - certified Num: `NumSpectral` (in `E02Common`), `NumEIW`, `E02Num` (`NumE0T`, `NumE0N`, `NumGard`, `NumE02T`),
     `NumMod`, `NumNl0`, `NumModE0`, `NumEIT`, `NumModFF`;
   - closed arithmetic: `E02Arith` (in `E02Common`; `e02Arith_hair` proves it). `modArith_hair` is used as a theorem;
   - structural: tip enclosure, `EIReg`, `E02Tip`, `F3Reg`, `Continuous D.f3`, `NumModFF.f3c1`;
   - state: `Constraints`, `ModEq`, `ModBounds`, `SupHyp`, `RegSupHyp`, `EIBox`, `E0Box`, `H8Box`, `E2Box`, `JetBox16`.
   Nothing hidden. Redundant: `ModBounds` (the E0 proof re-derives it by `modBounds_holds`; other parts use
   `hC`), and the `NumMod` pairing fields next to `NumModFF` (F-2).
6. **Original statement:** F-2.
7. **FFc copy:** F-1.
8. **Hygiene: OK** [run unless marked].
   - snapshot = live for the 8 Lean files; `gate2.py`, `lits.py` = snapshot; the four M3 files = UNITM_M3 snapshot;
   - no Hairclip file other than the 8 was modified after 14:39 (E2Mod), so nothing reviewed changed under them;
   - 18 guards, all `[propext, Classical.choice, Quot.sound]`, one per `#print axioms`;
   - `int_lint`, `int_plus_lint`: 0 hits / 8 files;
   - forbidden tokens: none; the only `set_option` is `pp.parens` for two `#print`s;
   - final compile logs: 8 files rc=0, `killed=False`, in dependency order, each after the file's mtime [log];
   - `numerics_table --strict` on `ModM/`: 148 OK, 0 FAIL, rc 0, identical to the writer's log; no new literal.

## Not checked
- No Lean compile; rc=0 and the axiom lists are from the writer's logs and guards. Per-file compiles only.
- The certificates behind `NumModFF` were not rerun (RM1b did the read; `ag_exact.py` not rerun here).
- `rest_lead_U` (E0Row, 150 lines of `ModArith` bookkeeping) was read for its statement and inputs, not line by line.
- The (iv) comparison with the text is at 4–5 digits; the text's H₃₃ = 32.1486 differs from Lean's `kIshi` = 31.5308.

## Files
- `tools/stmt_diff2.py` → `out/stmt_diff2.json`
- `tools/gate2_indep.py` → `out/gate2_indep.json`; `out/gate2_rerun.json`
- `tools/name_clash.py` → `out/name_clash.json`
- `out/int_lint.log`, `out/int_plus_lint.log`, `out/numerics_table_ModM.log`
