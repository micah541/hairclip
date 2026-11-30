# WP-20-S2 report (E0/E2 statements, second round; review R_WP20S GO WITH FIXES)

28 Nov 2026. Agent: Opus. New and edited files are all in `CWFlow/Hairclip/E02S/`, which is uncommitted. Pre-copies of
the S1 files are in `pre_S2/`. Nothing was committed and no file outside `E02S/` was touched (`BSMembers` is unchanged).
Labels: [meas], [hand]. Nothing here says that step 3 is closed.

**Status.** Run F was a clean compile of all 17 `E02S` files in dependency order: rc=0, 0 errors, and the sources did not change during the run (`logs/sha_*_F.txt`). Light imports: 2,907 MB, `heavy=[]`. 3,080 Lean lines, `snap/SHA256SUMS`.
- S2a is done. S2b is done at the statement level: every E0 table now has a meaning field.
- S2c is only partly done: `E02Arith` is now stated over ingredient fields, but `Num.Mod` is not built. The review's
  §6 item 8 says S2c needs a Fable design first.
- Proved this round: see §2.
- Checks [meas]:
  - all files rc=0 under `lq.sh … 4000`, one at a time; guards show std axioms only;
  - `int_lint` and `int_plus_lint` report 0 hits in 17 files; no forbidden token;
  - `numerics_table --strict` on `E02S/`: 227/227 OK, rc=0 (159 rows come from certificates that are not pinned
    directly; R-1, unchanged);
  - the float fidelity check, rerun: worst relative difference 7.2e-16, PASS.

## 1. What changed (review item → fix)

| item | fix | file |
|---|---|---|
| B-1 / T-3 | `JetBox16`: `max(\|w\|,\|w′\|) ≤ 10⁻³` on `[0,16.25]`; replaces `E2Box8`; used in the E0 and E2 block and nl statements | `Hyp.lean` |
| B-1 (bootstrap member) | `B1cBox16` (a new file, so `BSMembers.B1cBox` stays untouched) plus the proved bridges `toB1cBox`, `of_jetBox16`, `jetBox16`, `e0Box`, `e2Box`. The verifier certifies this box through `closure.sramp_sup`: the `K_ρ` bound with `K_ρ(12)` and `K_ρ(16.25)`, and since `ρ` is decreasing it holds on `[0,16.25]`. It is asserted as `Bb_IR_jet` with worst ratio 0.7475. The label at `closure.py:87` should be corrected (RECORDS_ERRATA) | `B1c16.lean` |
| F-1 / DESIGN-6 (a) | `NumE0T` gives meaning fields for: `CFr_abc` (one generic Taylor-remainder field per region), `ALIN_*`, `C_DR_CORE`, `M_STRIP_*`, `C3S_*`, `AG_MIN/CD*/CA*/CB0`, `IR/IRW/RW/SRW/χ′`, `SB/SA/IA/DS0–3`. `NumE0N` holds honest norm hypotheses for `GABN`, `NH2R`, `RA2`, `RB2`. The coefficient functions are generated from the pickles into `E0TDefs.lean` (`T_c^X/ρ` coefficients, `c_dr`, the commutator `A`, `B`, `coef_j`); each printed expression was rechecked against sympy, exactly | `NumE0T.lean`, `E0TDefs.lean`, `tools/gen_e0t.py` |
| N-4, §6 item 2 | `rest` is split into `nl` and `mod`. `nl` carries `C_dr\|α\|A²` explicitly and `mod` carries `(Π₃ + (M_α − C_dr)\|α\|)A²`; on the E2 side the split is `(ND + N_S)D_q` / `43.33A² + R_M D_q + F_{E2}F_nD_q`. The sum lemma (lin + comm + nl + mod = block) is proved by `ring` | `Expr.lean`, `Statement.lean`, `ProofsA.lean` |
| F-4 | `garding2` and `drho` are no longer `NumSpectral` fields. `NumGard` holds the pointwise `μ₂, e₁, e₀` for the operator `L` with weight `ρ` (sympy: `c̃₁ = −9km − q/4`, …; these differ from EIS's `L₁` versions). `drho` is **proved**. `garding2_statement` is **owed** (route below) | `Gard.lean`, `Drho.lean` |
| F-3 | `NumSpectral.lamt : D.lamt = −0.2561532224577463` (field `LAMTabs`, `e2_consts a_LAMT`). This is consistent with `Cells/BSBridge` (`D.lamt = lamtRes`) | `Spectral.lean` |
| F-2 | `E02Arith` is now over ingredients: `n₁₂₃(β₁₂ + d_lead) + ½H₃₃(ε₁n₃ + X) + (N(α_E) − M_α)α_E ≤ Π₃`, `C_dr ≤ M_α ≤ N(α_E)`, forcing, `n₁₂₃ ≤ 7.52`, `Π₃ < ω`, `0 < AG_MIN`, `1/AG_MIN ≤ CB1`, `XW²≥(35/48)²IR`. New fields: `H33`, `OFFD`, `C_DR_CORE`, `AG_MIN`, `LAMTabs`. It is proved for the hair instance by `norm_num` | `Hyp.lean`, `ProofsA.lean` |
| N-1 | `SpecClass.tip` is now `C⁴` and `E02Tip` is now evenness only, so the statements are stronger | `Defs.lean`, `Hyp.lean` |
| N-2 | not done: docstring wording only | — |
| non-vacuity | `e02_zero_state`: the zero state satisfies every state hypothesis of `E02Common` and all boxes (`ModEq` via `Fgr_zero`). The numeric parts stay as certified hypotheses | `Sanity.lean` |

Hypotheses that changed shape. In every case the statement is unchanged, or stronger on its hypotheses for the hair
instance:
- `E02Common` gains `arith : E02Arith CE C`. For the hair instance this is a proved theorem.
- The block statements take `E02Num` (`NumE0T`, `NumE0N`, `NumGard`, `NumE02T`).
- The split statements take `NumE0T` and `0 < AG_MIN`. Reason: `1 − ku ≠ 0` on `[0, 10.25]` is not implied by the S1
  hypotheses, so the S1 split statement was not provable.
- `E02_regSups_statement` takes `NumEIW S eiC`, which supplies the meanings of `PHX`, `K12` and `KREG*`.

## 2. Proved now (all guards std)

- `Lop_eq_deriv_Fgr_zero` (S1).
- `R0add_split`, `E2add_split`, `E0_rhs_sum`, `E2_rhs_sum` (by `ring`).
- `E0_block_of_pieces`, `E2_block_of_pieces`: split + lin + comm + nl + mod ⇒ block.
- `e02Arith_hair : E02Arith eiC e02C`.
- `specClass_wTilde`: `w̃ ∈ SpecClass` from `EIReg` + `E02Tip`.
- **`E0_lin`**.
- **`E2_lin_of_garding2`**.
- **`drho`**: `‖D_ρv‖ ≤ ‖v⁗‖ + t₂₂‖v‴‖ + t₁₂‖v″‖`, using the pointwise bounds `2|φ′| ≤ 2.2` and `|φ′² − φ″| ≤ 1.2`,
  proved through `t = (1+x²)^{1/3}`, plus Minkowski.
- **`regSups`**: the verifier's `sset(K_r)` bounds the true region sups (`E02_regSups_statement`, via `EI.rho_sob`).
- B1cBox16 bridges.
- `e02_zero_state`.

## 3. Remaining for a later proof round

1. **Split identities** (`E0_split`, `E2_split`). The statements are now provable but not yet proved. What is needed is
   continuity of `NAt`, `PhiF` and `MAt` on `[0, x_χ₁]` from `AG_MIN` + `E0Box`, and piecewise integrability of `Lw̃`
   and `D_ρw̃`. Route: adapt `EI/JoinReg` and `JoinSplit` to `[0, x_χ₁]`. [est] 300–500 lines.
2. **`garding2_statement`** (owed). Route: `EI2.t1_level2` with `W = ρ` on `[−x_χ₁, x_χ₁]` for even `v`, which needs
   `w` even on `(−x_χ₁, x_χ₁)` (WP-19 `SymAbout`). The alternative is a half-line version with parity boundary terms.
   Either way it also needs the density step (fix15 D-4).
3. **`E0_comm`, `E2_comm`, `E0_nl`, `E2_nl`** from `NumE0T` / `NumE02T`: divergence-form identities (`ring`-checked, as in
   `SAD1/DivAlg`), Taylor's formula for the `cf` and `c3s` fields, Sobolev/Hardy for the sups.
4. **`E0_mod`, `E2_mod`**: these remain interface hypotheses until unit M (the modulation algebra) exists.
5. **S2c / `Num.Mod`**: the Gram-level data. `gram7_g3`, `bloop`, `pair_f3`, `final_5e-4`, `lem_integrals` become
   fields; `LOOPC`, `HOB`, `H12*`, `DAB`, `NEEDE` and `FNEED` become closed arithmetic over them; and the property
   `N(α) = c₀ + c₁|α|` with `c₁ ≥ 0` is still open. Per the review's §6 item 8, **a Fable design comes first; I did not
   start it.**
6. `NumE0T` fields to review for fidelity against their scripts:
   - `drift` uses `ag = 1 − |k|(|u₀| + 0.02)` pointwise;
   - `mstrip` uses `m₀₀ = |b₀₀| + |c_dr|`;
   - `strip.RW` is stated as `ρ/W ≤ RW`, while the script bounds `sup ρ·K_W`; the two agree because `W ≥ 1/K_W` [read];
   - `cf` is stated in remainder form, while the certificate bounds `T₂(u₀+th)` [hand: Taylor].
7. Records: pin stage for the unpinned certificates (R-1), now including `e0_strip_drift.json`, `alin_E0_spec_0.001.json`,
   `tc_weighted.pkl`, `nlin_E0.pkl` and `coupling_constants.json`. Text round: T-a, and (B-b)/B1(c) on `[0, 16.25]`.
8. A statement review of the S2 fields (`NumE0T`, `NumE0N`, `NumGard`) before any `nl`/`comm` proof.

Records:
- `WP20S2/LOG.md`, `logs/` (raw compile logs, numerics_table, fidelity), `tools/` (`gen_e0t.py`, `leanprint.py`),
  `records/` (`e02_fields.json`, `cfsum.lean`).
- The constants generator is `WP20S/tools/gen_e02.py`; its pre-copy is `gen_e02_pre_S2.py`.
