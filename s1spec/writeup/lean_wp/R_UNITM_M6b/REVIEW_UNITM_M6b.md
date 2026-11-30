# REVIEW_UNITM_M6b (RM4): unit M, M6b — `NlIBP`, `NumNlInt`, and `NlPair` without the M6 obligations

29 Nov 2026, Fable. Read-only review; own files only in this directory (`tools/rm4_checks.py`, `out/`).
Target: `UNITM_M6b/snap/` (9 Lean files + `sym_reflect.py`), the live `ModM/NlPair{BD,GReg,Chain,Bdry,Cont,IBP2,
Final2,Gam,M6bAll}.lean`, `UNITM_M6b_REPORT.md`, `LOG.md`, `logs/c_*_fin.log`. No Lean was compiled.
Labels: [run] = run here, [read] = read against the source, [hand] = argument by hand.

## Verdict

**OK WITH FIXES. No blocking item.** Nothing here closes step 3.

- `nlPair_of_modC3 : tip box → NumNl0 S D modC → F3Reg D Bf → NumE0T S D e02C → NlPair S D modC B` concludes the
  reviewed `NlPair` unchanged and has no other hypothesis.
- `NlIBP` and `NumNlInt` are proved, not assumed. `NumNlInt` is built inside the state, from the state's
  `EIReg.s5/s5b`, as RM3 F-1 asked.
- `ModHyp2` is `ModHyp` with `nl` replaced by `nl0 + f3r`; the other 19 fields are identical.
- The reflection symmetry and the parities the boundary term needs are true (own sympy, exact).
- Hygiene is clean. The fixes are records, docstrings and consumer wiring (§7).

## 1. The final theorem

| question | answer |
|---|---|
| conclusion | `NlPair S D modC B`, the `def` of `Statement.lean:196–199`. `Statement.lean` is byte-identical to the unit's start (`UNITM_M6/pre/SHA256SUMS_ModM_start.txt`) [run]. |
| hypotheses | exactly the five in the `#check` of `logs/c_NlPairM6bAll_fin.log`: `-2.25 ≤ σ_tip`, `σ_tip ≤ -2.249`, `NumNl0 S D modC`, `F3Reg D Bf`, `NumE0T S D e02C` [read]. |
| hidden inputs | none. No instance argument, no default, no `variable` hypothesis: the theorem has its own binders `{S D B Bf}`, and the `@`-form `#check` shows nothing else. `B` occurs only in the conclusion, `Bf` only in `F3Reg`. The two arithmetic side conditions are theorems (`norm_num [modC]`, `six_ag_lt`). |
| `NumNlInt` | built in `nlPair_of_modC2` after `intro α w S0 S1 S2 S3 hr …`: `numNlInt_of S D hlo hhi (S5Reg.of_eiReg hr) hf hT six_ag_lt hγ`. `NumNlInt S D` does not mention the state, so the term type-checks and nothing leaks to the top level or into `ModHyp2` [read]. |
| `NlIBP` | `nlIBP_hair`, which also takes `S5Reg` from the state's `EIReg` inside its own `intro` [read]. |
| body | `nlPair_of_modC3 = nlPair_of_modC2 … (nlIntGam_of …)`; `nlPair_of_modC2` ends in the unchanged, reviewed `nlPair_of_modC` (UNITM_M6 snapshot, 16/16 files unchanged) [read]. |

## 2. Statements

| statement | faithful | true | non-vacuous | note |
|---|---|---|---|---|
| `S5Reg D B` | yes | — | yes | Character for character the fields `s5`, `s5b` of `EIReg` (`EIS/Hyp.lean:37–38`); `S5Reg.of_eiReg = ⟨h.s5, h.s5b⟩` [read]. |
| `BDf.BD O a b E n f` | yes | — | yes | `BD 0`: bounded on `[a,b] \ E`. `BD (n+1)`: continuous on `O`, differentiable on `O` (off `E` only when `n = 0`), `BD n f′`. So `f^{(j)}` exists on all of `O` for `j < n`, `f^{(n−1)}` is differentiable off `E`, `f^{(n)}` is bounded on `[a,b] \ E`, and nothing is claimed on `E` at top order. That is the class the FTC and the bound of `Λ` need. |
| `bd_comp` | yes | proved | yes | `G` `C^∞` on `U ⊆ ℝᵐ`, jet components in `BD n` and continuous, jet in `U` on `O` ⇒ `G∘J ∈ BD n`. Used once (`bd_dCf_n`) with `G = Gi i`, `U = {al ≠ 0}`. The loss of one order per step is carried by `bd_mono`. |
| mask in `bd_g` | yes | proved | — | `g_i ∈ BD i` needs the `u₀`-jets entering `∂_iF` to be in `BD i`. `u₀^{(j)} ∈ BD(5−j)`, so only `j ≤ 5 − i` may occur. `∂₀F, ∂₁F` do contain `u₄` (through `c₀₀₁u₄`) and are allowed it; `∂₂F, ∂₃F, ∂₄F` do not contain the masked slots (`dF2/3/4_eq`). Consistent with RM3 ("`Λ` contains `Ψ⁗` and `u₀⁽⁵⁾`") [hand]. |
| `Rfl` | yes | — | — | `B_lin(g₁..g₄; w) + ΨD₄(x; w, w′)·w‴ + P(x; w, w′, w″)`, the flux RM3 §6 checked at function level. |
| `flux_hasDerivAt` | yes | proved | yes | Value `ΨN(w) − (wΛ + QR)`. In `nlIBP_hair` it is passed to `K6.integral_eq_of_flux` with `f = Ψ_iN(w)`, `g = wΛ + QR`: the same `f − g` [read]. Hypotheses are pointwise (`DerivUpTo g_i i x`, `al ≠ 0` at the state and at the base). |
| `Rfl_zero`, `Rfl_end` | yes | proved | yes | §4. |
| `nlIBP_hair` | yes | proved | yes | Concludes the unchanged `NlIBP S D B`. Exceptional set `B ∪ Bf ∪ {x_χ₀, x_χ₁}`. Uses `EIReg.w4`, `EIReg.even`, `EIReg.s5/s5b` and `NlBox` (`|w| ≤ 0.02 < 1/40` on `[0, x_χ₁]`); `E02Tip` and `Constraints` are not used. |
| `NlIntGam` | yes | proved | yes | The six `γ` conjuncts of `NlIntPsi`, same order (`00, 01, 11, 02, 12, 22`), for `j : Fin 3`, `|α| ≤ 5·10⁻⁴`. Intermediate: discharged by `nlIntGam_of`. |
| `numNlInt_of` | yes | proved | yes | Concludes the unchanged `NumNlInt`. `Λ`, `Λ²/ρ` on `[0, x_χ₀]`, `Λ₀Λ₁/ρ` from `lam_GA` (a.e. bounded and measurable). |
| `nlIntGam_of` | yes | proved | yes | Each `γ` is continuous on `[x_χ₀, x_χ₁]` (`gam_cont`). No `S5Reg` needed: the `γ`'s contain `u₀` only up to order 4. |
| `nlPair_of_modC2/3` | yes | proved | yes | §1. |
| `Q0_rep`, `G1_rep`, `G2_rep`, `R1A`, `R2A`, `Phi0/1/2` | yes | proved | — | Equalities, not hypotheses. `R1c = R1A(v, s, t) − R1A(v, 0, 0)` matches `R1c`'s definition through `dF2_eq`; `R2c = R2A`; `G1`, `G2` are `Phi1`, `Phi2` at the profile `P1X`, `P2X` by unfolding [read]. No surviving statement depends on reading them correctly. |

Non-vacuity of the chain: `bd_g` and `gam_cont` need `[0, x_χ₁] ⊆ {al ≠ 0}`, which comes from `NumE0T` and
`6(1 − AG_MIN) < 1` (`al_state`), both certified inputs; no hypothesis is used in a contradictory way [read].

## 3. `ModHyp2` against `ModHyp`

- Field by field [run, `tools/rm4_checks.py`, text compare after whitespace normalisation]:
  - only in `ModHyp`: `nl`;
  - only in `ModHyp2`: `nl0 : NumNl0 S D C`, `f3r : F3Reg D Bf`;
  - the other 19 (`arith, num, spec, e0t, e0n, tipLo, tipHi, reg, tip, f3c, cons, modEq, valid, e0box, jet16, agmin,
    ebox, numT, d1core`): identical types, same order.
- Name resolution cannot differ silently: `ModHyp2.toModHyp` assigns each field of `ModHyp` from the field of the
  same name and compiles, so the kernel has checked that the types agree.
- `toModHyp` is correct: `nl := nlPair_of_modC3 h.tipLo h.tipHi h.nl0 h.f3r h.e0t`, everything else copied. It is
  stated at `modC`/`e02C` only, which is where every export uses `ModHyp`.
- Nothing is weakened or dropped. `ModHyp2` has one more parameter (`Bf`).

## 4. Boundary terms

Own sympy, `tools/rm4_checks.py` → `out/rm4_checks.json`, coefficients parsed from `GraphOpDefs.lean`, `al = 1 − ku₀`
explicit, `J⁻¹` handled through `∂_{u₁}J⁻¹ = −u₁J⁻³`, `∂_{u₀}J⁻¹ = k·al·J⁻³` [run, all exact]:

| check | result |
|---|---|
| `F(k, −m, p, −q, u₀, −u₁, u₂, −u₃, u₄) − F` | 0 |
| same at 40 random rational points, `J⁻² = 1/(al² + u₁²)` substituted | 0 |
| only even powers of `J⁻¹` occur in the seven coefficients | yes |
| `∂_{u_i}F` has parity `(−1)ⁱ` under the reflection, `i = 0..4` | residual 0 each |
| `∂_{u₃}F = 0` at `m = u₁ = 0` | 0 |
| `∂_{u₂}∂_{u₃}F − ∂_{u₁}∂_{u₄}F = 0` at `u₁ = 0` (the `B` coefficient) | 0 |

Lean side [read]:

- `p_neg`, `psi2_neg` (even), `q_neg`, `m_neg` (odd) are proved from `S.sym`, `S.nu_neg`, `S.T_neg`, `S.k_neg`; `ψ₂`
  resolves to even, as RM3 F-2 said. `aV_neg` uses the global evenness of `ψ̂₃, ĥ₂` (`SlowData`).
- `ideriv_even0`, `ideriv_odd0` are germ statements (`f(−y) = ±f(y)` on `(−1, 1)` only); the odd case is new.
- `Rfl_zero`: every term is killed.
  - `B_lin` at 0 needs `g₁(0) = g₂′(0) = g₃(0) = g₃″(0) = g₄′(0) = g₄‴(0) = 0` (the factors of `w(0)`, `w″(0)`) and
    `w′(0) = w‴(0) = 0` for the rest; all six are supplied by `g_odd0`/`g_even0`.
  - `ΨD₄·w‴` vanishes with `w‴(0) = 0`.
  - `P = A·w″ + B·w″²/2` with `A(0, s, 0) = 0` (`∂_y(ΨD₄)(0) = 0` by evenness in `y`; `D₃ = 0` at `m = a₁ = 0`) and
    `B(0, s, 0) = 0`.
  - Inputs: `F3Reg.even`, `1 ≤ x_χ₀` (so `χ ≡ 1` on `(−1, 1)`), `EIReg.even`.
- `Rfl_end`: `Ψ ≡ 0` on `[x_χ₁, ∞)`, so the jets of `g_i` of order `< i` and of `Ψ` of order `≤ 1` vanish at `x_χ₁`
  by continuity; `A = B = 0` there.

## 5. Hygiene

| check | result |
|---|---|
| snapshot = live | 9/9 `cmp` equal; `SHA256SUMS` OK (10 entries) [run] |
| UNITM_M6 snapshot | 16/16 = live, `SHA256SUMS` OK [run] |
| other files | under `CWFlow/Hairclip/` only these 9 files are newer than 13:20:30. Pre-existing ModM files match the start hashes except `NlPairStmt.lean` (the known R-1 change, = M6 snapshot) [run] |
| axiom guards | 24 `#print axioms` (16 in `NlPairM6bAll`, 8 in the other files), all `[propext, Classical.choice, Quot.sound]` [run] |
| forbidden tokens | none of `sorry, axiom, native_decide, implemented_by, maxHeartbeats, set_option, admit, unsafe`. `decide` occurs only as kernel `by decide` on `Fin`/`ℕ` facts [run] |
| `int_lint`, `int_plus_lint` | 0 hits / 9 files each [run]; logs in `out/` |
| compile logs | the 9 `*_fin.log` end `rc=0 killed=False`. Their times (14:08:29–14:13:31) follow the dependency order and all postdate the last source change (14:08:14). The 9 `.olean` files carry the same times; no ModM source is newer than its `.olean` [run] |
| `numerics_table --strict` on ModM | 148 OK, 0 FAIL, 0 UNREADABLE; 144 files not pinned [run]. No new literal. |
| linter warnings | a handful in the final logs (unused simp arguments, unused section variables, unreachable `ring`/`simp; omega`). Harmless. |

## 6. What remains for unit M as a whole

- **Lean, not proved:**
  - the E0 / E2 hair statements `E02S.E0_mod_statement`, `E2_mod_statement` (M3: E0 lemma (i)–(v) from `modFine` +
    `Num.Mod`);
  - `bridgeM_statement` (`AMod ↔ ModEq`, `b_graph = −b_frame`; needs the U-1 `w`-equation at fixed `P`);
  - `subM_statement` (`𝔅 ⊆ 𝒪`, `det m ≠ 0`; same identity);
  - the `ContSet` instance: `ContSet.closed` still lacks closedness of the `CoreBoxes` clauses on slabs (GS-4 limit
    argument); `modBound` is proved given the bridge;
  - the R-2 strip derivation from `NumModFF.kapR` + `f3c1` (so `ModHyp`/`ModHyp2` still carry the pairing-level
    `NumMod.SR*` fields).
- **Wiring of this unit:** the exports (`modBounds_holds`, `modBoundsR2_holds`, `modFine_holds`, `ContSetM`, `Bridges`)
  still take `ModHyp`. With `ModHyp2.toModHyp` the top-level hypotheses become `NumNl0 + F3Reg` in place of `NlPair`,
  but no consumer has been restated yet, and `Bf` has to be threaded through.
- **RM3 F-4:** `lam_gram2` is still not used by `NlPairRed` (needs a new version of that file); the M6 report-header
  and docstring fixes are not done.
- **Pins / certified records:** `agent_mod/ibp/*` and the G1 replay (R-4); the M-3 `fe_strip_k` check as a recorded
  stage; R-1 G-b export; 144 certificate files unpinned (R-7); chain errata F-C1, F-C2 (`ibp_final.py:63, 57`).
- **Repo records:** the whole `ModM/` directory is untracked (HEAD 6f28928); no aggregator import of the M6/M6b files into
  `ModM/All.lean`, no lake build, no commit (Micah's go).
- **Texts:** the `f₃` even-extension sentence and `F3Reg` in the hypothesis ledger [hand]; the `b_graph = −b_frame`
  sentence; `nlPair_of_modC` to be called conditional (RM3 F-5).

## 7. Items

- **F-1 (records, before any commit).** Per-file compiles only. Add the M6/M6b files (16 + 9) to an aggregator, run one
  `lake build` under the lakefile options, then commit (Micah's go). The All3 build of Nov 27 showed that per-file
  compiles can pass where the lake build fails.
- **F-2 (wiring).** State the consumer-facing exports on `ModHyp2` (or replace `ModHyp`), so that `NumNl0 + F3Reg`
  really are the top-level hypotheses. Until then `NlPair` is discharged only as a lemma beside the exports.
- **F-3 (ledger, text).** `F3Reg` is now a top-level structural hypothesis [hand]. Enter it in the hypothesis ledger
  and write the sentence that `f₃` on the line is the even extension of `χF − aη₁ − bη₃`. Three separate facts about
  `f₃` are now carried (`f3c`, `FFields.f3c1`, `F3Reg`); `F3Reg.c3` gives the first two only on `(−1, 61)`, so either
  keep all three or say why.
- **F-4 (docstrings, stale).** They change file hashes, so do them with the next snapshot:
  - `NlPairFinal2.lean:10, 73` call `NlIntGam` "still open"; it is proved in `NlPairGam.lean`;
  - `NlPairNum0.lean:76` calls `NlIntPsi` "[hand], owed from regularity"; it is now derived;
  - the report's guard count is right for the aggregator (16); the per-file guards (8) are not counted anywhere.
- **F-5 (carried).** RM3 F-4 (`lam_gram2`, M6 report header, M6 lint logs) and the pin stage for `agent_mod/ibp` and
  the G1 replay are still open.
- **F-6 (cosmetic).** The linter warnings; `flux_hasDerivAt` states the base condition as `aV … 0 + 0`.

## 8. Tools

- `tools/rm4_checks.py` → `out/rm4_checks.json` (nice 19, small memory): reflection symmetry with
  explicit `al` and `J⁻¹`, parity of `∂_{u_i}F`, the two vanishing facts behind `A(0, s, 0) = B(0, s, 0) = 0`,
  `ModHyp` against `ModHyp2`.
- `out/int_lint.log`, `out/int_plus_lint.log`, `out/numerics_table_ModM.log`.
