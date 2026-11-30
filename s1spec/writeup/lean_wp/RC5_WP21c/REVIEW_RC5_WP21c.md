# RC5: review of WP-21c (E_I lemma, level 2; `Hairclip/EI2/`, 16 files)

Nov 26–27, 2026. Reviewer: Fable (not the writer). Read-only; nothing compiled, no Lean file touched. Records of this
review: `tools/rc5_check.py`, `logs/rc5_check.log`.
Labels: [meas] measured here; [sym] sympy, rerun here; [rep] taken from the writer's logs; [hand] read and argued.

**Verdict: OK WITH FIXES. No blocking finding, no statement problem, no number or certificate touched.**
`EI2.ei_level2` proves `EIS.EI_level2_statement` as committed (40142fe), with no added hypothesis. The three new
generic statements are faithful, true, non-vacuous and strong enough for WP-19. The fixes are records, coordination
and text. Step 3 is not closed by this: `ei_level2` still rests on the hypotheses listed in §6, and the package is
per-file compiled only (no `lake build`, not in an `All*.lean`, uncommitted).

## 0. What was reviewed

| Item | How |
|---|---|
| 16 files of `CWFlow/Hairclip/EI2/` (3,702 lines) | sha256 = `WP21c/snap/SHA256SUMS`, all 16 [meas]; `cmp` with `snap/` identical |
| final compile logs `logs/final_*.log` | all 16 `rc=0`, `sha256_start = sha256_end = snap` [meas]; 0 lines with `error`/`sorry`; olean times 23:19–23:25 after the last source edit (23:17) [meas]. Compile itself not repeated (instruction) |
| guards | 27 `#guard_msgs in #print axioms`, every one `[propext, Classical.choice, Quot.sound]` [meas] |
| token scan | `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `admit`, `unsafe`: 0 hits [meas] |
| `int_lint.py` | 0 hits in 16 files [meas, rerun] |
| literals | EI2 adds no numeric literal and no `@cert` tag (only zone ends 10.25, 16.25, 34.25, 2.25/2.249 and tuple projections) [meas]; `numerics_table --strict` 413 OK / 0 FAIL / 0 unpinned [rep] |
| `EIS/`, `EI/`, `K6/` | tracked, `git status` clean for `CWFlow/Hairclip` apart from new untracked dirs (`EI2`, `P3`, `SAD1`, `SAProof`, `Toolkit2`) [meas] → the statement proved is the RC1(+fix)-reviewed one |
| writer's sympy `d4_flux.py`, `t8_flux.py` | rerun: residuals 0, flux `Q = 0` at `v″ = v‴ = 0`, `B″` not used [sym] |
| independent check `rc5_check.py` | concrete functions, exact integrands, 40 digits: see §1 [sym] |

## 1. Priority 1: the three generic statements (`EI2/Statement.lean:42, 57, 73`)

**`T1_level2_statement` (`:42–55`) — faithful.**
- Text `ei:129` level 2: `(L₁v)″ = M₁v″ + e₁v′ + e₀v`, `M₁ = −∂⁴ + a₂∂² + c̃₁∂ + c̃₀`, then the level-0 Gårding form on
  `z = v″`. With `L₁ = −∂⁴ + a₂∂² + a₁∂ + a₀`: `c̃₁ = 2a₂′ + a₁`, `c̃₁′ = 2a₂″ + a₁′`, `c̃₀ = a₂″ + 2a₁′ + a₀`,
  `e₁ = a₁″ + 2a₀′`, `e₀ = a₀″` [hand]. These are exactly the arguments passed to `mu1Form` at `:52–54` and the last
  integrand `:55`; they are `forms(a2, c1t, c0t)`, `e1`, `e0` of `int_garding.py:21–26` [hand]. `mu1Form`
  (`K6/EIStatement.lean:89`) is the K6-reviewed transcription of `forms()`.
- RC3 §4/§6 item 1: same hypotheses (`WJet4`, three `C²` coefficients as `C1J` chains, `Jet4`, `v″ = v‴ = 0` at both
  ends, `W v⁗²` integrable), same conclusion. `v = v′ = 0` is correctly absent: the flux `QT1` (`T1.lean:27`) has every
  term carrying `v₂` or `v₃` [sym].
- True and not vacuous: `rc5_check.py` with `ψ = x²/3 + x/5`, cubic `a_j`, and a `v` with `v″ = v‴ = 0` but
  `v, v′ ≠ 0` at the ends gives `LHS − RHS = −½∫W(v⁗ + Av″)² = −2.5249…` (difference 5e-41) [sym]. So the inequality
  holds with exactly the dropped square of RC3 §4, and is strict on this example.
- Not weaker than needed: the hair instance `t1L2_C` (`HairT138.lean:79`) applies it with `B`, `wW`, `a₂ = −k²`,
  `a₁ = −(7km + q/4)`, `a₀ = −8m² − (5/2)kp`; `mu2Hair_eq`, `e1Hair_eq` (`:60, :68`) identify the result with the
  certified fields `MU2`, `E1`, `E0` (`EIS/NumW.lean:33–41`). New closed forms `a1H″ = −(11/2)mp + 2k²q`,
  `e0H′ = −(13/2)mp + (5/2)k²q` (`HairT138.lean:30, 32`) and `e₁, e₀, c̃₁` recomputed along the profile ODE: equal [sym].

**`T8_level2_identity_statement` (`:57–63`) — faithful; new (not in RC3 §6).**
- Identity confirmed with concrete non-polynomial `A, B` (`lhs = rhs = −0.22999…`) [sym]; flux
  `R = W[(v‴ − P₁v″)(Av′ + Bv) − v″(A′v′ + Av″ + Bv′) + Av″²/2]` vanishes at `v″ = v‴ = 0` [hand].
- Against `ei:137` `T₈ = a[qv′ + (q′−1)v] + b[cos θ v′ − k sin θ v]`: `v″²` coefficient `(3/2)A′ + ψ′A/2 + B` gives
  `(ψ′q/2 + 5q′/2 − 1, ψ′ cos θ/2 − (5/2)k sin θ)`, bounded by the `T2` field; `(A″ + B′) = 2(q″, (cos θ)″)` gives
  `2Q_{2B}V₁V₂`; `−B′vv‴ + B′ψ′vv″` gives `Q_{2B}V₀(V₃ + Ψ₁V₂)` [hand]. This is the text bound and `rhs_iv.py` "4.9 T8".
- Hypotheses `A ∈ C²`, `B ∈ C¹` are what the hair data have; no inverse.

**`energyV2_identity_statement` (`:73–86`) — faithful, and sufficient for `U1Concl.V2_deriv`, `V2_cont`.**
- Conclusion = `HasDerivWithinAt V₂² (2⟨D₂v, q⟩_W)` on the closed `τ`-interval + continuity of the pairing:
  the shape of `U1Statement.lean:164–168` (`rhsV2 = 2∫W·D2v·vTau`, `:76`; `psiP2 := deriv dpsi` definitionally,
  `K6/HairWeight.lean:102`) [meas].
- End conditions: at each end and each `τ`, `q = q′ = 0` **or** `v″ = v‴ = 0`. Both alternatives checked on examples
  (`diff = 0` each) [sym]; flux `R = Wv″q′ − W(v‴ − P₁v″)q` vanishes under either [hand]. Text `ei:74` uses the first,
  `ei:151`(a) the second; U-1 supplies the second through `v_ends` (`U1Statement.lean:143`).
- Regularity is right: `q = v_τ` is only asked to be `C²` in `x`. This matters: written through the equation,
  `v_τ = ζ(wRHS)′` contains `w⁽⁵⁾`, which jumps on `B`; as `ζ∂ₓw_τ` it is `C³` (`w_cont`, `k ≤ 4`). No `∂_τ` of `v‴, v⁗`
  is asked. `∂_τ v″ = q″` only on the open `τ`-interval, endpoint derivative from continuity on the rectangle.
- Instantiation by WP-19: `Jet4` ← `v_jet4`; ends ← `v_ends`; continuity of `v″`, `q″` ← `w_cont`; `∂_τv″ = q″` ←
  `w_tau` (`k ≤ 3`) + Leibniz. One link is not a field of `U1Concl`: see **F-3**.
- Not vacuous (hypotheses hold for the examples above with `τ`-independent data, and for U-1 data).

## 2. Priority 2: `N_low′` and the MVT step (`EI2/NlowD.lean`, `Coef9.lean`)

- `hasDerivAt_NlowD` (`NlowD.lean:250`) is a `HasDerivAt (NlowAt S D α w) (NlowD …) x` about the **EIS** object
  `NlowAt` (the one inside `vtau` and `K2OR`), at `x ∈ (10.25, 60) ∖ B`, under `1 − k(u₀ + w) ≠ 0`, `1 − ku₀ ≠ 0`.
  `NlowD` (`:216–232`) read against `ei:133`: `d₀₁₀g‴ + (Dd₀₁₀ + d₁₀₀)g″ + Dd₁₀₀g′ + 2d₂₀₀g′g″ + Dd₂₀₀g′² +
  d₁₁₀(g″² + g′g‴) + Dd₁₁₀g′g″ + 3d₃₀₀g′²g″ + Dd₃₀₀g′³ + D(d₀₀₀)` with `g = w′`, `Dd = d^a + d^b·w″` — all 12 monomials
  present, same grouping after `ring` [hand]. `D(d₀₀₀) = A₁w″ + E_{0c}`,
  `E_{0c} = H(U) − H(u₀) − c₀′w + (l₁′ − c₀)w′`, `H = Dtot F` (`:148`): recomputed by hand from
  `d₀₀₀ = F(U) − F(u₀) − c₀w + l₁w′`, agrees, and agrees with `c2_t3d.py` docstring (`E0c(0,0) = 0`, `|E1c| ≤ A1`)
  and `RULES` (`U1′ = a2 + g1`, `a_j′ = a_{j+1}`, `g1 = 0` for `X^a`) [hand].
- **Is `F ∈ C²` available from the hypotheses? Yes.** `contDiffAt_U9_Flow` (`NlowD.lean:31`) proves `ContDiffAt ℝ 2`
  of the graph operator at every jet point with `1 − kU₀ ≠ 0` (no state hypothesis; `fun_prop` with the three
  non-vanishing side goals). `abs_E0c_le` (`:153`) takes `1 − k(u₀ + s) ≠ 0` for `|s| ≤ |w|` and the bounds on `B0C`
  on the leg `(u₀ + s, u₀′ + w′)` and on `B1C` on the leg `(u₀, u₀′ + s)`. Both legs stay in the product boxes
  `BoxIR`/`BoxF` (`EIS/Defs.lean:200, 204`, symmetric in `ω₀, ω₁`), so the fields `IR_B0, IR_B1, ZA_B1, ZB_B1,
  hd_B0` (`EIS/NumT.lean:87, 90, 165, 237, 260`) apply; the non-vanishing comes from the `kU` fields and
  `EIArith` (`T5Z1L2.lean:99–101`, `T5IRL2.lean:62–64`), i.e. the RC1 E-2 recipe. The MVT is
  `Convex.norm_image_sub_le_of_norm_deriv_le` on `uIcc`, with differentiability of the slices of `H` from `C²`
  (`diffAt_H_U0/U1`), so the `deriv`s inside `B0C`, `B1C`, `Dtot` are true derivatives where used, not junk.
- `B0/B1` fields hold only off `B` (they contain `u₀⁽⁵⁾`); the proofs use them only off `B` and take signs at a point
  outside `B`. Correct.

## 3. Priority 3: majorants against `rhs_iv.py` `_ei_v4` (sha256 `725faa16…`, = the hash cited in `EIS`)

Since `ei_level2` ends in the unmodified `EIS.I2`, `EIS.L2`, a wrong internal majorant cannot change the result; what
has to match the verifier is `EIS/Expr.lean`. Re-read line by line [hand]:

| Lean (`EIS/Expr.lean`) | `rhs_iv.py` | Result |
|---|---|---|
| `DV` `:56` | `DV = V4 + two_PSI1·V3 + PSI2·V2` | same |
| `SigmaZ` `:139–150` | `NZ` (19 summands) | same, term by term, `TF = max(ZA, ZB)`, `sZ`/`sG` placement, `hB0·sw16 + HB0·V0` |
| `R5` `:153–160` | `R5` (17 summands) | same, `S1z·D4 + S2z·W3` on `d110`, `B1·W1 + B0·A` |
| `I2` `:163–177` | `I2`, rows 4.1–4.7, T8–T12 | same |
| `L2` `:181–182` | `L_list` `c2 = fnwd + ABc·al·NAB + BTc·np3e + ABc·NP12`, on `V4, two_PSI1·V3, PSI2·V2` | same (`= c2·DV`) |

Fields consumed at level 2, statement re-read (variable, norm, weight, zone, direction):
`MU2` lower bound on `[10.25, 60]`, `dir=down`; `E1`, `E0` sup of `|·|`, `up`; `CF0..3 = sup_IR |commCoef 3..0|·(W/ρ)^½`
(`run_coup.py:76`, `c3..c0` — index reversal `CF0 ↔ c3` is as in the verifier row `CF0·D4`); `T2`, `Q2B` Euclidean
norm of the `(a, b)` pair on `[10.25, 60]`; `TC2` on IR with `(W/ρ)^½`; `PSI1`, `PSI2`, and `two_PSI1 ≥ 2·PSI1` from
`EIArith`. No mismatch. The internal families (`GZ` `T5Z1L2.lean:62`, `cIR`/`fIR` `T5IRL2.lean:25, 32`) are 13 entries
each; their sums are tied to `SigmaZ`/`R5` inside kernel-checked proofs, which I did not re-derive.
`FIDELITY.md` rows agree with what I read (line numbers of `rhs_iv.py` are off by one in places; harmless).

## 4. Priority 4: `ei_level2 : EIS.EI_level2_statement`, unmodified

- `Level2.lean:165` `theorem ei_level2 : EI_level2_statement`, with `open … EIS`; the only definition of that name
  is `EIS/EIStatement.lean:57` (grep) [meas]; that file is tracked and unmodified [meas].
- The `intro` list at `:166` is exactly the binder list of the statement; no extra hypothesis, no side lemma with an
  unproved premise (27 guards, 0 `sorry`). `ei_lemma : EI_statement` (`:259`) and `ei_hair : EI_hair_statement`
  (`:262`, with `eiArith_eiC`) likewise.
- `K2OR` is matched as a whole (`hK`, `Level2.lean:226–242`, through `EIMod.orRest_split`), not bounded: correct, it
  is the flux lemma's object.

## 5. Priority 5: hashes, guards, lint, junk values

- Hashes, guards, lint: §0, all pass.
- Inverses: the only `⁻¹` in EI2 are `(1 − k·u)⁻¹` in `ModL2.lean:287–303` (`T₉`), used after positivity is derived
  (`hpos`, `hal`, then `inv_anti₀`); none in a statement. `Statement.lean` has no division.
- `deriv`/`iteratedDeriv` junk: `deriv (NlowAt …)` on `B` and `v⁗` on `B` occur only under integrals; handled by
  finite exceptional sets (`pair_le_sumE`, `integral_congr_off`). `Dtot`, `B0C`, `B1C`, `dU1` are `deriv`-defined
  (`EIS/Defs.lean:60–107`); each use is preceded by `Dtot_eq_pd`/`dU1_eq_pd` under differentiability.
- `IntervalIntegrable (W v⁗²)` is a hypothesis of `T1_level2_statement` (needed: `Jet4.i4` gives only `v⁗ ∈ L¹`); the
  hair instance supplies it from `reg_W_v4_sq`. Without it the statement would be about a junk integral; it is there.

## 6. What `ei_level2` still assumes (unchanged, for the record)

`NumEIW`, `NumEIT` (certified fields; V-1 slivers certified in `step3nl_v4c_sliver/`, not yet pinned), `EIArith C`
(proved at `eiC`), the `σ_tip` enclosure, `EIReg` on `(−1, 61)` (RC3 F-2 bridge still open), `SupHyp`, `EIBox`, `BeBox`,
`ModBounds`. None is discharged by this package.

## 7. Findings

| # | Severity | Where | Finding | Fix |
|---|---|---|---|---|
| **F-1** | records | `WP21c_REPORT.md` "Not done"; PLAN_CORE_v2 AT-core | Per-file compiles only; `EI2/All.lean` is in no `Hairclip/All*.lean`; no `lake build`; uncommitted. Other agents' untracked dirs (`P3`, `SAD1`, `SAProof`, `Toolkit2`) sit beside it | add `EI2.All` to the next `All3.lean`, one `lake build` (1 thread), then commit on Micah's yes |
| **F-2** | process, closed by this review | PLAN lesson 2; RC3 §6 | The generic statements were proved before review, and `T8_level2_identity_statement` was not among RC3's two. Reviewed here (§1): no change needed | none; record that RC5 is the statement review |
| **F-3** | low; WP-19 | `Statement.lean:78–79`; `U1Statement.lean:108–112` | `energyV2` needs `C1J` chains `q → q₁ → q₂` in `x`, i.e. `x`-differentiability of `∂ₓᵏw_τ` (`k ≤ 3`) with derivative `∂ₓ^{k+1}w_τ`. `U1Concl` exports only continuity (`w_cont`) and the commutation `w_tau`. It follows (from `w_tau` at `k, k+1` and continuity: `G_k(σ, x+h) − G_k(σ, x) = ∫_x^{x+h} G_{k+1}(σ, ·)`), but nobody has written it | WP-19 proves it once (50–100 lines [est]) when instantiating; no change to `EI2` |
| **F-4** | records | `FIDELITY.md` | no row for the level-2 energy identity (it is not a summand, but it is the link `ei:74` ↔ `energyV2_identity`); `rhs_iv.py` line numbers approximate | add the row and exact lines at the next edit |
| **F-5** | hygiene | `final_*.log` | linter warnings only: unused section variables (`Level2.lean:58, 87`), 3 unused `simp` args, 3 no-op `fun_prop`, 2 deprecated `Set.Infinite.diff` | clean at the next touch; not before commit |
| **T-1** | text, next round | `ei:129`, `ei:151`(c) | RC3 T-1 confirmed in Lean: the density paragraph can be replaced by the flux identity `QT1`; add `QT1`, the `T₈` level-2 flux and the `V₂` energy flux to the sympy identity set (`WP21c/tools/d4_flux.py`, `t8_flux.py`) | text round |
| **T-2** | text, next round | `ei:151`(f) | says the `T₈` step uses (I5)–(I7) as pointwise identities with "no integration by parts beyond (a), (b)". At level 2 the identity is an integral identity whose flux vanishes because `v″ = v‴ = 0` at `10.25`, `60` (and at level 0 because `v = 0`); it is an integration by parts in the U-1 class (`v‴` Lipschitz suffices) | one sentence in (f) |
| **T-3** | text, optional | `ei:74` | boundary terms of the level-2 identity: the text cites `v_τ = (v_τ)′ = 0` at the ends, `ei:151`(a) cites `ζ, …, ζ‴ = 0` (i.e. `v″ = v‴ = 0`). Both are true and Lean accepts either; say one | wording |

## 8. Gate

| Question | Answer |
|---|---|
| Three generic statements faithful to `ei:72–76, 129, 137` and RC3 §6? | Yes (§1) |
| End conditions (`v″ = v‴ = 0`) correct and sufficient? | Yes [sym] |
| Vacuous? Weaker than WP-19 needs? | No; no (F-3 is a WP-19 lemma, not a statement defect) |
| 12-monomial `N_low′`, MVT step, `F ∈ C²` | correct; `C²` is proved from `1 − kU₀ ≠ 0`, which comes from the `kU` fields (§2) |
| Majorants = verifier level-2 rows | `EIS.I2/L2/SigmaZ/R5/DV` = `_ei_v4` / `L_list`, term by term (§3) |
| `ei_level2` proves the unmodified statement, no added hypothesis | Yes (§4) |
| Hashes, guards, lint, junk | pass (§0, §5) |
| **WP-21c** | **OK WITH FIXES** (F-1 before it counts as delivered into `All`; F-3 in WP-19; T-1..T-3 text round) |

Limits of this review: Lean was not compiled (the `rc=0` logs and olean times are the evidence); the proof bodies of
the 13-entry majorant families and of `mod_level2` were not re-derived by hand (kernel-checked, end statement fixed);
`NumEIW`/`NumEIT` field ↔ certificate fidelity is RC1's, only the level-2 consumers were re-read. Time: about 1 h.
