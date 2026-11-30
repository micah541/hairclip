# RC2 review: WP-21a, WP-21b, WP-21d, WP-15b

Date: Nov 26, 2026. Independent review, read-only (no Lean compile, no file outside `RC2/` written).
Lean tree: `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/` (`H/` below), HEAD b34c188, all 39 reviewed files untracked.
Texts: `writeup/lemmaU/bulk/fix27_texts_v44/` (`ei` = `ei_lemma_v4c_v44.tex`, `U1` = `U1_regularity_v44.tex`, `GS` = `GS_lemma_v44.tex`).
Verifier: `step3nl_v4c/verifier/rhs_iv.py` (sha 725faa16, matches the EIS docstrings), `closure.py`.

## Verdicts

| package | verdict | blocking |
|---|---|---|
| WP-21a (`EI/L0*`, 15 files) | **OK WITH FIXES** (records only) | none |
| WP-21b (`EI/Mod*`, 10 files) | **OK WITH FIXES** | none; B-1 must be proved before the join |
| WP-21d (`EI/Sups*`, 7 files) | **OK WITH FIXES** (minor) | none |
| WP-15b (`Lift/*`, `K5JoinOpen`, `K5JoinV2*`, 7 files) | **OK WITH FIXES** | none; E-1, E-2 are discharge/text items |

No soundness signal was found in any package. Nothing here closes step 3: these are pieces of the level-0 `E_I` inequality and of the K5 energy identity; the join, level 2, and the items below remain.

## 1. Mechanical checks (all four packages)

| check | result |
|---|---|
| live files = package snapshots | 39/39 identical (sha256): `WP21a/snap/final` 15, `WP21b/snap` 10, `WP21d/snap` 7, `WP15b/snap` 7 |
| `EIS/` = `RC1_FIX/snap/EIS` | 12/12 identical; `RC1_FIX/snap/SHA256SUMS` verifies |
| `L0Statement.lean` | b53d2002 = live = `snap/final` = `snap/L0Statement_pre_rename.lean` = sha in its only compile log (Nov 25 08:57) |
| forbidden tokens (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `admit`, `unsafe`, `opaque`, `extern`, `instance`, `macro`, `elab`, `open Classical`) | 0 hits in code. Only hits: the word "axiom" in a docstring (`L0All.lean:8`), "partial" in a docstring (`WindowRoot.lean:33`), `set_option pp.parens true in #print` (`L0Statement.lean:102-114`, display only) |
| axiom guards | 45 `#guard_msgs in #print axioms`, every expected text is exactly `[propext, Classical.choice, Quot.sound]`; every headline theorem is guarded (`wp21a_level0`, `mod_level0`, `sups_tier3`, `t3_state_of`, `t2_IR_shape_of`, `derivedSups_statement_proof`, `interp_statement_proof`, `chart_family`, `local_family`, `frame_path_extend`, `k5_join_open`, `chartAt_of_graph`, `local_chart_E`, `gs_chart_joint`, `k5_join_v2`, `_GSo`, `_graphSign`). Files with no guard of their own (7 `Mod*`, 6 `L0*`, `WindowRoot`, `K5JoinV2Statement`) are covered transitively |
| final compile logs | WP-21a (r4-r6 and the three Nov 25 logs), WP-21d (`*_resume26`), WP-15b (final runs listed in its report): rc=0, killed=False, start sha = end sha = live sha, `heavy=[]`. WP-21b: rc=0 for all ten final logs, **but no log records a source hash** (finding B-2) |
| compile order / stale oleans | import closure of the 39 files = 113 CWFlow modules: every olean exists, no dependency olean is newer than a dependent's olean. Three sources are newer than their oleans (`L0D000`, `L0Pair`, `L0Statement`, mtime Nov 26 16:44:46 from the rename pass); their content hash equals the hash in their Nov 25 compile logs, so nothing is stale (A-2) |
| `int_lint.py` | 0 hits in 39 files |
| `numerics_table.py --strict --require-pin` | 432 cert rows: 413 OK, **0 FAIL**, 19 UNREADABLE, 47 legacy, 0 unpinned; exit code 1 comes from the 19 UNREADABLE rows, all legacy tags in `Numerics.lean`, `M1Tip.lean`, `K6/NumericsK6.lean` and three prose lines in `EIS/`; none is in the four packages, which contain no `@cert` tag. Log: `RC2/numerics_table_strict.log` |
| name clashes | 0 duplicate declaration names between `L0*`, `Sups*` (both namespace `CWFlow.Hairclip.EI`) and `Mod*` (`EIMod`), by a text scan. The three sets have never been imported into one file (X-1) |

Helper scripts: `RC2/tools/logs_check.py` (its "latest log" choice is wrong for the WP-21b/d/15b log formats; those were re-checked by hand), `RC2/tools/olean_freshness.py`.

## 2. WP-21a: OK WITH FIXES

**What is proved.** `t4_level0`, `t5IR_level0`, `t5Z1_level0`, `t5_split`, `t6_level0`, each of type `T…_statement` from `L0Statement.lean`, and their conjunction `wp21a_level0` (`L0All.lean:27`).

- **A-1 (info, correction to the brief).** These five piece statements are **new** (`L0Statement.lean`, written Nov 25 08:57, after RC1). They are not instances of an RC1-reviewed statement; the RC1-reviewed `EIS.EI_level0_statement` is not proved by this package. Reviewed here:
  - Right sides: `EIS.I0` equals `I0T23 + V0·RQ + rowZ1 + rowIR + V0·C0W + I0mod` as text (whitespace removed, string-identical), so `rowZ1`, `rowIR` are verbatim the `I₀` summands, and the `T₄`, `T₆` right sides are the `V0·RQ`, `V0·C0W` summands.
  - Left sides against `ei:132-135` and `ei:79` (`EIS.K0OR`, `orRest`): `T₄` = `∫_IR W v(−cK₄ − c′K₃)` with the OR part in `orRest`; `T₅` = `−∫(Wζv)′N_low` on IR and on `Z₁` with the OR part the second integral of `K0OR`; `T₆` = `∫_{10.25}^{57} W v ζc₀′w` with the OR part in `orRest`. `t5_split` is (I10) with the zone rule. Faithful.
  - Hypotheses are a subset of those of `EI_level0_statement` (including the tip enclosure); `BeBox` only in the `Z₁` piece. Boxes used (`BoxIR` 1e-3; `BoxF` 0.02 / 0.5 split at 26, 0.02 for `w′`) are those of `EIBox` and of `closure.box_assert` (`constants.py:118-121`).
- **A-2 (low, records).** `L0D000`, `L0Pair`, `L0Statement` were touched by the rename pass without a content change and not recompiled; a `lake build` will rebuild them. Harmless.
- **A-3 (checked).** The rename changed identifiers only: `L0Reg` 9 lines (`contDiff_zetaL0`, `hasDerivAt_zetaL0`, `iteratedDeriv_wTilde_of_ltL0`), `L0T4` 3 lines (`continuous_rhoL0`); the other seven `*_pre_rename` files are byte-identical to the final ones.
- **A-4 (info).** `L0T5Z1` re-derives `|w″| ≤ s_Z` on `Z₁`, which is also `sups_tier3` clause 1 (WP-21d). Duplicate, not a defect.
- **A-5 (join obligation).** The pieces are inequalities between integrals; each holds as stated whether or not the left integrand is integrable. Summing them into `pair0` needs additivity, i.e. integrability of every piece, at the join.

## 3. WP-21b: OK WITH FIXES

**What is proved.** `mod_level0` (`ModLevel0.lean:138`): `⟨v, ζΦ_F′⟩_W + ⟨v, ζM′⟩_W ≤ I0modB + L0 + ∫_OR W v·orMod`, under the hypotheses of `EI_level0_statement` minus `BeBox`.

- **Checked.** `I0modB` (`ModLevel0.lean:32`) is string-identical to WP-21a's `EI.I0mod` (`L0Statement.lean:53`) and to the last seven summands of `EIS.I0`. `orRest_split` (`:44`) is a `ring` identity against the unchanged `EIS.orRest`; `orMod` is exactly its `T₉` and `T₁₂` parts (`ei:79`). `or_kept_eq` uses the true derivatives of `EAx`, `EBx` (`hasDerivAt_EAx/EBx`, with `1 − ku ≠ 0`, `1 − ku₀ ≠ 0` from `kuBox_of`/`kuZero_of`). The split of `|(a,b)| ≤ AB_x + AB_c`, `|β| ≤ BT_x + BT_c` into `I₀` and `L₀` entries matches `EIS.I0`/`EIS.L0` (`ei:137-140`). With WP-21a and K6 the summands of `I₀ + L₀ + K₀^OR` are all accounted for once.
- **B-1 (medium, open, as reported).** `t7_bound` (`ModT7.lean:131-133`) treats the non-integrable case by the junk value `∫ = 0`. The inequality is true as stated, but `mod_level0` keeps `⟨v, ζΦ_F′⟩` and `⟨v, ζM′⟩` as two integrals, and the join must split `pair0` (one integral of `ζ·deriv(L w + Φ_F + N + M)`). That needs interval-integrability of `W v ζΦ_F′` on `[10.25, 60]` and differentiability of each summand off `B`. It is provable from `EIReg` (`PhiF_hasDerivAt` off `B` exists; boundedness from `w5b`, `s5b`). **It must be proved, not assumed, before the join is called done.**
- **B-2 (low, records).** None of the 23 WP-21b logs has `sha256_start/end` or the lint line; the report's "rc=0 with hashes" holds only through file times. I checked: each source mtime ≤ its olean mtime, oleans in dependency order (`ModCalc` 08:45 … `ModT12` 09:08 Nov 25; `ModT7` 16:53, `ModLevel0` 16:54 Nov 26), sources = `snap/`. Fix: one recompile pass with the hashing wrapper, or the `lake build` of X-1.
- **B-3 (info).** `mod_level0` is a theorem, not a named `…_statement` Prop; fine for the join.

## 4. WP-21d: OK WITH FIXES (minor)

**What is proved.** `interp_statement_proof`, `derivedSups_statement_proof` (RC1-reviewed statements, `EIS/DerivedSups.lean` 94792064 unchanged), and the new `sups_tier3`, `t3_state_of`, `t2_IR_shape_of`.

- **`sups_tier3` (`SupsTier3.lean:120`) is faithful.** Against `ei:42` and `rhs_iv.py:130-137`:

  | clause | region | text / code | ok |
  |---|---|---|---|
  | `|w″| ≤ sZ` | `[16.25, 57]` | "sup over Z1 of \|g′\|" | yes |
  | `|v′| ≤ sOR` | `[57, 60]` | "sup over OR of \|v′\|" | yes |
  | `|w″| ≤ sg1` | `[10.25, 60]` | "sup over [10.25,60] of \|g′\|" | yes |
  | `|v′| ≤ sG` | `[10.25, 60]` | same | yes |
  | `|ζw″| ≤ S1z`, `|ζw‴| ≤ S2z` | IR | "sup over IR of \|ζg′\|, \|ζg″\|" | yes |

  `y ≥ 32` beyond 34.25 and `y ≥ 54.75` on OR hold for `yShift = 2.2490776515` (`DefsEnergy.lean:46`). `ζ′` bounds 35/96, 35/48 are proved exactly. Hypotheses `NumEIW`, `EIReg`, `SupHyp`, `BeBox` are those of the RC1 statements; no new one. Not vacuous: no hypothesis is stronger than in `EI_level0_statement`.
- **Tip enclosure in `t2_IR_shape_of` (`SupsClose.lean:74`).** `−2.25 ≤ σ_tip ≤ −2.249` is the same pair that already stands in the RC1-reviewed `EI_level0_statement`, `interp_statement`, `derivedSups_statement` (RC1 item 4b, accepted). It contains the verifier's enclosure `TIP = [−2.2490776515195, −2.2490776505754]` (`v4cert/c1_cut_sups.py:21`). It is used only for `χ = 1` on IR, `x_{χ1} ≥ 0` and the continuity of `w̃`. `t3_state_of` does not need it. `closure.box_assert` does not assert it (it is a step-1 fact, not a state box).
  - **D-1 (low, carried from RC1).** `c1_cut_sups.py:21` is a typed hull, not a certificate output. The discharge (WP-28) must cite the step-1 tip certificate.
- **Boxes in `t3_state_of`.** `EIBox.Ba/Bb/Bc/Bd` = `box_assert` `Bb_IR_jet` (1e-3), `Bc` (0.02), `Bd` (0.02 on `[16.25, 26]`, 0.5 beyond), table level 2.5e-4. Consistent.
- **D-2 (low).** `SupsClose.lean:63-70, 77` restate eight K6 literals (e.g. `0.0033654761100478945`) with no `@cert` tag, so `numerics_table` does not see them in this file. They are string-identical to `K6/CLink.lean:142…` and `K6/ShapeLink.lean:40`, and the proofs are `exact t3_state …` / `exact t2_IR_shape …`, so equality is kernel-checked. Suggest stating them through the K6 constant names.
- **D-3 (info).** Both closers conclude in `wl2`-norm form with K6 literals, not in the `I0T23` / `EIC` form; the link is `K6/CLink` at the join.

## 5. WP-15b: OK WITH FIXES

**What is proved.** `k5_join_v2`, `k5_join_v2_GSo`, `k5_join_v2_graphSign` (types are the three Props of `K5JoinV2Statement.lean`, 75a05c3a, unchanged since Nov 25), via `window_root`, `local_family`, `chart_family`, `contDiffOn_of_ode`, `ode_extend`, `frame_path_extend`, `chartAt_of_graph`, `k5_join_open`; plus `local_chart_E`, `gs_chart_joint`.

**Constructions, read at statement level.**
- `chart_family` (`TipLift.lean:312`): hypothesis is only "for each `τ ∈ [ta, tb]` a tip chart with `θ(0) = θ_tip` and `|ku| < 1`"; no continuity in `τ` and no injectivity of `Ψ` is assumed. Conclusion: `Θ, 𝒰` `C^∞` on an open `W ⊇ [ta,tb] × [−L,L]`, `Γ(τ,Θ) = Ψ(x,𝒰)`, `∂ₓΘ ≠ 0`, `1 − k𝒰 ≠ 0`, `𝒰 = u` on the compact set. The fixed `θ_tip` is what makes this true: `θ_tip` is a root of the foot-point equation at `x = 0` for every `τ`, so window uniqueness pins the continued root. Sound as a statement.
- `frame_path_extend` (`PathSmooth.lean:173`): from the one-sided ODE on `[a₀, b₀]` with values in an open `𝒪` to a two-sided `C^∞` solution on `(a₀ − ε, b₀ + ε)`. Standard.
- `k5_join_open` (`K5JoinOpen.lean:132`): the K5 identity over any open `R ⊇ [τa,τb] × [10.25, 60]`; chart past 60 comes from `W` open.
- `gs_chart_joint` (`JointChart.lean:326`): smoothness part of `GS:lem:open` only, and uniqueness of the graph function for nearby `P` **given** a tip chart there. Correctly not claimed: persistence of (GS°).

**Remaining hypotheses against the paper.**

| Lean hypothesis (`k5_join_v2_statement`) | paper | faithful |
|---|---|---|
| `Aa, Ab, Aβ` `C^∞` on open `𝒪 ⊆ ℝ⁴` | (P2′)(a), `U1:145` [hand] | yes, modulo E-1 |
| path in `𝒪` on closed `[τa, τb]`, `t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λb`, `α′ = λ̃α + β`, one-sided at the ends | (P2′)(b) and `U:eq:ode`, `U1:137-139`, `:146` [hand] | yes; the Lean statement needs neither uniqueness nor `c_j ≡ 0` |
| for every `τ`: tip chart on `|x| ≤ 60`, `θ(0) = θ_tip`, `|ku| < 1` | (GS) along the path = hypothesis of Theorem U-1 (`U1:165`), output of `GS:lem:boot`; `θ(0) = θ_tip` is `X(0) = 0`, proved in the paper by symmetry (`GS:76`) [hand] | yes; weaker than (GS) (`|u′|` bound not needed) |
| `IsCDF I γ` (I open), `t(τ) ∈ I` | (S4.1), C-1 | yes, modulo E-1 |
| `M` at `b_graph = −b` | `ei:64`; confirmed in `R_WP15_16` | yes |

- **E-1 (medium, text / discharge).** `IsCDF` requires `I` open (`Curve/Arclength.lean:429`) and the statement requires `𝒪` open in `ℝ⁴` with `P(τa) ∈ 𝒪`. At `τa = τ₁` this needs the flow, the (GS°) set and the modulation functions on a **two-sided** time neighbourhood of `t₁`. The paper defines `G` on `[t₁, t₁ + T) × …` (`U1:133`) and `𝒪 ⊂ 𝒪_GS` over it (`U1:145`): one-sided at `t₁`, not open in `ℝ⁴`. It is dischargeable (the flow exists before `t₁`: C-1 identifies it with the flow from Γ₀, and it is symmetric; WP-19-S `U1/ModStatement.lean:141` already takes `I = {t₀ < t < T_end}`), but `U:lem:graph` and (P2′)(a) must be restated on an open time interval containing `t₁`. Add to the K5 C4 text list.
- **E-2 (medium-low, join obligation).** `EIReg` (RC1 statement) asks for `w ∈ C⁴` on `(−1, 61)`. `chart_family` gives `𝒰` on an open `W` that reaches only some `δ > 0` past `x = 60`, and `k5_join_v2` does not export `𝒰` (its conclusion is about the given `u`, arbitrary outside `|x| ≤ 60`). The join needs either (i) a corollary exporting `𝒰` and a cutoff-extension lemma (the `E_I` quantities see `w` only on `[0, 60]`), or (ii) `EIReg` restated on an open neighbourhood of `[0, 60]`. Neither exists yet.
- **E-3 (low, open, as reported).** Not in Lean: first clause of `GS:lem:open` (openness of `𝒪_GS`; needs symmetry), evenness of `𝒰` (`EIReg.even`), the ray chart. WP-19-S states them; nothing proves them.
- **E-4 (low).** No non-vacuity instance for `k5_join_v2` (the report says the smoke instance was skipped). The hypotheses are those of the paper's U-1, so vacuity is not suspected; `Shrinker` has no Lean instance, so a full witness is not available anyway.
- **E-5 (info).** `TipLift` (parameter space `ℝ`) and `JointChart` (normed `E`) duplicate the foot-point machinery; `local_family` could be derived from `local_chart_E`. Not a defect.

## 6. Cross-package items

- **X-1 (should-fix before any commit).** None of the 39 files is in `Hairclip/All.lean`; all compiles are raw per-file; `L0*`, `Sups*`, `Mod*` have never been imported together. Add an `All2.lean` importing the four packages (and K6, Toolkit, EIS, SA, U1), run one `lake build` (1 thread, low priority), keep the log with source hashes, then commit. This also closes A-2 and B-2.
- **X-2 (join obligations, collected).** (a) integrability of the `Φ_F′` pairing (B-1) and additivity of all level-0 pieces (A-5); (b) `EIReg` on `(−1, 61)` from the chart (E-2) and evenness (E-3); (c) identification `I0modB = EI.I0mod` (`rfl`), `t3_state_of`/`t2_IR_shape_of` to the `I0T23` form via `K6/CLink` (D-3); (d) the V-1 sliver question (RC1 §2.4) still applies to the `NumEIT` table fields used by WP-21a/b; it is a hypothesis-side records item.
- **X-3.** Step 3 must still not be described as closed.

## 7. Findings by severity

| id | severity | where | item |
|---|---|---|---|
| B-1 | medium | `EI/ModT7.lean:131-133`, `ModLevel0.lean:138-145` | integrability of `W v ζΦ_F′` unproved; needed to split `pair0` |
| E-1 | medium | `K5JoinV2Statement.lean:60-62, 66-70`; `U1:133, 145` | open `𝒪`, open `I` at `t₁`: text is one-sided in `t` |
| E-2 | medium-low | `Lift/TipLift.lean:312-321`; `EIS/Hyp.lean:35` | chart reaches only `δ` past 60; `EIReg` wants `(−1, 61)` |
| X-1 | should-fix | all 39 files | no joint build, not in `All.lean`, uncommitted |
| B-2 | low | `WP21b/logs/*` | no source hashes in logs |
| D-1 | low | `EI/SupsClose.lean:75`; `c1_cut_sups.py:21` | tip enclosure needs the step-1 certificate at discharge |
| D-2 | low | `EI/SupsClose.lean:63-70, 77` | eight untagged literals restated from K6 |
| E-3 | low | `Lift/JointChart.lean:326` | openness of (GS°), evenness, ray chart not in Lean |
| E-4 | low | `K5JoinV2.lean` | no smoke instance |
| A-2 | low | `EI/L0D000, L0Pair, L0Statement` | source mtime newer than olean (content unchanged) |
| A-1, A-4, A-5, B-3, D-3, E-5 | info | | see sections |

## 8. Note on concurrent work (Nov 26, after the limit reset)

An assembly agent is adding files under `Hairclip/EI/` (seen: `JoinScratch.lean`; `Level0*` announced). They are outside this review. At the end of the review the 39 reviewed files were re-hashed against the four `SHA256SUMS` lists: 39 checked, 0 changed. Any later edit to a reviewed file voids the corresponding rows of section 1.
