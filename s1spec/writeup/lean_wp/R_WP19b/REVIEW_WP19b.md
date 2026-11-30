# REVIEW_WP19b: review of the WP-19 continuation (GS-4, `Bmod_closed`, (P2′) → U-1 glue)

28 Nov 2026. Reviewer: Fable. Read-only; nothing outside `lean_wp/R_WP19b/` was written. No Lean was compiled.

**Verdict: OK WITH FIXES. No blocking item.** `Bmod_closed_holds` proves the committed
`Bmod_closed_statement` unchanged; all five F-3 points of `R_WP19` are covered; `Bmod_closed_zero` and the four
glue lemmas are correct as stated. The fixes are records items, three small glue lemmas that are still missing,
and gaps in the report's open list. Step 3 is not closed by this package.

Evidence tags: [read] source read by me in full; [script] `tools/check_wp19b.py` (output `check_wp19b.out`);
[log] the writer's compile logs, not re-run; [hand] my own argument, not machine-checked.

## 0. What was reviewed

- The 7 files of `lean_wp/WP19/snap2/` (1,049 lines; the report says "≈1,150"). All read in full.
- Supporting definitions read: `U1/Defs.lean`, `U1/ModStatement.lean`, `U1/U1Statement.lean`, `DefsChart.lean`
  (`IsTipChart`, `GS`, `GSo`, `FramePt.curve`), `GSUniqueStatement.lean`, `DefsWellDefined.lean`, `BSMembers.lean`
  (`ValidityBox`, `wD1`, `wD2`), `Lift/JointChart.lean` (`frameFam`), signatures of `local_GSo`, `Misc.lean`.
- Not reviewed: `U1P/Join.lean` (live, 19:24, after `snap2`; see R-2).

## 1. `Bmod_closed_holds`

| Check | Result |
|---|---|
| `theorem Bmod_closed_holds : Bmod_closed_statement := by` (literal type) | yes [script, read] |
| `U1/*.lean`, `BSMembers`, `DefsChart`, `DefsEnergy`, `DefsWellDefined`, `GSUnique(Statement)`, `DefsCutoff`, `Shrinker`: working tree = blob at `090371e` = HEAD | equal [script] |
| Shadowing of `Bmod_closed_statement`, `BmodSet`, `GS`, `GSat`, `OMod`, `OGS`, `ContSet`, `SolvesOn`, `tipChart_unique` in live `U1P` (25 snapshotted files) | none [script] |
| `notation`, `macro`, `attribute`, `set_option`, `instance`, `axiom` in the 7 files | none [script] |

The proof is sequential closedness [read]. A limit `P*` of points of `𝔅_mod ∩ slab` is in the slab, so `t* ∈ I`
and `λ* ≥ ℓ₀ > 0`. Then:

| F-3 point | Where | Finding |
|---|---|---|
| (i) `C¹` closeness via the `u′` formula | `GS4C.uprime_eq`; used twice in `gs_limit_curve` (limit chart, and each `uₙ`) | covered. `uₙ′(x) = (1 − kuₙ)⟨cₙ′(θₙ), ν⟩/⟨cₙ′(θₙ), T⟩ → u′(x)` pointwise; `|u′| ≤ 1` by `le_of_tendsto`. One-sided at `±60` (`derivWithin` on the closed interval), as in `GS` |
| (ii) sign constancy | `GS4B.chart_near`, `hslope` | covered by avoidance: `s = ±1` is chosen per `x` from the sign of `⟨cₙ′(θₙ(x)), T(x)⟩`; monotonicity is only used inside the window at that `x`. No global sign is needed |
| (iii) `λₙ` bounded | `GS4D.gs_limit_frame` | covered: `closedBall q* (r/2) ⊆ {t ∈ I, λ ≠ 0}` (open), so `(t, λ, ξ)` stays in a compact set; uniform continuity of `Γ`, `∂_θΓ` on `closedBall × [0, 2π]`, extended to all `θ` by `IsCDF.periodic` |
| (iv) junk of `gsU` outside `[−60, 60]` | `BmodC`, `heqw`/`heqo`, `hW`, `hL`, `hD1`, `hD2` | covered: `shapeRhoSq_congr` (A, W₁), `Lam_congr` (it contains `VSq_congr`), `derivWithin_congr` (`wD1`), `iteratedDerivWithin_congr` + `iteratedDerivWithin_Icc_interior` (`wD2`); the strip `[29 − σ_tip, 32 − σ_tip]` is inside `(−60, 60)` by `SigmaTipBox`. `|α|` is closed directly |
| (v) `tipChart_unique` for the non-strict limits | `gs_limit_curve`, `hclose` | covered: one reference chart `(u*, θ*)` at `ε₀`; the chart built from any `(n, ε)` equals it on `[−60, 60]` (`|k u*| < 1` is the uniqueness hypothesis), hence `|u* − uₙ| ≤ C₁·40ε/c₀ + ε` eventually for every small `ε`: pointwise `uₙ → u*`, `θₙ → θ*`. `|k u*| ≤ ½` by `le_of_tendsto` |

Other steps of the route, all present [read]: `|c′| ≥ c₀` (`exists_lower_bound_deriv`, needs regularity of the
limit curve, from `IsCDF.reg` at `t* ∈ I` and `λ* ≠ 0`); `|θₙ′| ≤ 5/c₀`, `|⟨cₙ′, T⟩| ≥ c₀/10`; `θₙ` stays in
`[θtip ± 300/c₀]`; window IVT root with slope `≥ c₀/40`; regularity by the implicit function (`exists_implicit_E`)
and window uniqueness; `θ*(0) = θtip` because `θtip` is in the window at `x = 0` and `Γ_{P*}(θtip)` is real
(`frameFam_tip_im`, from `SymAbout` at `t* ∈ I`); injectivity by Rolle. Constants differ from the report's first
sketch (5 and 10 for 3 and 6); immaterial.

Continuity of the box quantities at `P*` uses the jointly `C^∞` local chart of `local_GSo` at `P*` ((GS) ⇒ (GS°),
`GS.gso`), `contOn_sliceIter` (joint continuity of `x`-jets, order ≤ 3 for `χW`, `ζ∂ₓW`) and `continuousAt_pint0`
(dominated convergence). `Λ` is unfolded to `shapeRhoSq 0, 2` and `VSq 0, 2`, which is the definition [read].

No hypothesis beyond the statement's is used (`Continuous D.f3` is not needed here).

## 2. `Bmod_closed_zero`

Correct [read, script]. Hypotheses = those of `Bmod_closed_statement` plus `Continuous D.f3`. The set is
`(𝔅_mod ∩ {∀ j, c_j = 0}) ∩ slab`, i.e. exactly the `ContSet.closed` shape for `𝔅 = 𝔅_mod ∩ {c_j = 0}`. Proof:
the limit is in `𝔅_mod ∩ slab` by `Bmod_closed_holds`; it lies in the open set `OGSP` (`t* ∈ I`, `λ* > 0`, (GS°));
`c_j` is continuous there (`cMod_smooth`); limits are unique.

## 3. Glue lemmas (`Glue.lean`)

| Lemma | Finding |
|---|---|
| `U1_along_modulation` | correct. Hypotheses: `IsCDF`, `SymAbout`, `SigmaTipBox`, `SlowData6`, `τ₁ < τ′`, and for `τ ∈ [τ₁, τ′]`: `P τ ∈ OMod` and the ODE within `Ici τ₁`. It instantiates `U1X_holds` with `𝒪 = OMod` (`OMod_open`), `Aa, Ab, Aβ = AMod · 0, 1, 2` (`AMod_smooth`), components of `P`; the derivative is restricted to `Icc τ₁ τ′` and projected. `t ∈ I`, `λ > 0` come from `OMod` |
| `OMod ⊆ 𝒪_GS` | **proved, not assumed**: it is the first conjunct of the definition of `OMod` (`tlx P ∈ OGS`). The term `(hsol τ hτ).1.1.2.2` has type `GSoAt S γ θtip ⟨t, λ, ξ, 0⟩`; U-1 wants `⟨t, λ, ξ, α τ⟩`. The two are definitionally equal because `FramePt.curve` does not use `alpha`; the kernel accepted it [log] |
| `U1_along_maximal` | correct: the previous lemma on `[τ₁, τ′]` for every `τ₁ < τ′ < τ_m`, from the (P2′)(b) clause |
| `maximal_noExt` | correct: from the maximality clause of (b), `τ_m = ↑τ_r`, `τ₁ < τ_r`, `P τ₁ = P₁`, it gives literally the non-extension hypothesis of `modulation_c_statement` |
| `BmodSet_alpha` | correct: projection of `ValidityBox.alpha`; `α_max = 5·10⁻⁴` |

Limits of the glue, none an error: see G-1 to G-3 below.

## 4. The report's open list

Accurate as far as it goes: (a), (c), (e), (f), the design rule (d), U-1 (c)/(d), the global `graphLemma` part.
Not complete. Missing:

- **G-1 slab identity and `ContSet` assembly.** `𝔅_mod` is not a subset of `{t ∈ I, λ > 0}` (`γ` is arbitrary
  off `I`; `λ < 0` is not excluded by `GSat`), so `ContSet.sub` needs `𝔅 = 𝔅_mod ∩ {t ∈ I, λ > 0}` (with or
  without `{c_j = 0}`). Its slabs equal those of `𝔅_mod` (R_WP19 §5, §6 (b)); the two-line identity and the
  `ContSet` constructor (`closed` from `Bmod_closed_holds`/`_zero`, `alphaBound` from `BmodSet_alpha`, `sub` and
  `modBound` as WP-20 hypotheses) are not written. Note [hand]: `sub` cannot be obtained by intersecting with
  `OMod`; `det m ≠ 0` is open, so that would break `closed`. The Neumann bound must hold on the whole closed set.
- **G-2 (b)+(c) corollary.** No lemma applies `modulation_c` to the maximal solution of (b) (`SolvesOn` from the
  (b) clause, `maximal_noExt`, `τ_m < ⊤`). About ten lines.
- **G-3 the chart depends on `τ′`.** `U1_along_maximal` gives a `uC` for each `τ′`; the cut-off radius `δ` may
  shrink as `τ′ ↑ τ_m`. On `[−60, 60]` all of them equal `gsU` (`u_gsU`), but past `60` they differ. `BSData.u` is
  one function, so the design rule "`B.u := uC` on all of `ℝ`" is defined only for a fixed `τ′`. WP-28 has to
  either run the bootstrap with a `BSData` per `τ′`, or prove a `τ′`-independent chart. [hand; consumers not checked]
- **Path in `𝔅_mod`** (bootstrap members + `Λ̄ ≥ sup L + 2C′`, R_WP19 N-2): in the first part of the report,
  not repeated in the continuation list.
- **Carried from R_WP19, not restated:** F-1 (no `lake build`, no aggregator, no commit), F-4 (`graphLemma`
  global part: listed as "skipped"), N-1 (text sentences), F-5 (wording of the `EIReg` bridge; now covered by the
  design rule).
- The first part of the report ("Not proved", items 1 and 4) is now out of date and not marked superseded.

## 5. Hygiene

| Item | Result |
|---|---|
| `snap2` hashes = `SHA256SUMS` = live files | 7/7 [script] |
| `snap` (18 files) still = live | yes [script] |
| Final log of each file: snapshot sha256 at start and end, `rc=0 killed=False`, no error | 7/7 [script, log] |
| Every `U1P` import finished its final compile before the importer's started | all 11 edges [script, log] |
| Axiom guards | 13, all `[propext, Classical.choice, Quot.sound]`, names matched, every `#print axioms` under `#guard_msgs` [script]. Guarded: `chart_near`, `gs_limit_curve`, `gs_limit_frame`, `Bmod_closed_holds`, `Bmod_closed_zero`, `U1_along_maximal`, `maximal_noExt`. `U1_along_modulation` has no guard of its own (it is used by `U1_along_maximal`, so covered); `BmodSet_alpha` none (a projection) |
| `int_lint.py` | 0 hits / 7 files |
| `int_plus_lint.py` | 0 hits / 7 files |
| Forbidden tokens (sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, unsafe, extern, opaque, csimp, ofReduceBool) | clean [script] |
| Warnings in final logs | one: `GS4B.lean:77` `push_neg` deprecated (cosmetic) [log] |

The one FAIL line of `check_wp19b.out` (1e) is `Join.lean`, see R-2. It is not a defect of the 7 files.

Limit: the logs are raw per-file compiles by the writer, with `-DautoImplicit=false`. No `lake build` covers `U1P`.

## 6. Items

| ID | Severity | Item | Fix |
|---|---|---|---|
| **R-1** | records; before it counts as delivered | `U1P` (25 files) is in no `All*.lean`, no `lake build`, uncommitted (R_WP19 F-1, unchanged) | aggregator, `lake build`, commit (Micah's go) |
| **R-2** | records | `U1P/Join.lean` (19:24, 6.6 kB, join identities and hand-off obligations) is live but in no snapshot and not in the report; compile logs `raw_U1P_Join_1/2.log` appeared during this review. Not reviewed | snapshot it, report it, review it |
| **G-1** | medium; before `modulation_c` is usable for `𝔅_mod` | slab identity and `ContSet` constructor for `𝔅_mod ∩ {t ∈ I, λ > 0}` (and the `{c_j = 0}` variant) not written; `sub` must hold on the whole closed set | 30–60 lines [est] in a new `U1P` file |
| **G-2** | low | no (b)+(c) corollary for the maximal solution | about ten lines |
| **G-3** | medium; WP-28 design | `uC` depends on `τ′`; the design rule fixes `B.u` only per `τ′` | decide in WP-28-S: `BSData` per `τ′`, or a `τ′`-independent chart |
| **D-1** | report | open list incomplete (§4); first "Not proved" list out of date; line count 1,049 not ≈1,150 | edit `WP19_REPORT.md` |
| **D-2** | cosmetic | `push_neg` deprecation; own guard for `U1_along_modulation` | with R-1 |
| **T-1** | text round | the Lean GS-4 uses no Arzelà–Ascoli: it needs the limit curve regular and periodic and `Γ_{P*}(θtip)` real (symmetry at `t* ∈ I`); the text's "Closed" paragraph could say this in one sentence. R_WP19 N-1 still owed | text round |

## 7. Answers to the five questions

1. Yes. The committed statement is proved unchanged, and the limit argument covers all five F-3 points (§1).
2. Yes (§2).
3. Yes. `OMod ⊆ 𝒪_GS` holds by the definition of `OMod` and is used as a proof term, not as a hypothesis (§3).
4. Accurate but not complete: G-1, G-2, G-3, `Join.lean`, and the carried items are missing (§4).
5. Clean for the 7 files: standard guards, both lints 0, no forbidden token, hashes equal, logs `rc=0` for the
   current hashes. Open: no `lake build` (R-1).
