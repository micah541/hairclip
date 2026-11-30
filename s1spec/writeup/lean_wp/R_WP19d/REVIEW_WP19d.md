# REVIEW_WP19d: review of WP-19d (G-1/G-2/D-2, U-1 (d) regularity, ray chart, `SAHypT.smooth` bridge, SymInst)

28 Nov 2026. Reviewer: Fable. Read-only; nothing outside `lean_wp/R_WP19d/` was written. No Lean was compiled.

**Verdict: OK WITH FIXES. No blocking item.** All seven files are correct as stated. `U1d_holds` proves
`U1d_statement`; `sa_smooth_of_U1d` concludes the committed `SAHypT.smooth` type exactly; G-1, G-2, D-2 and the
"SymAbout from `cdf_symmetric`" item of R_WP19 §6 (e) are closed. The fixes are: one gap in the open list (the
moving far region, O-1), three small glue lemmas, one correction to the report, and records. Step 3 is not closed
by this package.

Evidence tags: [read] source read by me in full; [script] `tools/check_wp19d.py` (output `check_wp19d.out`,
OVERALL PASS); [log] the writer's compile logs, not re-run; [hand] my own argument, not machine-checked.

## 0. What was reviewed

- The 7 files of `lean_wp/WP19d/snap/` (6 light, 1,209 lines, + `SymInst.lean`), all read in full except the
  body of `rayBase_cont` after l.125 (statement, proof plan and first half read; kernel-checked [log]).
- Supporting definitions read: `Shrinker.lean`, `DefsChart.lean` (`IsTipChart`, `IsRayChart`, `GRayWith`, `G`),
  `HandOff.lean` (`IsCharts`, `HandOffWith`), `BSMembers.lean` (`BSData`, `Ymax`, `f`, `MemGS`, `MemG`, `MemReg`,
  `BS`), `SAD1/HypT.lean`, `U1/ModStatement.lean` (`ContSet`, `SolvesOn`, (P2′)(b), (c)), `U1/Defs.lean`
  (`SymAbout`), `Curve/N1.lean` (`cdf_symmetric`), `Curve/Lift.lean` (`lift_isCDF`), signatures of
  `exists_pathChart`, `PathChart`, `local_family`, `window_root`, `tipChart_unique`, `M1Tip.lean` (`Num.TipS`).
- Text: `U1_regularity_v44.tex:122–131, 165–173, 194`; `continuation_v44.tex:33–40`.

## 1. G-1, G-2, D-2 (`ContSetMod.lean`)

| Item | Finding |
|---|---|
| `Iend`, `BmodI`, `BmodIZ`, `slab` | right sets: `Iend t₀ T_end` is the literal set of `modulation_c_statement`; `slab` is the literal set of `ContSet.closed` [read] |
| `BmodI_slab`, `BmodIZ_slab` | correct. On a slab `t₀ < s₀ ≤ t ≤ s < T_end`, `λ ≥ ℓ₀ > 0`, so the extra conjunct is automatic (`slab_sub`). The right side of `BmodIZ_slab` is the literal set of `Bmod_closed_zero` [read] |
| `contSet_BmodI`, `contSet_BmodIZ` | correct. `closed` from `Bmod_closed_holds` / `Bmod_closed_zero` through the slab identity; `alphaBound` from `BmodSet_alpha` with `α_max = 5·10⁻⁴`; `sub` and `modBound` are hypotheses on the **whole** set, as R_WP19b G-1 required (no intersection with the open `OMod`) [read] |
| `modulation_bc` | correct. (b) via `modulation_b_of6`; `SolvesOn` on `[τ₁, τ_r)` from the (b) clause; non-extension by `maximal_noExt`; conclusion is literally that of `modulation_c_statement` (`T_end ≠ ⊤`, `t → T_end` along `𝓝[<] τ_r`). `Continuous D.f3` comes from `SlowData6` [read] |
| D-2 | guard for `U1_along_modulation` present, standard [script] |

Note N-1 (not an error): `OMod = {tlx P ∈ 𝒪_GS} ∩ {det m ≠ 0}`, and the `𝒪_GS` half already holds on `BmodI`
(`t ∈ I`, `λ > 0`, (GS) ⇒ (GS°), as in `Bmod_closed_zero` l.249). So the true WP-20 content of `hsub` is only
`det m ≠ 0` on `BmodI`. A constructor variant taking that would save WP-20 a step.

## 2. The new statements

`theorem U1d_holds : U1d_statement := by` is the literal type [script]. `GRayAt`, `U1dConcl`, `U1d_statement` in
the source equal the `#print` in `logs/raw_U1P_U1D_2.log` [read].

**Faithful to the text.** U1:173 asks `z^A_k` continuous in `(τ, s)` and `C^∞` in `s` on `[ln 14, ln 700]`; U1:194
derives it from "`f = ∂_y𝓗(P(τ); y)` is `C^∞` in `y` with `∂_τ∂_y^k f` continuous" (U:lem:graph, ray half). The
Lean conclusion is stronger: one `(Θr, H)`, jointly `C^∞` on an open `W ⊇ [τ₁, τ′] × [14, Y₁]`, with the graph
identity and a uniqueness clause. `GRayAt` = WP-9 `IsCharts` (reviewed in R3) + the (GS°) bounds; `LinkedRay` =
the `ray`/`link`/`dir` fields of `IsCharts` on a general arm `[0, L]`. Differences from the text, all on the safe
side:
- the text does not say why "the" ray chart is well defined when the curve meets `{rayY = y}` several times; the
  Lean statement does (link to the tip arm + direction + arm bound, hence `184 < Y₁`). Text sentence owed (T-1);
- `SymAbout` is not a hypothesis (it is not needed: (GS°) along the path comes from the witnesses);
- only the regularity part of (d). The report says so.

**Non-vacuous.** No formal witness (none is cheap: it needs a closed CDF solution with a hair-clip arm). The
hypotheses are those of the reviewed `U1_statement` (minus `SymAbout`, `SigmaTipBox`) plus the witness clause, and
the intended instance satisfies them: at `τ₁` the witness is `HandOffWith.charts` (`IsCharts … 700`) with
`gs_ku`, `gs_du` [cert: step 4 (H4) incl. `AUDIT_H4/h4_true.json`, GS-1]. The conclusion is not trivial: the
`unique` field ties `H(τ, ·)` to every witness, so `H` cannot be junk. I found no contradictory or trivialising
hypothesis [hand].

**Hypotheses.**

| Hypothesis | Status |
|---|---|
| `3/2 ≤ S.k 0` | true, certified `k(0) ∈ [1.53982063762, 1.53982063822]` (`s1_tight/README.md`; that file is unpinned, TRUE_READ note). Sign convention as elsewhere (`M1Tip`). Only `|S.k 0| ≥ 3/2` is used |
| `‖S.Γ 0‖ ≤ 3` | true, certified `D ∈ [2.50080627654, 2.50080627668]`. `Γ(0)` is the tip (`Shrinker` parameter = arclength from the tip) |
| both | **already available as `Shrinker` facts**: `Num.TipS.k0_ge : 1.5398 ≤ S.k 0`, `Num.TipS.D_le : S.D ≤ 2.5009` (`M1Tip.lean:41, 44`; `S.D = ‖S.Γ 0‖` by `rfl`). The report's "`Numerics.Tip` has them only as bare reals" overlooks this (C-1) |
| arm bound | not a hypothesis: `GRayAt.arm` proves `rayY ≤ ‖Γ(0)‖ + |u(0)| + 3x ≤ 3 + 1 + 180 = 184 < Y₁` from `|k(0)u(0)| < 1`, `|u′| < 2` [read] |
| (G) witness `GRayAt` on `[14, Y₁]` at every `τ` | dischargeable: `gRayAt_of_mem` from `MemGS`, `MemG` and `700 ≤ Ymax(τ)` |
| path ODE, `𝒪`, `𝒜` | as `U1_statement`; from (P2′)(b) as in `U1_along_modulation`. The U-1 (d) analogue of that lemma is not written (O-2) |

## 3. `rayChart_unique`, `rayChart_family`, `rayBase_cont`

**`rayChart_unique`: sound** [read, hand]. The argument never uses injectivity of the curve. It works in the
parameter: `g = rayY ∘ c`, and both `ϑ_a, ϑ_b` are continuous monotone sections of `g` over `[Y₀, Y₁]`.
- Base (`ray_base_not_lt`): if `ϑ_a(Y₀) < ϑ_b(Y₀)`, either `ϑ_b(Y₀) ≤ ϑ_a(Y₁)`, then by IVT `ϑ_b(Y₀) = ϑ_a(y)`
  and `g` gives `y = Y₀`, contradiction; or `ϑ_a(Y₁)` lies between two arm parameters `θ(x_a), θ(x_b)`, then by
  IVT on `θ` it is `θ(x)` with `g(θ x) = Y₁`, against the arm bound.
- With equal bases: a value of one section below the top of the other is a value of the other at the same `y`.
- Monotonicity from continuity + injectivity; the direction from `dir` (non-strict, but `θ(0) ≠ θ(L)` and `ϑ`
  injective fix the sign); the decreasing case by `θ ↦ −θ`.
Self-crossings of `S₁` or of the immersed curve do not matter: two different arcs through the same point have
different parameters, and the statement is about parameters. What makes it work is the link to the common arm
and the arm bound; both are hypotheses, and the arm bound is proved under (GS°). `h` follows from `ϑ` by `rayH`.

In `U1dConcl.unique` the foreign witness has its own tip chart; it is reduced to the chosen one by
`tipChart_unique` (same `θ(0) = θtip`, `|ku| < 1`), then `rayChart_unique` applies. Correct [read].

**`rayChart_family`: sound** [read]. Root equation `rayY(Γ(τ, θ)) − y`, `∂_θ = rayY(∂_θΓ) = 1/ϑ′ > 0` along an
increasing chart (`rayY_pθ_pos`; non-vanishing from differentiating `g(ϑ y) = y`). `local_ray` continues the
window root from `ϑ(τ₀, ·)` and identifies it with `ϑ(τ, ·)` for nearby `τ` by window uniqueness at the base
(this is where base continuity is used) and `sections_eq`. Joint continuity of `ϑ` on the rectangle follows, then
one `window_root` on the compact rectangle. Hypotheses: `Γ` `C^∞` on an open `U`, charts in `U`, monotone,
continuous base.

**`rayBase_cont`: statement right, proof plan sound** [read to l.125, hand]. Base = `θ(τ, x(τ))` with `x(τ)` the
link point; `r > Y₀` right of it (`right_gt`, IVT + arm bound: sound [read]); `x(τ) → x(τ₀)` from above by
compactness, from below by `∂ₓr > 0` at the link point (the tip chart lives on `[−L, L]`, so a point left of
`x(τ₀)` exists also when `x(τ₀) = 0`). Joint continuity of `θ` from WP-15b `local_family`.
`rayFamily_of_tip` fixes one orientation along `[ta, tb]` (`θ(τ, L) − θ(τ, 0)` continuous, never zero) and
reflects in the decreasing case. Correct [read].

## 4. The bridge `sa_smooth_of_U1d`

- Conclusion = committed `SAHypT.smooth`, character for character after whitespace normalisation [script]:
  `ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700))`.
  `SAD1/HypT.lean`, `BSMembers.lean`, `U1/*` are unmodified against HEAD `090371e` [script].
- Proof correct [read]: `B.f τ y = derivWithin (B.h (τ, ·)) (Icc 14 (Ymax τ)) y`; restricted to `Icc 14 700`
  (`derivWithin_Icc_restrict`, `C¹` on the larger interval); `B.h = H` on `[14, 700]` by `U1dConcl.unique`
  applied to `gRayAt_of_mem`; `H` is differentiable at interior points of the open `W`, so the one-sided
  derivative at `14` and `700` is `∂_yH`. Then congruence with `(τ, s) ↦ ∂_yH(τ, e^s)`. Also gives
  `B.f τ y = ∂_yH(τ, y)` on the rectangle.
- `isCharts_restrict` correct (sign of `dir` survives because `ϑ` is strictly monotone on `[14, Ymax]`).

**Conditions.**

| Condition | Available? |
|---|---|
| `B.P τ = ⟨t, λ, ξ, α⟩(τ)` on `[τ₁, τ′]`, `B.τ₁ = τ₁` | by construction of the `BSData` in WP-28 (R3 F-2: tie path and `BSData`). Nothing to prove beyond the definition |
| `MemGS ∧ MemG` on `[τ₁, τ′]` | this is `MemReg`, a conjunct of `Mem`; `BS τ′` gives it on `Icc B.τ₁ τ′`. Non-circular: only the non-strict members on the closed interval are used, as in U1:167 |
| `700 ≤ Ymax(τ)` | `Ymax = 700 λ₁/λ(τ)`; needs `0 < λ(τ) ≤ λ₁`. `M1FrameLaw.lam_antitoneOn` (l.122, needs `4·ā < 1`) is the lemma; the two-line consequence is not written (in the report's WP-28 list) |
| `U1dConcl … 700 …` | `U1d_holds` with `Y₁ = 700 > 184`, witnesses from `gRayAt_of_mem` |

**G-3 for the ray chart: harmless** [hand]. `W`, `Θr`, `H` depend on `τ′`, but every consumer reads `B.h(τ, ·)`
only on `[14, Ymax(τ)]` (`B.f`, `MemG`), and there it is canonical: `rayChart_unique` + `tipChart_unique` hold
at each single `τ` on `[14, Ymax(τ)]` (`Ymax ≥ 700 > 184`). So one `B.h` can be fixed for all `τ` by choice,
independent of `τ′`, and `sa_smooth_of_U1d` then gives `smooth` for every `τ′`. The same holds for
`SAHypT.u_smooth` (on `[−60, 60]`, where `uC = gsU`). G-3 bites only where a consumer needs `u` past `60`
(`EIReg` on `(−1, 61)`). The report's sentence "the same applies to the U-1 (d) chart" is too pessimistic.

## 5. `SymInst.lean`

Correct [read]. `symAbout_of_isFlow` is `symAbout_of_conj (cdf_symmetric h hsym)`; the lifted `γ` is literally
the `γ` of `IsFlow.lift_isCDF` (`fun q => Φ q.1 (Circle.exp q.2)`), the interval is `Ioo 0 T` in both, and
`θtip = 0`. Guard standard; compiled once, rc=0, 295 s [log]. This closes R_WP19 §6 (e) "SymAbout from
`cdf_symmetric`". What stays a hypothesis: `IsFlow` and the symmetry of `Φ 0` (C-1, hand-off curve), as the
report says. Small gap: the (P2′)(c) lemmas are stated on `Iend 0 ↑T = {t | 0 < t ∧ (t : EReal) < ↑T}`, not on
`Ioo 0 T`; the set equality (one `Set.ext` with `EReal.coe_lt_coe_iff`) is not written (O-2 (iii)).

## 6. The report's open list

Accurate as far as it goes. Missing or wrong:

- **O-1 (not listed): the moving far region.** `U1d_statement` covers a fixed rectangle `[τ₁, τ′] × [14, Y₁]`;
  with `Y₁ ≤ min Ymax = 700` the part `700 < y ≤ Ymax(τ) = 700λ₁/λ(τ)` of `Ω(τ)` is not covered. `SAHypT.smooth`
  does not need it. The last sentence of U1:173 does ("every energy … compactly supported in the region where
  (G) holds (the window energies of Lemma U and the zone-III energies)"), and Lemma U's centres go to `700λ₁`.
  Rectangles `[τ₀, τ′] × [14, Ymax(τ₀)]` cover every point but give smoothness only from the right in `τ` at
  the top edge. A variable-top version is needed before the Lemma U regularity hypotheses are discharged (for
  example the family theorem in `y = 14 + s(Ymax(τ) − 14)`, `s ∈ [0, 1]`; `Ymax` is `C^∞` in `τ`). No committed
  consumer yet [script: only `SAHyp(T).smooth` reads `B.f` regularity].
- **O-2 (glue not written):** (i) the composite "path of (P2′)(b) + `MemReg` on `[τ₁, τ′]` ⇒ `SAHypT.smooth`"
  (`U1d_holds` with `𝒪 = OMod`, `𝒜 = AMod` as in `U1_along_modulation`, then `gRayAt_of_mem`,
  `sa_smooth_of_U1d`); (ii) `700 ≤ Ymax(τ)` (listed); (iii) `Ioo 0 T = Iend 0 ↑T`.
- **C-1:** `S.k 0`, `‖S.Γ 0‖` are listed as open "Shrinker facts (`Numerics.Tip` TODO(WP-8))". They exist:
  `Num.TipS` (`M1Tip.lean`).
- G-3 wording for the ray chart (§4).
- Carried, still open: R_WP19b R-1 (no aggregator, no `lake build`, no commit; now 32 `U1P` files +
  `SymInst`), R_WP19 F-4 (`graphLemma` global part), text items N-1/T-1 of the earlier reviews.
- Listed correctly: U-1 (c); U-1 (d) energy part; `rhsA/rhsB = 2·pairE0/2·pairE2` (Task 4; I did not check the
  Task 4 reading); G-3 for `uC`.

## 7. Hygiene

| Item | Result |
|---|---|
| snapshot = `SHA256SUMS` = live | 7/7 [script] |
| final log per file: hash at start and end = snapshot, `rc=0 killed=False`, no error | 7/7 [script, log] |
| every untracked CWFlow import (transitively) older than the importer's final compile start | 7/7 [script] |
| axiom guards | 15 (14 light + 1), all `[propext, Classical.choice, Quot.sound]`, names matched, no unguarded `#print axioms` [script] |
| `int_lint.py` | 0 hits / 7 files |
| `int_plus_lint.py` | 0 hits / 7 files |
| forbidden tokens (sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, unsafe, extern, opaque, csimp, ofReduceBool) | clean [script] |
| `notation`, `macro`, `attribute`, `instance`, `set_option` (other than `pp.parens` on the three `#print`) | none [script] |
| tracked files under `Hairclip/`, `HairclipGlue/`, `Curve/` vs HEAD `090371e` | unmodified [script] |
| name clashes of the 45 new declarations with other `U1P` declarations | none [script] |
| warnings in final logs | two unused-variable warnings (`ContSetMod.lean:42` `P`, `RayFamily.lean:44` `hU`), cosmetic [log] |

Limits: raw per-file compiles by the writer with `-DautoImplicit=false`; no `lake build` covers `U1P` or
`SymInst`. `SymInst` has a single compile log. The three `#print` commands in `U1D.lean` add build noise; drop
them or keep them deliberately when the aggregator is made.

## 8. Items

| ID | Severity | Item | Fix |
|---|---|---|---|
| **R-1** | records; before it counts as delivered | `U1P` (32 files) + `HairclipGlue/SymInst.lean` in no aggregator, no `lake build`, uncommitted | aggregator (light) + heavy build of `SymInst`, commit (Micah's go) |
| **O-1** | medium; before Lemma U / zone-III regularity is discharged | U-1 (d) only on a fixed rectangle; the region `700 < y ≤ Ymax(τ)` is not covered and not in the open list | variable-top family theorem; add to the report |
| **O-2** | low | glue: composite `MemReg` + (P2′)(b) path ⇒ `SAHypT.smooth`; `700 ≤ Ymax`; `Ioo 0 T = Iend 0 ↑T` | 40–80 lines [est] in a new `U1P` file |
| **C-1** | report | `k(0)`, `D` hypotheses follow from `Num.TipS` (`M1Tip.lean:41, 44`); G-3 is harmless for the ray chart and for `u` on `[−60, 60]` | edit `WP19d_REPORT.md`; two-line corollary `U1d` from `TipS` |
| **N-1** | optional | `contSet_BmodI.hsub`: only `det m ≠ 0` is a real WP-20 input | constructor variant |
| **T-1** | text round | U1:131 "the same argument" for the ray chart: say that the chart is that of the tip arc (starts on the arm, same direction) and is unique because `rayY ≤ 184 < 700` on the arm `x ≤ 60` | one sentence |
| **N-2** | cosmetic | two unused-variable warnings; `#print` in `U1D.lean`; `s1_tight/README.md` (source of `k(0)`, `D`) is unpinned | with R-1 / next manifest stage |

## 9. Answers to the seven questions

1. Yes. Constructors, slab identities and `modulation_bc` are correct (§1).
2. Faithful (stronger than the text on regularity, regularity part only), non-vacuous by the intended instance
   (no formal witness), hypotheses true and certified or dischargeable; the `S₁` facts are already in `Num.TipS`;
   the arm bound is proved, not assumed. `U1d_holds : U1d_statement` literally (§2).
3. Yes, the IVT-only argument is sound; self-crossing is irrelevant because the argument is in the parameter and
   uses the link to the arm and the arm bound. `rayChart_family` and `rayBase_cont` are sound (§3).
4. Yes, exactly the committed field. The conditions are available (`MemReg` from `BS`, path by construction,
   `Ymax` from `lam_antitoneOn`). The `τ′`-dependence of `(Θr, H)` does not matter for `SAHypT.smooth` (§4).
5. Yes (§5).
6. No: O-1 is missing, O-2 (i), (iii) are missing, C-1 is listed as open but exists (§6).
7. Clean: guards standard, both lints 0, no forbidden token, hashes equal, logs `rc=0` for the current hashes.
   Open: no `lake build` (R-1).
