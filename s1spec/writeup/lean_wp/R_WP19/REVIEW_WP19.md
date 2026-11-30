# REVIEW_WP19: independent review of WP-19 (modulation proofs, U-1, bridges)

28 Nov 2026. Reviewer: Fable. Read-only; nothing outside `lean_wp/R_WP19/` was written. No Lean was compiled.

**Verdict: OK WITH FIXES. No blocking item.** The proved theorems prove the committed WP-19-S statements
unchanged, the stronger `U1X_statement` is sound, and the two bridges are correct as stated. The fixes are
records/build items and gaps in the report's "remaining" list. Step 3 is not closed by this package.

Evidence tags: [read] source read by me; [script] `tools/check_wp19.py` (output `check_wp19.out`, ALL PASS);
[log] the writer's compile logs, not re-run; [hand] my own argument, not machine-checked.

## 0. What was reviewed

- The 18 files of `lean_wp/WP19/snap/` (3,250 lines). They equal `SHA256SUMS` and the live `U1P/` files [script].
- Read in full: `U1Main`, `All`, `Chart`, `U1A`, `U1W`, `U1R`, `Graph`, `Graph2`, `ModA`, `ModB`, `ModC`, `Misc`.
  Theorem lists only: `Slow`, `Slice`, `PInt`, `ODE`, `U1E`, `U1B` (their content is checked by the kernel against
  statements that I did read).
- Not reviewed: `U1P/GS4A.lean`, which appeared in the live directory at 18:41, after the snapshot.

## 1. Proved theorems against the committed statements

| Check | Result |
|---|---|
| `U1/*.lean`, `EIS/Hyp.lean`, `EIS/EIStatement.lean`, `SAD1/HypT.lean`, `BSMembers.lean`: working tree = blob at `090371e` (HEAD) | equal [script] |
| `U1_holds : U1_statement`, `modulation_a/b/c_holds : modulation_a/b/c_statement`, `gsGap_open_holds : gsGap_open_statement` | literal types [script, read] |
| A second definition of any `U1/*` name in `U1P` (shadowing) | none [script]; repo-wide, each statement name is defined once [read] |
| Hidden hypotheses | none possible: each headline type is a closed `Prop`; no instance arguments, no default or auto-param fields in `U1ConclX`, `SlowData6`, `PathChart`, `U1Hyp` [read] |
| Final log of each file carries the snapshot sha256 at start and end, `rc=0`, no error | 18/18 [script, log] |
| Every `U1P` import was last compiled before its importer | all 22 edges [script, log] |

Limit: the logs are raw per-file compiles by the writer. No `lake build` exists for `U1P` (F-1).

## 2. `U1ConclX`, the cutoff chart, the strip, `|k uC| < 1`

- `U1ConclX extends U1Concl` with two extra fields; `U1X_statement` has the hypothesis block of `U1_statement`
  word for word [script]; `U1_holds` is `h.toU1Concl`. So it is stronger and the projection is real [read].
- Chart: `uC(τ, x) = φ_δ(x)·𝒰(τ, x)`, with `φ_δ = 1` on `|x| ≤ 60 + δ/3` and `0` on `|x| ≥ 60 + 2δ/3`; `𝒰` is the
  WP-15b chart on `W₀ ⊇ T × (−60−δ, 60+δ)`. `uC_smooth` splits at `|x| < 60 + 5δ/6` (inside the tube) and
  `|x| > 60 + 3δ/4` (where `uC = 0`); the two cases overlap, so the cover is complete [read].
- `W = T × ℝ`, `T` open `⊇ [τ₁, τ′]`, so `W_full` and `rect_sub` hold honestly [read].
- No junk where a true value is needed [read]:
  - on the open set `T × (−60−δ/3, 60+δ/3)`, `uC = 𝒰`, so every value and every two-sided `x`-derivative on
    `[−60, 60]` (endpoints included) is that of the true chart; `u_gsU`, `u_chart`, `w_eq`, `w_eq_x`, `w_far` use
    only this set;
  - `ζ = 0` for `x ≥ 60`, `χ` is supported in `x ≤ 32 − σ_tip`, `ipRho` is `∫₀^{xChi1}`, `VSq` is `∫_{10.25}^{60}`:
    no energy sees `uC` past 60;
  - for `x ∈ (60+δ/3, 61)` the slice is not the curve's chart. `EIReg` asks only regularity there, and the `E_I`
    statements are quantified over every `w` in `EIReg`, so this is sound. See F-2(d) for the one condition on
    the consumer.
- `ku`: from the `|k·gsU| < 1` clause of (GS°) and `u_gsU`, on the rectangle only, which is what RC3 F-4 asked [read].

## 3. Bridges

- `eiReg_of_U1ConclX`: all seven fields as stated, for `w = wFun D α uC (τ, ·)`, `B = BU1 S`, every
  `τ ∈ [τ₁, τ′]`. `(−1, 61)` comes from `W_full`; `even` from `u_even` near `0` and evenness of `ψ̂₃, ĥ₂`; `w5b`
  from `w_d5_bdd`; `s5`, `s5b` from `SlowData5` (`Slow.lean`). It takes any `U1ConclX`, not only the constructed
  one [read]. RC3 F-2 / RC2 E-2 are resolved by this route without congruence lemmas.
- `sa_u_smooth_of_U1Concl`, `sa_alpha_smooth_of_U1Concl`: correct; the target sets are exactly `SAHypT.u_smooth`
  and `alpha_smooth`. Their hypotheses `B.τ₁ = τ₁`, `B.u = uC` on the rectangle, `B.alpha = α` are obligations
  of whoever builds the `BSData` (F-2(d)) [read].
- Not bridged, as the report says: `SAHypT.smooth` (ray chart, U-1 (d)), `chart`, `dprof`, `tip`, boxes.

## 4. (P2′) and (GS) openness against the text

| Lean | Text | Finding |
|---|---|---|
| `modulation_a_holds` | U1:145, 151–155 | matches. `c_j` via local charts of `local_GSo` and a parametric-integral lemma; `𝒜` by Cramer; `(c_j∘P)′ = 0` from `mᵀ𝒜 = −r`. `𝒪 ⊃ 𝔅` is not part of it (it is `ContSet.sub`) |
| `modulation_b_holds` | U1:146, 156 | matches; uniqueness and maximality included; field `C^∞` (text says `C¹`) |
| `modulation_c_holds` | U1:147, 157 | matches for a general `𝔅` with `ContSet`. The proof is the text's (log λ Lipschitz, Cauchy limit, closed slab, extension). `T_max = ∫λ⁴` is not stated (trivial) |
| `gsGap_open_holds` | U1:131, GS:108 second sentence | matches (gap `c₁ < ½`, `c₂ < 1` gives (GS) nearby) |
| `OGS_open`, `local_GSo`, `gsU_even` | U1:131, GS:108 first sentence | matches, locally. The global `V`, `𝒰` of `graphLemma_statement` is not proved (F-4) |

**What "the symmetry supplies the tip condition" relies on** (`Graph.lean`, `local_GSo`) [read]:
1. `SymAbout` at `θ = 0` only: `γ(t, θtip)` is real for `t ∈ I`. This is why the neighbourhood is cut to
   `{t ∈ I, λ > 0}` and why `IsCDF.isOpen` is needed.
2. `ξ, λ` real, so `Γ_P(θtip)` is real.
3. `S.sym` (tip of `S₁` on the axis) and the `Shrinker` field `tip_tangent` (`T(0) = −i`): hence the foot-point
   equation at `x = 0` vanishes at `θ = θtip`.
4. WP-15b's window uniqueness: the window at `x = 0` is centred at `θ₀(0) = θtip`, so `θtip` is in it for
   every nearby `P`, and is the root.
The full reflection is used only for evenness (`reflect_tipChart` + `tipChart_unique`). Without `SymAbout`
the Lean (GS°) (which fixes `θ(0) = θtip`) is not open, so the hypothesis is necessary, not a convenience. The
text sentence (RC3 T-2, N-1) is still owed.

## 5. Non-vacuity

- U-1: the hypotheses are those of the reviewed `k5_join_v2_statement` plus `SymAbout I` and `SigmaTipBox`; the
  intended instance (flow from C-1 on an open `I ∋ t₁`, `AMod` on `OMod`, the (P2′)(b) path) satisfies them
  [hand]. No hypothesis is contradictory or trivialising that I can find; `SymAbout` is on `I` only (RC3 F-1
  fix is in the committed files).
- (P2′)(a): the last clause holds for any `s` by the chain rule; harmless.
- (P2′)(c): `ContSet` is satisfiable in principle; `cbar ≥ 0` is derived, not assumed. With `𝔅 = BmodSet ∩
  {t ∈ I, λ > 0}` the slabs equal those of `BmodSet` (needs a two-line set identity, not written).
- I did not build formal witnesses.

## 6. The report's remaining-hypotheses list, and the Arzelà–Ascoli-free route

The four numbered items are accurate. The list is **incomplete** (F-2). Missing:

(a) For (P2′)(b): `P₁ ∈ OMod`, i.e. `det m(P₁) ≠ 0` (Neumann bound, WP-20) and (GS°) at `P₁`, and
    `c_j(P₁) = 0` ((S4.3), a hand-off item).
(b) Glue between (P2′) and U-1, which the report calls "discharged by" but no lemma states: `P : ℝ → P4` to
    components `(t, λ, ξ, α)`; `Aa, Ab, Aβ := AMod · 0, 1, 2`; derivative within `Ici τ₁` to within `Icc τ₁ τ′`;
    `t ∈ I`, `λ > 0` from `OMod`; the non-extension hypothesis of (c) from the maximality clause of (b);
    `alphaBound` from the validity box; the slab identity of §5. Est. 100–200 lines [est].
(c) The join identities `rhsV0 = 2·pair0`, `rhsV2 = 2·pair2` (from `w_eq_x`, at `b_graph = −b_frame`), and
    the `A², B²` right sides against the E0/E2 lemmas. No file outside `U1/`, `U1P/` mentions `rhsV0`.
    WP-28 obligation.
(d) `EIReg` is proved for `wFun D α uC`. For a `BSData` it applies only if `B.u` is *chosen* as `uC` on all
    of `ℝ` (the cut-off function); `sa_w_eq_of_U1Concl` gives equality on `[−60, 60]` only. So "no congruence
    lemma needed" is true only under that choice. State it as a WP-28 design rule. Also `B` of `NumEIT` must
    be `BU1 S`.
(e) `IsCDF I γ` with `I` open `∋ t₁` and `SymAbout I γ θtip` for the lifted flow (RC2 E-1; the link to
    `cdf_symmetric` and C-1 is by hand).
(f) `Continuous D.f3` (now `SlowData6`), `C³` of `f₃` for MOD_IBP (WP-20-S), and `SlowData5` for the real
    `c4fun` data are hypothesis-side items, not kernel facts.

**`Bmod_closed` route (report item 1): sound in outline** [hand]. I rebuilt the argument:
- on a slab, `t ∈ [s₀, s] ⊂ I` compact and `λ_n` bounded (convergent), so `|Γ_θ| ≥ c₀` uniformly by
  periodicity (`IsCDF.periodic`); then `|θ_n′| ≤ 3/c₀`, `|⟨Γ_θ, T⟩| ≥ c₀/6` at chart points; correct;
- for each large `N`, uniform continuity gives a window root of the foot-point equation of `Γ_{P*}` near
  `θ_N(x)`, a tip chart of `Γ_{P*}` with `θ(0) = θtip`, within `ε(N)` of `(u_N, θ_N)`;
- the charts obtained from different `N` coincide by `tipChart_unique`. This step is what replaces
  Arzelà–Ascoli and gives the **non-strict** limits `|k u*| ≤ ½`, `|u*′| ≤ 1`; the report names it but does not
  say why it is needed.
Points the report's sketch omits and the proof will need: (i) `C¹` closeness, via
`u′ = (1 − ku)⟨Γ_θ, ν⟩/⟨Γ_θ, T⟩`; (ii) constancy of the sign `σ` for large `n`; (iii) `λ_n` bounded above;
(iv) for `ValidityBox`/`LamOf`: `gsU` is arbitrary outside `[−60, 60]`, so use `Lam_congr`/`VSq_congr`
(`DefsWellDefined.lean`, on `(−60, 60)`) to pass to the local smooth chart. The 600–900 + 200–300 line estimate
looks low; I would plan 900–1,400 [est].

Caution for WP-20 [not checked]: if the modulation bound `|𝒜| ≤ c̄` uses the orthogonality `c_j = 0`
(the E0 audit used `w̃ ⟂ f₁..f₃`), then `ContSet.modBound` fails on all of `𝔅_mod` and `𝔅` must be
`𝔅_mod ∩ {c_j = 0}`. That set is still closed on slabs (`cMod_smooth`), and `ContSet` is general in `𝔅`, so
nothing proved here changes; the text's `𝔅` would.

## 7. Hygiene

| Item | Result |
|---|---|
| Snapshot hashes | 18/18 = `SHA256SUMS` = live files [script] |
| Axiom guards | 28, all `[propext, Classical.choice, Quot.sound]`, names matched; every `#print axioms` is under `#guard_msgs` [script]; 15 in `All.lean` |
| `int_lint.py` | 0 hits / 18 files |
| `int_plus_lint.py` | 0 hits / 18 files |
| Token scan (sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, unsafe, extern, opaque, csimp, ofReduceBool) | clean [script] |
| Linter warnings in final logs | cosmetic only: unused section variables (`ODE`, `PInt`, `U1A`, `U1E`), unused simp arguments (`Slow:86`, `U1B:163`), unused binder names (`U1A:91, 95`, `U1R:79, 83`) [log] |
| Report numbers | 18 files, 3,250 lines, 15 headline guards: correct |

## 8. Items

| ID | Severity | Item | Fix |
|---|---|---|---|
| **F-1** | records; before it counts as delivered | No `lake build`; `U1P` is in no `All*.lean`; uncommitted. Raw compiles ran file by file (earlier this hid an `autoImplicit` error, a489cee) | add `U1P.All` to an aggregator, `lake build`, commit (Micah's go). Clear the linter warnings in the same pass |
| **F-2** | medium; report + WP-28 planning | The remaining-hypotheses list omits §6 (a)–(f); "discharged by `modulation_a/b_holds`" is a claim with no lemma | add them to `WP19_REPORT.md`; write the glue file (b) in WP-19 while the context is fresh; record (d) as a design rule for `BSData` |
| **F-3** | medium; before `modulation_c` is usable | `Bmod_closed_statement` unproved (reported). Route sound; sketch incomplete (§6 (i)–(iv)); estimate low | prove it; review `GS4A.lean` when it is snapshotted |
| **F-4** | low | `graphLemma_statement` (committed) is proved only in its first conjunct. Nothing proved here uses the rest | prove the global part (200–300 lines [est]) or mark the statement as not consumed |
| **F-5** | low; wording | Report, Bridges: "all `EIReg` hypotheses … are discharged by U-1" holds for `wFun D α uC` only | reword with §6 (d) |
| **N-1** | text round | Symmetry sentence in `U:lem:graph` / `GS:lem:open` (RC3 T-2); U1:153 needs only `f_j` continuous; (b) field is `C^∞`; the Lean chart function is cut off past `60 + δ/3` (no text change needed, one remark) | text round |
| **N-2** | WP-20 | Check whether `|𝒜| ≤ c̄` needs `c_j = 0`; if so use `𝔅_mod ∩ {c_j = 0}` (§6) | decide in WP-20-S |

## 9. Answers to the seven questions

1. Yes: statements unchanged at `090371e`, literal types, no hidden hypotheses.
2. Yes: `U1ConclX` is stronger, `U1_holds` is its projection; the cutoff chart is valid; strip cover and
   `|k uC| < 1` are correct; no junk value reaches a consumer, given §6 (d).
3. Yes: `EIReg` as stated, `(−1, 61)` and evenness included; the two `SAHypT` bridges are correct.
4. (P2′)(a)–(c), `gsGap_open`, `OGS_open` match the text; the tip condition rests on the four facts of §4.
5. No vacuity found; hypotheses are satisfiable by the intended instance [hand].
6. The list is accurate but incomplete (F-2); the Arzelà–Ascoli-free route is sound in outline (F-3).
7. Clean, apart from the missing `lake build` (F-1) and cosmetic linter warnings.
