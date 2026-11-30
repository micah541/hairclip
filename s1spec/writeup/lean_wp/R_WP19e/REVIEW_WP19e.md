# REVIEW_WP19e: review of WP-19e (O-2 glue, U-1 (d) on the moving far region, U-1 (c))

29 Nov 2026. Reviewer: Fable. Read-only; nothing outside `lean_wp/R_WP19e/` was written. No Lean was compiled.

**Verdict: OK WITH FIXES. Nothing proved is wrong; one open statement must change before it is attempted.**

- Everything that is proved is correct as stated: `sa_smooth_of_modulation`, `U1dV_holds : U1dV_statement`,
  `U1c_holds : U1c_statement`, `agmon_Icc`. O-1, O-2 and C-1 of R_WP19d are closed.
- The open statement `U1cK_statement` (`K^OR` continuous) is **not provable as written** (K-1): its integrands
  divide by `1 − k u₀`, and no hypothesis keeps that away from zero. Fix the statement before the proof is started.
- Step 3 is not closed by this package.

Evidence tags: [read] source read by me in full; [script] `tools/check_wp19e.py` (output `check_wp19e.out`,
77 checks, OVERALL PASS); [log] the writer's compile logs, not re-run; [hand] my own argument, not machine-checked.

## 0. What was reviewed

- The 6 files of `lean_wp/WP19e/snap/` (1,168 lines), read in full; the two `#print` logs.
- Supporting definitions read: `SAD1/HypT.lean`, `BSMembers.lean` (`BSData`, `Ymax`, `f`, `MemF2`, `MemReg`),
  `M1FrameLaw.lean` (`ModLaw`, `modDom`, `lam_antitoneOn`, `antitoneOn_of_hasDerivWithinAt`), `M1Tip.lean`
  (`Num.TipS`), `Defs2Far.lean` (`energyU`, `sDer`, `chiU`), `EIS/Defs.lean` (`gj`, `orRest`, `K0OR`, `K2OR`,
  `Qu`, `Cu`, `EAx`, `EBx`, `EAf`, `EBf`), `GraphOpDefs.lean` (`cAt`, `NlowAt`), `EIS/EIStatement.lean`,
  `EIS/KUDerive.lean` (`kuZero_of`), `U1P/Join.lean`, `U1P/U1Main.lean` (`U1ConclX`), signatures in `U1DBridge`,
  `ContSetMod`.
- Text: `U1_regularity_v44.tex:160–194`; `flux2_lemma_v44.tex:60–125`; `lemmaU_v44.tex:102`.

## 1. `sa_smooth_of_modulation` and the glue (`U1DGlue.lean`)

| Item | Finding |
|---|---|
| Conclusion | equals the committed `SAHypT.smooth` type character for character after whitespace normalisation [script]. `SAD1/HypT.lean` is unmodified against HEAD `090371e` [script] |
| Proof | correct [read]. Path ODE components from `hsol` (within `Ici τ₁`, restricted to `Icc`); `700 ≤ Ymax` from `lam_le_of_path`; witnesses from `gRayAt_of_mem`; then `U1d_of_tipS` at `Y₁ = 700` and `sa_smooth_of_U1d` |
| `U1d_of_tipS`, `tipS_k0`, `tipS_D` | correct. `1.5398 ≤ k(0)` and `S.D ≤ 2.5009` are `Num.TipS` fields; `S.D = ‖S.Γ 0‖` by `show`. Closes C-1 |
| `Iend_zero_eq` | correct: `Iend 0 ↑T = {t | 0 < t ∧ (t : EReal) < ↑T} = Ioo 0 T` by `EReal.coe_lt_coe_iff`. Closes O-2 (iii) |
| `ymax_ge_of_lam_le` | correct: `700 ≤ 700λ₁/λ` from `0 < λ ≤ λ₁` |
| `ymax_ge_of_modLaw` | correct: literally `ModLaw.lam_antitoneOn` (`4ā < 1`) between `τ₁` and `τ` in `modDom`; `B.lam1 = lam τ₁` through `B.τ₁ = τ₁` |
| `lam_le_of_path` | correct: `λ′ = −(¼ − a)λ ≤ 0` when `a ≤ ¼`, `λ > 0`; same lemma as `M1.antitoneOn_of_hasDerivWithinAt` on `Icc` |

**The new input `AMod(P τ)₀ ≤ ¼` on `[τ₁, τ′]`: true and available** [hand].
- True: certified `|a| ≤ ā = 2.14039·10⁻⁷`.
- Available: `MemF2` (`|B.a τ| ≤ 10⁻⁶`) is a conjunct of `Mem` (in `MemScalar`), so `BS τ′` gives it on the closed
  `Icc B.τ₁ τ′`; `SAHypT.ab` gives the same.
- Not circular: F2 is a member, not a consequence of `SAHypT.smooth`.
- Still owed, as the report says: `B.a τ = AMod(P τ)₀` (R3 F-2, tie the path to `BSData`; WP-28).

Minor (D-1): the docstring of `sa_smooth_of_modulation` says "and `B.f τ y = ∂_yH(τ, y)`", but the theorem returns
only the `ContDiffOn` part (`.2`).

## 2. U-1 (d) on the moving region (`RayFamilyV`, `U1DVStatement`, `U1DV`)

`theorem U1dV_holds : U1dV_statement := by` is the literal type [script]. Source = `#print` [read].

**Faithful** [read]. `U1dV_statement` is `U1d_statement` with the fixed `Y₁` replaced by `Yt`, `ContinuousOn Yt`
on `[τ₁, τ′]`, `184 < Yt` there, and witnesses `GRayAt … (Yt τ)`. `U1dVConcl` is `U1dConcl` on `regionV`. With
constant `Yt` it is `U1d_statement` (reviewed in R_WP19d), so it is strictly more general and non-vacuous for the
same reason. The `unique` field ties `(H, Θr)(τ, ·)` to every witness on `[14, Yt(τ)]`, so `H` is not junk.

**Covers U1:173 / Lemma U zone III** [read, hand].
- Region of (G): `14 ≤ y ≤ Ymax(τ) = 700λ₁/λ(τ)` (`continuation_v44:38`) = `regionV τ₁ τ′ 14 B.Ymax`.
- `184 < Ymax`: from `700 ≤ Ymax` (§1). Continuity: `ymax_continuousOn` (path `λ` continuous, positive). Both are
  discharged inside `f_smoothV_of_modulation`.
- Lemma U's energies (`Defs2Far.energyU`) integrate over `s ∈ [ln 28, ln(379.5λ₁/λ)]`, zone III is
  `r ≤ 379.5λ₁` (`lemmaU_v44:102`). So their support stays strictly below the top `Ymax`, inside the region.
- `sDer` is a two-sided `iteratedDeriv`; on the open `y`-interval it agrees with derivatives of `∂_yH`, because
  `B.f = ∂_yH` on the region and `H` is smooth on the open `W`.

**Proof** [read]. `local_rayV`: tube lemma plus a `δ/2` margin above `Yt(τ₀)`, continuity of `Yt` keeps
`[Y₀, Yt(τ)]` inside; window uniqueness at the base, then `sections_eq`. `rayChart_familyV`: continuous extension
of `ϑ|regionV` by clamping `(τ, y)` into the region, one `window_root` on the compact region
(`isCompact_regionV`). `rayFamilyV_of_tip`: orientation fixed along `[ta, tb]`, base continuity from the frozen
`rayBase_cont` on `[Y₀, Y₁]` with `Y₁ = min Yt`, monotonicity extended by `monotoneOn_extend`.
`U1dV_holds`: as `U1d_holds`; arm bound against `min Yt > 184`; uniqueness via `tipChart_unique` +
`rayChart_unique` at each `τ` on `[14, Yt(τ)]`. Sound.

**V-1 (should fix, small): export the `H` form from `f_smoothV_of_modulation`.** It returns only `ContDiffOn ℝ ∞`
of `B.f` on the closed, non-product set `regionV` (and its log version). `ContDiffOn` on a set that is not known
to be `UniqueDiffOn` does not give usable partial derivatives, and the Lemma U consumers need `∂_τ∂_s^k f`
continuous (U:lem:leib) and two-sided `s`-derivatives. The usable form is already proved in
`f_smoothV_of_U1dV`: `∃ W open ⊇ regionV, H ∈ C^∞(W), B.f p.1 p.2 = ∂_yH p` on `regionV`. Return that (with `W`,
`H` existential) from the `_of_modulation` lemma too. 10–20 lines.

## 3. U-1 (c) (`U1CStatement`, `U1C`)

`theorem U1c_holds : U1c_statement := by` is the literal type [script]. Source = `#print` [read].

**Objects vs `flux2_lemma_v44`** [read].

| Lean | Text | Finding |
|---|---|---|
| `MOR w l = √∫_{57}^{60} (gj w l)²`, `gj w l = w^{(l+1)}` | `M_l² = ∫_OR (∂ˡg)²` (:68) | faithful |
| `NOR w l` with `wW` | `N_l² = ∫_OR W(∂ˡg)²` | faithful (`wW` is the `E_I` weight) |
| `s2OR w = sSup |gj w 2| '' Icc 57 60` | `s₂ = sup_OR |g″|` | faithful |
| `phi2 C w` | `φ₂ = (1/(2λ₁)+½)(x₃N₃ + d₁₁₀N̄₂s₂)² + (1/(2λ₂)+½)(N₄ + 𝔞₃N₃)²` (:107–110) | faithful term by term |
| `U1cConcl` | U1:171 | `C^∞(OR)`; `M_l`, `N_l` (all `l`), `s₂`, `φ₂` continuous; `φ₂ ≥ 0`; integrable on `[τ₁, τ′]` (so on every window); Agmon at every `τ`. Faithful |

**`U1c_holds`: correct** [read]. Joint continuity of `gj` on `[τ₁, τ′] × OR` from `U1ConclX.w_far`; parameter
integrals and sups by clamping; Agmon from `agmon_Icc` with `f = gj w 2`, `f′ = gj w 3`, length `3`.

**`agmon_Icc`: correct** [read, hand]. `f(x)² ≤ (∫f²)/(d−c) + 2‖f‖‖f′‖`: minimum of `f²` below the mean, FTC for
`f²` between `x₀` and `x` (both orders), `|∫_{x₀}^{x} 2ff′| ≤ ∫_c^d |2ff′|`, Cauchy–Schwarz. Hypotheses are
two-sided `HasDerivAt` on the closed interval; available because `w(τ, ·)` is smooth near every `|x| > 28`.

**Design choice 1, `Phi2C` as a parameter structure: fine.** Continuity and integrability hold for every choice of
the six constants; non-negativity needs only `λ₁, λ₂ > 0`, and that is the hypothesis. The certified instance is
one choice. `N̄₂` is a constant in the text too.

**Design choice 2, `K^OR` at `(α, Aa, −Ab)`: correct** [read]. `EI_level0/2_statement` use `K0OR S D α a b w` with
the same `(a, b)` as `pair0/pair2`, and `Join.rhsV0_eq_pair0`, `rhsV2_eq_pair2` evaluate those at
`(α, Aa, −Ab, Aβ)(P(τ))`. `BSData.b` is `b_frame` (`ξ′ = −λb`), so `b_graph = −Ab`. The flux bounds use
`|(a, b)| ≤ ā`, symmetric in the sign.

**K-1 (must fix before the `K^OR` proof): `U1cK_statement` is not provable as written.**
- `EAx`, `EBx` divide by `(1 − k·u)(1 − k·u₀)` (`EIS/Defs.lean:124–126`); `NlowAt` contains `d000` at the
  `u₀`-jet, which divides by `1 − k·u₀` (R_WP15_16 F2; I did not re-derive `d000`); `Qu`, `Cu`, `cAt` use
  `1 − k·u`.
- `U1ConclX.ku` gives `|k·uC| < 1` on `[−60, 60]`. Nothing bounds `u₀ = αψ̂₃ + α²ĥ₂`: `α` is a free path
  component in the statement.
- The report's plan (ii) names only `1 − ku`.
- Fix: add a hypothesis to `U1cK_statement`, either `∀ τ ∈ [τ₁, τ′], ∀ x ∈ OR, 1 − S.k x * u0 D (α τ) x ≠ 0`, or
  `|α τ| ≤ 2.5·10⁻⁴` with `NumEIT`, `EIArith` (then `EIS.kuZero_of` gives it; this is the box B1(c) under which
  the flux lemma is used anyway). The file is untracked and unconsumed, so it can be edited; redo the `#print`.
- Text: U1:171/186 state the continuity without this condition. One sentence owed (T-1).

**K-2 (plan, otherwise sound).** (i) Replacing `ζ` by its polynomial on `(57, 60)` is right: the first factor of
`zeta` is `1` for `x ≥ 16.25`, the junk values of `ζ⁗` at `57`, `60` are a null set. (ii) Joint continuity of the
`x`-derivatives is fine once K-1 is in. At `x = 60` the two-sided derivatives need `1 − ku ≠ 0` and
`1 − ku₀ ≠ 0` on a neighbourhood: open conditions, available by continuity. Alternatively prove continuity of the
integrand on the open rectangle with a bound and use dominated convergence, as the text does. The estimate of
600–1000 lines is plausible.

**C-2 (should fix, small): export `ContDiffAt`.** `U1cConcl.smooth_OR` is `ContDiffOn` on `Icc 57 60`
(within-derivatives), while `gj` is a two-sided `iteratedDeriv`. `wSl_contDiffAt` (smooth at every `|x| > 28`) is
proved in `U1C.lean` but is not in the conclusion. The flux-lemma consumer will want it (for example
`g⁗ ∈ L²(OR)` in terms of `gj w 3`). Add it as a field or cite the lemma.

## 4. The report's open list

Accurate. Missing:

- **K-1** above (statement of `U1cK_statement`).
- **O-3: transfer from the U-1 chart to the bootstrap objects.** `U1c_statement` is about `wSl D α uC` for a U-1
  chart `uC`. The bootstrap uses `B.w D τ` (from `B.u`). `uC = B.u` holds on `[τ₁, τ′] × [−60, 60]` only. `M_l`,
  `N_l`, `K^OR` are integrals, so they agree. `s2OR` takes a sup over the closed `[57, 60]`, and at `x = 60` the
  two-sided `iteratedDeriv` of `B.w` depends on `B.u` past `60`. The sups still agree (continuity on the closed
  interval, junk value `0` cannot raise a sup of absolute values) [hand], but the lemma is not written. Same
  remark for any consumer that reads `gj` at `x = 60`. This is G-3 of R_WP19d showing up again.
- **O-4: "(F:eq:star) at every `τ`".** The report says it need not be stated because the Lean `E_I` lemma is
  pointwise in `τ`. That covers the `E_I` half. The flux half (`K^OR ≤ …`, text "for a.e. `τ`") is not yet a Lean
  statement; when it is written it must be stated at every `τ` (Agmon is, by `U1cConcl.agmon`). Obligation for
  the flux-lemma package.
- Already known and still open, not in this report: the chart identity on the shell
  (`z^A_k ∘ Y = D^k(w′ + d) + χ_k`, RC1 plan gap), which the flux data lemma needs.
- V-1, C-2, D-1 above.

Listed and confirmed open: `U1cK_statement`; the energy part of (d) (`E^A_j ∈ C¹`, Lemma P point terms, window
integrals); `B.a = AMod₀` tie (WP-28); N-1, N-2; R-1 (no aggregator for the 38 `U1P` files or `SymInst`, no
`lake build`, uncommitted).

## 5. Hygiene [script unless noted]

| Check | Result |
|---|---|
| Snapshot = live = `SHA256SUMS` | 6/6 |
| Final compile logs | 6/6 `rc=0 killed=False`, hash at start = end = current, no warning or error, `heavy=[]` [log] |
| Compile order | `U1DVStatement` compiled after the final `RayFamilyV`; `U1DV` after the final `U1DGlue`; `U1C` after `U1CStatement` [read of timestamps] |
| Axiom guards | 12, all `[propext, Classical.choice, Quot.sound]`; every `#print axioms` is guarded |
| Forbidden tokens | none (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `notation`, `macro`, `attribute`, `instance`, …); `set_option` only `pp.parens`; plain `#print` only in the two statement files |
| `int_lint.py`, `int_plus_lint.py` | 0 hits in 6 files |
| Frozen snapshots | WP19 (18 files) and WP19d (7 files, `SymInst` in `HairclipGlue/`) equal the live files; every one of the 38 `U1P` files has a matching snapshot |
| Committed files | no tracked file under `CWFlow/Hairclip`, `CWFlow/HairclipGlue`, `CWFlow/Curve` differs from HEAD `090371e`; `U1P/`, `E02S/`, `ModM/`, `Cells/`, `SymInst.lean` are untracked |
| Report numbers | 1,168 lines, 38 files, 12 guards, table hashes: correct |

## 6. Items

| # | Item | Class |
|---|---|---|
| K-1 | add `1 − k u₀ ≠ 0` on OR (or `|α| ≤ 2.5·10⁻⁴` + `NumEIT` + `EIArith`) to `U1cK_statement`; plan (ii) to include `u₀` | must fix before the `K^OR` proof |
| V-1 | `f_smoothV_of_modulation` to return `∃ W H` with `B.f = ∂_yH` on `regionV`, `H ∈ C^∞(W)` | should fix |
| O-3 | transfer lemma `uC = B.u` on the rectangle ⇒ `MOR`, `NOR`, `s2OR`, `phi2`, `K^OR` of `wSl` = those of `B.w` | should fix (WP-28 or here) |
| C-2 | export `ContDiffAt` of `wSl` near OR in `U1cConcl` | should fix |
| O-4 | flux lemma in Lean to be stated at every `τ` | obligation, flux package |
| D-1 | docstring of `sa_smooth_of_modulation` | wording |
| T-1 | text U1:171/186: `K^OR` continuity uses `1 − ku₀ ≠ 0` on OR (box B1(c)) | text round |
| R-1 | aggregator, `lake build`, commit of `U1P/*` + `SymInst` | records (Micah) |
