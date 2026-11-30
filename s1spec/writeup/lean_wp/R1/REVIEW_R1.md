# Review R1: MaxCDF, endgame core, Theorem O statement (and a glance at WP-10, 17, 14)

24 Nov 2026. Reviewer: Fable (independent of the writers). Scope: statement fidelity only, not proofs.
Read-only; no Lean was compiled; nothing outside `lean_wp/R1/` was written.
Lean repo: `/mnt/c/Users/micahw/agents/lean/CWFlow` (HEAD 7dd55a8; `CWFlow/Hairclip/`, `CWFlow/HairclipGlue/` untracked).
Short names: `H/` = `CWFlow/Hairclip/`, `O/` = `writeup/lemmaO/`, `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`, `AI` = `writeup/author_items/author_items.tex`.

## Verdicts

| Item | Verdict |
|---|---|
| 1. `Prelude`, `MaxCDF`, `EndgameCore`, glue `OfFlow` vs M1 (7dd55a8) | **OK WITH FIXES** (no statement defect; the glue is not compiled yet) |
| 2. Lemma O `Defs.lean`, `OStatement.lean` | **OK WITH FIXES** (no blocking; two should-fix items concern what step 3 consumes) |
| 3a. WP-10 `Bootstrap*.lean` | **OK** |
| 3b. WP-17 `EnergyV0*.lean` | **OK** |
| 3c. WP-14 `RescaledFrame*.lean` | **OK** |

No blocking finding. No vacuous statement found. Nothing reviewed here may be called "closed" beyond what its own compile log shows.

## How it was checked

- All files read in full (statements; proofs only skimmed).
- Item 1: the four M1 structures were compared with their light copies by a script (strip docstrings, replace `lift (Φ t)` by the slice `fun θ => γ (t, θ)`, rename types, delete `not_extendable`): `TrappedCore`, `Trapped`, `EndgameConsts`, `EndgameConclusion` are then character-identical to `TrappedCoreL`, `TrappedL`, `EndgameConstsL`, `EndgameConclusionL`. The three corollaries were compared with `diff`.
- Item 2: every `def` re-derived by hand against `O/lemmaO.tex`, `O/lemmaO_v2.tex`, `lemmaO_v32/lemmaO_v32.tex` l.11, l.16 and `lemmaO_v32_interval.py::consts` (l.63–97). Derivatives `a′, a″, b′, b″`, `c₁…c₄`, the sups, `S′`, `S″`, `S₁`, `S₂`, `S₁₁` recomputed by hand.
- Hashes: the current `MaxCDF`, `Prelude`, `EndgameCore`, `OfFlow`, `LemmaO/{Defs,OStatement}`, `Bootstrap*`, `EnergyV0*`, `RescaledFrame*` equal the snapshots in `lean_wp/WP{0,1,10,17,14}/snap*/SHA256SUMS`.
- Token scan of `H/` and `HairclipGlue/`: no `sorry`, `axiom`, `native_decide`, `admit`, `maxHeartbeats`, `implemented_by`, `opaque`, `unsafe`.

---

## 1. MaxCDF, EndgameCore, glue — OK WITH FIXES

**Is `MaxCDF` the right abstraction? Yes**, for everything step 3 and the endgame use.

- `cdf` (`H/MaxCDF.lean:32`): `IsCDF (Ioo 0 T) γ` for every real `0 < T` with `ofReal T ≤ Tmax`. This is what `isCDF_of_forall_isFlow` (`Curve/Lift.lean:27`) gives from `IsMaximalCDF.flow`; the `≤` (so `T = Tmax` is allowed when finite) is correct because the time set is open.
- `crit` (`:33–34`): for `0 ≤ t₀`, `ofReal t₀ < Tmax`, `Tmax ≠ ⊤`: `∫κ²ds` unbounded on `Ico t₀ Tmax.toReal`. This is the fourth clause of `cdf_maximal_shift` (`Curve/MaxShift.lean:51–52`) after the shift `t = t₀ + s`. The glue's `toReal` arithmetic (`OfFlow.lean:38–43`) is right.
- ENNReal handling: `ofReal` of a negative time is `0`, and every use has `0 < T` or `0 ≤ t₀`, so no junk enters. `Tmax = ⊤` makes `crit` empty, as intended.
- `EndgameConclusionL` is `EndgameConclusion` minus `not_extendable`, exactly (script check above). The glue derives `not_extendable` from `IsMaximalCDF.maximal` and `T_eq` (`OfFlow.lean:83–86`): `ofReal T' < ofReal T ⇒ T' < T`, correct by reading.
- `TrappedL`, the frame-law corollary and `endgame_core_hairclip` (`ā ≤ 1e-6`, `ρtip = 13.2`, `2.24/λ`: M1 review F-2, F-4, F-5 are in) match M1 line by line.

Findings.

- **1.1 (should-fix, records). The glue is not compiled.** `lean_wp/WP0/raw_OfFlow_H1.log` contains only "lock busy / free commit < 6500 MB, waiting" lines. So the WP-0 acceptance test (`OfFlow.lean:96–102`, `example : type_of% @CWFlow.Curve.endgame := @endgame_via_core`) has only been run against a mock (`WP0_REPORT.md`, "Glue pre-check"). Until batch H1 returns rc=0 with the 3 guards, say "light core compiled; glue written, not compiled".
- **1.2 (wording). `MaxCDF` is weaker than "maximal flow", and the docstring should say so** (`H/MaxCDF.lean:28–30`). It records: CDF on `(0, Tmax)` plus the blow-up criterion. It does not record the initial curve, regularity at `t = 0`, or uniqueness. Consequences, all harmless:
  - `MaxCDF 0 γ` holds for every `γ` (both fields empty). `TrappedL.t₁_lt` and `Tf_le` force `Tmax > 0`, so `endgame_core` is not affected.
  - `MaxCDF ⊤ γ` holds for every eternal CDF flow.
  - For `0 < Tmax < ⊤` the pair of fields does pin `Tmax` (a later `Tmax` contradicts `curv_bdd`), so the name is fair there.
  - Anything that needs `γ(0,·)` or uniqueness (e.g. `not_extendable`, the identification with the step-4 curve at `t₁`) must stay in the glue. PLAN §1 already says this.
- **1.3 (wording).** `crit` at `t₀ = 0` may return `t = 0`, where the light form puts no constraint on `γ(0,·)`. The instances with `t₀ > 0` give the meaningful statement, and `endgame_core` uses `t₀ = t₁ > 0` (`EndgameCore.lean:166`). No change needed.

## 2. Lemma O — OK WITH FIXES

**Definition-by-definition result: every `def` is faithful.**

| Lean (`H/LemmaO/Defs.lean`) | Source | Result |
|---|---|---|
| `coefA, coefB` (`:31–33`) | `O/lemmaO.tex:18` | match |
| `coefA1, A2, B1, C1…C4` (`:35–46`) | `:47–49` | match; `a″ = −4(1−5p²)s⁻⁴`, `b″ = −18p(5p²−3)s⁻⁵` recomputed |
| `rr, aMin, A1, B0, B1, CC1…CC4` (`:49–66`) | `:45, :51` | match (`sup|p|s⁻³ = r/4` on `|p| ≤ ¼`) |
| `sPoly, sPoly1, sPoly2, clamp01, sstep*` (`:71–84`) | `:63` | match; `S′ = 30σ²(1−σ)²`, `S″ = 60σ(1−σ)(1−2σ)` |
| `S1, S2, S11` (`:87–91`) | `:63` | `15/8`, `10/√3`, `10/7` recomputed |
| `cutoff, cutoff1, cutoff2` (`:94–100`) | `:63` | match; junk only for `wd ≤ 0`, excluded by `Admissible` |
| `wE, zetaP, zetaQ, zetaE` (`:103–109`) | `:65`; v2 `:12–14` | match (`ζ_E = 0` for `|x| ≥ X`) |
| `dx, dt` (`:115–120`) | `:16` | within-derivatives on the closed intervals; right convention for "smooth on the closed cylinder" |
| `Gop`, `GraphCDF` (`:123–130`) | `:16–19` | match; coordinates are `(t, x)` in Lean, `(x, t)` in the text |
| `HypA`, `HypI` (`:133–141`) | `:25–26` | match, on `[-X, X]` as v2 `:12` |
| `Params`, `Admissible` (`:146–158`) | v2 `:12` | match, plus `K₃ ≥ 0` (see 2.5) |
| `lam, Z, Z2, m, q, Zq` | `:67`; v2 `:16` | match |
| `kappa` (`:173`) | v3.2 `:11` | match: `K₃ + min(√(2X)M, K₃)` |
| `p1, k2, Gam, rho0, beta1, gamma1, Lam1` | v2 `:24–28` | match, term by term |
| `Ybar, omBar, nu0, nuBar, fPoly` | `:109–111`; v2 `:32` | match |
| `CsBound` (`:209`) | `:113` | faithful replacement of `C_* = 2 max f` (see 2.6) |
| `Yc, ell, C1, C2, C3, C0` | `:147`, (consts) `:155–161`; v2 `:21–24` | match (min of two alternatives) |
| `tstar1/2/3, tstar` | v2 `:47`; v3.2 `:16` | match |
| `E1_statement`, `E3_statement`, `mean_statement`, `lemmaO_statement` (`OStatement.lean:30–53`) | Props 2, 3, Lemma 4, Theorem 1 | match; quantifiers and the `∫ … ≤ …` parsing are right |

All formulas also agree with `lemmaO_v32_interval.py::consts`, which is what the certified numbers evaluate.

**Vacuity and junk.** `OHyp` is satisfiable (`h ≡ 0`, or `h = cx` with `|c| ≤ ¼`), and the conclusion is then `0 ≤ C_j√t`, true. `HypI`/`HypA` force `M ≥ 0`, `K₂ ≥ 0` because `X > 1`. `CsBound` forces `Cs ≥ 0` (`f(0) ≥ 0`). All square roots have nonnegative arguments under `OHyp ∧ CsBound`. `t₁ < 0` makes everything empty; `t₁ = 0` is trivial (2.4).

**The v2 choice is right.** Step 3 uses `X = 3` (cone) and `X = 2` (far), the min-form `C₁, C₂` and the v3.2 `κ`; v1 (`X = 2`, `κ = K₃ + 2M`, one alternative) would not serve the cone family. At `X = 2` the Lean statement is stronger than v1 Theorem 1, not equal to it.

Findings.

- **2.1 (should-fix, scope). `lemmaO_statement` bundles a conclusion that step 3 does not use.** `OStatement.lean:44–53`. The first conjunct `|h − h₀| ≤ C₀√t` (and with it `mean_statement`, `:38–40`, and the only `t₁`-dependent constant) plays no role in step 3: `AI:158` (N2: "`H`, `C₀` and the dropped H8 play no role"), and v44 uses only `g_x`, `g_xx`, `∫g_xxx²` and slope persistence (`v44/bootstrap_v44.tex:41, 63`; `v44/continuation_v44.tex:38–44`). Split the statement: a core (`|g_x|`, `|g_xx|`, `∫_{-1}^{1} g_xxx²`; constants free of `t₁`) and a separate `C₀` statement. WP-7 should take only the core as hypothesis, so the mean bound is off the critical path.
- **2.2 (should-fix, plan pointer; no change to the Lean). The H6 closure that step 3 consumes is the v44 one, not `lemmaO_v32.tex` Theorem H6 as written.** v44 uses the fixed-`L` cone family (centres `[300, 380]λ₁`, `L = 50λ₁`, `X = 3`, `(M, K) = (0.12, 0.18)`), the far family with centres `≥ 490λ₁` (`L = 113λ₁`, `X = 2`, `(0.15, 0.3)`), and U-fine in place of the strip statement of Lemma S(B): `v44/bootstrap_v44.tex:41`, `v44/step3_v44_main.tex:49, 79`. `lemmaO_v32.tex:64–97` is the v3.2 family `L_m = r_m/4` with Proposition B′. PLAN WP-7 cites `lemmaO_v32.tex:63–111` first. Theorem O itself is family-agnostic, so `Defs`/`OStatement` are unaffected; fix the WP-7 sources before its statement file is written.
- **2.3 (should-fix, one docstring line). Closed time interval.** `GraphCDF` and (A) are on closed `[0, t₁]`; the flow is smooth only on `[t₁ᴴ, T)`. This is fine because `C₁, C₂, C₃` do not depend on `t₁`: WP-7 applies the lemma on every closed sub-interval. Say so in `OStatement.lean` (and note that Lemma O's `t₁` is a duration in cylinder units, not the hand-off time). This is a second reason for 2.1: `C₀` is the one constant that does depend on `t₁`.
- **2.4 (wording). `t₁ = 0`.** `derivWithin` on a point is `0`, so `GraphCDF.eqn` then also asks `∂ₓG(h₀) = 0` (`Defs.lean:127–130`). The conclusion at `t = 0` is trivial, so nothing false is stated. Already noted in `WP1_REPORT.md`. No `0 < t₁` hypothesis is needed.
- **2.5 (wording). `K₃ ≥ 0` in `Admissible`** (`Defs.lean:158`) is needed and faithful: for `K₃ < 0` (A) is still satisfiable (`∫ ≤ K₃²`) but `κ < 0` and `√κ` is junk. `M ≥ 0`, `K₂ ≥ 0` are not in `Admissible`; they follow from (I), (A). The monotonicity claims of `lemmaO_v32.tex:47` (WP-5, WP-7) will need them as explicit hypotheses.
- **2.6 (wording). `CsBound`.** Correct. The docstring's "equivalent" (`Defs.lean:207–208`) also needs that `max f` exists (true: degree 8, negative leading coefficient) and is nowhere proved; only the direction "Lean ⇒ text at a certified rational `Cs`" is used. Say "implies". Also: `tstar*` return `0` when a `C_j` is `0` (`x/0 = 0`), where the true value is `+∞`; this is conservative and only occurs for degenerate data.
- **2.7 (wording). v2's proof is a list of replacements** (`O/lemmaO_v2.tex:37`, "go through verbatim with `|I₀| = 2X`"). I rechecked each replacement in `β₁, γ₁, ν₀, Γ, κ` by hand and found them consistent, but WP-2/3 will be the first complete check of the v2 constants. `Defs.lean` header also cites `lemmaO_v3.tex §1(a)`; cite `lemmaO_v32.tex:11` only (the file step 3 uses).

Compatibility with WP-6 (glance): `Gauge.graphGauge_statement` produces `LemmaO.GraphCDF C.X ((tb − ta)/L⁴) (graphFn …)` in cylinder units, which is the `cdf` field of `OHyp`. Consistent with `AI:127–145` (Def. arc, O1, O3).

## 3. Glance at WP-10, WP-17, WP-14

### 3a. WP-10 `BootstrapStatement.lean`, `Bootstrap.lean` — OK

Against `v44/bootstrap_v44.tex:86–103`. The split `Reg` (GS, G) / scalar `Q i ≤ c i` with uniform gap / `Late` ((F1), B3U(a)) / `NoGap` (B1(a,b)) is the one the proof uses, and each field is a step of it. Conclusion `BS τ'` for `τ₁ ≤ τ' < τ_mod` is the first sentence of the Proposition. A non-vacuity `example` is in the file (`Bootstrap.lean:126–139`). Proved, axiom guards present.

- **3.1 (wording).** There is no `init` field for `NoGap`: B1(a,b) at `τ₁` comes from `first_touch` at `σ = τ₁` (`BootstrapStatement.lean:119–120`), so (H1) must be discharged inside the instance of `first_touch`. Likewise, in "Closed" the text passes B1(a,b) to `τ*` by continuity of a barrier (`bootstrap_v44.tex:93`), while the Lean re-derives them by first touch on `[τ₁, τ*]`. Both are valid and the Lean route is the simpler one; the header sentence "each hypothesis is one sentence of the proof" is slightly too strong.
- **3.2 (wording, for WP-12).** The strict improvement of GS, G, (F1), B3U(a) is not a field; it is hidden in `reg_closed`, `reg_open`, `late_closed`, `late_open`, which take the members as input. The instance must run the implication step inside those fields. Record this in WP-12's field ↔ certificate table.

### 3b. WP-17 `EnergyV0Statement.lean` — OK

Against `v44/ei_lemma_v4c_v44.tex:72–77` (first identity) and `v44/U1_regularity_v44.tex:176–180` (Lemma "differentiation"). `V0sq`, `V0pair` are `∫ W v²`, `∫ W v v_τ` with `v = ζg`; the conclusion is `HasDerivWithinAt … (2·V0pair) (Icc τa τb)` at every `τ` plus continuity of `V0pair`, i.e. "`V₀²` is C¹ and `½ d/dτ V₀² = ⟨v, v_τ⟩_W`". Degenerate `τa ≥ τb` is harmless.

- **3.3 (wording).** The hypothesis asks `g_τ` continuous on the whole closed rectangle. The text's lemma allows a finite exceptional set in `x`. At level 0 this is enough (`g_τ = ∂_τ w′` involves only `ψ̂₃′, ĥ₂′`, which are C³). It would not be enough for the level-2 identity, which is outside WP-17. The statement is a Leibniz rule with no PDE content; the K5 join (WP-14–17 together) is still to come.

### 3c. WP-14 `RescaledFrameStatement.lean` — OK

Against `v44/U1_regularity_v44.tex:122–123, 136–140` and `step3_proof_v32.tex:39–44`. Recomputed by hand: `Γ_τ = λ³γ_t + (¼−a)Γ + b e₁`, `κ_ss[Γ] = λ³κ_ss[γ]`, `ν[Γ] = N[γ]`, so with `γ_t = −κ_ss N` the stated formula holds with the text's signs (`ξ′ = −λb`). `e₁ = 1 ∈ ℂ`, `ξ` real, `ν = iT` as in `IsCDF.vel`. Omitting the `α` equation is right.

- **3.4 (wording).** The first conjunct gives the whole velocity vector with no tangential part. That is true only because `IsCDF` is in the normal gauge (a fixed `θ` moves normally, `Curve/Arclength.lean:433–435`); the text states the normal component. The docstring should say "in the parametrisation of `IsCDF`". Second conjunct (via `deriv`) is the text's formula literally.

---

## Fix list (none blocking)

1. Compile `HairclipGlue/OfFlow.lean` in batch H1; until then do not call WP-0's acceptance test passed (1.1).
2. Split `lemmaO_statement` into a core without `C₀` and a `C₀` statement; WP-7 depends on the core only (2.1).
3. Point WP-7 at the v44 families and closure (`bootstrap_v44.tex:41`, `step3_v44_main.tex:49, 79`, `Z5_REPORT.md`), not at `lemmaO_v32.tex` Theorem H6 as written (2.2).
4. Docstrings: `MaxCDF` (1.2), closed time interval and the meaning of `t₁` in `OStatement` (2.3), `CsBound` "implies" (2.6), normal gauge in WP-14 (3.4), WP-10 header (3.1).

Not checked: any proof; the heavy closure; `Coef/Smoothstep/OneD/CutoffL2` lemma statements (beyond their use of the `def`s); the WP-6 and WP-8 files (outside R1 except the one WP-6 statement glanced at).
