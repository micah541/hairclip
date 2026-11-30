# Review of Lean milestone M1 ("endgame")

Date: 2026-11-24. Reviewer: Fable (independent; read-only; nothing compiled).
Reviewed: `CWFlow/Curve/Endgame{Scale,Turn,,All}.lean` in `agents/lean/CWFlow` (untracked), snapshot
`lean_m1/snap_1/`, `M1_STATEMENT.md`, `M1_REPORT.md`, `M1_LOG.md`, `raw_*.log`, `attempts/`.
Against: `lean_scope2/SCOPE2.md` (M1 row, 3.14), `author_items/author_items.tex` Thm 9 ("S"),
`fix27_texts_v44/{continuation,bootstrap,U1_regularity,main_v3,step3_v44_main}_v44.tex`, base `Curve/*.lean`.

**Verdict: SOUND WITH FIXES.** The Lean is correct and proves what it states; no blocking finding.
One should-fix concerns what the hypothesis `Trapped` silently contains (F-1); the rest is records and wording.

## 1. What I checked and how

| check | result |
|---|---|
| live files = `snap_1/` = `SHA256SUMS` (4 files) | identical (c7705463, 71919512, e2cc258e, 770cc766) |
| base files used (`MaxShift`, `Criterion`, `Energy`, `Lift`, `Defs`, `N1Basic`, `Periodic`, `Arclength`) = `lean_bridge/snap_final` / `snap_s3` | identical (8 of 8 hashed) |
| text search `sorry / axiom / native_decide / implemented_by / maxHeartbeats / unsafe / opaque / extern / admit` in `Endgame*.lean` | none |
| `#guard_msgs in #print axioms` | 8, all `[propext, Classical.choice, Quot.sound]`: `endgame`, `endgame_of_immersion`, `endgame_of_frameLaw`, `endgame_hairclip`, `FrameLaw.scale`, `FrameLaw.centre`, `exists_abs_curv_ge_of_turning`, `integral_curv_sq_ge_of_turning` |
| unguarded declarations | all are dependencies of a guarded theorem, except `hairclip_energy_const` (one `norm_num`; unused) |
| compile logs | rc=0, `killed=False` for all four; only deprecation / unused-variable warnings |
| logs ↔ sources | the logs carry no hash. By timestamps: each source's last write precedes its `.olean` and its final log (Endgame 15:17:21 → olean 15:18:04 → try4 15:18:06; Scale 14:54:11 → 14:54:35; Turn 14:52:02 → 14:55:09; All 14:48:40 → 15:18:47), and `raw_Endgame.log` = `attempts/raw_Endgame_try4.log`. try3 shows the guards do fail on `sorryAx`, so they are live |
| repo drift since the full build of 3130aef | HEAD 8e49987 adds new files only (`AK/`, `OpBridge/`); tracked diffs ignoring CR: `notes/PLAN.md` only |
| proof reading | all of `Endgame.lean`, `EndgameScale.lean`, `EndgameTurn.lean` read line by line; statements of `cdf_maximal_shift`, `cdf_exists_maximal`, `IsCDF.curv_sq_le`, `isCDF_of_forall_isFlow`, `IsFlow.lift_isCDF`, `curv`, `lift`, `bendingEnergy` read |

Not done: no compile, no `lake build`; `IsFlow`/`IsCDF` internals taken from review W7.

## 2. Statement fidelity

### 2.1 What matches
- `IsMaximalCDF` is exactly clauses (2), (3) of `cdf_exists_maximal` with `F₀ = Φ 0`; `cdf_maximal_shift` derives the energy criterion on `[t₁, Tmax)` from them. Quantifier order in `endgame_of_immersion` is right (`Tmax`, `Φ` are fixed before `t₁ lam p k`).
- `EndgameConclusion` ↔ texts: `T_eq`, `T_le`, `not_extendable` = Main Thm (i) (finite maximal time, `T − t₁ ≤ λ₁⁴/(1−4ā)`); `scale_bounds`, `lam_tendsto`, `centre_tendsto` = (iii) and (S1); `pstar_axis`, `centre_bound` = Thm 9(a); `rate`, `tip_energy` = Thm 9(b); `bdd_off`, `unbdd_near` = Thm 9(d) for κ itself = Main Thm (ii).
- Frame law: `λ_τ = −(¼−a)λ`, `dτ = λ⁻⁴dt` gives `λ' = −(¼−a)λ⁻³`, `(λ⁴)' = −(1−4a)`, `|p_t| ≤ C b̄ λ⁻³`, and `C_p = C_b/(¼−ā)` (author_items proof (a)). `FrameLaw` and `FrameLaw.scale/centre` state and prove this correctly. Deviation 1 (integrated form) is a genuine weakening and is justified.
- Deviation 3 (`C_far/r + K_far`, r = distance from p): justified; it is what (S4)+(S5) give, and author_items Remark (ii) says the text's "r" is a coordinate, not a distance.
- Deviation 4 (`axis`, `ρtip`) and 5 (`0 < t₁`), 6 (∃θ instead of `⨆`): all in the texts (p on the x-axis; 13.2λ disc; t₁ ≈ 4.598) and harmless.

### 2.2 Vacuity and junk values
- No hypothesis pair is contradictory for the intended constants; the exact self-similar S1 flow satisfies `Trapped` [hand]. No Lean instance exists (stated in the report).
- `Tmax = ⊤`: `Trapped` is then false (`frameDom_eq_Ico` derives `Tmax ≤ ofReal(t₁ + λ₁⁴/(1−4ā))` from `lam_pos` + `scale`). That is the theorem "trapped ⇒ finite time", not a vacuity.
- Division: `curv` divides by `‖c'‖³`, but every slice on `[t₁, T)` is proved smooth and regular (`hslice`) before `curv` is used. `Cfar/‖·‖` at distance 0 is reachable only if `R ≤ 0`; then `far` is just a stronger hypothesis. `rpow`: bases `T − t > 0` and `1 + 4ā > 0`. `Real.sqrt` only in `hearly`, via `Real.abs_le_sqrt`. Interval integrals: integrands are continuous (smooth regular slices), so no junk-zero integral is exploited. No `sSup`.
- No sign conditions on `Cp, ρtip, R, Cfar, Kfar`: wrong signs make `Trapped` false or stronger, never the conclusion wrong.

## 3. Findings

**F-1 (should-fix; fidelity, not soundness). `Trapped` assumes the frame on all of `[t₁, Tmax)`; in the paper that is partly a conclusion of the endgame.** `Endgame.lean:65-95` (every field is over `frameDom t₁ Tmax`), `Endgame.lean:135`, `:155-163`.
- Paper: BS and the frame hold on `[τ₁, τ_mod)` (`bootstrap_v44.tex:88`). P2′(c) gives `t(τ) ↑ t₁+T_max` only if `τ_mod < ∞` (`bootstrap_v44.tex:88,106`; `U1_regularity_v44.tex:149`). Prop. "global existence" then excludes `τ_mod < ∞`. In the real case `τ_mod = ∞` the frame covers `[t₁, T_∞)`, `T_∞ = t₁ + ∫λ⁴dτ ≤ T_max`, and `T_∞ = T_max` is proved by the tip curvature blowing up (`continuation_v44.tex:101`; author_items Thm 9(b), last sentence of the proof).
- Lean: that identification is built into the hypothesis. `T_eq` then follows from `lam_pos` + `scale` alone, `not_extendable` from `IsMaximalCDF` alone, and the blow-up criterion is used only to get `λ⁴ ≤ (1+4ā)(T−t)` (`scale_upper_of_unbounded`), which in the paper is immediate from `τ_mod = ∞`.
- Consequence: M3 cannot discharge `Trapped` from "BS on `[τ₁, τ_mod)`" without first proving `T_∞ = T_max` itself (turning lower bound + boundedness of κ on compact time intervals of a smooth flow). `exists_abs_curv_ge_of_turning` is available for that, but the step is not in M1, and neither `M1_STATEMENT.md` §2 nor `M1_REPORT.md` ("Hypotheses that remain") lists it. No logical circularity; an unlisted obligation.
- Fix (either): (a) list it as a discharge obligation of M3, with the two-case argument; or (b) restate: frame on `Ico t₁ T_f` with `ofReal T_f ≤ Tmax` and the paper's alternative `ofReal T_f = Tmax ∨ Tendsto lam (𝓝[<] T_f) (𝓝 0)`; case 1 is the present proof, case 2 needs a new lemma (κ or `bendingEnergy` bounded on `[t₁, T_f]` if `T_f < Tmax`). (b) is the faithful form of 3.14.

**F-2 (should-fix, minor). The tip arc may wrap the curve.** `Endgame.lean:80-83`, `:118-120`. `a ≤ b` only; nothing bounds `b − a ≤ 2π`. The hypothesis is the user's, so nothing is unsound, but `tip_energy` then does not give `bendingEnergy ≥ Θ²/(ℓλ)` (the form the paper's "∫κ² → ∞, hence T maximal" uses, and the lemma F-1(b) needs). Add `b − a ≤ 2 * π` to `tip` and carry it into `tip_energy`.

**F-3 (should-fix, records). No full build; files untracked.** `lake build CWFlow.Curve.EndgameAll` is owed (as S1 of W7 was), and Micah should commit the 4 files; until then they are identified by `snap_1/SHA256SUMS`. The raw logs should record the source sha256 (now only timestamps tie log to file).

**F-4 (should-fix, robustness). `ha : k.abar ≤ 2.15e-7` is 0.45% above the certified value.** `Endgame.lean:354`. Certified: `sup_ab = 2.14039e-07` (`step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json`, key `1.5e-4`). The older `fin12f4` value 2.19103e-7, still printed in `step4_proof_v3.tex:817` (history section), `lemmaS_A_v44.tex:92`, `flux2_lemma_v44.tex:228`, does not satisfy the hypothesis. Both constants (0.33, 2.1e-17) survive `ā ≤ 1e-6` (the typed bound of the flux lemma): 6.782/20.53/(1+1e-6) = 0.33034, (6.75e-5)⁴/(1−4e-6) = 2.0760e-17. Recommend `ha : k.abar ≤ 1e-6`.

**F-5 (wording). `endgame_hairclip` is narrower than its docstring suggests.** `Endgame.lean:350-357`. It fixes Θ, ℓ, ā, λ₁ only; `ρtip = 13.2` is not imposed and the `2.24/λ` tip-energy bound is not in the conclusion (`hairclip_energy_const`, `EndgameScale.lean:381`, is unused). Either add them or say so.

**F-6 (wording). `M1_STATEMENT.md` vs code.** §3 lists `unbdd_near` with `∃ t₀ < T` (code: `t₀ ∈ Ico t₁ T`, noted on top), a theorem `hairclip_constants` (code: `hairclip_rate_const`, `hairclip_energy_const`, `hairclip_time_const`), and `endgame_of_immersion` without `0 < Tmax`. Sync the document to `snap_1`.

**F-7 (wording, text side). 20.6 vs 20.53.** Confirmed: author_items Thm 9(b) statement has 20.6 and 0.33; 6.782/20.6 = 0.3292. The proof's 20.53 (= 2·10.2491·1.00138 = 20.5265) gives 0.33034. Lean's ℓ = 20.53 is right; change the text's 20.6 to 20.53. Also the statement's arc is `|x| ≤ 10.25` while length and turning are computed on `|x| ≤ X₀ ≤ 10.2491`; say X₀.

**F-8 (wording). Report sentence "these hypotheses are weaker than the paper's"** (`M1_REPORT.md`, deviation 1) is true for the frame law only; taken as a whole `Trapped` is stronger than the paper's bootstrap output (F-1).

## 4. Numerics in `endgame_hairclip` (all arithmetic re-done by hand)

| constant | Lean | source | status |
|---|---|---|---|
| ā | ≤ 2.15e-7 | `final_alpha_points_5e-8.json` `1.5e-4.sup_ab` = 2.14039e-7; `numbers_A_v44.tex:101`; `main_v3_v44.tex` (i) | certified; see F-4 |
| λ₁ | ≤ 6.75e-5 | `step4_proof_v3.tex` proof after l.817: ln λ̃ ∈ [−9.64236, −9.60485] (Lemma t1), frame factor ≤ 0.99999511, e^{3.38e-8}; e^{−9.60485} = 6.7401e-5 | certified inputs; consistent |
| T − t₁ | ≤ 2.1e-17 | (6.75e-5)⁴ = 2.07594e-17, /(1−8.6e-7) | kernel `norm_num`; matches Main Thm (i) |
| Θ | 6.782 | 2·3.4321 − 2·0.04094 = 6.78232; 3.4321 from `s1_tight/prof/prof_tight.txt` (sha c55625ae…, last box angle −3.43226…, checked); 0.04094 from `GS_boot_v4c.json` `sup_uprime` 0.0409352, `sup_ku` 5.39022e-4 | inputs certified; the combination is hand arithmetic (author_items "Further points (4)") |
| ℓ | 20.53 | 2·10.2491·√((1.00054)²+0.040936²) = 20.5265 | same |
| rate | 0.33 | 6.782/20.53 = 0.33034, /(1+2.15e-7) | kernel |
| Θ²/ℓ | 2.24 | 2.2404 | kernel, but not used in a theorem about the flow (F-5) |
| ρtip | 13.2 | 2.5009 + 10.25 + 3.5e-4 + 0.040936·10.25 = 13.17 | hand; not fixed in Lean (F-5) |
| C_p, C_far, R | free | finite, not certified (texts say so) | only finiteness used |
| K_far | free | 0.3/(50λ₁) (B4) | — |

The kernel checks only the last arithmetic step. That Θ, ℓ, ρtip hold for the flow is the hypothesis `tip`.

## 5. What M1 does not establish

1. No object is shown to satisfy `Trapped`; nothing about Γ0, step 4, the bootstrap, the verifier or S1 is in Lean. M1 is "if trapped then …".
2. The frame reaching `Tmax` (F-1), i.e. the paper's `τ_max = ∞` / `T_∞ = T_max` step, is assumed.
3. The relation `γ = p + λΓ` is not in Lean: `lam`, `p` are arbitrary functions tied to `Φ` only through `energy`, `tip`, `far`.
4. `tip` needs GS for all τ, the S1 turning, and reparametrization of ∫κ ds into the lift parameter; `far` needs (S4), (S5), the covering (Lemma O4 and the unrecorded end-face check of author_items Remark "Ogap"), and the distance-vs-y comparison (R ≈ 66); `energy` needs B1, B2′, B3U(b), Z1, B4 and length decrease. All [hand] today.
5. Thm 9(c) (m ≥ 1), (d) for derivatives, (e); Main Thm (iv), (v), (vi). `bdd_off` is for κ only.
6. `IsFlow` is the repo's normal-velocity flow in a fixed parametrization; identification with the step-4 solution is C-1 [hand].

A reader could mistake `endgame_hairclip` for "the hair clip blows up with rate ≥ 0.33 (T−t)^{−1/4}", and `not_extendable`/`T_eq` for a proof that the frame's blow-up time is the maximal time. Neither is so: the first is conditional on `Trapped`, the second is contained in it.

## 6. Recommended order
F-1 (decide (a) or (b); (b) with F-2 is about 100–200 lines), F-4, F-5, then full `lake build` + commit (F-3), then sync `M1_STATEMENT.md`/`M1_REPORT.md` (F-6, F-8) and the text (F-7).
