# WP-15b report: K5's geometric hypotheses discharged (K5_VERDICT condition C1)

25 Nov 2026. Approved by Micah 25 Nov. New files only, all under `CWFlow/Hairclip/` in the repo
`/mnt/c/Users/micahw/agents/lean/CWFlow`. No commits; no existing file edited. Not independently reviewed.

**Status (26 Nov 2026): all 7 files compile, rc=0, no `sorry`; every `#guard_msgs` axiom guard is
`[propext, Classical.choice, Quot.sound]`.** This covers `k5_join_v2`, `k5_join_v2_GSo`, `k5_join_v2_graphSign`,
`chart_family`, `local_family`, `frame_path_extend`, `chartAt_of_graph`, `k5_join_open`, `local_chart_E` and
`gs_chart_joint`. The guards are transitive, so `window_root`, `contDiffOn_of_ode` and `ode_extend` are covered through
their users.
- Final logs: `raw_Lift_WindowRoot_3`, `raw_Lift_TipLift_6`, `raw_Lift_PathSmooth_3`, `raw_K5JoinOpen_2`,
  `raw_K5JoinV2Statement_2`, `raw_K5JoinV2_3`, `raw_Lift_JointChart_5`. They were compiled as one ordered chain on 26 Nov;
  each log shows the same source sha256 at the start and the end, and the lint gives `heavy=[]`.
- `int_lint.py` found 0 hits in the 7 files. The token scan (sorry, axiom, native_decide, implemented_by,
  maxHeartbeats, admit, unsafe) is clean.
- **Not done:** no `lake build` (raw per-file compiles only); no commit; no independent review; the optional
  circle-over-line smoke instance.
- About 6 agent-hours in total (Nov 25 about 5 h, Nov 26 about 1 h) [est], well under the 30 h cap and inside the
  verdict's 5–15 h estimate.
- Nov 26 fix: `JointChart.window_E` hit the default heartbeat limit. It was split into `refC`, `refC_eq`,
  `continuous_refC`, `window_E_sign` and `window_E_K`, with explicit implicit arguments to `window_root`; the
  heartbeat limit was not changed. In the earlier `K5JoinV2` version a `rw` under a β-redex failed; it was fixed to
  `simp only` before the stop.

## Headline

`K5.k5_join_v2` (`K5JoinV2.lean`, statement `K5JoinV2Statement.lean`) has the same conclusion as `k5_join`:
`½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W` on `[τa, τb]`, one-sided at the ends, with a continuous right side.
Its hypotheses are:

- the flow: `IsCDF I γ` (H7);
- `SlowData` (H8) and `Shrinker` (H9);
- modulation functions `Aa, Ab, Aβ`, `C^∞` on an open `𝒪 ⊆ ℝ⁴`. Paper: Proposition (P2′)(a), `U1_regularity_v44.tex` [hand];
- a frame path `P = (t, λ, ξ, α)` in `𝒪`, with `t(τ) ∈ I` and `λ > 0`, solving `t′ = λ⁴`, `λ′ = −(¼ − Aa(P))λ`,
  `ξ′ = −λ Ab(P)`, `α′ = λ̃α + Aβ(P)` on the closed interval `[τa, τb]` (one-sided derivatives at the ends),
  with `τa < τb`. Paper: (P2′)(b);
- for every `τ ∈ [τa, τb]`, `u(τ, ·)` is the graph function of a tip chart of `Γ_{P(τ)}` on `|x| ≤ 60`, with tip
  parameter `θ_tip` and `|k u| < 1`. This is the part of (GS°) at `P(τ)` that is used, and it is weaker than (GS).
  Paper: Lemma GS:lem:boot, `GS_lemma_v44.tex` [hand].

Two corollaries:

- `k5_join_v2_GSo` takes `GSoAt` at each `P(τ)` as its hypothesis and concludes for *the* graph function. It shows
  that every tip chart with that tip parameter has that graph function on `|x| ≤ 60`.
- `k5_join_v2_graphSign` uses the literal sign of `ei_lemma_v4c_v44.tex:64`, `b_graph`.

## H1, H1′, H2–H5 and the joint chart: how each is closed

| # | K5 hypothesis | Closed by | Remaining input |
|---|---|---|---|
| H1 | `NormalCoords` (global `(X, N)` with `Γ = Ψ(X, N)`) | **Removed.** The lift is done the other way round. `Lift/TipLift.chart_family` builds the chart `(Θ, 𝒰)` on an open `W ⊇ [τa, τb] × [−60, 60]` of `(τ, x)`-space, with `Γ(τ, Θ) = Ψ(x, 𝒰)`. `Θ(τ, x)` is the root of the scalar foot-point equation `⟨Γ(τ, θ) − S₁(x), T(x)⟩ = 0`, followed along the arc from the given tip charts (`Lift/WindowRoot.window_root`: IFT at each point, uniqueness in a window of fixed width around a continuous reference root, compactness). **No tube injectivity is used, and `Ψ` is never inverted globally** (S₁ self-crosses). Joint continuity of the tip parameters in `τ` comes from local continuation plus WP-8 `tipChart_unique` (`TipLift.local_family`). WP-16's `NormalGraphChartAt` is then proved from the graph relation directly (`K5JoinOpen.chartAt_of_graph`). `(X, N)` is not constructed. | (GS°)-type tip charts at each `τ` |
| H1′ | path `(t, λ, ξ)` C^∞ | ODE bootstrap (`Lift/PathSmooth.contDiffOn_of_ode`): `P′ = v(P)` with `v` C^∞ gives `P` C^∞ | (P2′)(a): `𝒜 = (a, b, β)(P)` C^∞ on an open `𝒪` |
| H2 | `MonoArc` (continuous end parameters, `∂_θX > 0`) | **Removed.** The chart is given as `Θ(τ, x)`, so no end parameters are needed. `∂ₓΘ ≠ 0` on `W` is part of `chart_family`; either orientation is allowed. | none |
| H3 | chart past `x = 60` | `W` is open and contains `[τa, τb] × [−60, 60]`, so the chart extends past `±60` automatically. This is the uniform `ε′` of GS:lem:open, obtained here from compactness inside `window_root`. In addition the identity is shown to be independent of `u` outside `|x| ≤ 60`: `ζ(60) = 0`, and the jets at `x < 60` are local (`K5JoinV2.vOf_congr`, `pairRHS_congr`) | none |
| H4 | `ta < τa` (the `τ₁` end) | The path is extended past both ends by Mathlib's local existence theorem for the same smooth ODE, glued with matching one-sided derivatives (`PathSmooth.ode_extend`, `frame_path_extend`). The chart set `W` is open in `τ`. (GS°) is needed only on the closed `[τa, τb]` | (P2′)(b) on `[τ₁, τ′]` |
| H5 | `1 − k u ≠ 0` | from `|k u| < 1` on `K`, and by continuity on `W` | none |
| H6 (part) | `β` continuous | `β = Aβ(P)` | (P2′)(a) |
| (e) | chart jointly C^∞ in `(t, λ, ξ, x)` | `Lift/JointChart.local_chart_E` (the lift for any normed parameter space) and `gs_chart_joint`. If (GS°) holds at `P₀`, there is an open `𝒩 ∋ (t₀, λ₀, ξ₀)`, an open `v ⊇ [−60, 60]` and a `𝒰` that is C^∞ on `𝒩 × v` such that every tip chart of `Γ_P`, `P ∈ 𝒩`, with the same tip parameter and `|k u| < 1` has graph function `𝒰(P, ·)` on `[−60, 60]`. This is the smoothness part of GS:lem:open | — |

**Not proved, and not claimed.** That (GS°) persists for `P` near `P₀` (the first clause of GS:lem:open). For a
nearby `P`, the condition `θ(0) = θ_tip` needs the tip of `Γ_P` to lie on the normal line of `S₁` at 0. The texts get
this from symmetry. `k5_join_v2` does not need it, because (GS°) along the path is a hypothesis there (it is the
bootstrap's output).

## Files (repo `CWFlow/Hairclip/`)

| File | Lines | sha256 | Content |
|---|---|---|---|
| `Lift/WindowRoot.lean` | 200 | 471dac43… | IFT root of a scalar equation along a compact set, uniqueness in a window of fixed width, compactness (`window_root`) |
| `Lift/TipLift.lean` | 424 | 2b474ed6… | foot-point equation; `local_family` (joint continuity of tip parameters), `chart_family` (headline H1/H2/H3/H5) |
| `Lift/PathSmooth.lean` | 226 | 5b37b62d… | `contDiffOn_of_ode` (bootstrap, H1′), `ode_extend`, `frame_path_extend` (H4) |
| `Lift/JointChart.lean` | 349 | 35450737… | `local_chart_E` (normed parameter space), `frameFam_smooth`, `gs_chart_joint` (condition (e)) |
| `K5JoinOpen.lean` | 282 | dbf26563… | `chartAt_of_graph` (WP-16 `NormalGraphChartAt` from the graph relation), `k5_join_open` (join over an open chart set) |
| `K5JoinV2Statement.lean` | 128 | 75a05c3a… | statements `k5_join_v2_statement`, `_GSo_statement`, `_graphSign_statement` (imported by WP-19-S `U1/*`; unchanged since 25 Nov) |
| `K5JoinV2.lean` | 213 | 3e8ac9d9… | proofs; locality lemmas `vOf_congr`, `VSq0_congr`, `pairRHS_congr` |

Total 1,822 lines. All are new files, none committed; every module is light (`heavy=[]`, closure ≤ 2,893 MB).

Logs: `logs/raw_*.log`. Each log records the lint line and the source sha256 at the start and at the end of the
compile. Snapshot: `snap/` with `SHA256SUMS`. Compiled with `lq.sh … 4000`, one at a time, using raw per-file
compiles; no `lake build` was run.

## Notes for the texts (to add to K5_VERDICT C4)

- `U:lem:graph`, proof: say *lift along the arc* (scalar foot-point equation, IFT, uniqueness in a window, compactness),
  not "Ψ⁻¹∘G". The Lean proof follows this route.
- U-1 / (P2′): "`P ∈ C^∞`" follows by bootstrap. The `τ₁` endpoint is handled by extending the path backwards with the
  same ODE.
- Not used by the join: `|u′| < 2`, symmetry, evenness.
