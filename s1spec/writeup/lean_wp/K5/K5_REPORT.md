# K5 join report (24 Nov 2026)

**Status: joined and compiled.** `k5_join` and `k5_join_graphSign` compile with no sorry. `#guard_msgs` checks their
axioms: [propext, Classical.choice, Quot.sound]. All three files lint `heavy=[]` (at most 2,888 MB). Each was compiled on
its own with `lq.sh … 4000`, rc=0, using raw per-file compiles; no `lake build` was run. New files only, no commit,
nothing existing edited. Not independently reviewed. The Fable verdict and Micah's decision on the kill rule are still open.

| File (repo `CWFlow/Hairclip/`) | Lines | sha256 | Content |
|---|---|---|---|
| K5JoinStatement.lean | 112 | e8e467ac1f01bfd08ed620b04125326fb6147555cda02654a28e3a19db9398e6 | `wPath`, `wRHS`, `pairRHS`, `k5_join_statement`, `k5_join_graphSign_statement` |
| K5JoinCalc.lean | 133 | d0503603d498739cb8c80b35ab14bd30360af8f7d90f8a62bf69aa9880c52461 | glue: partials of a function C^∞ on an open set (fderiv form), Schwarz, continuity; continuity of `wW`, `zeta` |
| K5Join.lean | 195 | fcb8f6faa65134cf84602d51928a9acfb64565b51aec213759519c08533528d6 | `k5_join`, `k5_join_graphSign` |

Logs: `logs/raw_*.log` (lint line and source sha256 at the start and end of each compile; final logs are
Statement_1, Calc_4, Join_3). Snapshot: `snap/` + `SHA256SUMS`. Before the join, all upstream snapshots
(WP-8/14/15/16/17) matched the repo.

## Statement (informal)
**Hypotheses.**
- `IsCDF I γ`.
- Real functions `t, λ, ξ, a, b, α, β`. For every τ ∈ [τa, τb]:
  - t(τ) ∈ I and λ > 0;
  - t′ = λ⁴, λ′ = −(¼−a)λ, ξ′ = −λb, α′ = λ̃α + β, as pointwise `HasDerivAt`.
- β is continuous on [τa, τb].
- `NormalCoords S Γ X N V` for Γ = `frameCurve γ t λ ξ`. This is the global normal-coordinates hypothesis WP-15 leaves open, and it stays explicit.
- `MonoArc X A B ta tb um up`, with the arc inside V.
- ta < τa, τb < tb, A < 10.25 and 60 < B.
- 1 − k u ≠ 0 on [τa, τb] × (A, B).

**Conclusion.** Take the chart function u = `chartU X N um up` (WP-15) and w = `wOf D α u` = u − αψ̂₃ − α²ĥ₂ (WP-8).
- At every τ ∈ [τa, τb] (one-sided at the ends), `τ ↦ VSq w(τ) 0` = ∫_{10.25}^{60} W (ζ w′)² has derivative
  2∫_{10.25}^{60} W · vOf w · ζ · ∂ₓ(LAt w + PhiF + NAt w + MAt(a, −b, β, u)).
- That derivative is continuous on [τa, τb].

In the text's words this is ½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W, so V₀² is C¹.

**Sign of b, reconciled explicitly.**
- `k5_join` keeps the text's frame ODE ξ′ = −λb (U1:137) and puts `−b` into M.
- `k5_join_graphSign` is the same theorem with b_graph := −b: frame ODE ξ′ = λ b_graph and M containing +b_graph. That is the literal form of ei_lemma_v4c_v44.tex:64 / EI_SPEC §2.1.

**Chain.**
1. WP-15 `normalGraphChart` gives u C^∞ on [ta,tb]×[A,B] and `NormalGraphChartAt` at interior points.
2. WP-16 `wEquation` (which uses WP-14 `rescaledFrame`) gives ∂_τ w = RHS at every point of [τa,τb]×(A,B).
3. Glue. On the open rectangle, g = ∂ₓw has the continuous time derivative g_τ = D²u(1,0)(0,1) − α′ψ̂₃′ − 2αα′ĥ₂′. Schwarz, together with uniqueness of derivatives on the open interval (A,B), gives g_τ = ∂ₓ RHS on [10.25,60].
4. WP-17 `energyV0_identity_K5` is then applied with W = wW, ζ = zeta.

## Hypotheses left open (Lean) and where the paper proves them
| # | Hypothesis in `k5_join` | Paper | Status |
|---|---|---|---|
| H1 | `NormalCoords` on V: global (X, N) with Γ = Ψ(X, N) along the arc (gluing of local normal coordinates) | U1_regularity_v44.tex:133 (Lemma U:lem:graph proof: local (X,N), "local solutions agree on overlaps by uniqueness of θ(x)"); GS_lemma_v44.tex Lemma GS:lem:open | [hand]. Lean has only the local pieces (WP-15 `normalCoords_local`). The global form needs Ψ injective on a tube, which the paper does not state as such. |
| H2 | `MonoArc` (continuous um, up; ∂θX > 0; X(τ,um)=A, X(τ,up)=B) with the arc in V | (GS) at P(τ) (U1:130) + GS:lem:open (∂θX > 0, "same holds for P near P₀") | [hand] |
| H3 | A < 10.25 and 60 < B (chart strictly past x = 60) | GS:lem:open: X(P₀,·) maps onto an interval containing [−60−ε′, 60+ε′]. Uniformity over a compact τ-interval follows by compactness, which is not written. | [hand], partly implicit |
| H4 | ta < τa and τb < tb: the identity is proved on a compact interval strictly inside the chart's time interval | U-1 states C¹ on [τ₁, τ′], including the start τ₁ | **Gap in the Lean form:** τa = τ₁ needs either the path extended backwards (the flow exists for t < t₁) or a one-sided variant. The paper does not discuss this. Minor. |
| H5 | 1 − k u ≠ 0 on [τa,τb] × (A,B) | (GS): \|ku\| ≤ ½ on [−60,60] (U1:130; GS:lem:boot: ≤ 5.40e-4). On (60,B) by continuity (choose B close to 60). | [hand]/[cert] |
| H6 | Frame and α ODE pointwise on [τa,τb]; β continuous | Proposition (P2′)(b), U-1(a) (a, b, β ∈ C¹) | [hand]. Lean: WP-11 / M-tier, not done |
| H7 | `IsCDF I γ`, t(τ) ∈ I | Lean `Curve/` T4 `IsFlow.lift_isCDF`, C-1 | in Lean (heavy glue; not instantiated here) |
| H8 | `SlowData`: ψ̂₃, ĥ₂ ∈ C⁴ (data) | U1:188; c4fun.py | numerical (WP-13 Numerics) |
| H9 | `Shrinker` fields (S₁ data) | WP-8 / s1_tight enclosures | numerical (WP-13) |

Not part of the join, and not done: the V₂ identity with vanishing boundary terms, the level-0 IBP, the v-equation
expansion T1–T12, evenness, and the U-1 endpoint x = ±60 version.

## Agent-hours (from the reports and logs)
| Package | Hours | Source |
|---|---|---|
| WP-14 | ≈ 0.5 [est] | not stated in WP14_REPORT; compiles at 18:34–18:35, 4 iterations |
| WP-15 | ≈ 2 | WP15_REPORT / WP15_LOG:22 |
| WP-16 | ≈ 4 | WP16_REPORT |
| WP-17 | ≈ 0.15 | WP10_LOG 18:15–18:23 |
| K5 join | ≈ 0.3 | this log, 21:33–21:45 |
| **Total** | **≈ 7 agent-hours** | against the 80 h kill budget (PLAN K5) |

Lines: WP-14 194, WP-15 618, WP-16 1,188, WP-17 195, join 440 (≈ 2.6k), against the plan's 3.3–6.6k.
