# WP-15 report: normal-graph chart over S1, joint in time (K5)

**Status: DONE. Compiled, no sorry, axioms [propext, Classical.choice, Quot.sound] (#guard_msgs in NormalChart.lean).**
Not reviewed independently. No commits. Only new files, all in CWFlow/Hairclip/ (repo /mnt/c/Users/micahw/agents/lean/CWFlow).

| File | Lines | sha256 | Content |
|---|---|---|---|
| NormalChartStatement.lean | 91 | 0bc16945... | `NormalCoords`, `chartTheta`, `chartU`; 3 statement Props |
| NormalChartGeom.lean | 210 | 09413984... | Frenet copies, `dPsi`, `dPsiEquiv` (DΨ invertible iff 1-kn≠0), graph derivative, ‖g′‖=J, ⟨ν,N_g⟩=al/J, ⟨g′,N_g⟩=0 |
| NormalChartMain.lean | 183 | 350a2c60... | `normalGraphChart : normalGraphChart_statement`; `chartAt_of_local` |
| NormalChartLocal.lean | 98 | 6e39c5ff... | `normalCoords_local`, `frameCurve_smooth` |
| NormalChart.lean | 36 | f311febc... | `wp15_all`, axiom guards |

Lint: every file heavy=[], max 2878 MB. Each compile 20 s at lq.sh 4000. Logs `logs/raw_*.log` (with source sha256); snapshot `snap/SHA256SUMS`.
Imports: GraphOpStatement (WP-16, sha 2668eabe..., unchanged during my work) and Chart/IFT1D (WP-6, sha 652bc31f...).

## Match with WP-16
The headline concludes **exactly** WP-16's hypothesis `GraphOp.NormalGraphChartAt S Γ u ϑ τ x`, with
`u = chartU X N um up`, `ϑ = chartTheta X um up`, at every interior point (τ, x) ∈ (ta, tb) × (A, B) with
`alG (S.k x) (u (τ, x)) ≠ 0`. That is the same side condition WP-16's `graphEquation_statement`/`wEquation_statement` already
assume. Because the Prop is imported, not restated, there is no mismatch.

## Statements (informal)
1. `normalGraphChart_statement` (headline). Hypotheses:
   - `NormalCoords S Γ X N V`: V open, X and N C^∞ on V, Γ = Ψ(X, N) on V; Γ's smoothness is derived, not assumed;
   - `MonoArc X A B ta tb um up` (WP-6): continuous arcs J(τ) = [um τ, up τ] with ∂θX > 0 and X(τ, ·) running from A to B;
   - each arc lies in V.

   Conclusions:
   - ϑ = X(τ, ·)⁻¹ and u = N(τ, ϑ) are C^∞ on the closed rectangle [ta, tb] × [A, B];
   - ϑ(τ, y) ∈ J(τ) and Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y)) there;
   - NormalGraphChartAt holds at interior points with al ≠ 0, i.e. local C⁴ in y, ∂yϑ ≠ 0, the graph relation on an open O ∋ x, and
     `HasDerivAt (σ ↦ u(σ, x)) (J/al · ⟪∂σΓ(σ, ϑ(τ, x))|τ, N_g(x)⟫) τ`.
2. `normalCoords_local_statement`: if Γ is C^∞ on an open V ∋ q₀ and Γ(q₀) = Ψ(x₀, n₀) with 1 − k(x₀)n₀ ≠ 0, then there is an open W ∋ q₀ inside V with C^∞ normal coordinates and (X, N)(q₀) = (x₀, n₀). Proof by the inverse function theorem for Ψ.
3. `frameCurve_smooth_statement`: if `IsCDF I γ` and t, λ, ξ are C^∞ on an open O with λ ≠ 0, then {τ ∈ O : t τ ∈ I} is open and frameCurve γ t λ ξ is C^∞ on it × ℝ.

## Faithfulness map
| Text (U1_regularity_v44.tex) | Lean |
|---|---|
| :123 Ψ(x, n) = S1(x) + nν(x); DΨ invertible where 1 − k(x)n ≠ 0 | `Shrinker.Psi`; `Geom.dPsiEquiv` (needs alG ≠ 0) |
| :133 "G is C^∞" | `frameCurve_smooth` |
| :133 "Ψ⁻¹∘G = (X, N) near the arc, smooth where \|kN\|<1, locally" | `normalCoords_local` (local); the global (X, N) along the arc is the hypothesis `NormalCoords` on V |
| :133 "θ ↦ X(P, θ) C¹ bijection onto [−X_S, X_S], ∂θX ≠ 0" | `MonoArc` (∂θX > 0, endpoints A, B; the case ∂θX < 0 is the same after θ ↦ −θ) |
| :133 IFT for X(P, θ) − x = 0, gluing by uniqueness, compactness up to the endpoints | WP-6 `invCoord_contDiffOn`/`invCoord_local` (C^∞ on the closed rectangle) |
| :133 𝒰 = N(P, Θ(P, x)) smooth | `chartU` C^∞ on the closed rectangle |
| PLAN WP-15 "identity between u_τ and normal velocity" (used in graph_eq.py / EI_SPEC §2.1) | last conjunct = `NormalGraphChartAt` (WP-16's form) |

Differences from the text, stated plainly:
- **Smoothness in τ, not in (t, λ, ξ).** Smoothness is in (τ, x) along a path (PLAN R4 "chart function u(τ, x)"), not jointly in (t, λ, ξ, x). Openness of 𝒪_GS is not formalised.
- **Gluing of normal coordinates is a hypothesis.** Lean does not glue local normal coordinates into one (X, N) along the whole arc, which would need Ψ injective on a tube. The headline takes the global (X, N) on V as a hypothesis; `normalCoords_local` supplies only the local pieces.
- **Not formalised:** evenness (𝒰(·; −x) = 𝒰(·; x)), the ray chart, and the GS-3 endpoint version at x = ±60. The headline does give C^∞ up to the edges of the rectangle.

## Notes
- **Run 1 of NormalChartLocal.** My shell timeout cut it off while it waited for the lock, so log _1 is incomplete. An orphaned queued waiter may have compiled the file afterwards; that is harmless.
- **Effort.** About 2 agent-hours and 618 lines, against an estimate of 10–20 h and 1,000–2,000 lines.
