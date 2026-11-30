# WP-14 report: rescaled frame equation (K5)

**Status: DONE, compiled, no sorry, axioms [propext, Classical.choice, Quot.sound]** (#guard_msgs in file).

Files (new, repo /mnt/c/Users/micahw/agents/lean/CWFlow, not committed):
- `CWFlow/Hairclip/RescaledFrameStatement.lean` (62 lines) sha256 0fef5e4e73c9a5ebcb10e62a6cde15b4487c6eb7ee92bb73b3035c1c69e7769c — `frameCurve`, `kss`, `unitNormal`, `rescaledFrame_statement : Prop`.
- `CWFlow/Hairclip/RescaledFrame.lean` (132 lines) sha256 a1ae642c4c5643665403a36ba9179b79c083759401decbff2aee77a1add69338 — `theorem rescaledFrame : rescaledFrame_statement`, plus scaling lemmas `deriv_rescale`, `norm_deriv_rescale`, `curv_rescale`, `dS_rescale`, `dS_const_mul`, `kss_rescale` (κ_ss[(c−x)/ℓ] = ℓ³κ_ss[c]), `unitNormal_rescale` (ν unchanged).
- Imports: Prelude only (light); lint heavy=[], 2874 MB; each compile 20 s at lq.sh 4000. Logs `logs/`, snapshot `snap/SHA256SUMS`.

## Statement (informal)
For `IsCDF I γ`, functions `t, λ, ξ, a, b : ℝ → ℝ` and τ with `t(τ) ∈ I`, `λ(τ) > 0`, `t' = λ⁴`, `λ' = −(¼−a)λ`, `ξ' = −λb` (pointwise HasDerivAt at τ), and every θ, with `Γ(τ,θ) = (γ(t(τ),θ) − ξ(τ))/λ(τ)`, `κ_ss`, `ν = iΓ_θ/|Γ_θ|` those of the slice `Γ(τ,·)`:
1. `HasDerivAt (σ ↦ Γ(σ,θ)) (−κ_ss ν + (¼−a)Γ + b) τ` (full velocity vector, stronger than the text);
2. `⟪∂_τΓ, ν⟫ = −κ_ss + (¼−a)⟪Γ,ν⟫ + b⟪1,ν⟫` (the text's formula, literal, via `deriv`).

## Faithfulness map
| Text | Lean |
|---|---|
| U1_regularity_v44.tex:123 `Γ_P := (γ(t) − ξe₁)/λ`, λ>0, ξ∈ℝ | `frameCurve` (e₁ = 1 ∈ ℂ), hyp `0 < lam τ` |
| U1:137 `t' = λ⁴` | `HasDerivAt t (lam τ ^ 4) τ` |
| U1:137 `λ' = −(¼−a)λ`; step3_v32:39 `λ_τ/λ = −(¼−a)` | `HasDerivAt lam (-(1/4 - a τ) * lam τ) τ` |
| U1:137 `ξ' = −λb` | `HasDerivAt xi (-(lam τ * b τ)) τ` |
| U1:137 `α' = λ̃α + β` | omitted (does not enter the formula) |
| U1:139 / step3_v32:41-43 `⟨Γ_τ,ν⟩ = −κ_ss + (¼−a)⟨Γ,ν⟩ + b⟨e₁,ν⟩` | conjunct 2 |
| U1:139 "velocity of γ is −k_ss N" (Lemma U:lem:vel); step3_v32:39 CDF normal velocity −κ_ss | `IsCDF.vel` (Curve/Arclength.lean:428), `N = iγ_θ/|γ_θ|` |
| "C¹ path" | weakened to pointwise derivatives at τ (stronger theorem) |

Sign check: the formula holds with exactly the text's signs (Γ_τ = λ³γ_t + b e₁ + (¼−a)Γ, κ_ss[Γ] = λ³κ_ss[γ], ν[Γ] = N[γ]); U1:139's remark "the sign of b is fixed by this formula" is consistent with ξ' = −λb. The orientation of ν is `iT` (as in IsCDF and curv); the text's ν is the same convention as N in Lemma U:lem:vel.

No errata found. Not reviewed independently.
