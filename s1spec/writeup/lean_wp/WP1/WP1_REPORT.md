# WP-1 report: Lemma O coefficients, cutoffs, 1D inequalities, statements

24 Nov 2026. Package WP-1 of `writeup/lean_plan/PLAN.md`. Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`,
new files only, all in `CWFlow/Hairclip/LemmaO/`. Nothing committed; no existing file edited.

## Result
All 7 files compile through `lq.sh … 4000` with rc=0 and no errors (logs in `logs/compile_*.log`, each with the source sha256).
Lint: every file is light, `heavy=[]`, at most 2878 MB. Imports: `CWFlow.Hairclip.Prelude` (WP-0) only.
No `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`. `WP1Check.lean` has `#guard_msgs` checks:
36 headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.

| File | Lines | Content |
|---|---|---|
| `Defs.lean` | 234 | every definition, no proofs (coefficients, smoothstep, cutoffs, `dx`, `dt`, `Gop`, `GraphCDF`, `HypA`, `HypI`, `Params` and all constants) |
| `OStatement.lean` | 55 | `OHyp`, `E1_statement`, `E3_statement`, `mean_statement`, `lemmaO_statement` (`def … : Prop`, no proofs) |
| `Coef.lean` | 239 | Lemma 1: derivative formulas, `c₁…c₄` identities, all sups, (Gx), (Gxx) |
| `Smoothstep.lean` | 342 | `S ∈ C²`, `S′, S″` everywhere, `0 ≤ S ≤ 1`, `S′ ≤ 15/8`, `|S″| ≤ 10/√3`, `∫₀¹S′² = 10/7`; cutoffs `C²`, bounds, support, nesting |
| `OneD.lean` | 245 | Cauchy–Schwarz, (S), (L4), (Y), (S′), `l2_mul_le` |
| `CutoffL2.lean` | 74 | `∫_{−X}^{X} ζ′_{ρ,ω}² = 2S₁₁/ω`; `‖ζ_p′‖² = 2S₁₁/w` |
| `WP1Check.lean` | 84 | imports all, axiom guards |

Snapshot with `SHA256SUMS`: `snapshot/`. Resumable log: `WP1_LOG.md`.

## Which version of Lemma O is formalised
The constants are those of `lemmaO_v2.tex` (cylinder `[-X,X]`, `λ = √(2X)`, `w_E = X−1−2w`, `C₁, C₂` as the minimum
of two alternatives) with `κ = K₃ + min(√(2X)M, K₃)` from `lemmaO_v3.tex` §1(a) = `lemmaO_v32.tex` l.11. This is
exactly `lemmaO_v32/lemmaO_v32_interval.py::consts`, i.e. what the certified v3.2 numbers (WP-5) evaluate, and what
`author_items.tex` §2(a) names as "the statement as used". v1 (`lemmaO.tex`) is the case `X = 2` with the larger
`κ = K₃ + 2M` and only the first alternative in `C₁, C₂`; since every constant is nondecreasing in `κ` (nonnegative
coefficients), the v1 statement follows from the Lean one once that monotonicity is proved (WP-4/5).

Cross-check [est, mpmath 60 digits]: `tools/defs_crosscheck.py` re-evaluates the Lean `def`s (hand transcription)
against the script for the cone (X=3, M=0.12, K=0.18, w=0.271) and far (X=2, M=0.15, K=0.3, w=17/125) cases:
`κ, Λ₁, C₀, C₁, C₂` agree to relative 0 (cone `C₁ = 18.6924`, `C₂ = 98.8622` with the script's `C_* = 3573.50`). Log `defs_crosscheck.log`.

## Faithfulness notes (Lean item ↔ source; `l.N` = `lemmaO.tex`)
| Lean | Source | Note |
|---|---|---|
| `coefA, coefB` | l.18 | `a = (1+p²)⁻²`, `b = −3p(1+p²)⁻³` verbatim |
| `coefA1, coefB1, coefC1…C4`, `coefA2` | l.47–49 | formulas verbatim; `a″ = −4(1−5p²)s⁻⁴` added (enters `c₃ = a″+5b′`) |
| `hasDerivAt_coef*`, `coefC{1,2,3}_eq` | l.47–49, l.60 | `a′, a″, b′, b″ = c₄` proved as derivatives; `c₁ = 2a′+2b`, `c₂ = a′+2b`, `c₃ = a″+5b′` |
| `rr, aMin, A1, B0, B1, CC1…CC4` | l.45, l.51 | `r = (16/17)³`, `a_min = (16/17)²`, values verbatim; `C₄ = 27/2` (an upper bound, as in text) |
| `coef_lemma` | l.44–51, l.60 | all nine bounds for `|p| ≤ ¼` proved; key step `|p|s⁻³ ≤ ¼r` via `(1+x²)³ − 4(17/16)³x = (¼−x)q(x)`, `q ≥ 0` |
| `hasDerivWithinAt_G` | (Gx) l.54 | `G_x = a p₃ + c₂p₁p₂ + b′p₁³` for `G = a(p)p₂ + b(p)p₁²`, abstract `p, p₁, p₂, p₃`, any set `s` |
| `hasDerivWithinAt_Gx` | (Gxx) l.55 | `G_xx = a p₄ + c₁p₁p₃ + c₂p₂² + c₃p₁²p₂ + c₄p₁⁴` as the derivative of the (Gx) expression |
| `sPoly, sstep, sstep1, sstep2`, `clamp01` | l.63 | `S` on `[0,1]`, `0` below, `1` above, written as `S(clamp σ)`; `S′ = sstep1`, `S″ = sstep2` proved everywhere |
| `contDiff_sstep`, `sstep_nonneg/le_one`, `sstep1_le`, `abs_sstep2_le`, `integral_sstep1_sq` | l.63 | `C²`, `0≤S≤1`, `max S′ ≤ 15/8`, `max|S″| ≤ 10/√3`, `∫₀¹S′² = 10/7` (the maxima are attained; only `≤` is proved, which is what is used) |
| `cutoff, cutoff1, cutoff2` | l.63 | `ζ_{ρ,ω}(x) = S((ρ+ω−|x|)/ω)`; `ω` renamed `wd` (`ω` is a Lean token) |
| `contDiff_cutoff`, `hasDerivAt_cutoff(1)`, `cutoff_eq_one/zero`, `abs_cutoff{1,2}_le`, `cutoff1_ne_zero`, `cutoff_neg` | l.63 | even, `C²` (for `ρ > 0`), `=1` on `|x|≤ρ`, `=0` on `|x|≥ρ+ω`, `|ζ′| ≤ S₁/ω`, `|ζ″| ≤ S₂/ω²`, `{ζ′≠0} ⊂ {ρ<|x|<ρ+ω}` |
| `wE, zetaP, zetaQ, zetaE` | l.65; v2 l.12–14 | `w_E = X−1−2w` (v1: `X=2`); `zetaE_eq_zero`: `ζ_E = 0` for `|x| ≥ X` (so `ζ_E(±X) = 0`) |
| `zetaQ_eq_one_of_zetaP_ne`, `zetaE_eq_one_of_zetaQ_ne` | l.67 | `supp ζ_p ⊂ {ζ_q=1}`, `supp ζ_q ⊂ {ζ_E=1}` |
| `integral_zetaP_deriv_sq` | l.136 | `‖θ′‖² = 2S₁₁/w` for `θ = ζ_p` on `[−X,X]` (`1+w ≤ X`) |
| `l2`, `C1On` | – | `‖u‖_{L²(α,β)}`; `C¹` on `[α,β]` with derivative in the interior |
| `integral_abs_mul_le_l2` | I5 (appendix) | Cauchy–Schwarz |
| `sq_le_l2_mul_l2` | (S) l.72 | hypothesis `u(α)=u(β)=0` instead of "compact support in `I₀`" (weaker hypothesis, stronger lemma) |
| `integral_pow_four_le` | (L4) l.73 | same hypothesis |
| `l2_mul_le_ibp`, `le_of_sq_le_quad` | (Y), (Y₂) l.74–75, proof l.79 | generic: `ζ(α)=ζ(β)=0`, `|ζ′|≤Z`, `u′=v`, `v′=w` ⟹ `‖ζv‖ ≤ 2Z‖u‖ + √(‖u‖‖ζ²w‖)`; no `ζ ≤ 1` needed. (Y) = instance `(g₃,g₄,g₅)` on `[−X,X]`; (Y₂) = instance `(ζ_q,g₁,g₂,g₃)` on `[−r_E,r_E]` plus `l2_mul_le` (`‖ζ_q²g₃‖ ≤ X₃`); assembling the instances is left to WP-2/3/4 |
| `sq_le_avg` | (S′) v2 l.39 | `ℓ = β − α` |
| `dx, dt` | l.16, l.21 | derivatives of `h(t,·)` within `[-X,X]`, of `h(·,x)` within `[0,t₁]` (`h` smooth up to the boundary). `g_j` of the text appears as the difference `dx X h j t x − dx X h j 0 x` (Theorem 1 is written in that form) |
| `Gop`, `GraphCDF` | l.16–19 | `ContDiffOn ℝ ∞` on `[0,t₁]×[−X,X]`, and `h_t = −∂ₓG(h)` at every point of the closed rectangle. Degenerate `t₁ = 0`: the within-derivative on a point is 0, so the equation then also asks `G_x = 0`; the theorem is trivial at `t₁ = 0` anyway |
| `HypA`, `HypI` | (A) l.25, (I) l.26 | verbatim on `[−X,X]` |
| `Params`, `Admissible` | v2 l.12 | `X > 1`, `0 < w < (X−1)/2`; plus `K₃ ≥ 0` (a norm bound in the text) |
| `lam, Z, Z2, m, q, Zq` | l.67, v2 l.12–16 | verbatim |
| `kappa` | v3.2 l.11 | `K₃ + min(√(2X)M, K₃)`; v2: `K₃ + λM`; v1: `K₃ + 2M` |
| `p1, k2, Gam, rho0` | l.40, l.86; v2 l.24, l.26 | verbatim (`Γ = K₃ + λB₀K₂²`) |
| `beta1, gamma1, Lam1` | l.86–89; v2 l.26–28 | v2 forms (`λ` in place of v1's `2`, `2X` in place of `4`) |
| `Ybar, omBar, nu0, nuBar, fPoly` | l.109–111; v2 l.32 | `K^{3/2} = κ√κ`, `K^{1/4} = √√κ` (as in the script) |
| `CsBound` | l.113 | "`Cs/2 ≥ f(u)` for all `u ≥ 0`" replaces "`C_* = 2 max f`": all constants are nondecreasing in `Cs`, so the statements for all such `Cs` are equivalent to those at `Cs = C_*` (and let WP-5 supply a rational `Cs`) |
| `Yc, ell, C1, C2, C3, C0` | l.147, (consts) l.155–161; v2 l.21–24 | v2 forms (min of two alternatives in `C₁, C₂`) |
| `tstar1/2/3, tstar` | v2 l.47; v3.2 l.16 | slack factor `fs` (`f` in the text) |
| `OHyp` | l.16–27 | admissible data + `GraphCDF` + (A) + (I) |
| `E1_statement` | Prop. 2 l.83–90 | `∫_{−X}^{X} ζ_E² g_x² ≤ Λ₁ t`; uses `κ` (v3.2) for the text's `κ′` |
| `E3_statement` | Prop. 3 l.106–113 | `∫ ζ_E⁴ g_xxx² ≤ Cs·t` for every `Cs` with `CsBound` |
| `mean_statement` | Lemma 4 l.135–136 | `|∫_{−X}^{X} ζ_p g| ≤ t √(2S₁₁/w) Γ` |
| `lemmaO_statement` | Theorem 1 l.29–33 (v2 l.18–24) | four conclusions on `t ∈ [0,t₁]`, `x ∈ [−1,1]` |

## For downstream packages
- WP-2/3/4: prove `E1_statement`, `E3_statement`, `mean_statement`, `lemmaO_statement`. Tools: `hasDerivWithinAt_G(x)`
  for `G_x, G_xx`; `coef_lemma`; cutoff lemmas (`hasDerivAt_cutoff`, `zetaE_eq_zero`, nesting); `OneD` lemmas.
  They still need: `g_j` smoothness/IBP from `GraphCDF.smooth`; `‖g₃‖_{L²(−X,X)} ≤ κ` from (A),(I); monotonicity of the
  constants in `Cs` (and in `κ` for the v1 corollary).
- WP-5: the quantities to bound are `Params.C1/C2/C3/C0/tstar*` and `CsBound` at rational `Cs`, for `Params` with
  rational fields (cone `⟨3, 3/25, 9/50, 9/50, 271/1000⟩`, far `⟨2, 3/20, 3/10, 3/10, 17/125⟩`). The `def`s contain `√`.

## Errata found in the source
None. Every coefficient formula, sup, smoothstep constant and identity of `lemmaO.tex` l.37–80 checked out in Lean.
