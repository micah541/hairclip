# WP-8 report (Definitions I)

24 Nov 2026. **Done and compiled; not independently reviewed.**

## What exists

Nine new light files in `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/` (1,497 lines), each `heavy=[]`
(2,875–2,876 MB proxy), each compiled with `lq.sh … 4000`, rc=0, no warnings. No existing file was edited; no commit.

| File | Lines | Content |
|---|---|---|
| `Shrinker.lean` | 212 | `structure Shrinker`; `T, ν, k, m, p, q`, `Ψ`, `σ`, `X₀`, `D`, turning, ray chart; 19 lemmas |
| `DefsCutoff.lean` | 320 | `S₇`, `χ₃₂` (in `σ`), `ζ`, `ρ`, `W`; 53 lemmas (endpoint values, piecewise forms, `W = (1+x²)⁻²` on `[0, 30.25]`) |
| `DefsChart.lean` | 172 | `FramePt`, `Γ_P`, `IsTipChart`, `GSWith`, `GS`, `GS°`, `IsRayChart`, `GRayWith`, `G`, `Gat` |
| `DefsChartLemmas.lean` | 59 | restriction of (GS) to a smaller range; GS-1 certificate ⇒ GS |
| `DefsEnergy.lean` | 234 | `SlowData`, `w`, `w̃`, `v`, `⟨·,·⟩_ρ`, `E`, `V_j`, `E_I`, `Λ`, `J_j`, `f₁, f₂`, constraints |
| `GSUniqueStatement.lean` | 37 | statement: the tip chart is unique |
| `GSUnique.lean` | 271 | its proof (Frenet, foot-point derivative, local injectivity of `Ψ` by Rolle, continuous induction) |
| `DefsWellDefined.lean` | 91 | `Λ` depends only on `w` on `(−60, 60)`; two (GS°) witnesses give the same `Λ` |
| `ShrinkerSanity.lean` | 106 | non-vacuity: a straight line satisfies every `Shrinker` field; (GS) is satisfiable |

Axiom guards (`#guard_msgs`, `[propext, Classical.choice, Quot.sound]`): `tipChart_unique`, `GSo_unique`,
`LamOf_unique`.

Every definition has a docstring with the text file and line it formalizes. `DEFS_DESIGN.md` has the full
Lean ↔ text table, the conventions, 12 ambiguities, and the renames `Numerics.lean` should adopt.

## Findings in the texts (details in DEFS_DESIGN.md §3)

1. **`χ₃₂` lives in `σ`, and the texts' `x`-values for it are rounded.** `σ = 29, 32` is `x = 31.24908, 34.24908`,
   not `31.25, 34.25`. "`χ = 0` for `x ≥ 34.25`" is true; "`χ = 1` for `x ≤ 31.25`" is false on a sliver of width
   `9·10⁻⁴` (by about `3·10⁻¹³` [est]). The box regions "`[16.25, 31.25]`" and "strip `[31.25, 34.25]`" in
   `bootstrap_v44.tex:37` are therefore not exactly the regions where `w̃ = w` / where `χ` varies. The code I looked at
   uses the right strip; I did not audit every consumer.
2. **"A sub-arc containing the tip" is not a definition.** The tip of `Γ_P` is never defined, and `S₁` crosses the axis
   more than once. Lean's (GS) takes the tip parameter `θ₀` as an argument and requires `θ(0) = θ₀`.
3. **The norms are half-line integrals** (settled from `step4/p2/t9h/h1.py`, not from the step-3 texts).
4. **`y` has three meanings** (`x − 2.2490776515`, the ray coordinate, `r/λ`), and (G) is stated on `[14, 700]` in
   one place and on `{14 ≤ y, r ≤ 700λ₁}` in another. Lean uses the ray coordinate and `y ≤ 700λ₁/λ`.
5. `ψ̂₃`, `ĥ₂`, `f₃`, `λ̃` are numerical objects; in Lean they are data (`SlowData`).
6. The texts never say which mirror copy of `S₁` is meant; Lean fixes `T(0) = −i` from `s1chart2.py`.

## Decisions a reviewer should confirm

- `θ(0) = θ₀` inside (GS) (finding 2).
- (G) carries a tip chart and states only the arm `x > 0`; its Lemma O clause is a `Prop` parameter for WP-9.
- `Shrinker` has fields `tip_tangent`, `sigmaTip` (+ limit), `rayDir` (+ limit) beyond the SCOPE2 sketch; `k` is a
  definition, not a field.
- Names live in `CWFlow.Hairclip.Step3` to avoid clashes with the parallel packages.

## Not done

- Independent line-by-line review of the statements (acceptance test AT, PLAN review R3).
- `Numerics.lean` not edited; it still uses bare reals and `namespace Hairclip.Num` (DEFS_DESIGN.md §5).
- Definitions II (hand-off, bootstrap members, shell/window energies, `U₁`, boxes): WP-9.

## Records

`DEFS_DESIGN.md`, `WP8_LOG.md`, `compile.sh`, `logs/raw_<file>_<n>.log` (lint line, source sha256 before and after,
compiler output), `snap/` (copies of the nine files + `SHA256SUMS`), `SHA256SUMS`.
