# WP-6 report: graph gauge (Lemmas O1, O2) and Chart/IFT1D

Nov 24, 2026. Package WP-6 of `writeup/lean_plan/PLAN.md`. Source: `writeup/author_items/author_items.tex`
l.127-141 (Def. `arc`, Lemmas O1, O2), `writeup/lemmaO/lemmaO.tex` l.15-21 (graph equation).

## Result
All four WP-6 statements are proved, light (lint `heavy=[]`, 2874-2879 MB), compiled via `lq.sh ... 4000`,
no `sorry`/`axiom`/`native_decide`/`implemented_by`/`maxHeartbeats`. `Gauge/All.lean`: `wp6_all` and 11 other
headline theorems pass `#guard_msgs in #print axioms` = `[propext, Classical.choice, Quot.sound]`.

| Lean | Text |
|---|---|
| `Gauge.graphGauge : graphGauge_statement` | Lemma O1 |
| `Gauge.arcUnique : arcUnique_statement` | Lemma O2, "unique graph arc" |
| `Gauge.arcExtend : arcExtend_statement` | Lemma O2, "maximal interval [ta,t#) or [ta,tb]" (right-openness) |
| `Gauge.arcPersist : arcPersist_statement` | Lemma O2, "if abs(h_xi) <= 1/4 ... it is all of [ta,tb]" |
| `Gauge.graphGauge_refl` | O1 in a reflected frame |
| `Gauge.graphFn_spec`, `Gauge.dx_one_graphFn` | definition of the graph function; h_x = eta_u/xi_u |
| `Chart.invCoord_local`, `Chart.invCoord_contDiffOn` | proof of O1 ("implicit function theorem ... smooth in (t, xi) up to the ends"); **for WP-15** |
| `Chart.MonoArc.{glue,unique,step,extend,persist}` | proof of O2, generic in the coordinate F |
| `Gauge.isCDF_stdCurve` | "scaling of (G)" (Prop. O3 / v3.2 §1(c)), done on the curve |

Files (all new, `CWFlow/Hairclip/`): `Chart/IFT1D.lean` 255, `Chart/ArcPersist.lean` 206, `Chart/ArcStep.lean` 257,
`Gauge/{Defs 76, GaugeStatement 63, Reparam 175, Scale 136, LocalPDE 227, Gauge 254, Persist 154, Reflect 41,
All 45}.lean`; 1,889 lines. Snapshot `snap/` + `snap/SHA256SUMS`; logs `raw/` (final logs: start = end sha256).

## Faithfulness map (Lean vs `author_items.tex` l.127-141)

**Def. `arc`.**
- "smooth flow of immersions F : [ta,tb] x S^1 -> R^2" -> `γ : ℝ × ℝ → ℂ`, `IsCDF I γ` (`Curve/Arclength.lean:428`:
  open `I`, smooth, 2π-periodic, regular, `∂ₜγ = −κ_ss N`) with `Icc ta tb ⊆ I`. Difference: Lean needs the flow on
  an open time set containing `[ta, tb]` (in step 3 the flow lives on `(0, Tmax)`, so this holds for every
  `[ta, tb] ⊂ (0, Tmax)`; the interval cannot end at `Tmax`). Lemma O2 in the text needs only a smooth flow; the
  Lean O2 is stated for `IsCDF` flows (it uses only smoothness, periodicity and regularity).
- "cylinder: Euclidean frame (ξ, η), length unit L, half-width X" -> `Cyl` (`z0`, unit `e`, `L > 0`, `X > 0`),
  `ξ(z) = Re((z − z0) ē)`, `η(z) = Im((z − z0) ē)`. `Cyl` is **oriented** (η-axis = i e). A reflected frame has the
  same ξ (so the same graph arcs and the same O2 statements) and graph function `−graphFn`; O1 for it is
  `graphGauge_refl` (`GraphCDF` is invariant under `h ↦ −h`).
- "continuous family of closed parameter intervals J(t) = [u−(t), u+(t)] ⊊ S^1" -> `um, up : ℝ → ℝ`,
  `ContinuousOn` on `[ta, tb]`, `um ≤ up` (parameters in the lift ℝ of S^1). The condition `⊊ S^1` is **not** in
  the Lean definition; nothing uses it (it follows from strict monotonicity of ξ∘γ on J(t) plus periodicity, not
  proved in Lean).
- "∂u(ξ∘F) > 0 on J(t)" -> `MonoArc.pos` (`pθ` = derivative of the θ-slice).
- "ξ∘F(t,·) maps J(t) onto [−XL, XL]" -> `ξ∘γ(t, um t) = −XL`, `ξ∘γ(t, up t) = XL`; equivalent given monotonicity:
  `Chart.MonoArc.image_eq` (proved).
- graph function `h(t, ξ) = η∘F(t, (ξ∘F(t,·)|J)^{-1}(ξ))` -> `graphFn` **in cylinder units** (`x = ξ/L`,
  `τ = (t − ta)/L⁴`, values `η/L`), the form Prop. O3 and Lemma O use. `graphFn_spec`: at `(τ, x)` in the closed
  cylinder, `graphFn = η(γ(t, u))/L` for the unique `u ∈ J(t)` with `ξ(γ(t, u)) = L x`.

**Lemma O1** -> `graphGauge`: `IsCDF I γ → Icc ta tb ⊆ I → ta < tb → GraphArc … → LemmaO.GraphCDF X ((tb−ta)/L⁴)
(graphFn …)`, i.e. `C^∞` on `[0, (tb−ta)/L⁴] × [−X, X]` (WP-1's `ContDiffOn` on the closed rectangle) and
`h_τ = −∂_x(a(h_x)h_xxx + b(h_x)h_xx²)` at every point of the closed rectangle with WP-1's one-sided
`derivWithin`/`iteratedDerivWithin`. Added hypothesis `ta < tb` (for `ta = tb` the time derivative within `{0}` is 0
and `GraphCDF` would be false). Physical units are not stated separately (equivalent by the scaling of (G)).
Proof follows the text: local implicit function theorem at every point incl. edges/corners (`invCoord_local`; no
continuity of the inverse is assumed), reparametrisation invariance of κ and ∂_s (`Reparam.lean`), graph formula
∂_sκ = G (`dS_curv_graph`, the `sanity.py` identity of lemmaO.tex l.20), and `∂_t h = V √(1+h_x²)` from
`∂_t γ = V N` by the chain rule (`LocalPDE.graph_local`).

**Lemma O2.**
- "there is a unique graph arc J(t)" -> `arcUnique` (two arcs on `[ta, tb]` with the same `J(ta)` agree).
- "on a maximal interval [ta, t#) or [ta, tb]" -> `arcExtend` (an arc on `[ta, s]`, `s < tb`, extends to some
  `s' > s`, agreeing on `[ta, s]`). With `arcUnique` this gives the maximal-interval statement; the maximal arc
  itself (on a half-open interval) is not constructed as a Lean object.
- "if |h_ξ| ≤ 1/4 on the interval of existence, it is all of [ta, tb]" -> `arcPersist`: hypothesis
  "every arc from `J(ta) = [a, b]` on any `[ta, s] ⊆ [ta, tb]` has `|∂_x graphFn| ≤ 1/4` on its cylinder" (by
  `arcUnique` this is the unique arc), stated with WP-1's `dx … 1` = the slope of hypothesis (A); the slope is
  scale invariant, so this is `|h_ξ| ≤ 1/4`. Conclusion: an arc from `[a, b]` on all of `[ta, tb]`.
- Proof differs in form: instead of "u± Lipschitz, limits at t#", a uniform step (`Chart.MonoArc.step`) of length
  depending only on a lower bound `c` of `ξ_u` on the arcs and bounds of `∂_t ξ, ∂_u²ξ, ∂_t∂_u ξ` on `[ta,tb] × ℝ`
  (finite by periodicity); `c = min(m₀/2, min_{J(ta)} ξ_u)`, `m₀ = min |γ_u|`, using `ξ_u² ≥ (16/17)|γ_u|²` from
  the slope bound (the text's `(1 + 1/16)^{-1/2}|F_u|`).

## Interfaces and unification notes
- WP-1: `GraphCDF`, `dx`, `dt`, `Gop`, `coefA`, `coefB` from `LemmaO/Defs.lean` (sha256 3904efce…, mtime 18:10) are
  used unchanged; nothing of WP-1 is redefined. `Reparam.lean` has its own `gA`, `gB`, `gOp` (same formulas;
  identified with `coefA`, `coefB`, `Gop` by unfolding in `Gauge.std_local`). If WP-1 changes `Defs.lean`, recompile
  `Gauge/{Defs, GaugeStatement, Gauge, Persist, Reflect, All}`.
- WP-15: reuse `Chart/IFT1D.lean` (`MonoArc`, `invCoord`, `exists_implicit`, `invCoord_local`,
  `invCoord_contDiffOn`); generic arc continuation in `Chart/ArcPersist.lean`, `Chart/ArcStep.lean`.
- WP-7 (H6 closure) can take `graphGauge`, `arcPersist` directly (or the statements as hypotheses).
- Namespaces `CWFlow.Hairclip.Chart`, `CWFlow.Hairclip.Gauge`; no file of another package was edited.

## Not done / open
- Independent line-by-line statement review (PLAN AT) not yet done.
- `J(t) ⊊ S^1` not formalised (unused). The nightly `lake build CWFlow.Hairclip.All` does not yet include these
  files (no `Hairclip/All.lean` was edited; `Gauge/All.lean` is the WP-6 root).

## Calibration
Scoped 700-1,500 lines, 5-10 h. Actual 1,889 lines (incl. Reflect, All), about 1 agent-hour
(18:30-19:29), 28 compiles of about 20 s each.
