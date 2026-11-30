# WP-27 report: (P3′) interior regularity in Lean

Date 26–27 Nov 2026. Source: `writeup/author_items/author_items.tex` l.37–120 (Proposition 1 = `P`, Corollary 2 =
`Pcor`; approved by Micah 24 Nov). Repo `agents/lean/CWFlow` (HEAD 40142fe), new files only, under
`CWFlow/Hairclip/P3/` (19 files, 3,324 lines), **uncommitted**. All files light (import closure ≤ 2894 MB, `heavy=[]`,
LIGHT). Compiled one file at a time via `lq.sh … 4000` (no lake build). No `sorry`, `axiom`, `native_decide`,
`implemented_by`, `maxHeartbeats`. `int_lint.py`: 0 hits / 19 files.

## Result

* `P3_holds : P3_statement` — **Proposition 1 as stated** (general `t0`): for `h ∈ C^∞([t0,T)×[a,b])` solving
  (G) with (i)–(iii), on every `[t0,T)×[c,d]`, `a < c ≤ d < b`: every `∂_s^m κ` bounded, every `∂_x^j h` (`j ≥ 1`)
  and `∂_x^j h_t` bounded, and every `∂_x^j h(t,·)` converges uniformly on `[c,d]` as `t ↑ T`.
* `P3_uniform_holds : P3_uniform_statement` — the dependence clause (l.56): the bound on `∂_s^m κ` is uniform over
  all solutions with the same data and the same `h(t0,·)` on `[a,b]` (`t0`, `T` fixed).
* `P3_corA_holds : P3_corA_statement` — Corollary 2 (A), analytic content: `|h_x| ≤ ¼`, `|h_xx| ≤ K₂`,
  `∫ h_xxx² ≤ K₃²` on `[−X,X]` give (i)–(iii) with `Σ = ¼`, `K = K₂`, `E = 2K₃² + (9/4)XK₂⁴`.
* Axioms of all three (and of `pdt_Phi`, `good_all`): `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`).
* Statements: `P3Statement.lean`, `#print` with `pp.parens` in `logs/P3Statement.log`; fidelity table `FIDELITY.md`.

## Text findings (none blocking; for the final text round)

* T-1: Step 5 (l.82): "`Q_1` is a combination of `κ²φ_3, κφ_1φ_2, φ_1³`" — the recurrence gives
  `Q_1 = −3κφ_1φ_2 − κ²φ_3` (no `φ_1³`). Harmless.
* T-2: Step 7 (l.108) uses `∂_t ∂_x^j h = ∂_x^j h_t` (for the Lipschitz claim) without saying so; true for smooth `h`
  (proved here on rectangles).
* T-3: Cor 2 (A) assumes `|h_x| < ¼`; only `≤ ¼` is used.
* T-4: Dependence clause: "depends on `T − t0`" is translation invariance; the Lean statement fixes `t0, T`.
* T-5: Step 3: `η ∈ C_c^∞(int J)` can be weakened to `η ∈ C²`, `η = 0` at the ends of `J` (what Lean uses).
* Proof details that differ from the note but not its claims: Step 1 proved for all `j` (the note's sympy covers
  `j ≤ 1`); Step 5's `φ_2²φ_1` term via `|φ_1| ≤ (1+φ_1²)/2` instead of Cauchy–Schwarz; Step 6's `σ` replaced by
  explicit continuous majorants `c(1 + a_2² + a_3²)`.

## Not covered (stated plainly)

* Corollary 2's link to the step-3 objects (member B4, the tracked graph arc, the cylinder frames, B3U) and
  part (B) (the ray window) — step-3 objects not formalised here; Cor 2 (A) is proved only as the implication
  "cylinder bounds ⟹ (i)–(iii)".
* (W5)/Main Theorem (v) themselves (the use of (P3′) in `continuation_v44.tex` l.112) are not stated in Lean.
* No review yet (reviewer ≠ writer, PLAN_CORE_v2 §4).

## Files

`CWFlow/Hairclip/P3/`: `P3Statement` (defs + statements), `Fields`, `Evolution` (Step 1), `Energy`, `EIInt`
(Step 3), `Sob` (Step 2), `Gronwall`, `StepsPt`, `StepsAlg`, `Close`, `Steps` (Steps 4–6), `Glue`, `InductionA`,
`InductionB` (`P(m)`), `Step7`, `Step7Poly`, `Step7Conv` (Step 7), `Main`, `All`.
Records: `WP27_LOG.md`, `FIDELITY.md`, `logs/` (per-file compile logs; `final_*.log` = clean sequential rebuild),
`snap/` + `snap/SHA256SUMS`, `tools/cofactor.py` (sympy cofactors used by `linear_combination`),
`tools/rebuild_all.sh`.
