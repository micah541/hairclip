# WP-2 report: Lemma O level 1 (`E1_statement`)

24 Nov 2026. Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`, new files only in `CWFlow/Hairclip/LemmaO/`. Nothing
committed, no existing file edited (Defs/OStatement hashes equal the WP-1 snapshot). `E1_statement` unchanged.

## Result
`theorem E1_holds : E1_statement` (E1.lean) compiles; `#guard_msgs` confirms axioms `[propext, Classical.choice,
Quot.sound]`. All files lint light (`heavy=[]`, ≤ 2880 MB), compile via `lq.sh … 4000` rc=0 (logs/compile_*.log,
each with source sha256). No sorry/axiom/native_decide/implemented_by/maxHeartbeats. 1189 lines total (estimate 600–1200).

| File | Lines | Content |
|---|---|---|
| `CutoffEnergy.lean` | 183 | **reusable** (for WP-3): `cutoffEnergy_continuousOn`, `cutoffEnergy_hasDerivAt`, `cutoffEnergy_le` |
| `Partials.lean` | 146 | **reusable**: `rect`, `pdx`, `pdt` (fderivWithin partials on `[0,t₁]×[a,b]`); smoothness; `iteratedDerivWithin_eq_pdx_iterate` (= `dx`); `derivWithin_eq_pdt` (= `dt`); `pdt_pdx` (mixed partials commute); `pdx_congr`, `pdx_neg` |
| `Annulus.lean` | 128 | `∫|k| ≤ K·2(X−r)`, `∫|kf| ≤ K√(2(X−r))‖f‖` for `k` vanishing on `|x|≤r` (replaces `|{ζ′≠0}| ≤ m`); `∫|cv| ≤ √(2X)‖v‖` |
| `E1Core.lean` | 477 | 1D estimate at fixed time, abstract cutoff: `E1_identity` (two IBPs), `E1C.rest_pt` (pointwise remainder), `E1_restInt`, `E1_core` (`≤ β₁²/(2a_min)+2γ₁`) |
| `E1.lean` | 255 | `Gfun`, `pdt_pdx_eq` (`∂ₜ∂ₓh = −∂ₓ²G` from `GraphCDF.eqn`), `E1_deriv_le`, `E1_holds` |

## CutoffEnergy statement (frozen)
For `a ≤ b`, `φ` ContinuousOn `[a,b]`, `u v` ContinuousOn `Icc 0 t₁ ×ˢ Icc a b`,
`hd : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc a b, HasDerivAt (fun r => u (r, x)) (v (s, x)) s`:
`cutoffEnergy_le … (hL : ∀ t ∈ Ioo 0 t₁, ∫ x in a..b, φ x * (2 * u (t, x) * v (t, x)) ≤ L) :
 ∀ t ∈ Icc 0 t₁, ∫ x in a..b, φ x * u (t, x) ^ 2 ≤ (∫ x in a..b, φ x * u (0, x) ^ 2) + L * t`.
For WP-3: `u = pdx^[3] h − pdx^[3] h(0,·)`, `v = pdt (pdx^[3] h)`, `hd` from `hasDerivAt_pdt`; `pdt_pdx` +
`pdt_pdx_eq` pattern give `∂ₜ g₃ = −∂ₓ⁴G`. `c1On_slice` (E1.lean) turns slices into OneD's `C1On`.

## Faithfulness (source `lemmaO.tex` l.82–104, v2 l.26–28)
- Proof follows the text: `½E₁′ = ∫(ζ²g₁)_x G_x`, `G_x = a g₄ + r₁`, IBP of the `a g₄` terms, bounds T1–T4.
  The Lean constants come out exactly as `Params.beta1/gamma1/Lam1` (checked by `exact`, defeq).
- `κ` bound: `‖g₃‖ ≤ ‖h_xxx(t)‖ + ‖h₀‴‖ ≤ K₃ + min(λM, K₃)` (triangle pointwise, Cauchy–Schwarz separately;
  `‖h₀‴‖ ≤ K₃` from (A) at t=0, `≤ λM` from (I)). Matches the v3.2 κ in Defs.
- `t₁ ≤ 0` case is trivial (t = 0). No errata found in l.82–104.

## Notes
- First monolithic `E1_core` hit the 200k heartbeat limit; split into 4 lemmas (no heartbeat option used).
- One harmless linter warning (unused simp arg) in E1Core.lean.
- Snapshot: `snapshot/` with `SHA256SUMS`. Log: `WP2_LOG.md`.
