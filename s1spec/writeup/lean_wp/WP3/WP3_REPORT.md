# WP-3 report: Lemma O level 3, `E3_statement` proved

24 Nov 2026, 18:43–19:21 PST. Package WP-3 of `writeup/lean_plan/PLAN.md` (the calibration point).
Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`; new files in `CWFlow/Hairclip/LemmaO/` only; nothing committed,
no existing file edited.

## Result
`E3_holds : E3_statement` (`E3.lean`). `E3_statement` (`OStatement.lean`, WP-1) is unchanged
(sha256 60dce330… = WP-1 snapshot). Axioms `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`, 23 theorems in
`WP3Check.lean`, plus `example : E3_statement := E3_holds`). No sorry/axiom/native_decide/maxHeartbeats.
All files lint light (`heavy=[]`, ≤ 2876 MB) and compile through `lq.sh … 4000` with rc=0 and no warnings
(logs `logs/compile_*.log`, each with the source sha256; snapshot `snapshot/` + `SHA256SUMS`).

| File | Lines | Content (source `lemmaO.tex` l.105–133, cylinder form of `lemmaO_v2.tex`) |
|---|---|---|
| `E3L2.lean` | 111 | `l2` tools: domination, constant bound, triangle inequality, weighted Cauchy–Schwarz, `C1On.sub/mul` |
| `E3Slice.lean` | 375 | `slice_bound`: Steps 2–3 at a fixed time (six terms, (Y), (L4), the seven pieces of `ν`), abstract in `ζ, ζ′, ζ″` and the coefficients; `e3_algebra`: Step 4 (`≤ f(s^{1/4})`) |
| `E3Ibp.lean` | 91 | `C1On` chains of `iteratedDerivWithin`, double IBP, cutoffs `C1On`, smoothness of coefficients |
| `E3.lean` | 255 | Step 1: `∂ₜ∂ₓ³ = ∂ₓ³∂ₜ` (`pdt_pdx_iterate`), `v = −∂ₓ⁴G`, `G_xx` = (Gxx), two IBPs; `κ ≥ ‖g₃‖`; conclusion via `cutoffEnergy_le` |
| `WP3Check.lean` | 62 | axiom guards |
| **total** | **894** | |

Uses WP-2's `CutoffEnergy.lean` (sha 2c7e17eb…) and `Partials.lean` (sha 05d69e7d…), both compiled by WP-2
(hashes in `snapshot/SHA256SUMS.deps`). If WP-2 changes either file, recompile `E3.lean` and `WP3Check.lean`.

## Calibration (PLAN §2)
| | Estimate | Actual |
|---|---|---|
| Lines | 900–1,800 | 894 (×0.66 of midpoint 1,350; plus WP-2's shared 326 lines, not counted) |
| Hours | 5–9 | 0.63 agent-hours wall (18:43–19:21), of which ≈ 10 min waiting on the shared compile lock; 12 compiles (4 files × 1–4 rounds) |

Well under 2× the estimate, so no rescaling upward. Rate ≈ 1,400 lines/agent-hour, consistent with M1 and the bridge
(700–1,000): the 100–200 lines/h planning rates are conservative by about ×5–10 for this kind of 1D analysis.
Caveat: WP-2 supplied the parametric-integral and mixed-partial machinery (`CutoffEnergy`, `Partials`) in parallel.

## Faithfulness notes
- Step 2's six terms and Step 3's bounds are the text's term by term; the only formal change is that `N₂, N₄` are
  split into their `h₀`- and `g`-parts (7 pieces), which gives exactly `ν₀ + C₁′K₂Ȳ + 2C₂′ω̄` with v2's `λ = √(2X)`.
- `‖g₃‖_{L²(−X,X)} ≤ κ = K₃ + min(λM, K₃)` is proved from (A) at times `t` and `0` and (I) (v3.2 `κ`).
- `|Q| ≤ qζ²` uses `0 ≤ ζ ≤ 1`; `|a| ≤ 1`; no hypothesis beyond `OHyp` and `CsBound` is used.
- Degenerate `t₁ = 0` handled separately (`E₃(0) = 0`).

## Errata found in the source
None.
