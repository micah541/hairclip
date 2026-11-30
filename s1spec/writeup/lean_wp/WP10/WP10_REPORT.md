# WP-10 (+ WP-17) report, 24 Nov 2026

Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`, new untracked files in `CWFlow/Hairclip/` only; no existing file edited;
no commit. Each file linted (`import_closure.py`: heavy=[]) and compiled alone via `lq.sh <file> 4000` (rc=0, ~15–20 s).
No sorry/axiom/native_decide/implemented_by/maxHeartbeats. `#guard_msgs in #print axioms` = [propext, Classical.choice,
Quot.sound] for every headline theorem.

## WP-10: abstract bootstrap closure (bootstrap_v44.tex:86–104)
| file | sha256 | lines | imports |
|---|---|---|---|
| `Hairclip/BootstrapStatement.lean` | 7c1d39bcaa753aa6e4127496fc56fa5c344eedfed657e868c7f6072d27b69d2c | 127 | 4 Mathlib order-topology modules (1713 MB) |
| `Hairclip/Bootstrap.lean` | ca89de4d0060dad20b6b43c21143cf3a16763b5929958653f1295233a304ada4 | 147 | BootstrapStatement |

- `bootstrap_closure_statement` (def Prop): for `BootstrapData ι` (`ι` finite) and `BootstrapHyp D`, `BS(τ')` for every
  `τ' ∈ [τ₁, τ_mod)`, `τ_mod : WithTop ℝ`.
- Members are split as in the proof: `Reg` = GS ∧ G (own closed/open lemmas GS-3/GS-4, C:lem:G); scalar gap
  members `Q i ≤ c i` (B1(c), (F2), B2′, scalar parts of B3U, B4), continuous wherever `Reg` holds (U-1), improved to a
  fixed `c' i < c i` under BS (uniform gap); `Late` = (F1), B3U(a) (closed/open need U-1 on the interval);
  `NoGap` = B1(a,b), never extended by continuity, re-derived on `[τ₁, σ]` by first touch from the other members on
  `[τ₁, σ]` only (review fix18 F-1). One hypothesis field per proof sentence, each docstring cites it.
- `bootstrap_closure` proved (sup argument on `[τ₁, b]` for each real `b < τ_mod`), plus a non-vacuity `example`.
- Not included: the "End of the interval" paragraph ((P2′)(c), C:prop:global) — belongs to WP-11/12.
- Import note: Prelude.lean (WP-0) existed but had no .olean when WP-10 started; WP-10 imports only Mathlib
  order-topology modules (closure verified ⊂ Prelude's closure), as PLAN WP-10 ("order topology only") says.

## WP-17: level-0 energy identity (ei_lemma_v4c_v44.tex:72–77; U-1(b)) — records in `../WP17/`
| file | sha256 | lines | imports |
|---|---|---|---|
| `Hairclip/EnergyV0Statement.lean` | ee64fb3a82e358a678eba8118415446e119b2b7d3c77787701f9b273f062b700 | 45 | Prelude only (2874 MB) |
| `Hairclip/EnergyV0.lean` | a0e33f678fd57e5a13a737fbd5843ce14fe7263df44e536daf0e50adcf617668 | 150 | EnergyV0Statement |

- `energyV0_identity`: `W, ζ` continuous on `[a,b]` (a ≤ b), `g, g_τ` continuous on `[τa,τb]×[a,b]`, `∂_τ g = g_τ` on
  the open time interval ⇒ `V₀² = ∫_a^b W (ζg)²` has derivative `2⟨v, v_τ⟩_W` (`v_τ = ζ g_τ`) within `[τa,τb]` at
  every point (one-sided at the ends) and `⟨v,v_τ⟩_W` is continuous there (C¹). `energyV0_identity_K5`: `[10.25, 60]`.
- Scope: only the V₀ identity (as PLAN WP-17 says, "one energy identity"). The V₂ identity with vanishing boundary
  terms (needs ζ, ζ′, ζ″, ζ‴ = 0 at the ends and the IBP of Lemma U:lem:ibp) and the level-0 IBP are NOT done.
- Hypotheses are weaker than U-1(a) supplies (U-1 gives C¹ in τ on the closed interval), so no weakening.

## Open
- Independent statement review (PLAN AT) not done. Not built with `lake build`; raw per-file compiles only.
