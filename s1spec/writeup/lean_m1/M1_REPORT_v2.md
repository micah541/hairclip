# M1 "endgame": report v2 (fixes from the review)

Date: 2026-11-24. The review is `lean_m1_review/REVIEW_M1.md` (Fable, verdict SOUND WITH FIXES). The statements are in
`M1_STATEMENT.md`, which is regenerated verbatim from `snap_2/`; v1 is kept as `M1_STATEMENT_v1.md`. The log is
`M1_LOG.md` (round 2). Version 1 of this report is `M1_REPORT.md`; it is superseded where it disagrees with this one.

## Bottom line

- **Compiled, sorry-free, axiom-clean.** Each file was compiled separately against the existing oleans, in order
  Scale, Turn, Endgame, All. All return rc=0.
- **Axioms.** 12 `#guard_msgs` checks pass, each with `[propext, Classical.choice, Quot.sound]`. Four are new:
  `integral_le_bendingEnergy`, `curv_bdd_of_isFlow`, `scale_upper_of_small` and `TrappedCore.trapped_of_frameLaw`.
- **Text search.** No `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `unsafe`, `opaque` or
  `admit`.
- **Snapshot.** `snap_2/SHA256SUMS`, 1040 lines in total:

  | file | sha256 | lines |
  |---|---|---|
  | `Endgame.lean` | `66252dd2…` | 523 |
  | `EndgameScale.lean` | `56753a51…` | 421 |
  | `EndgameTurn.lean` | `574d3968…` | 87 |
  | `EndgameAll.lean` | `71919512…` | 9 (unchanged) |

- **Logs.** `raw_{EndgameScale,EndgameTurn,Endgame,EndgameAll}_v2.log`, plus failed attempts in `attempts_v2/`. Each log
  ends with the sha256 of the source it compiled, and these equal `snap_2`.
- **Repo.** Only the 4 files were touched, and nothing is committed. `git status` also lists modified `CWFlow/AK/*`
  files; those are Micah's concurrent work, not mine.
- **Owed (needs Micah's go):** a full `lake build CWFlow.Curve.EndgameAll` and a commit of the 4 files.

## Findings

**F-1. Fixed (option (b), the faithful form).** The frame is no longer assumed on all of `[t₁, Tmax)`.

- **New hypotheses.**
  - `Trapped Tmax Tf …` puts every field on `frameDom t₁ Tf`.
  - New fields: `Tf_le : Tf ≤ Tmax` and `frame_end : Tf = Tmax ∨ ∀ ε > 0, ∃ t ∈ frameDom t₁ Tf, lam t ≤ ε`.
  - `frame_end` is (P2′)(c) (`U1_regularity_v44.tex`; `bootstrap_v44.tex:88,106`): either τ_mod < ∞ and the frame
    reaches t₁+T_max, or τ_mod = ∞. In the second case λ_τ = −(¼−a)λ says λ is not bounded below.
  - `t₁_lt` is now `ofReal t₁ < Tf`.
- **New conclusion.** `Tf_eq : Tf = Tmax`, next to `T_eq : Tmax = ofReal T`.
- **Proof.**
  - In both cases λ becomes small. In case 1 this uses the blow-up criterion, as before; in case 2 it is the
    hypothesis.
  - The new `scale_upper_of_small` then gives λ⁴ ≤ (1+4ā)(T_f−t) with no criterion.
  - If `ofReal T_f < Tmax`, the flow exists on `[0, T']` for some T' > T_f. The new `curv_bdd_of_isFlow` bounds κ on
    `[t₁,T_f]×S¹`, using joint smoothness, compactness and periodicity.
  - The tip arc gives |κ| ≥ Θ/(ℓλ) → ∞, a contradiction. This is `continuation_v44.tex:101` and the end of the proof
    of author_items Thm 9(b).
- **Effect.** `T_eq`, `Tf_eq` and `not_extendable` are now real conclusions.
- **Remaining obligation (M3), now explicit.** Discharge `frame_end` from (P2′)(c) and the bootstrap, i.e. BS on
  `[τ₁, τ_mod)`. This is a paper result [hand], not a new assumption.
- **The old full-frame statement.** It was not kept as a separate theorem: it is the special case `Tf := Tmax` with
  `Or.inl rfl`.

**F-2. Fixed.**

- `tip` now carries `b − a ≤ 2π`. Justification [hand, M3]: the arc |x| ≤ X₀ ≤ 10.2491 lies inside the GS graph region
  |x| ≤ 60 over the S1 tip. It is a proper sub-arc, traversed once, so its parameter interval is at most one period.
- New `integral_le_bendingEnergy` (EndgameTurn): for a 2π-periodic curve and b−a ≤ 2π, ∫_a^b κ² ds ≤ bendingEnergy.
- `tip_energy` now also concludes `Θ²/(ℓλ) ≤ bendingEnergy`.
- New conclusion `energy_tendsto` (∫κ² ds → ∞ as t ↑ T): Thm 9(b), last sentence.

**F-3. Partly fixed (records).**

- Done: every v2 log carries the sha256 of the source it compiled.
- Not done (needs Micah's go): the full `lake build CWFlow.Curve.EndgameAll` and the commit. Until then the files are
  identified by `snap_2/SHA256SUMS`.

**F-4. Fixed.** `endgame_hairclip`, `hairclip_rate_const` and `hairclip_time_const` now use `ā ≤ 1e-6` (the flux
lemma's typed bound). The certified value is 2.14039e-7, and the old fin12f4 value 2.19103e-7 now also satisfies the
hypothesis. The constants survive; the inequalities were checked exactly with rationals and in the kernel by `norm_num`:

| constant | value with ā = 1e-6 | bound |
|---|---|---|
| rate | 6.782/(20.53·(1+1e-6)) = 0.330346 | ≥ 0.33 |
| time | (6.75e-5)⁴/(1−4e-6) = 2.07595e-17 | ≤ 2.1e-17 |

**F-5. Fixed.**

- `endgame_hairclip` now also assumes `hρ : k.ρtip = 13.2`.
- It concludes:
  - the rate point lies within `(13.2 + Cp)λ` of p⋆;
  - an arc of parameter length ≤ 2π within `(13.2 + Cp)λ` of p⋆ carries `2.24/λ ≤ ∫ κ² ds`;
  - `2.24/λ ≤ bendingEnergy`.
- `hairclip_energy_const` is now used (6.782²/20.53 = 2.24041).
- The docstring says that everything is conditional on `Trapped`.

**F-6. Fixed.** `M1_STATEMENT.md` is generated from `snap_2/` (verbatim declarations, proofs omitted), so it matches the
code. Among other things, it now shows `unbdd_near` with `t₀ ∈ Ico t₁ T`, the three `hairclip_*_const` theorems, and
`0 < Tmax` in `endgame_of_immersion`.

**F-7. Not fixed here (text side, outside this round's files).** Lean uses ℓ = 20.53. author_items Thm 9(b) should
replace 20.6 by 20.53 and state the arc as |x| ≤ X₀ (X₀ ≤ 10.2491), not |x| ≤ 10.25. This is listed for the next text
round.

**F-8. Fixed (wording).**

- The v1 sentence "these hypotheses are weaker than the paper's" applies to the frame law (i), (iv) only, which are in
  integrated form.
- Taken as a whole, `Trapped` is a hypothesis package: the paper's bootstrap output is still to be shown to imply it (M3).
- Since v2, `Trapped` no longer contains the identification T_f = Tmax; that is now proved. It still contains, as
  hypotheses, `frame_end`, `energy`, `tip` (including b−a ≤ 2π) and `far`, all [hand] in the texts.

## Hypotheses that remain (M3 obligations)

These are as in `M1_REPORT.md`, with these changes:

- **New `Tf_le`, `frame_end`.** Discharged by (P2′)(b),(c) plus the closure of BS on `[τ₁, τ_mod)`.
- **`tip`.** It also needs b − a ≤ 2π, i.e. the tip arc is a single sub-arc in the lift parameter (GS region).

Not changed: M1 is "if trapped then …". No Lean object is shown to satisfy `Trapped` (review §5).
