# M1 "endgame" — report

Date: 2026-11-24. Plan: `lean_scope2/SCOPE2.md` §3 row M1 (item 3.14). Statement document: `M1_STATEMENT.md` (written
before the code). Log: `M1_LOG.md`.

## Bottom line

- **Compiled, sorry-free, axiom-clean.** Four new files in `CWFlow/Curve/` of the sibling repo
  `agents/lean/CWFlow` (untracked; **not committed**, nothing else in the repo touched):
  `EndgameScale.lean` (391 lines, Mathlib only), `EndgameTurn.lean` (64, imports `Curve/Energy`),
  `Endgame.lean` (386, imports `MaxShift`), `EndgameAll.lean` (9, aggregator). **850 lines in total**, well under the
  1.5–3k estimate.
- Compiled per file with `lean` against the existing build outputs (Mathlib-level files with `tools/rawsafe.sh`, which is
  `raw.sh` with its watchdog at 2.5 GB; `Endgame`, `EndgameAll` with the authorized `lean_bridge/tools/raw.sh`). All
  return rc=0: `raw_EndgameScale.log`, `raw_EndgameTurn.log`, `raw_Endgame.log`, `raw_EndgameAll.log` (failed earlier
  attempts in `attempts/`). A full `lake build` was not run.
- **Axioms.** 8 `#guard_msgs` checks at the end of `Endgame.lean` pass, each with the output
  `[propext, Classical.choice, Quot.sound]`. They cover `endgame`, `endgame_of_immersion`, `endgame_of_frameLaw`,
  `endgame_hairclip`, `FrameLaw.scale`, `FrameLaw.centre`, `exists_abs_curv_ge_of_turning` and
  `integral_curv_sq_ge_of_turning`. A text search finds no `sorry`, `axiom`, `native_decide`, `implemented_by` or
  `maxHeartbeats`.
- **Snapshot:** `snap_1/` with `SHA256SUMS`. The hashes are
  `Endgame.lean c7705463…`, `EndgameScale.lean e2cc258e…`, `EndgameTurn.lean 770cc766…` and
  `EndgameAll.lean 71919512…`.

## Main statements (verbatim names; full text in `snap_1/Endgame.lean`)

```lean
theorem endgame (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Φ t₁ lam p k T pstar
theorem endgame_of_immersion (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax, 0 < Tmax ∧ ∃ Φ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ ∧
      ∀ t₁ lam p k, Trapped Tmax Φ t₁ lam p k → ∃ T pstar, EndgameConclusion …
theorem endgame_of_frameLaw (hΦ) (hc : TrappedCore …) (hF : FrameLaw (frameDom t₁ Tmax) lam p k.abar Cb)
    (hk : k.Cp = Cb / (1/4 - k.abar)) : ∃ T pstar, EndgameConclusion …
theorem endgame_hairclip (hΦ) (h : Trapped …) (hΘ : k.Θ = 6.782) (hℓ : k.ℓ = 20.53)
    (ha : k.abar ≤ 2.15e-7) (hl : lam t₁ ≤ 6.75e-5) :
    ∃ T pstar, EndgameConclusion … ∧ T - t₁ ≤ 2.1e-17 ∧
      ∀ t ∈ Ico t₁ T, ∃ θ, ‖lift (Φ t) θ - pstar‖ ≤ (k.ρtip + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1/4)) ≤ |curv (lift (Φ t)) θ|
```

- `IsMaximalCDF Tmax Φ` is clauses (2) and (3) of `cdf_exists_maximal` (T1).
- `frameDom t₁ Tmax = {t | t₁ ≤ t ∧ ofReal t < Tmax}`.
- `EndgameConclusion` has these fields:
  - `T_eq` (Tmax = ofReal T, finite) and `t₁_lt_T`;
  - `T_le`: T − t₁ ≤ λ(t₁)⁴/(1−4ā);
  - `scale_bounds`: λ⁴/(1+4ā) ≤ T−t ≤ λ⁴/(1−4ā);
  - `lam_tendsto` (λ → 0);
  - `not_extendable`: no flow from Φ 0 lives on [0,T′] with T′ ≥ T;
  - `pstar_axis`, `centre_bound` (‖p−p⋆‖ ≤ C_p λ), `centre_tendsto`;
  - `rate`: a point within (ρtip+C_p)λ of p⋆ where |κ| ≥ Θ/(ℓ(1+4ā)^{1/4})·(T−t)^{−1/4};
  - `tip_energy`: ∫κ²ds ≥ Θ²/(ℓλ) on such an arc;
  - `bdd_off`: κ bounded on [t₁,T) × {|z−p⋆| ≥ r₀};
  - `unbdd_near`: sup κ → ∞ in every disc about p⋆.
- The arithmetic of the paper's numbers is checked in the kernel by `norm_num`:
  - c ≥ 0.33;
  - Θ²/ℓ ≥ 2.24;
  - λ₁⁴/(1−4ā) ≤ 2.1e-17.

## Hypotheses that remain, and how each will be discharged

| field | text | discharge (later milestone) |
|---|---|---|
| `t₁_pos`, `t₁_lt` | Main Thm (i); C-1 | step 4 + C-1 ([hand]) |
| `abar_nonneg`, `abar_lt` | (S1) | `modsups_fin13v4c` ā ≤ 2.14039e-7 |
| `Θ_pos`, `ℓ_pos` | Thm 9(b) | arithmetic |
| `lam_pos`, `scale`, `centre` (or `FrameLaw`) | (S1); `continuation_v44` §5.1–5.2, gap 6 | (P2′) modulation (U-1) + verifier ā, b̄ (M3) |
| `axis` | frame convention, symmetry (S4.2) | `cdf_symmetric` + modulation (M3) |
| `energy` | proof of Prop. global existence (i), (ii) | BS members B1, D1, B2′, B3U(b), Z1, B4 + length decrease (M3+) |
| `tip` | Thm 9(b) | GS (`GS_boot_v4c.json`) + certified S1 turning ≥ 3.4321 + reparametrization of ∫κds into the lift parameter (M3 chart layer) |
| `far` | Thm 9(c),(d), inputs (S4),(S5) | B3U(b) ⇒ κ_Γ ≤ C/y; Z1; B4 (Lemma O, \|κ\| ≤ 0.3/(50λ₁)); plus "distance ≥ Rλ from p ⇒ not on the tip arc and y ≥ \|Γ\|/2.3", R ≈ 66 [hand] (M3) |

## Deviations from SCOPE2's M1 row (all recorded in M1_LOG.md)

1. **(i) and (iv) are in integrated form.** The integrated forms are
   `(1−4ā)(t−s) ≤ λ(s)⁴−λ(t)⁴ ≤ (1+4ā)(t−s)` and `‖p(t)−p(s)‖ ≤ C_p(λ(s)−λ(t))`. These hypotheses are weaker than the paper's.
   - The paper's derivative form is `FrameLaw` (physical time):
     - λ′ = −(¼−a)λ⁻³ with |a| ≤ ā;
     - ‖p′‖ ≤ C_b λ⁻³ (as SCOPE2 states).
   - It is proved to imply the integrated form, with C_p = C_b/(¼−ā).
2. **(ii) is stated as "bounded where λ ≥ δ"**, i.e. ∀δ>0 ∃K. This is the same as "G bounded on compact subsets of (0, λ₁]".
3. **(v) has an extra "+ K_far".** SCOPE2's "≤ C/r" alone is not what the texts give: Lemma O members have |κ| ≤ 0.3/(50λ₁). Here r is the distance from p(t), not the coordinate along the ray (author_items remark (ii)).
4. **New hypotheses** (both are in the texts):
   - `axis`, so that p⋆ is on the axis;
   - the tip-arc location ρtip, so that the curvature is unbounded *near p⋆*.
5. **`0 < t₁` is assumed (absolute time).** T5 (`IsCDF.curv_sq_le`) works on open intervals (0, b). The paper has t₁ ≈ 4.598.
6. **sup|κ| is stated as ∃θ**, not with `⨆`, which takes a junk value on unbounded sets.

## Honest gaps

- **The hypotheses are not proved consistent in Lean.** No Lean object is shown to satisfy `Trapped`. The exact self-similar S1 solution would do so [hand], but it is not formalized. So, like any hypothesis-structured theorem, it could be vacuous if a field were mis-stated. An independent statement review against the texts (as W7 was) is owed.
- **Text inconsistency found.** author_items Thm 9(b) states "length ≤ 20.6λ" together with "sup|κ| ≥ 0.33/λ", but 6.782/20.6 = 0.3292 < 0.33. The 0.33 needs the proof's 20.53, and that is what Lean uses. Recommend changing 20.6 to 20.53 in the text, or quoting 0.329.
- **Not in M1, by design:**
  - Thm 9(c) for m ≥ 1, and (e);
  - Main Thm (v), which needs (P3′) (M4);
  - Main Thm (iv) (the bootstrap, M3+);
  - Thm 9(c) for m=0 in the arclength-from-tip variable. Its use, (d), follows from (v) directly.
- **Build status:** compiled per file against existing oleans, with no full `lake build`.
- **Build conditions:**
  - The `Endgame` compile drives free Windows commit down to about 330 MB; the IsFlow closure needs about 6+ GB.
  - The first two attempts were killed by my own stricter watchdog. One of them overlapped Micah's concurrent `lake build CWFlow.AK.FibW CWFlow.AK.SprayCoef`, and I waited for that build to finish.
- **Not committed:** Micah commits.
- `rawsafe.sh` lives in `lean_m1/tools/`. A helper file I briefly put in the repo's `scratch_curve/` was deleted.
