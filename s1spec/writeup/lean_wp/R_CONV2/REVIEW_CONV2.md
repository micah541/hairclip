# REVIEW_CONV2: review of CONV_FIX2 (R-1, R-2 route (a), R-4 of REVIEW_CONV)

27 Nov 2026. Independent reviewer (Fable). Read-only except this directory. **No Lean was compiled**; compile
status is taken from `CONV_FIX2/logs/`. Nothing here says step 3, (D1) or Lemma S(A) is closed.

Labels: [read] read in the cited file; [run] run by me (arb / Python, nice 19, ulimit 800 MB); [hand] derived by hand;
[est] estimate; [cert] quoted from a certified file.

Paths: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `CS3:` = `H/SAD1/ConvStatement3.lean`,
`CC3:` = `ConvCore3.lean`, `CT:` = `ChartTrue.lean`, `HT:` = `HypT.lean`, `JR:` = `JetsR.lean`, `LT:` = `LevelAtT.lean`,
`CV:` = `ConvTrue.lean`; `RP:` = `lean_wp/CONV_FIX2/replay/d1_replay_v2.py`; `F12` = `step4/p2/v38/f12_sliver_v38.py`,
`step4/p2/out_v38/f12/f12_sliver.json`; `S1C:` = `step4/p2/t9h/s1chart.py`.

---------------------------------------------------------------------------------------------------------------

## Verdict: **OK WITH FIXES** (no blocking finding in the 7 files)

The seven files do what the log says. R-1 and R-4 are fixed by a strictly stronger statement that is proved;
route (a) is implemented faithfully: `SAHypT` is `SAHyp` with the chart and the `d` tables moved to the shift
`c = −σ_tip` plus the tip enclosure, the conclusion of (D1) is unchanged, `conv_true` is `conv_core3` at the right
arguments, and the replay v2 passes all level-0/1 targets with a valid `G`. The fixes are scope and record items
for the next units (F-1, F-2 first).

| check asked | result |
|---|---|
| (1) `SAHypT` vs `SAHyp` | `check_hypT_fields.py` [run]: missing `[]`, extra `['tip']`, differ `['chart','dprof']`, order equal. `chart` also gains the F-3 integrability conjunct (it is `RampChartI` at shift `c`; stated at `HT:11`) |
| (1) `SA_level_statementT` / `SA_level_atT` | `gen_levelT.py` [run]: body = `SA_level_statement` with `SAHyp → SAHypT` only; conclusion character-identical [read `LT:27–39` vs `SA/Statement.lean:55–67`] |
| (1) `SA_theorem_abT` | conclusions = conjuncts (a), (b) of `SA_theorem_statement` character for character (`LT:196–201` vs `SA/Statement.lean:150–153`) — **under `SAHypT`**, see F-1 |
| (2) `TipEncl` | outward and equal to the step-1 record: `tipLo` is 7.19e-14 below, `tipHi` 5.69e-14 above the `TT − 8` ball of `S1C:18–19` [run, arb]; = `s1_tight/README.md:19`; `X0lo = 2.2490776505 < tipLo`; `tipHi − yShift = 1.95e-11` exactly |
| (3) `wW_mix`, 4.8e-12 | correct [read + hand]; ranges of `wW_eq` hold; `conv_true` uses `ρ = rhoT(−σ_tip)`, `ct = yShift`, `c = −σ_tip` |
| (4) replay v2 | pin assertion non-vacuous, domain right, rerun by me reproduces the logs; 22/22 targets ok, tightest room/pad 0.9935 |
| (5) hashes | tree = `snap/SHA256SUMS` = end-sha of each final log, 7/7; `replay/SHA256SUMS` 8/8 OK; G1 files, `SA/Hyp`, `SA/Statement`, `LevelAt`, `Jets` unchanged (`find -newer`: only the 7 files) |
| (5) guards / tokens | 27 `#guard_msgs`, all `[propext, Classical.choice, Quot.sound]`; my token scan: 0 (`decide` at `LT:161–164` is the kernel tactic, copied from `LevelAt.lean`) |
| (5) junk / vacuity | none found (§2) |

---------------------------------------------------------------------------------------------------------------

## 1. Findings

### Should fix before the next units

**F-1. `SA_theorem_abT` gives the conclusions (a), (b), not `SA_theorem_statement`; the rest of Theorem A is still in
the Lean reading.** `LT:186–201`, `LT:19–20` (doc); `H/SA/Statement.lean:146–159, 167–174`.
- `SA_theorem_statement K` quantifies over `SAHyp` (Lean-reading chart, no certified discharge, G1 F-4) and has
  the conjunct (c)-chart with `CoreChart` (`σ + yShift`). `SA_theorem_abT` has hypothesis `SAHypT` and the four
  sign hypotheses on `K`. So the **unmodified** `SA_theorem_statement K` is neither proved nor implied; what exists
  is its (a), (b) and (c)-core (`SA_theorem_coreT`) under the true-reading hypothesis set. The doc sentence
  "(a), (b) of `SA_theorem_statement`" is right only for the conclusions.
- Still Lean reading, no true-reading version: `CoreChart` (`SA/Hyp.lean:101–103`), `SA_rampBox_statement`
  (`Statement.lean:167–174`: `DProfFacts`, `RampChart`, `x ∈ … + yShift`). The log lists this as open; it needs
  `CoreChartC c`, a `SA_theorem_statementT`, `SA_rampBox_statementT` (same pattern, `c = −σ_tip`, verifier sups on
  `σ + c`), and a check of every consumer of `SA_theorem_statement` / `SAHyp` (WP-24, bootstrap) before any of
  them is instantiated.

**F-2. The (D1) proof files cannot yet be used under `SAHypT`.** `H/SAD1/EnergyId.lean:102–218`,
`UEq.lean:93, 100, 141`, `LevelBound.lean:80, 85, 115`.
- These take `h : SAHyp …`. Fields used [grep]: `smooth`, `alpha_smooth` (EnergyId, UEq) and **`ab`**
  (`LevelBound.lean`, twice). `SAReg` (`JR:26–30`) has `le, smooth, alpha_smooth` only. Before `SA_level_atT` can be
  proved they need the same restatement as `JetsR`, with `SAReg` extended by `ab` (or a second structure). The
  later units (conversion consumer, `slope`, `box_*`, `hjw`) will use more fields; a single projection
  `SAHypT → (SAHyp without chart, dprof)` would avoid repeating the generator per field.

**F-3. Replay v2 covers levels 0, 1 only.** `RP:` docstring; `replay/logs/margins_v2.txt`.
- Level 2 (`k = 3`: `G 3 = 1.6394134304207`, `convWg … 3`, `Dsrc2`, `Ds2`, `C0_2/C1_2` pads) is not replayed with
  `G_needed` and the factor `1 + 4.8e-12`. Expected effect ≤ ~1e-11 relative [est: 5e-12 from κ as at levels 0/1,
  G part ≤ 1.6e-8 × 7.5e-4 = 1.2e-11 from REVIEW_CONV R-1] against the 1e-9 pad, but it is not checked. Do it
  before any level-2 or `NumSliver` literal is written.

### Minor (records, wording)

**F-4. Replay records.** (a) `RP:479–481` asserts the `f12_sliver.json` hash equals the pin found in the manifest,
but not the manifest's own hash; it is `be909bbf…` [run] and is recorded in `args.inputs`; add the assert.
(b) `G_leanDomain[0] = 1.95383735203e-14 < G_needed[0] = 1.95383735236e-14` although the Lean domain is the larger
one (by 7e-26): this is arb radius rounding (30-bit radii) in the cell balls, 1.7e-10 relative; both are rigorous
upper bounds and the field is the maximum, so it is valid. The log sentence "recomputed G on it is ≤ G_needed, so
the field is G_needed" should read "the field is max(G_needed, G on the Lean domain); the second is a rigorous
bound on the Lean domain by itself". (c) `F1.G_needed` is "reported only" in the pinned stage; the replay
recomputes it at prec 200 with a copy of `sliver_G_dom` and asserts equality [read; copy = pinned function, diff
empty after renaming; v33 and v38 function text identical].

**F-5. Doc lines.** `CT:57` (docstring of `rhoT`): says "`1 + ρ` of the true-reading instance"; `rhoT` is `ρ`.
`CONV_FIX2/LOG.md` final report: "level-2 Φ objects (`db22R`, `epsR`) still in the Lean reading" — inside
`RampChartC` these two conjuncts carry no shift (`CT:109, 112`) and are already the certified ones; say which
objects outside `RampChartC` are meant. `CS3:` and `CV:` module docs are accurate.

**F-6. `TipEncl` has no `@cert` tag.** `CT:35–39`. `tipLo`, `tipHi` are step-1 literals (source `S1C:18–19`,
`s1_tight/README.md:19`); give them the plan tag format so `numerics_table.py` reads them, and merge with the
`−2.25 ≤ σ_tip ≤ −2.249` hypotheses of `EIS/EIStatement.lean:48, 59` at the WP-13 discharge (`tipEncl_bounds`,
`CT:59`, already gives that implication).

**F-7. Records.** Per-file compiles only; no aggregator imports the 7 files; no `lake build`; not committed.
27 guards for 60 theorems; the unguarded ones are either used by a guarded theorem or are leaves of `JetsR`
(e.g. `vA_hasDerivAt_tR`, `EAd_continuousOnR`); token scan is clean, so this is a completeness item only.
`ConvRampStatement3` / `conv_ramp3` (Lean reading) have no certified discharge and are marked so (`CS3:59–61`).

**F-8. Option, not a defect.** The conditioned tip enclosure of `s1_tight/ext_tip/README.md:71`
(`−σ_tip ∈ [2.249077651120778, 2.2490776511213615]`) lies entirely **below** `yShift = 2.2490776515`, so with it
`mixK(−σ_tip) = 0` and the 4.8e-12 factor disappears. It is not the enclosure the chain's `s1chart.py` uses by
default (`S1C:21–22`, env `S1TT`), so `TipEncl` as written is the right hypothesis for the pinned chain.

---------------------------------------------------------------------------------------------------------------

## 2. Checked, no finding

- **R-1, R-4** (`CS3:31–52, 62–72`; `CC3:27–153`). `ConvCoreStatement3` = `ConvCoreStatement` with `14 ≤ W.Y σ →`
  inserted in the `G` hypothesis, nothing else [read against `conv_core`'s argument order via `convCore3_imp`,
  `CS3:78–81`]. The proof uses `G` at `σ_a` with `Y = 14` (`CC3:66`) and on `(σ_a, σ_b]` with `14 < Y` (`CC3:109–110`).
  `ConvRampStatement3`: `G` on `[14 − eR, 28 + 2⁻¹⁹]`, `i ≤ k`; `sigma_ge_of_Y` (`CC3:21`). `eR` (Lean) =
  `4.388123301592984e-10` ≥ `n1 ramp.e = 4.3881233015929833e-10` [run].
- **`RampChartC`** (`CT:101–113`) vs `RampChart`/`RampChartI` (`SA/Hyp.lean:80–92`): `yShift → c` in the two transfer
  weights and the `χ` integrals, `ChartIdAt → ChartIdC c … (dProfC … c)`, plus the F-3 conjunct; `rampChartC_yShift_iff`
  is `Iff.rfl` (`CT:119`). `dProfC` (`CT:68–69`) = `dProf` with `+ c`; `cU y^p` in `σ` as before. `DProfFactsC`
  (`CT:86–92`) = `DProfFacts` with `c`. Certificates in the true reading: `n1_chart.py:47, 112, 130–131` (`X0` ball
  `2.2490776515 ∪ −STIP`, the same `x` in numerator and denominator), `b0_dprof.py:15, 32, 60` [read].
- **`SAHypT` is not weaker where it matters.** Hypothesis sets of the T and non-T statements are incomparable by
  design; the T set is the one with certificates. Added hypotheses: F-3 integrability (free at discharge, REVIEW_CONV
  F-3) and `tip` (step-1). `sigmaTip ≤ 32` is kept (now implied by `tip`; harmless).
- **`TipEncl`** (`CT:35–39`). `TT = arb(mid, rad·1.000001) ∪ a ∪ b`, `σ_tip = 8 − TT`; `Shrinker.sigma x = x + sigmaTip`
  (`H/Shrinker.lean:102`), so `x = σ + c`, `c = −σ_tip = TT − 8`. `F12` builds `G_needed` with `X0lo ≤ tipLo` and
  `ymax = 16.25 − X0lo ≥ σ` on the sliver; larger `c` only shrinks the sliver, so the field covers every `c` of the
  enclosure. `zeta` (`H/DefsCutoff.lean:185`) `= 1 − S₇((16.25 − x)/6)` on `[10.25, 16.25]`, `= 1` up to 57;
  `σ + c ≤ 30.25`.
- **`wW_mix`** (`CV:49–86`). `t + yShift ≥ 16.249` (`14 − 2⁻¹⁹ − eR + yShift = 16.2490757…`), `0 ≤ t + c ≤ 30.25`,
  `t + yShift ≤ 30.25` hold, so both weights are `(1 + x²)⁻²`. Case `c ≤ yShift`: monotone, factor 1. Case
  `c > yShift`: `dd ≤ 1.95e-11`; `quad_mix` (`CV:39–45`): at `x = 16.249`, `1.95e-11·(2x + dd) = 6.3371e-10 ≤
  2.392e-12·(1 + x²) = 6.3395e-10`, increasing in `x` [hand]; `(1 + 2.392e-12)² = 1 + 4.784e-12 + … ≤ 1 + 4.8e-12`.
  `transfer_mix` (`CV:95–110`) uses `|Y − σ| ≤ eR` for the range of `t = Y`. `rhoT c = (1 + rhoR)(1 + mixK c) − 1`,
  `rhoT_le` gives the uniform `(1 + rhoR)(1 + kapMix) − 1` = the replay's `RHO` (`RP:535–537`).
- **`conv_true`** (`CV:132–149`): arguments `(−σ_tip, yShift, rhoT(−σ_tip), b22R, b32R, b33R, dW, XRamp)`; side
  conditions `10.25 ≤ 13 + c`, `29 + c ≤ 60` from the enclosure; chart conjuncts mapped `h1, h2, h3, transfer_mix(h4,
  h2, h6), h8, h9, h10`; `d` norms from `DProfFactsC.wnorm`; tables at `wW(y + yShift)` (the chain's).
- **`JetsR`**: `gen_jetsR.py` [run]: body = generator output from `Jets.lean` (sha `a598f3e8…`), 24 lemmas;
  `Jets.lean` uses only `h.le`, `h.smooth`, `h.alpha_smooth` [grep].
- **Replay v2** [run into `R_CONV2/rerun/`, 85 MB]: log identical to `run1.log` apart from the output path; diff
  against `WP23a_U0/tools/d1_replay.py` = F5 block, `RHO`, paths, nothing else. `G` literals `1.9538373523638e-14,
  1.1862371793419e-9, 5.4012672378048e-5, 1.6394134304207` ≥ the arb values; ratios to `G_old` 1.0000062 … 1.0000016.
  Margins: `Dsrc1` 0.9935, `Ds0` 0.9949, `Ds1` 0.9962, `Dsrc0` 0.9982 of the pad left, the rest ≥ 0.9998; change vs v1
  ≤ 5.05e-12.
- **Vacuity.** `SAHypT` adds to the satisfiable `SAHyp` model only the shift (the core model `Y = id`, `χ = β = 0`,
  `z(y) = w′(y + c) + d_c(y)` works for every `c`) and `TipEncl`, which the certified `S₁` satisfies. `1 + ρ ≥ 0`,
  `G, b, tab ≥ 0` are derived (`CC3:58–71`), not assumed.
- **Junk.** `ζ⁻¹` only at `x ≥ 16.249`; `mixK` is a plain `if`; divisions by `wW > 0`, `Y > 0`; `η⁻¹`, `η > 0`.

## 3. Not done

- No Lean compiled; proofs read for `CC3:27–153` (against the statement), `CV:` whole file, `LT:` whole file; `JR:`
  by generator check only.
- Level 2 not replayed (F-3). The provenance of `s1_tight` `box_tau_tip` itself (step 1) was not re-audited.
- The dischargeability of the chart identity (C:lem:id, slope equation; RC1 plan gap) is still unreviewed.
