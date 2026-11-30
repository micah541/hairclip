# REVIEW_CONV: review of the G1 fix (conversion lemma A:lem:conv: `RampChartI`, `ConvCoreStatement`, `conv_core`, `conv_ramp2`)

27 Nov 2026. Independent reviewer (Fable). Read-only except this directory. **No Lean was compiled**; compile
status is taken from `G1_FIX/logs/`. Nothing here says step 3 or (D1) is closed.

Labels: [read] read in the cited file; [hand] derived by hand here; [est] estimate; [cert] quoted from a certified file.

Paths: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `CS2:` = `H/SAD1/ConvStatement2.lean`;
`CC:` = `H/SAD1/ConvCore.lean`; `RCI:` = `H/SA/RampChartI.lean`; `C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`;
`N1:` = `lemmaU/bulk/fix13_v37chain/n1/n1_chart.py`; `F12` = `step4/p2/v33/f12_sliver.py`,
`step4/p2/out_v38/f12/f12_sliver.json`; `B0` = `step4/p2/v33/b0_dprof.py`.

---------------------------------------------------------------------------------------------------------------

## Verdict: **OK WITH FIXES**

The four files are what the report says: G1 F-1, F-2, F-3, F-5, F-6 are fixed, F-4 is served by a correct
shift-parametric core, `conv_ramp2` is the right instance, and the core applied at the true chart shift gives
exactly the conclusion (D1) consumes. **Route (a) is sound without recertification** (R-1 below gives the one
place where the two shifts meet and its cost). Nothing blocks the files. Two findings must be handled before
the next units (U11 / `NumSliver` / the discharge of the chart), and one is a correction of a number in the
predecessor review that the new doc text repeats.

| check asked | result |
|---|---|
| G1 F-1..F-5 fixed | yes, all five (+ F-6) [read] |
| `ConvCoreStatement` = chain `convk`/`cvw`/`cvd` for general shift | yes, term by term [read]; conclusion does not contain `c`, `ct` |
| `conv_ramp2` instance | correct: `c = ct = yShift`, literals `rhoR, b22R, b32R, b33R, dW, XRamp` [read] |
| core at `c = −σ_tip`, tables as certified: gives what (D1) needs? | yes; same conclusion as `ConvRampStatement2`; cost ≤ 4.8e-12 relative in the worst case of the tip enclosure (R-1) |
| route (a) sound without recertification | **yes** [read + hand]; every input is already certified for the true reading (R-1 table) |
| `RampChartI` = `RampChart` + integrability | yes; `diff` of the bodies: one added conjunct, nothing else |
| `RampChartI` dischargeable from `n1_chart` | in the true reading yes (as a restated predicate); in the Lean (`yShift`) reading no (G1 F-4, unchanged) |
| vacuity, junk | none found (§3) |
| hashes = `snap/SHA256SUMS` | yes, 4/4, tree = snap = last compile log; `SA/Hyp`, `SA/Defs`, `ConvStatement.lean` unchanged vs RC1_FIX / WP23a_L2 snaps |
| guards | 12 `#guard_msgs` axiom guards, all `[propext, Classical.choice, Quot.sound]`; token scan clean (my own grep) |

---------------------------------------------------------------------------------------------------------------

## 1. Findings

### Should fix before U11 / `NumSliver` (not a defect of the proved theorem)

**R-1. The sliver hypothesis `G` is asked on a domain whose certified values break the 1e-9 pads.**
`CS2:109–110` (core), `CS2:133–134` (`ConvRampStatement2`); `CC:365, 405`.
- Both statements require `|D^i(1/ζ) − δ_{i0}| ≤ G i` for **all** `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`. The certified sups on
  that domain are `G_new` (`F12` json `F1.G_new` [cert]): `1.97004e-14, 1.19361e-9, 5.42362e-5, 1.64280`.
- The pinned chain, and with it the `SAlit` targets, are computed with `G_old = assembly_arb.sliver_G()` (domain
  `y ∈ [14, 16.25 − X0]`, `C/base_ibp/rigor/assembly_arb.py:60–77`, `C/rigor/assembly_rep.py:331` [read]).
  `G_new/G_old − 1 = 8.3e-3, 6.2e-3, 4.1e-3, 2.1e-3`. `G_old` is **not** a valid value for the Lean hypothesis.
- With `G_new` the (A) numbers move by up to **1.6e-8** relative (`A_interface`), 4.8e-8 (`asm_*`)
  (`F12` json `exceeded_summary`, v38 [cert]; this includes the `sI2′` change, 8e-12). The `SAlit` pad is 1e-9
  (RC1 S-3). The G0 replay passed with `G_old` (`WP23a_U0/U0_REPORT.md:106`: "F5 sliver … `assembly_arb.sliver_G`"),
  so **the G0 kill check does not cover a valid F5 field**.
- The proof uses `G` only at `σ_a` and on `(σ_a, σ_b]`, i.e. where `14 ≤ Y(σ) ≤ 28` (`CC:365, 405` [read]).
  With `|Y − σ| ≤ e` this is `σ ≥ 14 − e`, and `F12` certifies that domain too: `G_needed/G_old − 1 =
  6.2e-6, 4.7e-6, 3.1e-6, 1.6e-6` [cert, "reported only" in the stage]. Scaled effect on the (A) numbers:
  ≈ 1.2e-11 to 3.6e-11 relative [est, linear scaling by 7.5e-4], inside the pad, but 10–25 times the 1.5e-12 the
  G0 replay reported.
- **Fix:** restate the `G` hypothesis of the core as `∀ σ ∈ Icc …, 14 ≤ W.Y σ → …` (or on `Icc σlo (28 + ws19)` with
  a parameter `σlo` and the hypothesis `∀ σ, 14 ≤ W.Y σ → σlo ≤ σ`). Proof change: two lines (`CC:365` at `σ_a`
  with `Y = 14`; `CC:405` with `hY14`). Then rerun `d1_replay.py` with the `G_needed` values (and R-2's factor)
  before any `NumSliver` field is written. New file versions; the present files stay as they are.

**R-2. Route (a): sound; what it costs, and one wrong number in the record.** `CS2:29, 33–36` (doc), `CS2:108, 114`;
`G1_CONV/REVIEW_G1.md` F-4.
- **Correction.** `σ_tip` enclosure: `−σ_tip ∈ [2.249077650575472, 2.249077651519443]`
  (`step4/p2/t9h/s1chart.py:18,22` [read]); `yShift = 2.2490776515`. So `δ = yShift + σ_tip ∈ [−1.95e-11, 9.25e-10]`.
  REVIEW_G1 F-4 wrote `−2.0e-14` for the lower end; it is `−1.95e-11` (factor 1000). `CS2:29` quotes only the
  upper end and is correct.
- **What the core needs at `c = −σ_tip`, and what certifies it** [read]:

  | core hypothesis | certificate | covers `c = −σ_tip`? |
  |---|---|---|
  | chart: cover, `Y′ > 0`, identity `ChartIdC c`, `β` bounds (`CS2:111–115`) | `N1` (true reading: `x = σ − STIP`, `N1:4, 112`) | yes, this is the reading it certifies |
  | weight transfer `Y′(σ/Y)^{2m} W(Y+ct)/W(σ+c) ≤ 1+ρ` (`CS2:114`) | `N1:132`: same shift in numerator and denominator, `X0 = 2.2490776515 ∪ (−STIP)` (`N1:47`) | yes **for `ct = c`** |
  | `∫ W(σ+c) χ_k² ≤ X_k` (`CS2:116–117`) | `N1:136, 163` (`W` with the `X0` ball) | yes |
  | `d ∈ C³`, `∫ W(σ+c)(∂^m d)² ≤ W_d` (`CS2:118–119`) | `B0:49, 60` (jets at `y − STIP`, weight with the `X0` ball); slivers `N1:139–150, 174` | yes, for `d_c(σ) = α(ψ̂₃′(σ+c) − c_U σ^p) + α²ĥ₂′(σ+c)` (not `dProf`, which fixes `yShift`) |
  | sliver sups `G` for `ζ(σ + c)` (`CS2:109–110`) | `F12:43, 73–77`: domain built with `X0lo = 2.2490776505 ≤ −σ_tip`, `ymax = 16.25 − X0lo` | yes, for every `c ≥ X0lo`. **The remark "`ymax^m` short by 6e-11 rel." (`CS2:34`, REVIEW_G1 F-4 (a)) is wrong**: `σ ≤ 16.25 − c ≤ ymax` on the sliver |
  | tables `F y^{2m−1}/W(y + ct) ≤ tab m` (`CS2:108`) | chain `Wt`, `X0 = 2.2490776515` exactly (`assembly_arb.py:38, 53`) | at `ct = yShift` only |

- **The only meeting point of the two shifts** is therefore table (`yShift`) against weight transfer (`ct = c`).
  Take `ct = c`. `W(y + ·)` is decreasing, so the `yShift` tables are valid at `ct = c` **exactly** when
  `c ≤ yShift` (cost 0 on the whole 9.25e-10 side). On the other side, `c − yShift ≤ 1.95e-11`, the tables grow by
  `W(y+yShift)/W(y+c) ≤ 1 + 4x/(1+x²)·1.95e-11 ≤ 1 + 4.8e-12` (`x ≥ 16.249`, `4x/(1+x²) ≤ 0.2453`) [hand].
  `convWg`, `convDg` are homogeneous of degree 1 in `tab`, so the right side grows by the factor `≤ 1 + 4.8e-12`.
  Equivalent form: `ct = yShift`, `1 + ρ := (1 + rhoR)(1 + 4.8e-12)`.
- **Against the pads:** 4.8e-12 is 1/200 of the 1e-9 pad; with R-1's `G_needed` (≤ 3.6e-11 [est]) and the 1.5e-12
  of the G0 replay the total is ≤ 4.2e-11 [est], about 4 % of the pad. **No recertification is needed**; a Lean
  lemma `tab` at `yShift` ⇒ `tab·κ` at `c` under the tip enclosure (≈ 20 lines, `wW` explicit for `x ≤ 30.25`)
  does it. The enclosure is a step-1 hypothesis already used elsewhere (`sigma_tip ∈ [−2.25, −2.249]`, WP-21d).
- **By contrast** keeping the Lean reading and absorbing the deviation analytically (REVIEW_G1 F-4 numbers:
  `b22R` +5.5 %, `b33R` +6 %, `eR` ×3) costs about 4e-10 on `convW 3` [hand, predecessor], 40 % of the pad, and
  needs new chart literals. Route (a) is the better one.
- **Scope of route (a) (not done; new files):** a true-reading chart predicate (`RampChartI` with `c = −S.sigmaTip`
  in `ChartIdC`, in both weights and in `XRamp`), `d_c` and a `DProfFacts` at `c` (stated for all `c` in the
  enclosure; `B0` covers it), `SAHyp.chart`/`SAHyp.dprof` and `SA_level_at` re-pointed (RC1-reviewed files: new
  versions + one-line re-review), the level-2 `Φ` objects (`db22R`, `epsR`) in the same reading. `conv_ramp2`
  (Lean reading) then has no dischargeable use and should be marked so.
- **Paper side (records / erratum, tiny):** the chain itself pairs tables at `X0 = 2.2490776515` with a weight
  transfer certified at equal shifts. For `−σ_tip ∈ (yShift, yShift + 1.95e-11]` the product is short by the same
  factor `≤ 1 + 4.8e-12` (0.46 % of `ρ_meas = 1.047e-9`) [hand]. No margin is near this; one sentence in the chart
  lemma or `ρ_meas + 5e-12` at the next rerun.

### Minor

**R-3. Doc lines to correct in the next version** (no code effect): `CS2:34` (sliver row: covered, no shortfall,
see R-2); `CS2:38–40` should name the route chosen once decided; `G1_FIX/REPORT.md` "sliver sups G for the yShift
reading" (they are certified for both). `H/SAD1/ConvStatement.lean` (`ConvRampStatement`, false hypotheses, G1 F-1)
is still in the tree and imported: mark it superseded in its doc when a new version is cut (it is frozen).

**R-4. `ConvRampStatement2` asks `G` for `i ≤ 3`, the core for `i ≤ k`.** `CS2:133` vs `CS2:109`. Harmless
(stronger hypothesis), same pattern as G1 F-5.

**R-5. Records.** Per-file compiles only (`lq.sh`), `RampChartI`/`ConvStatement2` last compiled 01:29, `ConvCalc`/
`ConvCore` 01:32 after a warning fix; hashes at start and end of each final log equal the tree [read]. No
aggregator imports the four files (`All2` does not); no `lake build`; not committed. `G1_FIX/REPORT.md` was
written by the main session, not by the agent (stated there).

### Checked, no finding

- **F-1** `CS2:136` `ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1)`; `dProf` hypothesis gone; `dProf_contDiffOn`
  (`CS2:152`) and `w_contDiffOn_of_SAHyp` (`CS2:166`) proved from `psi3_contDiff`, `h2_contDiff`, `u_smooth`.
  **F-2** `vSq_integrand_intervalIntegrable` (`CS2:203`) is about exactly the integrand of `VSq`
  (`H/DefsEnergy.lean:142` [read]). **F-3** `RCI:25–36`; body lines `RCI:27–35` = `H/SA/Hyp.lean:80–88` verbatim
  (`diff`: only the trailing `∧`), plus `RCI:36`; `rampChart_of_rampChartI`. For the real chart `χ^add_k` is a
  continuous function of `σ` on the whole range (`w ∈ C⁴`, `P‴` continuous), so the conjunct is free at discharge.
  **F-5** `m ≤ k` at `CS2:132` and `CS2:108, 114, 119`. **F-6** `CS2:14–17`.
- **Core vs chain** [read `assembly_arb.py:36, 79–87`; `assembly_rep.py:95, 136–146`]: `convBase` = `base`
  (`a₀J₀`; `Bell_k Σ_{m≥1} S(k,m) a_m J_m`); `convK` = `convk` with `G` (sum over `i = 0..k`, `i = 0` included);
  `betaKg` = `BK`; `convWg` = `cvw` (`RHO·(√C_k + Σ β√C_i)²`, same table); `convDg` = `cvd`
  (`RHO·(√base_k(d) + √(a₀X_k))²`); `convW_eq`, `convD_eq` tie them to the old definitions. The conclusion
  (`CS2:121–122`) is the conclusion of `ConvRampStatement` with the literals as parameters.
- **General shift is used consistently:** `w′`, `ζ`, the chart weight and the `d`, `χ` weights all at `σ + c`;
  only the table weight at `Y + ct`; `VSq` is in `x` and shift-free; side conditions `xIR0 ≤ 13 + c`,
  `29 + c ≤ xOR1` keep `σ + c` in the open `E_I` interval (hold for `c ≈ 2.249`).
- **`conv_ramp2`** (`CC:489–503`): passes `yShift, yShift, rhoR, b22R, b32R, b33R, dW, XRamp`; chart conjuncts
  mapped in the right order (`h6` = weight transfer, `h8..h10` = `β`); `d` norms from `DProfFacts.wnorm`.
- **Vacuity:** the hypotheses of the core are jointly satisfiable with content (`Y = id`, `χ = β = 0`, `ρ = 0`,
  `z(y) := w′(y + c) + d(y)`; G1 F-2 model, now with `w ∈ C⁴` on the closed interval). `1 + ρ ≥ 0`, `G, b ≥ 0`,
  `tab ≥ 0` are derived (`CC:356–368`), not assumed.
- **Junk:** `ζ⁻¹` only where `ζ > 0` (`zeta_pos`); zpow at `y ≥ 14`; `η⁻¹` with `η > 0`; `/wW` with `wW > 0`;
  two-sided `deriv w` only at interior points; left side `0` if not integrable is consistent (`≤` a nonnegative
  right side); `VSq` and the `χ` integral are no junk zeros (F-2, F-3).
- **Axioms / tokens:** 12 guards; `grep` for `sorry|axiom|native_decide|admit|maxHeartbeats|implemented_by|unsafe`
  in the four files: none.

---------------------------------------------------------------------------------------------------------------

## 2. Not done

- No Lean compiled; proofs were not read line by line beyond `CC:332–408, 440–503` (the kernel result is taken
  from the logs).
- R-1's and R-2's effects on the `SAlit` roots are estimates; the check is a `d1_replay.py` run with `G_needed`
  and the factor `1 + 4.8e-12`.
- Which `A_interface` keys behind the 1.6e-8 are `SAlit` roots was not traced.
- The dischargeability of the chart identity itself (C:lem:id, slope equation; RC1 plan gap) is still unreviewed.
