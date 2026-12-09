# ADDENDUM_REPORT — step3nl_v4c_chart_addendum (Dec 8, 2026)

A small certified addendum stage for the chart block (A5 `ChartNum`, unit RB `RampSupNum`). The spec is
`writeup/lean_wp/TAKEOVER/R_A5/DESIGN_A5.md` §2.3, §3.4, §4.3, §5 (F-2) and §6, decision 1. It was built from the prototypes
`R_A5/tools/a5_lit.py` and `feed_arb.py`. **The stage is not pinned yet**; that is left for a later pin stage.

**Result: all 22 checks PASS** (certified). Two runs gave byte-identical output.

## Files
| File | sha256 (first 12) |
|---|---|
| `code/chart_addendum.py` | ce02efcf0ec5 |
| `code/common.py` (self-contained copy of the GATES helpers) | 397e343bd842 |
| `code/rsswatch.py` (RSS watchdog, 800 MB, no `ulimit -v`) | 8c4ed50aa116 |
| `run.sh` | c06ef1dd5b28 |
| **`out/chart_addendum.json`** | **8d25b31fd205** (full: 8d25b31fd20526a7a4edccb20d16644468d77c555477f636290412ea9e77d8d5) |
| `out/chart_addendum.timing.json` | timing only, not compared |
| `ERRATUM_F2.md` | one-paragraph erratum line for F-2 |
| `logs/run{1,2}.log`, `logs/run{1,2}.watch.json`, `logs/chart_addendum.run{1,2}.json` | runs |

**Method.**
- python-flint 0.9.0, arb at 128 bits, outward: every double read-out goes through `math.nextafter(·, +inf)`.
- Lean literals are compared with certified values exactly, as `Fraction`s.
- sympy 1.14.0 and Python 3.14.4.
- Run: `./run.sh`, which uses `PYTHONHASHSEED=0` and `nice -n 19`, one process at a time, under the watchdog.
  - Peak RSS was 91 MB polled; wall time 4 s per run.
  - `cmp` of the two output JSONs: **IDENTICAL**.
- Records: the JSON `args` block holds argv, env, versions, the manifest sha and the Lean repo `git HEAD`
  (fa9efc4c2742; the TipRay files are untracked), plus every input with its sha256.
  - The 12 certificate inputs are **required** to be pinned in `FINAL_manifest_v39.json` and are asserted equal to their pins (all
    `pinned_v39_ok`): `n1_chart.py`, `n1_chart_fin13v4c.json`, `chart4_shell.py`, `chart4_shell.json`,
    `rate_table_fin13v4c_a0.00015.json`, `f12_sliver.json` (v38), `s1chart.py`, `hstail.py`, `lintail2.py`, `c4fun.py`,
    `psi3fun.py`, `h2fun.py`.
  - The Lean files are read as text and only hashed, not pinned: `SA/Consts`, `EIS/Const`, `EIS/Defs`, `EIS/DerivedSups`,
    `DefsEnergy`, `DefsCutoff`, `HandOff`, `BSMembers`. So are `DESIGN_A5.md` and `GATES_REPORT.md`.
- Nothing outside this directory was written (checked with `find -newer`).

## Fidelity checks (text of the Lean files) — PASS
- `alpha1 = 3/20000`, `muL = 2/25`, `epsI = 3/100000`, `epsE = 1/100000`, `SA.peak = 5.3085e-8`.
- `KR16 = exp(phi 16.25)` with `phi x = (1+x²)^(2/3)/4`.
- The member boxes `w60` (1/2), `d1` (0.02) and `s1` (`yOf x·|w″| ≤ 0.6`).
- The `supsV` formulas (`sI1V`, `sI2V`, `sset0`, `sset1`, `S0sV` with `min PHI34 PHI34_c4`) are literally those evaluated in (c).
- The eight `eiC` fields are present and positive.
- `σ_tip ∈ [−2.25, −2.249]`.

## (a) Two-zone core replay of `n1_chart` (corrects F-2) — PASS [certified]
- **Evaluator identity.** The one-zone replay (the certificate's own boxes on all of [28, 60], 128 cells of width 1/4) reproduces the
  pinned `core.sup_add[0] = 3.948644210952588e-19`, `core.sup_add[1] = 2.140015886974352e-17` and `core.e = 3.3381890826597627e-20`
  **bit for bit**.
- The RampBox decimals `wR0..2` parse to the raw verifier doubles and are ≤ the certificate boxes `UPd(raw)`, compared exactly.
- **Two-zone CoreBox.** For σ ≤ 32 the box is RampBox at |α| ≤ 1.5e-4. For σ > 32 it is |w| ≤ ½, |w′| ≤ 0.02, |w″| ≤ 0.6/32 at |α| ≤ 1.5e-4.
- σ ≤ 32 implies x ≤ 34.25, which was checked from the σ_tip enclosure.

| Literal (SA/Consts.lean) | Two-zone value [cert] | Rel. room of the literal | Far zone / literal |
|---|---|---|---|
| `chiC0` = 3.948644210952588e-19 | 3.948644210952588e-19 | 4.3e-17 (sub-ulp; equals the pinned value) | 3.761e-4 |
| `chiC1` = 2.140015886974352e-17 | 2.140015886974352e-17 | 2.1e-17 | 4.583e-4 |
| `eC` = 3.338189082659763e-20 | 3.3381890826597627e-20 | 9.9e-17 | 2.624e-3 |

- The near-zone sups equal the pinned one-zone values: the sups are attained in [28, 32]. The far zone (σ ∈ [32, 60]) is 4e-4 to 3e-3
  of each literal, and its η is at most 1.79e-22 < 1.
- **Robustness variant (recorded, not a ChartNum field).** On the far zone, |α| ≤ 2.5e-4 and |w″| ≤ 0.6/31 also pass, with far/literal
  3.800e-4, 4.647e-4 and 2.940e-3. This matters because `MemB2.s1` bounds `y|w″|` with `y = x − 2.2490776515`. That can be below σ by
  ~2e-11, so `0.6/32` is not literally implied by s1 at σ just above 32. A Lean producer may use e.g. `0.6/31` instead.
- `n1`'s `core.sup_add[2,3]`, `core.E` and `core.beta*` have no Lean consumer and were not re-checked, as in DESIGN_A5.

## (b) Shell literals ≥ `chart4_shell` enclosures (|α| ≤ 2.5e-4, member boxes) — PASS [certified, exact]
- All 15 literals equal the ChartNum draft (DESIGN_A5 §2.3), parsed from the file.
- The 14 gate-A0 literals appear verbatim in GATES_REPORT §A.4. `epsSh` is only in DESIGN_A5.
- Each literal is exactly the smallest 6-significant-digit decimal ≥ the pinned upper bound.

| Lean | Literal | Pinned cert upper | Rel. room |
|---|---|---|---|
| AshK 0..4 | 1.68492e-44, 2.25973e-42, 3.02299e-40, 4.07569e-38, 5.54553e-36 | 1.68491175e-44, 2.25972145e-42, 3.02298716e-40, 4.07568627e-38, 5.54552412e-36 | 4.9e-6, 3.8e-6, 9.4e-7, 9.1e-7, 1.06e-6 |
| Bsh22, Bsh32, Bsh33 | 3.54039e-40, 9.61483e-38, 2.58601e-38 | 3.54038860e-40, 9.61482371e-38, 2.58600622e-38 | 3.9e-7, 6.5e-7, 1.46e-6 |
| Bsh42, Bsh43, Bsh44 | 2.18232e-35, 8.83222e-36, 1.77122e-36 | 2.18231871e-35, 8.83221397e-36, 1.77121754e-36 | 5.9e-7, 6.8e-7, 1.39e-6 |
| Bsh422 | 1.39685e-36 | 1.39684023e-36 | 7.0e-6 |
| eSh, epsSh, rhoSh | 1.60368e-44, 3.91979e-44, 2.22045e-16 | 1.60367434e-44, 3.91978081e-44, 2.22044605e-16 | 3.5e-6, 2.3e-6, 1.8e-6 |

- The certificate boxes are α = 2.5e-4 and |w| ≤ 0.5. ShellBox has |w′| ≤ 0.0153 ≤ cert w1 and 0.6/54.75 ≤ cert w2 (exact).
- The shell range [54.75, 57.76] contains [57, 60] − σ_tip.

## (c) Feed: far sups over all shapes at the Lean peak 5.3085e-8 vs RampBox — PASS [certified]
**Method.**
- The quarter ellipses μ(V₀² + ε_I V₂²) ≤ peak² and A² + εB² ≤ peak² are cut into 100 000 angle boxes. At the monotone corner
  (cos t₀, sin t₁) the eiC literals enter exactly, and `KR16 = exp(phi 16.25)` is computed in arb (upper bound 30208.00613945124).
- V₁ and W₁ are bounded by their interpolation bounds.
- The sliver constants are the Lean literals 2.7e-14 ≥ f12 2.6995553e-14 and 1.08e-10 ≥ f12 1.0797203e-10 (pinned f12_sliver F2,
  exact).

| RampSupNum row | Certified bound | Box | Rel. room |
|---|---|---|---|
| far (1): sI1 ≤ wR1 (\|w′\|, [16.25, 34.25]) | 1.160343030633e-3 | 1.160564936278624e-3 | **1.912e-4** |
| sI2 ≤ wR2 (\|w″\|, [16.25, 34.25]) | 1.545676158828e-2 | 1.5459208322197328e-2 | 1.583e-4 |
| far (2), sliver: (1+2.7e-14)·sI2 + 1.08e-10·sI1 ≤ wR2 (\|w″\|, x ∈ [16.249, 16.25)) | 1.545676158838e-2 | 1.5459208322197328e-2 | **1.583e-4** |
| ir: sset0(K12) ≤ wR0 | 7.685e-6 | 7.475057733935293e-4 | 0.990 |
| ir: sset1(K12) ≤ wR0 | 1.3547e-4 | 7.475057733935293e-4 | 0.819 |
| ir: sset0(KR16) ≤ wR0 | 4.240e-5 | 7.475057733935293e-4 | 0.943 |
| ir: sset1(KR16) ≤ wR0 (\|w\|, \|w′\| on [10.25, 16.25], covers the sliver for w, w′) | 7.473883352330e-4 | 7.475057733935293e-4 | **1.571e-4** |
| s0s: sset0(KR16) + √min(PHI34, PHI34_c4)·V₀ ≤ wR0 (independent maxima) | 6.315797576940e-4 | 7.475057733935293e-4 | 0.155 |

- These agree with the prototype `feed_arb.json` to the printed digits. The small differences come from exact Lean literals and
  `min PHI34`.
- A 2 000-box smoke run fails (the corner overestimate is larger than the room). So the 1.6e-4 rooms need the fine subdivision.
- The pinned verifier values at √Λ_max have no room against themselves. Context only, recorded in the JSON.

## Caveats / open
- **Not pinned.** A later pin stage should add `out/chart_addendum.json` plus the code. It should also add the Lean-side hashes at
  repo HEAD fa9efc4, but SA/Consts.lean etc. may change in later literal edits.
- (c) certifies the numeric premise `RampSupNum` only. The analytic steps of `rampBox_of_Lam` are Lean work (unit RB):
  - the Sobolev bound from 10.25 at the sliver;
  - `Λ ≤ peak²` under BS;
  - `hζ`.
- The eiC literals themselves are covered by the numerics_table checks, not re-certified here.
- Erratum text for F-2: `ERRATUM_F2.md`. It goes with the text round (`chart_lemma_body_v44.tex:45`).
