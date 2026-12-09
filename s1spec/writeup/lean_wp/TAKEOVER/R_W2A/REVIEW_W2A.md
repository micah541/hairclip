# REVIEW_W2A — independent review of the A5/A6 chart units (U1–U5, RB)

2026-12-09 (Fable). Read-only: no Lean compiled, no repo file edited. Repo `/mnt/c/Users/micahw/hairclip`, HEAD 2e66bc2,
ten untracked files `lean/CWFlow/Hairclip/TipRay/{Split,SDerJets,RampBoxDefs,RampSupNum,RampBoxFeed,ChartNum,ChartIdBase,ChartId,ChartId2,Canon}.lean`.
All ten sha256 equal the table in `W2A/W2A_REPORT.md` (checked). Paths below are relative to `lean/CWFlow/Hairclip/` unless rooted.

Tags: **[read]** read the Lean/Python text; **[exact]** my own exact `Fraction` check; **[log]** taken from the implementer's
compile log (rc=0, not recompiled by me); **[est]** estimate.

Own checks (python, nice 19, peak RSS 16 MB): `R_W2A/tools/rw_rb_exact.py` → `out/rw_rb_exact.txt`,
`R_W2A/tools/rw_literals.py` → `out/rw_literals.txt`; rerun of `W2A/tools/rb_{witness,check,slack}.py` (all pass).

## 0. Verdict

**No blocking finding. Nothing false found. The chart block is usable as built.** Three files carry fixes (records and
two small additions); the rest are OK.

| File | Verdict | Main point |
|---|---|---|
| `TipRay/Split.lean` (U1) | **OK** | statements = DESIGN_A5 §2.1 [read]; identities not re-derived by me (compile log only) |
| `TipRay/SDerJets.lean` (U3) | **OK** | statements = §3.1 [read] |
| `TipRay/RampBoxDefs.lean` | **OK** | three raw doubles, equal to the pinned rate-table values [exact via `n1.verifier`] |
| `TipRay/RampSupNum.lean` (RB) | **OK** | all four rows hold exactly as typed [exact] |
| `TipRay/RampBoxFeed.lean` (RB) | **OK** | faithful; hypotheses dischargeable under BS (§3) |
| `TipRay/ChartNum.lean` (U2) | **OK WITH FIXES** | pure fixed-number premise; all literals outward [exact]; fixes N-1..N-4 are records |
| `TipRay/ChartIdBase.lean` (U4) | **OK** | |
| `TipRay/ChartId.lean` (U4) | **OK** | `chart_master` = §3.2 verbatim [read] |
| `TipRay/ChartId2.lean` (U4) | **OK** | |
| `TipRay/Canon.lean` (U5) | **OK WITH FIXES** | conclusions match the consumers exactly; C-1, C-2 are additions wanted by F3/F4 |

Limits of this review: the Lean proofs were not recompiled (instruction); "compiles" rests on `W2A/out/compile_seq_*.log`
(rc=0 for all ten; the logs do not record source hashes, see N-4). The sympy identities behind U1 were not rerun.

## 1. `ChartNum` (task 1)

**1.1 No trajectory fact.** [read] `ChartNum S D` (`ChartNum.lean:109`) quantifies only over reals `σ, α, w₀, w₁, w₂`
(and a fixed majorant `M : ℝ → ℝ` in `ramp_chi`). `chartVal` (`:39–47`) reads `S` and `D` only. `RampBox`, `CoreBox`,
`ShellBox` are boxes on those reals. No `BSData`, no curve, no time. The `IntervalIntegrable` conjunct of `ramp_chi`
(`:112`) is a qualitative fact about `M` (the certificate's cell step function), not about a trajectory.

**1.2 True reading.** [read] `cs = −S.sigmaTip` in every field; both weights of the weight transfer and the `χ`
integral use `wW(· + −σ_tip)`, as `TR.RampChartC` does (`SAD1/ChartTrue.lean:100–112`). `n1_chart.py:46,111,131–135`:
slow-data jets at `S − STIP`, weights with the hull `X0 = 2.2490776515 ∪ (−STIP)`, which contains `−σ_tip`.
`chart4_shell.py:157`: `X = S − STIP`.

**1.3 Literals, exact comparison** (`out/rw_literals.txt`, all True):
- 15 shell literals ≥ the pinned `fix13_v37chain/flux/out/chart4_shell.json` uppers (`Abar[0..4]`, `Bbar{22,32,33,42,43,44}`,
  `B422`, `e`, `eps_c`, `rho_meas`).
- 18 ramp/core literals of `SA/Consts.lean:188–256` ≥ the pinned `fix13_v37chain/n1/out/n1_chart_fin13v4c.json` values
  (rooms 2e-18 … 5e-16 relative, i.e. one ulp).
- `wR0, wR1, wR2` are the raw doubles; the certificate boxes are `UPd(raw)` (`n1.verifier`: 0.0007475057733935294,
  0.0011605649362786243, 0.01545920832219733), so the Lean box is inside the certificate box and the Lean premise is
  the weaker one. `max(far_w, S_ramp) = S_ramp` confirmed from the same record.
- Shell boxes: certificate `w1 = 0.015300000000000003`, `w2 = 0.010958904109589045` ≥ Lean `0.0153`, `0.6/54.75`.

**1.4 Far `CoreBox` `0.6/31`** (`ChartNum.lean:74–75`). [read + JSON] Covered by the addendum's variant
`variant_alpha2.5e-4_w2_0.6over31` (`chart_addendum.json` `a_core_two_zone.results`): far/literal = 3.80e-4, 4.65e-4,
2.94e-3 for `chiC0, chiC1, eC`; near zone = pinned one-zone values bit for bit; `holds: true` against the exact Lean
literals. The variant is certified at `|α| ≤ 2.5e-4`, which contains the field's `|α| ≤ α₁`. The deviation from the
design (`0.6/32`) is correct and necessary: for `σ` just above 32, `yOf x = x − 2.2490776515` can be below 32.

**1.5 Field-by-field reading against the certificate code** [read]:
- `ramp_chi`: `n1_chart.py:125` `add_k = A + B2·|P″| + B3·|P‴| + (B2/s0² + 2B3/s0³)·s1·W2SUP + pᵏ·dU`. This dominates
  `|chiAddV|` (`ChartNum.lean:61–64`): `1/σ ≤ s1/s0²`, `2/σ² ≤ 2 s1/s0³` on the cell. `X_W` (`:163`) is the integral of
  `W_cell·add²`, so `M` = cell step function works. `W_cell = (1+(S+X0)²)⁻²` needs `wW x = (1+x²)⁻²`, true for
  `x ≤ 30.25`; the ramp reaches `x ≤ 30.24908`.
- `ramp_jet`: `β` formulas `:126`; weight transfer `m = 0..3` with exponent `2m` (`:131`) = Lean `m ≤ 3`, `2 * m`.
- `shell`: `chart4_shell.py:175–181`: `Abar = A + pᵏ dU`; `meas` = `Y′(σ/Y)^m`, `meas2` = `(Y/σ)^m / Y′`, `m = 0..8`,
  both directions = the last two conjuncts (`ChartNum.lean:150–154`).
- Cell covers: ramp `[14 − 2⁻¹⁹, 28 + 2⁻¹⁹]` (`:157`), core `[28, 60]` in steps ¼ (32 is a cell edge), shell
  `[54.75, 57.76]`.

**Findings on `ChartNum.lean`**
- **N-1 (records; owed before `ChartNum` is called certified).** The identification "certificate `χ_k` = Lean
  `Topᵏ Fx − Dᵏb`" is a full symbolic identity only for `k ≤ 2` (`GATES_REPORT.md:53–57`). For `k = 3` (fields
  `chiR3`, `XR3`, `b32R`, `b33R`) and `k = 4` (shell `AshK 4`, `Bsh4•`, `Bsh422`), and for `dbeta22V` (`a5_sym.py` S5),
  it is an exact evaluation at 6 random rational points. That is strong evidence, but by the project rule it is a
  sampling claim. Owed: a full `expand`/`cancel` identity for `k = 3, 4` and `Dβ₂₂` (may need > 800 MB; ask first), or
  label these rows "[sym at 6 points]" in the ledger.
- **N-2 (records).** `chart_addendum.json` (8d25b31f…) is not pinned; the `@cert` tags of the shell literals
  (`ChartNum.lean:81–104`) point to it. Pin it with the next manifest stage. The addendum recorded the Lean repo at
  fa9efc4; the Lean inputs it hashes (`SA/Consts.lean` etc.) should be re-hashed at the commit that adds TipRay.
- **N-3 (cosmetic).** `ChartNum.lean:155` leaves a bare `#print ChartNum` (prints on every build). Other statement
  files do the same; keep or remove consistently.
- **N-4 (records).** `W2A/out/compile_seq_*.log` have rc=0 but no source sha256. Record hashes with the logs at the
  aggregator build.
- Note, not a finding: the shell `rhoSh = 2.22045e-16` is the certificate's value (one double ulp above 1), far above
  the true ~1e-43. Valid upper bound; the flux arithmetic already uses it.

## 2. `Canon.lean` against the consumers (task 2)

**2.1 `rampChartC_of_box` (`Canon.lean:152`)** concludes `SA.D1.TR.RampChartC (-S.sigmaTip) D B τ`, which is exactly the
type of `SAHypT.chart` at `τ` (`SAD1/HypT.lean:57`) and the premise of `Conv.conv_true…` (`SAD1/ConvTrue.lean:127,179`)
and of `SA_rampBoxT_holds` (`Sonnet/RampBoxProof.lean:150`). All eleven pointwise conjuncts, the cover, the `χ`
integrals and the integrability are produced [read]. Premises: `Num.TipS`, `ArmRampS`, `TipEncl`, `ChartNum`, `IsCDF`,
`MemReg` at `τ`, `700 ≤ Ymax`, `|α| ≤ α₁`, a smooth representative `ub`, and the ramp box at `wj`. All are available
on the window (§3, §4).

**2.2 `coreChartT_of_box` (`:233`)** concludes `SA.D1.CoreChartT S D B τ` (= `CoreChartC (−σ_tip)`,
`SAD1/TheoremT.lean:54–63`), the premise of `SA_coreChartT_statement` and `memB2_s1_of_thmT`.

**`chartWcut` junk beyond `x = 60` is harmless** [read]:
- `CoreChartC` asks, for every `σ ∈ [28, 60]`, the bounds `|Y − σ| ≤ eC`, `|χ₀| ≤ chiC0`, `|χ₁| ≤ chiC1`, and the
  identity only where `σ + c < XS`. For `σ + c ≥ 60` the witness is the `w = 0` jet, and the three bounds come from
  `ChartNum.core` at `(0, 0, 0)` (`Canon.lean:268–275`), a fixed-number fact. No curve fact is claimed there.
- `CoreChartC` has no cover, derivative or continuity conjunct, so the jump of `chartWcut.Y` at `σ = 60 − c` is not
  seen by any consumer.
- The only consumer of the identity, `SA_coreChartT_statement` (`TheoremT.lean:106–110`, open), ranges over
  `x ∈ [34.25, 60]`, i.e. `σ ≤ 57.751`, inside the uncut zone except the single point `x = 60`.
- **Note for whoever proves `SA_coreChartT_statement`:** at `x = 60` the identity is not available (`σ + c < XS` fails;
  `chart_master` needs the open interval). The bound at `x = 60` must come by continuity of `wD2 (B.w D τ)` on the
  closed interval (from `SAHypT.u_smooth`). This is a property of the reviewed `CoreChartC`, not of W2A.

**2.3 `shellChart_of_box` (`:290`) + `ShellBounds` (`:281`)** against F:lem:data / F:lem:chart4
(`flux2_lemma_v44.tex:71–96`) and `FluxMData` (`Flux3/Window.lean:75–78`):
- Identity for every `k ≤ 4` at `σ = x + σ_tip`, `x ∈ [57, 60)`: left side `sDer k (B.vA τ)` at `log Y(σ)`, right side
  `sDer k (w′(·+c) + d_c)` plus the `A`, `B_{k2}, B_{k3}, B_{k4}`, `EQ` terms in `u‴, u⁗, u⁽⁵⁾`. Complete for the flux
  use: `Bk2 = 0` (`k ≤ 1`), `Bk3 = 0` (`k ≤ 2`), `Bk4 = EQ = 0` (`k ≤ 3`) are compiled (`ChartId2.lean:24–28`,
  `Split.lean:376–380`), and `ShellBounds` has a literal for every remaining coefficient (`Bsh22, Bsh32, Bsh33, Bsh42,
  Bsh43, Bsh44, Bsh422`, `AshK 0..4`).
- Change of variable `y = Y(σ)`: `ShellBounds` has `|Y − σ| ≤ eSh`, `|Y/(σY′) − 1| ≤ epsSh` and both directions of the
  measure factor for `m ≤ 8`.
- `x = 60` is excluded (`Ico`); `FluxMData` is `L²` only, so a null set. `s2OR` (a sup) is handled elsewhere (Agmon).
- The `w`-side right term is smooth although `SlowData` is `C⁴`: `ψ̂₃′, ĥ₂′` cancel between `w′` and `d_c` [read].

**Findings on `Canon.lean`**
- **C-1 (addition, wanted by F3/F4; 10–20 lines).** `shellChart_of_box` does not export `HasDerivAt Y (dY σ) σ` and
  `0 < dY σ` at the shell points. F4 needs both for `y = Y(σ)`. They follow under the same premises from
  `chartIdC_of_charts` (`ChartId2.lean:62`, first two conjuncts) or `chartW_hasDerivAt` + `yp_pos`. Add them to the
  conclusion of the `bsCanon` wrapper (§4.3) rather than editing `shellChart_of_box`.
- **C-2 (addition, wanted by F4; est. 80–150 lines).** The window bounds use Minkowski in `L²(S × I)`. That needs
  measurability in `τ` of the shell quantities along the path (`cv … (uC(τ,·)) σ`, `α = α(τ)`). `Canon.lean:59–103`
  proves continuity in `σ` at fixed `τ` only. A joint-continuity lemma in `(τ, σ)` for `cv`/`Ek ∘ setB` with
  `ub = uC(τ,·)`, `uC` jointly smooth (`U1ConclX.u_smooth`, `W_full`), is owed. Same proof shape as
  `continuous_cv_atom`.
- **C-3 (statement hygiene, optional).** `hTE : TipEncl S` implies `SigmaTipBox S` (`tipEncl_bounds`); the glue should
  not carry both.

## 3. RB: `rampBox_of_Lam` (task 3)

Statement (`RampBoxFeed.lean:226–228`):
`NumEIW S eiC → U1.SigmaTipBox S → EIReg D Bk w → Lam S w ≤ SA.peak ^ 2 → ∀ x ∈ Icc 16.249 34.25, RampBox (w x) (deriv w x) (iteratedDeriv 2 w x)`.

**Faithful** [read]: it is the verifier's ramp box (`max(far_w, S_ramp)`, `max(sI1, S_ramp)`, `sI2` as raw doubles) on
the whole range including the sliver, with `sI2` (never `sI2′`, DESIGN_A5 F-3). It is a proof: no `RampSupNum`
premise, no `hζ` premise. It has fewer premises than the design, so it is stronger.

**Route** [read]:
- `Λ = E + μE_I` gives both ellipses (`rb_ellipses`, `:44`).
- `|w|`: IR `ρ`-sup `≤ 1e-4` on `[16.249, 16.25]`; `S0sV ≤ 1e-4 + 3139.22·1.8769e-7 = 6.892e-4 ≤ wR0` on `[16.25, 34.25]`.
- `|w′|`: `≤ 1e-3 ≤ wR1` on the sliver; `sI1V ≤ 1.16045e-3 ≤ wR1` beyond.
- `|w″|`: `v′ = ζ′w′ + ζw″`, `|v′| ≤ 1.5458e-2` at every `x` of the range (`W_sob_at`, `:66`, needs only `1 ≤ K_W W(x)`,
  proved on `[10.25, 34.25]` in `one_le_KW_wW`, `:87`), `ζ ≥ 1 − 1e-12`, `|ζ′| ≤ 1e-9` (`zeta_ramp_bounds`, `:105`),
  then `(1.5458e-2 + 1e-9·wR1) ≤ wR2(1 − 1e-12)` (`:274`).

**Exact witnesses** (`out/rw_rb_exact.txt`; values as typed in `RampSupNum.lean:91–141`) [exact]:

| Row | `t` | `λ` | side conditions | room of `λR² ≤ T²` |
|---|---|---|---|---|
| `sI1_num` (`T = 1.16045e-3`) | 0.0993 | 38223000 | all hold | 1.714e-4 |
| `sI2_num` (`T = 1.5458e-2`) | 17.53 | 6782400000 | all hold | 1.601e-4 |
| `sset0_num` (`K = 30300`, `T = 1e-4`) | 0.0743 | 700000 | all hold | 0.80 |
| `sset1_num` (`K = 30300`, `T = 1e-3`) | 23.1 | 200000000 | all hold | 0.44 |

Also exact: `μ·(1.8769e-7)² ≥ peak²`; `3139.22² ≥ 9854657.569177369`; `(1/6000)⁴·36 ≤ 1e-12`;
`(1/6000)³·140/6 ≤ 1e-9`; `(16.249 − 10.25)/6 ≥ 1 − 1/6000`; the four closing comparisons with `wR0, wR1, wR2`.
The reruns of `W2A/tools/rb_witness.py`, `rb_check.py`, `rb_slack.py` print the recorded values and `ALL OK`
(peak RSS 16 MB).
- Records note: `rb_slack.py` searches its own optimum (`λ = 640570`, `199023276` at `t = 23.1039`) and does not test
  the pair typed in Lean for `sset0/sset1` (`700000`; `23.1`, `200000000`). My script tests the typed values. The
  certified cross-check of the same rows is addendum (c).
- Remark: at `K ≤ 30300` the IR bound for `|w′|` is `7.49e-4`, above `wR0 = 7.4751e-4`. That is fine: Lean sends the
  sliver `|w′|` to `wR1`, not `wR0`. The design's `RampSupNum.ir` row "`sset1 ≤ wR0`" was not needed.

**Dischargeable under BS** [read]:
- `Lam S w ≤ peak²`: `SAHypT.lam_peak` is `LamOf S D (B.alpha τ) (B.uAt τ) ≤ peak²` (`HypT.lean:54`), and
  `Traj.lamOf_eq_Lam_wSl` (`Traj/RepSlice.lean:155`) rewrites it to `Lam S (wSl D α uC τ)`. Its source is B1(b) with
  `Λ̄ ≤ peak²`. No circularity: the chart is built after `lam_peak`.
- `EIReg`: `U1P.eiReg_of_U1ConclX` (`U1P/U1Main.lean:117`) for `w = wSl D α uC τ`, `Bk = BU1 S`.
- `SigmaTipBox S`: standing; also implied by `TipEncl`.
- `NumEIW S eiC`: standing fixed-number premise, already used by `tipBox_of_Lam`.
- No `α` hypothesis, so it serves the ramp, the near core zone and the F-1 corollary at every time of the window.

## 4. Remaining glue: exact statements (task 4)

None of this exists yet. All of it is short; the hard parts (`pathChart_bsCanon`, `wSl_eqOn`, `Lam_congr_XS`,
`derivWithin_eq_deriv_ub`, `ModM.deriv_congr_XS`) are compiled. Proposed file `TipRay/CanonBS.lean`
(imports `TipRay.Canon`, `TipRay.RampBoxFeed`, `Traj.RepSlice`). Est. 250–400 lines in total. Statements are designs,
not compiled.

### 4.1 Box links (`w` in `x` → `wj` at `σ`)

```lean
/-- G1: `wj i σ` is `iteratedDeriv i (wOf D α ub) (σ + cs)` by definition. Range: `σ − σ_tip ∈ [16.249, 34.25]`. -/
theorem rampBox_wj {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {α : ℝ} {ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (hr : EIReg D Bk (wOf D α ub))
    (hL : Lam S (wOf D α ub) ≤ SA.peak ^ 2) {σ : ℝ} (hσ : σ + -S.sigmaTip ∈ Icc (16.249 : ℝ) 34.25) :
    RampBox (wj D (-S.sigmaTip) α ub 0 σ) (wj D (-S.sigmaTip) α ub 1 σ) (wj D (-S.sigmaTip) α ub 2 σ)
```
Use: ramp range `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]` gives `x ∈ [16.24907, 30.24908]` under `TipEncl`; near core zone
`σ ∈ [28, 32]` gives `x ≤ 34.25`.

```lean
/-- G2: the two-zone core box. Members read `u` (`wD1`, `wD2` are derivatives within `[−60, 60]`); at interior
points they equal the derivatives of the representative. -/
theorem coreBox_wj {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {α : ℝ} {u ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hr : EIReg D Bk (wOf D α ub)) (hL : Lam S (wOf D α ub) ≤ SA.peak ^ 2)
    (hw60 : ∀ x ∈ Icc (34.25 : ℝ) 60, |wOf D α u x| ≤ 1 / 2)
    (hd1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 (wOf D α u) x| ≤ 0.02)
    (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (wOf D α u) x| ≤ 0.6) :
    ∀ σ ∈ Icc (28 : ℝ) 60, σ + -S.sigmaTip < XS →
      CoreBox σ (wj D (-S.sigmaTip) α ub 0 σ) (wj D (-S.sigmaTip) α ub 1 σ) (wj D (-S.sigmaTip) α ub 2 σ)
```
Proof plan, with the one trap: for `σ > 32` the point `x = σ − σ_tip` can lie in `(34.249, 34.25)`, where the
members `w60`, `s1` are not stated. Split on `x ≤ 34.25`: there use G1 and `wR0 ≤ ½`, `wR1 ≤ 0.02`, `wR2 ≤ 0.6/31`
(0.015459 ≤ 0.019355). For `x > 34.25`: members, with `yOf x ≥ 34.25 − 2.2490776515 > 31`.

```lean
/-- G3: the shell box from the flux one-time boxes (`FluxPtHyp0.box`, `.be`; `s1F = 0.6/54.75`). -/
theorem shellBox_of_be {D : SlowData} {α : ℝ} {ub : ℝ → ℝ}
    (hw : ∀ x ∈ Icc (57 : ℝ) 60, |wOf D α ub x| ≤ 1 / 2)
    (hbe : ∀ x ∈ Icc xOR0 xOR1, |deriv (wOf D α ub) x| ≤ 0.0153 ∧ |iteratedDeriv 2 (wOf D α ub) x| ≤ Flux3.s1F) :
    ∀ x ∈ Ico (57 : ℝ) 60, ShellBox (wOf D α ub x) (deriv (wOf D α ub) x) (iteratedDeriv 2 (wOf D α ub) x)
```
Dependency to keep in view: `|w′| ≤ 0.0153` on `[57, 60]` is `Be0`, which comes from `Traj/BeBoxInduction.lean`
(`be0_window_bsOfMod`), not from the members. The shell chart must be called after it. The core chart uses `d1`
(0.02), so it has no such dependency.

### 4.2 F-1 corollary

```lean
theorem wR_le_SA : wR1 ≤ SA.sI1 ∧ wR2 ≤ SA.M1ver / 28          -- norm_num; 0.0011605649 ≤ 0.001161, 0.0154592 ≤ 0.0154607

/-- The premise of `SA_rampBoxT_statement` (`TheoremT.lean:77–78`), for the data `B.w D τ`. -/
theorem rampSups_of_Lam {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {B : BSData} {τ : ℝ} {ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hr : EIReg D Bk (wOf D (B.alpha τ) ub)) (hL : Lam S (wOf D (B.alpha τ) ub) ≤ SA.peak ^ 2) :
    ∀ x ∈ Icc (14 - SA.ws19 + -S.sigmaTip) (28 + SA.ws19 + -S.sigmaTip),
      |deriv (B.w D τ) x| ≤ SA.sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ SA.M1ver / 28
```
With `Sonnet/RampBoxProof.lean:150` (`SA_rampBoxT_holds`) and `rampChartC_bsCanon` this closes the ramp box of
`improve`. Both rooms are small but exact: `wR1/sI1 = 0.99963`, `28·wR2/M1ver = 0.99990`.

### 4.3 `bsCanon` wrappers

Context = that of `Traj.pathChart_bsCanon` (`Traj/RepSlice.lean:108`): `hγ hsym htip hτm hsol hlt hσ hGS`, giving
`W, uC` with `U1ConclX`, `B.u = uC` on the rectangle, `B.alpha τ = (P τ).2.2.2`. Write `B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend`,
`ubτ := fun x => uC (τ, x)` (`ContDiff ℝ ∞` from `W_full` + `contDiffAt_slice`; `EqOn ubτ (B.uAt τ) (Icc (-XS) XS)`).

```lean
theorem rampChartC_bsCanon (… context …) (hN : Num.TipS S) (hR : ArmRampS S) (hTE : TipEncl S) (hW : NumEIW S eiC)
    (hCN : ChartNum S D.toSlowData)
    (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip B τ) (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ)
    (hα : ∀ τ ∈ Icc τ₁ σ, |B.alpha τ| ≤ alpha1)
    (hL : ∀ τ ∈ Icc τ₁ σ, LamOf S D.toSlowData (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    ∀ τ ∈ Icc τ₁ σ, SA.D1.TR.RampChartC (-S.sigmaTip) D.toSlowData B τ       -- = `SAHypT.chart`

theorem coreChartT_bsCanon (… same …) (hc : ∀ τ ∈ Icc τ₁ σ, MemB1c S D.toSlowData B τ)
    (hs1 : ∀ τ ∈ Icc τ₁ σ, ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D.toSlowData τ) x| ≤ 0.6) :
    ∀ τ ∈ Icc τ₁ σ, SA.D1.CoreChartT S D.toSlowData B τ

/-- The shell data at one time: `shellChart_of_box`'s conclusion plus C-1. -/
def ShellData (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (ub : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ico (57 : ℝ) 60,
    HasDerivAt (chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y
      ((chartW S D (-S.sigmaTip) (B.alpha τ) ub).dY (x + S.sigmaTip)) (x + S.sigmaTip) ∧
    0 < (chartW S D (-S.sigmaTip) (B.alpha τ) ub).dY (x + S.sigmaTip) ∧
    (∀ k ≤ 4, [the identity of `shellChart_of_box`, `Canon.lean:297–308`]) ∧
    ShellBounds (x + S.sigmaTip) (B.alpha τ) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip))

theorem shellChart_bsCanon (… context …) (hN) (hR) (hTE) (hCN)
    (hReg) (hYm) (hα : ∀ τ ∈ Icc τ₁ σ, |B.alpha τ| ≤ 2.5e-4)
    (hP0 : ∀ τ ∈ Icc τ₁ σ, Flux3.FluxPtHyp0 S D.toSlowData (BU1 S) (B.alpha τ) (B.a τ) (B.b τ) (U1P.wSl D.toSlowData α uC τ)) :
    ∀ τ ∈ Icc τ₁ σ, ShellData S D.toSlowData B τ (fun x => uC (τ, x))
```
`|w| ≤ ½` on `[57, 60]` is in `EIBox` (`FluxPtHyp0.box`); check the exact field name when writing.

### 4.4 Producer of `FluxMData` (wave 3, F3/F4)

Two things are missing besides the proof, and both should be settled before F3/F4 start:

1. **A new fixed-number premise for the shell profile** (not in `ChartNum`, not in `FluxShellNum`). F:lem:data needs
   `Dᵏd` (`k ≤ 4`) and `P⁽ⁱ⁾` (`i = 2, 3, 4`) on the shell at `|α| ≤ 2.5e-4`. `DProfFactsC` stops at `k ≤ 3` and `α₁`.
   Source: pinned `chart4_shell.json` keys `Dd_sup`, `Dd_int_ds`, `Pbar`, `P_int_ds`, `P2sq_int_ds`, `S_ds`.
   `P⁽⁴⁾` needs `ψ̂₃ ∈ C⁵`, so the structure is over `SlowData5`.

```lean
structure ShellProfNum (S : Shrinker) (D : SlowData5) : Prop where
  dD : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ k : Fin 5, ∀ σ ∈ Icc (54.75 : ℝ) 57.76,
    |sDer k (SA.D1.TR.dProfC D.toSlowData α (-S.sigmaTip)) (Real.log σ)| ≤ dSh k
  dDint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ k : Fin 5,
    ∫ σ in (57 + S.sigmaTip)..(60 + S.sigmaTip), sDer k (SA.D1.TR.dProfC D.toSlowData α (-S.sigmaTip)) (Real.log σ) ^ 2 / σ ≤ dShI k
  P : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ i : Fin 5, ∀ x ∈ Icc (57 : ℝ) 60, |Pj5 D α i x| ≤ PSh i      -- `Pj` over `SlowData5`
  Pint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ i : Fin 5, ∫ x in (57 : ℝ)..60, Pj5 D α i x ^ 2 / (x + S.sigmaTip) ≤ PShI i
  P2sq : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∫ x in (57 : ℝ)..60, Pj5 D α 2 x ^ 4 / (x + S.sigmaTip) ≤ P2sqSh
```
   (Keep only the fields the Lean-shaped replay PF1 actually uses; literals from the pinned JSON with `@cert` tags.)

2. **The producer.**

```lean
theorem fluxMData_of_shell {S : Shrinker} {D : SlowData5} {B : BSData} {K : BSConsts} {τ₁ τ' : ℝ}
    {α : ℝ → ℝ} {uC : ℝ × ℝ → ℝ}
    (hSP : ShellProfNum S D) (hTE : SA.D1.TR.TipEncl S)
    (hSh : ∀ τ ∈ Icc τ₁ τ', ShellData S D.toSlowData B τ (fun x => uC (τ, x)))      -- 4.3
    (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ ∧ |α τ| ≤ 2.5e-4)
    (hw : ∀ τ ∈ Icc τ₁ τ', EqOn (U1P.wSl D.toSlowData α uC τ) (B.w D.toSlowData τ) (Icc (-XS) XS))
    (hE : ∀ τ ∈ Icc τ₁ τ', ∀ j < 3, energyA (B.vA τ) j ≤ 2 * K.Eh j)                -- `MemB2.energy`
    (hF1 : ∀ τ ∈ Icc τ₁ τ', MemF1 B K τ)                                             -- (BΦ), `k = 1, 2`
    (hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
      (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)))                               -- `SAHypT.smooth`
    (huC : ∀ p ∈ Icc τ₁ τ' ×ˢ (univ : Set ℝ), ContDiffAt ℝ ∞ uC p)                   -- `U1ConclX`
    (hA : MDataArith K) :                                                            -- closed arithmetic, norm_num at `hairK`
    Flux3.FluxMData τ₁ τ' (U1P.wSl D.toSlowData α uC)
```
   - `MDataArith K` is gate PF1 in Lean form (`DESIGN1.md` §4.4): Minkowski with the fixed weights `θ_i`,
     `σ_min = 54.75`, `y_max = 57.76`, `1 + rhoSh`, `28·y_max⁻⁵ ≤ εω`, the `ShellBounds`/`ShellProfNum` literals,
     `2·K.Eh`, `2(K.C0 k + K.C1 k·T)` ⟹ `FWL.M0..M2`, `m3c, m3s, m4c, m4s`. DESIGN1 records that `C0 2`, `C1 2`
     of `hairK` are above the certificate's values by 5.9e-7 and 9.4e-8; the `FWL` literals come from the
     `hairK` replay, so the node must be re-evaluated exactly before coding.
   - Steps: `Dᵏg` from `sDer k (w′(·+c))` by `sDer_of_jets` (Stirling); `u⁽ⁱ⁺¹⁾ = g⁽ⁱ⁾ + P⁽ⁱ⁾` (`SlowData5`); the
     `B_{44} g⁗` term is absorbed on the left (`Bsh44 = 1.77e-36`); `‖g″²‖² ≤ M̄₂² ∫ s₂²` couples `m4` to `win_s2`
     (the fixed point noted in GATES §B.3), so F4 must prove `m3` → `s2` → `m4` in that order.
   - Needs C-1 and C-2 of §2.

## 5. Other observations

- **Report wording.** `W2A_REPORT.md` "Open" is accurate. `LOG_RB.md` is accurate. Step 3 remains not closed;
  `ChartNum` joins the open fixed-number premises (`NumEIW`, `ArmRampS`, `Num.TipS`, …).
- **Aggregation.** Ten files are untracked and not in any `All*.lean`. Before commit: aggregator, `lake build`
  (1 thread), source hashes with the logs (N-4). Check for a top-level name clash: `Canon.lean:28` declares
  `TipRay.CE.continuousOn_eval` inside `namespace CWFlow.Hairclip.TipRay`; fine as long as no other file opens a
  second `CE.continuousOn_eval`.
- **Order of use inside the bootstrap** (no circularity found): `lam_peak` (B1(b)) → `rampBox_of_Lam` →
  `rampChartC_bsCanon` (→ `SAHypT.chart`, and with 4.2 the ramp box of `improve`); members `w60, d1, s1` + near-zone
  RampBox → `coreChartT_bsCanon` → `SA_coreChartT_statement` (open) → improved `s1`; `Be0` (BeBoxInduction) + boxes →
  `shellChart_bsCanon` → `FluxMData` → `FluxTraj`.

## 6. List of fixes

| # | Item | Where | Size | Blocks |
|---|---|---|---|---|
| N-1 | full symbolic identity certificate-form = Lean-form for `k = 3, 4`, `Dβ₂₂` (now: 6 rational points) | python, new record | may exceed 800 MB: ask | calling `ChartNum` certified |
| N-2 | pin `chart_addendum.json` + code; re-hash Lean inputs at the TipRay commit | manifest stage | small | pinning |
| N-3 | bare `#print ChartNum` | `ChartNum.lean:155` | 1 line | — |
| N-4 | source hashes with compile logs; aggregator; `lake build` | records | — | commit |
| C-1 | export `HasDerivAt Y`, `0 < dY` on the shell | wrapper `ShellData` (§4.3) | 10–20 lines | F4 |
| C-2 | joint `(τ, σ)` continuity of the shell coefficient functions | new lemma | 80–150 lines [est] | F4 |
| G | glue §4.1–4.3 (`rampBox_wj`, `coreBox_wj`, `shellBox_of_be`, `wR_le_SA`, `rampSups_of_Lam`, three `bsCanon` wrappers) | `TipRay/CanonBS.lean` | 250–400 lines [est] | `SAHypT` producer, F3 |
| F | `ShellProfNum` (new fixed-number premise, pinned source exists) + `MDataArith` exact pre-check, then `fluxMData_of_shell` | F3/F4 | F3 400–700, F4 800–1300 (DESIGN1) | `FluxTraj` |
