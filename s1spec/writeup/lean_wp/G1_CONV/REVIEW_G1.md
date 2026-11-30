# REVIEW_G1: statement review of `ConvRampStatement` (conversion lemma A:lem:conv, gate G1 of the (D1) proof)

27 Nov 2026. Independent reviewer (Fable). Read-only except this directory. **No Lean was compiled.**
Nothing here says step 3 is closed, in Lean or on paper. `ConvRampStatement` is a `Prop` with no proof.

Labels: [read] = read in the cited file; [hand] = derived by hand in this review; [est] = float test
(`fc4_conv.py`, `fc4_sharp.py`; numpy, not certified); [cert] = quoted from a certified file.

Paths: `CS:` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/ConvStatement.lean`;
`H/` = `.../CWFlow/Hairclip/`; `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`;
`CL:` = `lemmaU/bulk/fix27_texts_v44/chart_lemma_body_v44.tex`; `C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`;
`N1:` = `lemmaU/bulk/fix13_v37chain/n1/n1_chart.py`.

---------------------------------------------------------------------------------------------------------------

## Verdict: **GO WITH FIXES**

The formula (right side, table weight, sliver sums, β-terms, d-part, single time τ) is the chain's `cvw`/`cvd`,
term by term, and the float test finds it sharp where it should be. **But the statement as written must not be
proved yet:** two of its hypotheses are false for the real data, and two integrability facts that the proof needs
are not available from the hypotheses. Fix F-1, F-2, F-3 in the statement first (small edits, new file version),
and decide F-4 before `RampChart` is discharged. The proof itself can start once F-1..F-3 are in, best against a
shift-parametric core lemma (F-4, recommendation).

| question asked | answer |
|---|---|
| table weight `W(y + yShift)` | correct: it is the chain's `Wt` at the ray coordinate, and what the weight transfer of `RampChart` needs |
| `σ = x − yShift` vs `x + σ_tip` | the statement is self-consistent in the Lean reading; the **certificate is for the other reading** (F-4) |
| domain of the sliver sups `G` | correct, satisfiable, covered by `f12_sliver` |
| regularity hypotheses | **not satisfiable for the real data** (F-1); **not sufficient** for `VSq` (F-2) and for `χ` (F-3) |
| single time τ | correct object; it is what (D1) consumes |
| junk values (inverses) | none in the statement; two junk-integral traps (F-2, F-3) |
| FC-4 | run; passes; sharp at `k = 0` to 7e-8; controls bite |
| true? provable with planned fields? what the assembly needs? | true after F-1..F-3 [hand]; provable; yes with F-5 |

---------------------------------------------------------------------------------------------------------------

## 1. Findings

### Blocking for writing the proof (fix the statement first)

**F-1. Both `C^∞` hypotheses are false for the intended data.** `CS:99`.
- `ContDiffOn ℝ ∞ (B.w D τ) (Ioo xIR0 xOR1)`: `w = u − αψ̂₃ − α²ĥ₂` (`H/DefsEnergy.lean:88`). `ψ̂₃, ĥ₂` are only `C⁴`
  (`H/DefsEnergy.lean:76–77` `ContDiff ℝ 4`; `c4fun.py:1–6`; `U1_regularity_v44.tex:88`), with jumps of the
  fifth derivative at `x = 12, 14, 17, 20, 23, 26, 28` (`H/U1/Defs.lean:31–32`), all inside `(10.25, 60)`.
  So for `α ≠ 0` the hypothesis fails, and it cannot be discharged from `SAHyp` + `SlowData`.
- `ContDiffOn ℝ ∞ (dProf D (B.alpha τ)) (Ioo 13 29)`: `dProf` contains `deriv D.psi3 (y + yShift)`
  (`H/Defs2Far.lean:71`), which is `C³`; the breakpoints `x = 17, 20, 23, 26, 28` are `y = 14.75 … 25.75`.
  Same failure.
- A proof under these hypotheses would be a correct theorem that the assembly can never apply.
- What the proof needs [hand]: `w ∈ C⁴` near `x ∈ [14 − 2⁻¹⁹ + yShift, 28 + 2⁻¹⁹ + yShift]` (three derivatives of
  `w′`, and of `v = ζw′` with `ζ ∈ C³`), and `d ∈ C³` in `y` on the chart range.
- **Fix:** replace by `ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1)` (see F-2 for the closed interval), and **delete**
  the `dProf` hypothesis: `ContDiffOn ℝ 3 (dProf D α) (Ioi 0)` is a lemma from `D.psi3_contDiff`, `D.h2_contDiff`.
  Dischargeable: `SAHyp.u_smooth` (`H/SA/Hyp.lean:131`) gives `u(τ,·) ∈ C^∞` on `Icc (−XS) XS ⊇ Icc xIR0 xOR1`.

**F-2. `VSq` can be a junk `0`: integrability on `[10.25, 60]` is not implied.** `CS:99, 101`; `H/DefsEnergy.lean:142`.
- `VSq w m = ∫ x in 10.25..60, W·(v^{(m)})²`. Smoothness on the *open* interval allows `w′ ~ (60 − x)^{-5}` at
  the end (`ζ ~ (60−x)⁴` does not save it), the integrand is then not interval-integrable and Lean's integral is `0`.
  With `V_m² = 0` the right side keeps only `convD`, while the left side sees `w′` on the ramp. A model with
  `Y = id`, `χ = β = 0`, `h′(y) = u′(y + yShift)` satisfies every hypothesis of `CS:93–99` [hand], so the
  statement as written is **false in that model** (not merely unprovable).
- The proof needs `∫_{chart range} W (v^{(m)})² ≤ VSq m`, i.e. monotonicity of the integral in the domain, which
  needs integrability on all of `[10.25, 60]`.
- **Fix:** the closed-interval hypothesis of F-1 (`ContDiffOn ℝ 4 … (Icc xIR0 xOR1)`): on `Ioo` the two-sided
  derivatives equal the within-derivatives, which are continuous on `Icc`, so `W (v^{(m)})²`, `m ≤ 3`, is bounded
  and continuous on `Ioo`. (Alternative: add `IntervalIntegrable` for `m ≤ 3` as hypotheses.)

**F-3. `RampChart` gives no integrability of `W χ_k²`; its bound `∫ W χ_k² ≤ XRamp k` is vacuous for a
non-integrable `χ_k`.** `H/SA/Hyp.lean:88` (and `:78–87`); consumed at `CS:89, 98`.
- `ChartW.χ` is an arbitrary function. `ChartIdAt` constrains it only where `Y(σ) > 14` (`H/SA/Hyp.lean:63–64`); on
  `[14 − 2⁻¹⁹, σ_a)` (`Y(σ_a) = 14`) it is free apart from `|χ_k| ≤ chiRamp k`. For `k = 2, 3` it is not even
  determined on the rest (`β₂₂, β₃₂, β₃₃` are free bounded functions).
- The proof needs `∫_{σ_a}^{σ_b} W χ_k² ≤ XRamp k`. Without integrability on the whole range this does not follow,
  and the sup bound is no substitute: `chiR0² ∫W ≈ 2.9e-20` against `XR0 = 1.876e-21` [hand from
  `H/SA/Consts.lean:188, 204`], a factor 15, where the targets have 1e-9 of room.
- Minimal addition [hand]: `∀ k, IntervalIntegrable (fun σ => wW (σ + yShift) * W.χ k σ ^ 2) volume (14 − ws19) (28 + ws19)`
  inside the existential. Measurability of `β` is not needed (use `|β_{ki} D^i w′| ≤ b_{ki}|D^i w′|` pointwise, and
  `|χ_k| = √(χ_k²)`).
- `RampChart` is `∃ W, …`, so this cannot be added from outside. **Fix (main session's choice):** either
  (a) a new predicate `RampChartI` (new file: `RampChart`'s body plus the integrability conjunct) used by the
  conversion lemma, with `SAHyp.chart` upgraded when `RampChart` is discharged (it is still an undischarged
  hypothesis, design R-9, RC1 plan gap); or (b) amend `H/SA/Hyp.lean` (RC1-reviewed file: needs a one-line re-review).
  `SA_level_at` (`H/SAD1/LevelAt.lean:31`) inherits whichever is chosen. For the real chart `χ_k` is continuous,
  so the conjunct costs nothing at discharge.
- Same pattern, no action needed: `DProfFacts.wnorm` (explicit continuous integrand); the left side of `CS:100`
  (if not integrable it is `0 ≤` right side; the proof should split on that or work in `∫⁻`).

### To decide before `RampChart` is discharged (not a defect of the formula)

**F-4. The Lean reading `σ := x − yShift` is not the reading that `n1_chart` certifies.** `H/SA/Defs.lean:152–156`,
`H/SA/Hyp.lean:63–88`, `CS:96–97`; `CL:19`; `N1:4, 45–47`.
- Text and certificate: `σ` = CAPD arclength of `S₁`, `x = σ − σ_tip`, `D = σ d/dσ`, with `σ_tip` only enclosed,
  `−σ_tip ∈ [2.2490776505754, 2.2490776515195]` (`H/DefsEnergy.lean:44–46`), `≈ 2.2490776511` (`H/U1/Defs.lean:69`).
  Lean: `σ_L = x − 2.2490776515`. So `σ = σ_L + δ`, `δ = σ_tip + yShift ∈ [−2.0e-14, 9.25e-10]`, about `4e-10`.
- **`ConvRampStatement` itself is consistent** in the Lean reading: `wW (σ + yShift) = W(x)`, `zeta (σ + yShift) = ζ(x)`,
  `VSq` in `x`, tables at `W(y + yShift)` exactly as the chain's `Wt` (`C/base_ibp/rigor/assembly_arb.py:38, 53`).
  The sliver sups are certified for exactly this function (`sliver_G`, `X0 = 2.2490776515`; `f12_sliver` domain
  `[14 − 2⁻¹⁹, 16.25 − 2.2490776505]`, `step4/p2/v33/F12_REPORT.md` §1). `DProfFacts` is covered too: `b0_dprof`
  evaluates `P` at `y − σ_tip` over the whole `σ_tip` ball, which contains `yShift` (`step4/p2/v33/b0_dprof.py:30–49`).
- **`RampChart`'s literals are not covered** in the Lean reading [hand]: `D = (1 + δ/σ_L) D_L`, so
  `D²w′ = (1+ε)² D_L²w′ − ε(1+ε) D_L w′`, `ε = δ/σ_L ≤ 6.6e-11`, hence `β₂₂^L = β₂₂ + (2ε + ε²)(1 + β₂₂)`:
  up to `+1.3e-10` on `b22R = 2.408e-9` (5.5 %; 2.4 % at the nominal `σ_tip`), `β₃₃` up to `+2.0e-10` on `3.196e-9`
  (6 %), `|Y − σ_L| ≤ e + δ ≤ 1.36e-9` against `eR = 4.388e-10`, `χ₀` `+2e-13` (`U(σ) − U(σ_L)`), and the literals
  are the certified values with no pad (`H/SA/Consts.lean:186–240` tags). The weight transfer has the favourable
  sign except for the `2e-14` end of the enclosure.
- Size of the consequence: `≤ 4e-10` relative on `convW` at `k = 3` [hand], the same order as the 1e-9 pad of the
  `SAlit` targets (RC1 S-3). So this is not cosmetic for the Lean tree, although it is far below every margin of
  the paper proof.
- Options: (a) restate the Lean chart objects in the true `σ` (`wpS := deriv w (σ − S.sigmaTip)`, weight
  `wW (σ − S.sigmaTip)`, `d` with the same shift, tip enclosure as a hypothesis): all certificates stay as they
  are; touches `SA/Defs`, `SA/Hyp` (RC1 files) and the `G`-hypothesis of `CS:96–97` (then `ζ(σ − σ_tip)`; `f12_sliver`'s
  domain covers the shifted sliver, the factor `ymax^m` is short by `6e-11` relative, no pad). (b) keep the Lean
  reading and recertify the chart bounds for it (new stage; changes `b22R`, `b32R`, `b33R`, `eR`, `chiRamp`, `XRamp`
  and the numbers downstream of them). This is the RC1 item "σ = x − yShift vs x + σ_tip reading unchecked"; it is
  now checked, and the answer is that the two readings differ at the 1e-10 level. **Micah's / main session's call.**
- **Recommendation for the proof unit:** prove a core lemma that is parametric in the shift `c` (functions of `σ`:
  `x = σ + c`) and takes the chart witness with its bounds and the integrability of F-3 as explicit hypotheses;
  derive `ConvRampStatement` as a corollary. The 600–900 lines are then independent of how F-3 and F-4 are settled.

### Should fix (cheap)

**F-5. The table hypothesis asks for more than the chain's tables hold.** `CS:95`.
- It requires `F y^{2m−1}/W ≤ tab m` for all `m ≤ 3`, for every `k`. The chain's tables have the keys `STIR[k]`
  only: `q.0 = {0}`, `q.1 = {1}`, `q.2 = {1, 2}` (`C/out/ramp_rep.json` `res.j.q` [read]); `infl_tab(j)` likewise
  (`assembly_arb.py:57`). The right side uses `tab m` only for `m ≤ k` (`convBase` at levels `≤ k`).
- As written, a `k = 1` use must also supply true sups for `m = 2, 3` (derivable as `tab 1 · 28^{2m−2}`, but
  pointless). **Fix:** `∀ m : ℕ, m ≤ k → …`. `m = 0` stays needed for `k ≥ 1` (sliver term `i = k`, `χ` term);
  the instantiation `tab 0 := tab 1 / 196` is valid (`y ≥ 14`), as `CS:19–21` says.

**F-6. Doc line.** `CS:35–36` says the regularity is "to be discharged from `SAHyp` / U-1"; after F-1 say which
fields (`u_smooth`, `SlowData.psi3_contDiff`, `h2_contDiff`), and drop the claim for `d`.

### Checked, no finding

- **N-1 Formula vs chain** [read + hand]. `convBase` = `base` (`assembly_arb.py:81–83`); `convK` = `convk` with `G`
  (`:85–86`), sum over `i = 0..k` with `C(k,i) G_i √base(k−i)`; `convW` = N1 `cvw` (`C/rigor/assembly_rep.py:143–146`),
  `betaK` = `BK` (`:95`); `convD` = N1 `cvd` (`:136–139`) with `dW = dWram` (`:82`, slivers added) and `XRamp`;
  `stir`, `bell` = `STIR`, `BELL` (`assembly_arb.py:36`). `(1+η)`, `(1+η⁻¹)` = `trq` (`assembly_rep.py:107–110`).
  Derivation [hand]: `y = Y(σ)`, `ds = Y′/Y dσ`; `F(Y)(Y′/Y)σ^{2m} ≤ tab_m (1+ρ) W(σ + yShift)` from the table at
  `Y` and the weight transfer (`H/SA/Hyp.lean:84–85`, `m = 0` included); Stirling + Cauchy–Schwarz; Leibniz
  `D^k w′ = D^k v + Σ_i C(k,i)(D^i g − δ_{i0}) D^{k−i}v`, `g = 1/ζ`; `ChartIdAt`; Minkowski; Young. Each step
  uses only hypotheses of the statement once F-1..F-3 are in.
- **N-2 Table weight.** `W` at the curve point `Y = y ∈ [14, 28]` with shift `yShift`: equals the chain's
  `Wt(t) = (1 + (y + X0)²)⁻²` (`assembly_arb.py:53`); `wW = (1+x²)⁻²` for `x ≤ 30.25`, and `28 + 2⁻¹⁹ + yShift < 30.25`.
- **N-3 `G` domain.** `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]` is the range of chart points, the right one. Satisfiable:
  `ζ ∈ C³` (`smooth7`, `S′ = 140t³(1−t)³`), so the third derivative exists at the corner `x = 16.25` and is `0`;
  beyond it `1/ζ ≡ 1` (`x ≤ 30.25 < 57`). `ζ > 0` on `x ≥ 16.249`, no inverse junk. `G_i ≥ 0` follows.
- **N-4 Single time.** (D1) in `SA_level_at` (`H/SAD1/LevelAt.lean:39–43`) is pointwise in `τ` with an existential
  source `𝔰` and separate damped / window bounds on `𝔰`. `𝔰(τ)` is made of ramp integrals at time `τ`, so the
  pointwise conversion is the right object. Time integration reproduces the chain exactly [hand]: the right side is
  `(Σ_j c_j √(b_j(V²)))²` with `c_j ≥ 0` and `b_j` linear with coefficients `≥ 0`, so by Minkowski in `L²(dμ(τ))`
  `∫ convW(V²(τ)) dμ ≤ convW(∫V² dμ)`; `V₃²` is replaced pointwise by `SAHyp.interp` first (monotonicity), then
  Cauchy–Schwarz in time gives `√(J₂J₄) + c_{1W}J₂` = the chain's `Je[3]` (`assembly_rep.py:142`). `η` constant in
  time is what `trq` does. Note for U11: `hjw_int` covers `m ∈ {0,1,2,4}` only, so the order must be interp, then
  integrate. The pointwise form also serves `F_max` at level 2.
- **N-5 Junk values.** `η⁻¹` with `0 < η`; `/ wW` with `wW > 0`; zpow `y^{2m−1}` at `y ≥ 14`; all `√` arguments
  are `≥ 0` under the hypotheses (`tab m ≥ 0` from `F ≥ 0`, `VSq ≥ 0`, `G_i ≥ 0`, literals); `√(convK) ` is the
  inner sum. `sDer k (B.vA τ)` is used only through `ChartIdAt` at interior points. The `∫`-precedence trap (L-4)
  is avoided: `CS:100` is parenthesised.
- **N-6 Scope.** `k : Fin 4` covers levels 0, 1 (and the level-1 foot `Jf2`, since `(1+ρ)(1+β₂₂)²C₂ = convW 2`).
  Not covered, by design: the level-2 `Φ` objects `J_G` (with `1 + ε_c`, `Dβ₂₂`; `assembly_rep.py:157–160`).

---------------------------------------------------------------------------------------------------------------

## 2. FC-4 float test [est]

Scripts and outputs in this directory; numpy only, one process at a time, max RSS 180 MB and 73 MB, nice 19, about 190 s and 200 s.

- `fc4_conv.py` / `.log` / `.json`: random data. Passes (0 violations in 208 cases), but min RHS/LHS is 3.05 to 301,
  and no negative control violates. **This test alone would not detect a wrong term**; kept as a record.
- `fc4_sharp.py` / `.log` / `.json`: near-sharp data (`F = y^{1−2k} W(y + c)`, narrow bump for `w′`,
  `d` and `χ_k` proportional to it, constant `β`, chart `Y = σ + e₀ sin`), in the statement's geometry
  (`c = yShift`, `2⁻¹⁹`, `|e| ≤ 1e-6`) and in a stress geometry (`c = 0`, slivers `0.5`, `|e| = 0.3`, `ζ < 1` on a
  wide part). All "literals" are the exact float sups / integrals of the synthetic data.

Results of `fc4_sharp.py` (min RHS/LHS over 10 trials, RHS at the optimal `η`; 160 statement cases, 0 violations):

| geometry | k = 0 | k = 1 | k = 2 | k = 3 |
|---|---|---|---|---|
| statement geometry, bump where `ζ = 1` | 1.00000007 | 1.0147 | 1.683 | 3.597 |
| statement geometry, bump at `σ ≈ 14.0005` | 1.353 | 1.333 | 2.469 | 4.909 |
| stress, `ζ = 1` at the bump | 1.800 | 2.206 | 3.997 | 11.74 |
| stress, `ζ < 1` at the bump | 1.808 | 1.904 | 3.758 | 8.300 |

Negative controls in the statement geometry (same data, one term removed from the right side):
- `ρ := 0`: violated at `k = 0` in 4 of 10 trials (min 0.99999924), so the factor `1 + ρ_meas` is needed and is in
  the right place;
- `X := 0` (no `χ` term): violated 10/10 at `k = 0, 1`, 4/10 at `k = 2`; `dW := 0` (no `d` term): 10/10, 10/10, 8/10.
- `G := 0`, `β := 0`, `Bell := 1`: **not violated** by this test in any geometry (the sliver is `9e-4` wide against a
  bump of width `0.12`; in the stress geometry the global sups `ρ`, `G` leave too much room; the bump makes the top
  order dominate, so the Stirling cross terms are small). These three terms are therefore supported by the
  derivation N-1 only, not by the float test. `β := 0` shows as a drop of the ratio at `k = 2, 3` (1.68 → 1.46,
  3.60 → 2.69), consistent with the term being used.

What the test shows: the right side is sharp at `k = 0` (7e-8) and within 1.5 % at `k = 1`; the ratios at
`k = 2, 3` sit near `Bell_k`-type factors as expected. What it does not show: anything about the junk-integral
issues F-2, F-3 (the synthetic data are smooth), or about F-4 (the test uses one reading throughout).

Line-by-line table Lean ↔ `convk` ↔ `SA:176–186`: `L2_REPORT.md` §2 is correct for the conversion rows [read];
N-1 above adds the derivation.

---------------------------------------------------------------------------------------------------------------

## 3. Statement after the fixes (proposal, not compiled)

```lean
def ConvRampStatement' : Prop :=
  ∀ (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ),
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m) →   -- F-5
    (∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + yShift))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    RampChartI D B τ →                                                                                  -- F-3
    DProfFacts D → |B.alpha τ| ≤ alpha1 →
    ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) →                                                          -- F-1, F-2
    0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convW tab (fun m => VSq (B.w D τ) m) G k + (1 + η⁻¹) * convD tab k
```
`G` for `i ≤ k` would also do. The shift reading (F-4) is unchanged here; if option (a) is taken, `yShift` in the
`G` line and inside `RampChartI`/`DProfFacts` becomes `−S.sigmaTip`, the table line keeps `yShift`.

## 4. Not done

- No Lean compiled; the proposal of §3 is untested syntax.
- `RampChart`'s dischargeability beyond F-3/F-4 (the RC1 plan gap: slope equation, C:lem:id) was not reviewed.
- The counter-model of F-2 is a hand argument; the one sketched for F-3 shows unprovability, not falsity.
- `NumD1` and `SA_level_at` (the other two G1 items of design §7) were not in this task.
- F-4's numbers are hand estimates from the certified literals, not a recertification.
