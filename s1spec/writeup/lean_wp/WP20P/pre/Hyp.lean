import CWFlow.Hairclip.E02S.Spectral

/-!
# WP-20-S: hypotheses of the E0 and E2 blocks beyond `EIS/Hyp.lean`

* `E02Tip`: the tip evenness the spectral class needs (`w` even near `x = 0`; `EIReg` records only
  `w′(0) = w‴(0) = 0`; `C⁴` near `0` is `EIReg.w4`; S2, review N-1).
* `JetBox16` (S2, review B-1/T-3; replaces `E2Box8`): `max(|w|, |w′|) ≤ 10⁻³` on `[0, 16.25]`. Used by the E2 tables
  (`[8, 16.25]`) and by the cubic table `cubic_E0fine` (`|w|, |w′| ≤ 0.01` on `[0, 16.25]`). The verifier certifies it
  through `closure.sramp_sup` (`closure.py:34–49`: the `K_ρ` pointwise bound with `K₁₂ = K_ρ(12)` and `K_ρ(16.25)`,
  `ρ` decreasing, so the bound holds on `[0, 16.25]`), asserted as `Bb_IR_jet` (`closure.py:87`, whose label
  `[10.25, 16.25]` understates it).
* `NumE02T`: the E2 nonlinear coefficient tables `ND1 … ND8`, `NF1 … NF7` (`e2v4b_constants.json`, from
  `v4bcert/out/nl_regions_a2.5e-4.json`) as pointwise sups of the coefficients of
  `N = c w⁗ + d₀₁₀w‴ + d₁₀₀w″ + d₂₀₀w″² + d₁₁₀w″w‴ + d₃₀₀w″³ + d₀₀₀`, `|d₀₀₀| ≤ A₀|w| + A₁|w′|`, on the jet boxes of
  `E2_AUDIT.md` §3 (tip: `[0, 8]` box `10⁻⁴`, `[8, 12]` box `10⁻³`; far: `[12, 16.25]` box `10⁻³`, `[16.25, 34.25]`
  box `0.02`), with the coefficient functions of `EIS/Defs.lean` (`atB`, `cC`, `d010C`, …, `A0C`, `A1C`).
* `E02Arith`: the closed arithmetic of the coded E0 constants (kind a; the budgets of `E0_LEMMA_v4c_v44.tex`
  (iii), (iv)).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- Tip evenness of the state (even class, `ei:36`; U-1). -/
def E02Tip (w : ℝ → ℝ) : Prop := ∀ x ∈ Ioo (-1 : ℝ) 1, w (-x) = w x

/-- **The jet box on `[0, 16.25]`** (S2, review B-1, T-3): `max(|w|, |w′|) ≤ 10⁻³`. -/
def JetBox16 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (0 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3

/-- Jet-box radius of the E2 coefficient tables at `x` (`E2_AUDIT.md` §3). -/
def etaE2 (x : ℝ) : ℝ := if x ≤ 8 then 1e-4 else if x ≤ 16.25 then 1e-3 else 0.02

/-- **The E2 nonlinear coefficient tables** (`e2v4b_constants.json` `ND*`, `NF*`; certified by
`v4bcert/e2_nlin_regions.py`, `nl_regions_a2.5e-4.json`): tip = `[0, 12]`, far = `[12, 34.25]`, at
`|α| ≤ 2.5·10⁻⁴`, `|ω₀|, |ω₁| ≤ etaE2 x`. -/
structure NumE02T (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  tip : ∀ x ∈ Icc (0 : ℝ) 12, ∀ α ω0 ω1 : ℝ, |α| ≤ 2.5e-4 → |ω0| ≤ etaE2 x → |ω1| ≤ etaE2 x →
    |atB S D cC α x ω0 ω1| ≤ C.ND1 ∧ |atB S D d010C α x ω0 ω1| ≤ C.ND2 ∧ |atB S D d100C α x ω0 ω1| ≤ C.ND3 ∧
    |atB S D A0C α x ω0 ω1| ≤ C.ND4 ∧ |atB S D A1C α x ω0 ω1| ≤ C.ND5 ∧ |atB S D d200C α x ω0 ω1| ≤ C.ND6 ∧
    |atB S D d110C α x ω0 ω1| ≤ C.ND7 ∧ |atB S D d300C α x ω0 ω1| ≤ C.ND8
  far : ∀ x ∈ Icc (12 : ℝ) 34.25, ∀ α ω0 ω1 : ℝ, |α| ≤ 2.5e-4 → |ω0| ≤ etaE2 x → |ω1| ≤ etaE2 x →
    |atB S D cC α x ω0 ω1| ≤ C.NF1 ∧ |atB S D d010C α x ω0 ω1| ≤ C.NF2 ∧ |atB S D d100C α x ω0 ω1| ≤ C.NF3 ∧
    |atB S D d200C α x ω0 ω1| ≤ C.NF4 ∧ |atB S D d110C α x ω0 ω1| ≤ C.NF5 ∧ |atB S D d300C α x ω0 ω1| ≤ C.NF6 ∧
    |atB S D A0C α x ω0 ω1| ≤ C.NF7 ∧ |atB S D A1C α x ω0 ω1| ≤ C.NF7

/-- **Closed arithmetic of the coded E0 constants** (kind a; S2, review F-2: over the ingredient fields).

* `Π₃`: `n₁₂₃(β₁₂ + d_lead) + ½H₃₃(ε₁n₃ + X) + (N(α_E) − M_α)α_E ≤ Π₃` (`E0_LEMMA_v4c_v44.tex:59, 75–76`;
  `d_lead = CE.BETA0_dlead`), with `C_dr ≤ M_α ≤ N(α_E)` (the split of S2 carries `C_dr|α|A²` in `E0_nl`, so `E0_mod`
  needs `M_α − C_dr`);
* forcing `5.34395 ≤ f`; `n₃,₁₂₃ ≤ 7.52`; `Π₃ < ω`;
* `0 < AG_MIN`, `1/AG_MIN ≤ CB1`, `XW_COEF² ≥ (35/48)²·IR` (the `e0_strip_drift.py` composites from their fields).

**Not closed arithmetic yet (pending `Num.Mod`, S2c):** `NEEDE` (= `N(α_E)`) and `FNEED` are composites of the
modulation-system data (`Q_full`, `m_new`, the E0-4 pieces, the forcing parts); the step
`(N(α) − M_α)|α| ≤ (N(α_E) − M_α)α_E` needs `N(α) = c₀ + c₁|α|`, `c₁ ≥ 0` (E0 lemma (iv), l.75), a property of those
data. Both are obligations of unit M (review §6 item 5). -/
def E02Arith (CE : EIC) (C : E02C) : Prop :=
  C.N3P * (C.OFFD + CE.BETA0_dlead) + 1 / 2 * C.H33 * (C.EPS1 * C.N3E2 + C.XU3) + (C.NEEDE - C.MODA) * 2.5e-4
      ≤ C.PI3 ∧
    C.C_DR_CORE ≤ C.MODA ∧ C.MODA ≤ C.NEEDE ∧ C.FNEED ≤ C.f572 ∧ C.N3P ≤ C.b752 ∧ C.PI3 < C.thOmega ∧
    0 < C.AG_MIN ∧ 1 / C.AG_MIN ≤ C.CB1 ∧ (35 / 48) ^ 2 * C.IR ≤ C.XW_COEF ^ 2 ∧ 0 ≤ C.XW_COEF

end CWFlow.Hairclip.E02S
