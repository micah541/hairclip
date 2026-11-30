import CWFlow.Hairclip.E02S.Spectral

/-!
# WP-20-S: hypotheses of the E0 and E2 blocks beyond `EIS/Hyp.lean`

* `E02Tip`: the tip regularity/evenness the energy identities and the spectral class need (`w` even and `C⁵` near
  `x = 0`; `EIReg` records only `w′(0) = w‴(0) = 0`).
* `E2Box8`: `|w|, |w′| ≤ 10⁻³` on `[8, 16.25]` (H-E2c of `E2_AUDIT.md` §3). The verifier asserts it through
  `S_ramp` (`closure.py:35, 87`: KREG bounds on `[8, 12]` and `[12, 16.25]`); `EIS.EIBox.Bb` and the text's (B-b)
  (`ei:50`) state only `[10.25, 16.25]` (finding T-3 of the report).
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

/-- Tip regularity and evenness of the state (even class, `ei:36`; U-1). -/
def E02Tip (w : ℝ → ℝ) : Prop := ContDiffOn ℝ 5 w (Ioo (-1) 1) ∧ ∀ x ∈ Ioo (-1 : ℝ) 1, w (-x) = w x

/-- **(H-E2c)** `max(|w|, |w′|) ≤ 10⁻³` on `[8, 16.25]` (`E2_AUDIT.md` §3). -/
def E2Box8 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (8 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3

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

/-- **Closed arithmetic of the coded E0 constants** (kind a): the `α A²` budget `Π₃^true + (N(α_E) − M_α)α_E ≤ Π₃`
with `M_α ≤ N(α_E)` (`E0_LEMMA_v4c_v44.tex:75–76`, `e0_A2_budget_v4c.json` criterion), the forcing budget
`5.34395 ≤ f` (`:61–64`), `n₃,₁₂₃ ≤ 7.52` (`:54`), and `Π₃ < ω` (the E0 dissipation is positive). -/
def E02Arith (C : E02C) : Prop :=
  C.PI3T + (C.NEEDE - C.MODA) * 2.5e-4 ≤ C.PI3 ∧ C.MODA ≤ C.NEEDE ∧ C.FNEED ≤ C.f572 ∧ C.N3P ≤ C.b752 ∧
    C.PI3 < C.thOmega

end CWFlow.Hairclip.E02S
