import Mathlib.Data.Real.Basic

/-!
# TipRay A5/RB: the ramp box (raw verifier doubles), `R_A5/DESIGN_A5.md` §2.3, decision E3

The verifier's sups on `x ∈ [16.249, 34.25]` at the `α₁` row: `max(far_w, S_ramp)`, `max(sI1, S_ramp)`, `sI2`.
Raw doubles, NOT the 4-digit `SA.sI1`, `SA.M1ver/28` (gate A0). No `sI2′` (F-3). Producer: unit RB
(`RampBoxFeed.lean`, `rampBox_of_Lam`). Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

noncomputable section

namespace CWFlow.Hairclip.TipRay

/-- Verifier sup on `[16.249, 34.25]` (`rate_table_fin13v4c_a0.00015.json` `S_ramp_max_along_trajectory`; proved in Lean by `rampBox_of_Lam`, feed at `SA.peak`, room `1.571e-4`).
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c_feed.rows.ir.sset1_KR16.bound_upper raw=0.0007473883352329643 lit=7.475057733935293e-4 dir=up kind=c -/
def wR0 : ℝ := 7.475057733935293e-4

/-- Verifier sup on `[16.249, 34.25]` (`rate_table_fin13v4c_a0.00015.json` `far_max.sI1`; proved in Lean by `rampBox_of_Lam`, feed at `SA.peak`, room `1.912e-4`).
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c_feed.rows.far.sI1.bound_upper raw=0.0011603430306328575 lit=0.001160564936278624 dir=up kind=c -/
def wR1 : ℝ := 0.001160564936278624

/-- Verifier sup on `[16.249, 34.25]` (`rate_table_fin13v4c_a0.00015.json` `far_max.sI2`; proved in Lean by `rampBox_of_Lam`, feed at `SA.peak`, room `1.583e-4`).
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c_feed.rows.far.sliver.bound_upper raw=0.015456761588375084 lit=0.015459208322197328 dir=up kind=c -/
def wR2 : ℝ := 0.015459208322197328

/-- The ramp box: `|w| ≤ wR0`, `|w′| ≤ wR1`, `|w″| ≤ wR2`. -/
def RampBox (w0 w1 w2 : ℝ) : Prop := |w0| ≤ wR0 ∧ |w1| ≤ wR1 ∧ |w2| ≤ wR2

end CWFlow.Hairclip.TipRay
