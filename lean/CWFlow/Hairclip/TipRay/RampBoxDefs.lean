import Mathlib.Data.Real.Basic

/-!
# TipRay A5/RB: the ramp box (raw verifier doubles), `R_A5/DESIGN_A5.md` §2.3, decision E3

The verifier's sups on `x ∈ [16.249, 34.25]` at the `α₁` row: `max(far_w, S_ramp)`, `max(sI1, S_ramp)`, `sI2`.
Raw doubles, NOT the 4-digit `SA.sI1`, `SA.M1ver/28` (gate A0). No `sI2′` (F-3). Producer: unit RB
(`RampBoxFeed.lean`, `rampBox_of_Lam`). Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

noncomputable section

namespace CWFlow.Hairclip.TipRay

/-- @cert file=s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json key=S_ramp_max_along_trajectory raw=0.0007475057733935293 lit=7.475057733935293e-4 dir=up kind=c
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c.ir_sset1_KR16 (feed at SA.peak, room 1.571e-4) -/
def wR0 : ℝ := 7.475057733935293e-4

/-- @cert file=s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json key=far_max.sI1 raw=0.001160564936278624 lit=0.001160564936278624 dir=up kind=c
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c.far_sI1 (feed at SA.peak, room 1.912e-4) -/
def wR1 : ℝ := 0.001160564936278624

/-- @cert file=s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json key=far_max.sI2 raw=0.015459208322197328 lit=0.015459208322197328 dir=up kind=c
@cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=c.far_sI2_sliver (feed at SA.peak, room 1.583e-4) -/
def wR2 : ℝ := 0.015459208322197328

/-- The ramp box: `|w| ≤ wR0`, `|w′| ≤ wR1`, `|w″| ≤ wR2`. -/
def RampBox (w0 w1 w2 : ℝ) : Prop := |w0| ≤ wR0 ∧ |w1| ≤ wR1 ∧ |w2| ≤ wR2

end CWFlow.Hairclip.TipRay
