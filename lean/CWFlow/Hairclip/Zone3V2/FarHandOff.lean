import CWFlow.Hairclip.Zone3V2.Statements

/-!
# Zone III v2: the far-order hand-off hypothesis `HandOffFar`

Author decision (Dec 9, 2026, relayed by the coordinator of unit Z5CP): the far-order premise `hfar` of
`h6GeomFar_v2_statement` / `b4Open_v2_statement` (review R_ZS G-1) is a **step-4 hand-off hypothesis**, not derived
in step 3. Step 4 certifies it in substance: the far rows of `h4far_v38` run contiguously from base arclength 471 to
the far end (GZ-H6 D3). This file only names it, so that the final theorem can list it next to `HandOffWith`.
-/

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open Step3

/-- **(HF) the far-order hand-off hypothesis**: the hand-off ray-chart point at `y = 700` lies in the far family's
centre range `uIcc (ϑ₁ 490) θend`, i.e. the ray chart runs towards the far end `θend` and does not pass it before
`y = 700`. Exactly the premise `hfar` of `h6GeomFar_v2_statement`. -/
def HandOffFar (ϑ₁ : ℝ → ℝ) (θend : ℝ) : Prop := ϑ₁ 700 ∈ farCentres ϑ₁ θend

theorem HandOffFar.mem {ϑ₁ : ℝ → ℝ} {θend : ℝ} (h : HandOffFar ϑ₁ θend) : ϑ₁ 700 ∈ farCentres ϑ₁ θend := h

end CWFlow.Hairclip.Zone3V2
