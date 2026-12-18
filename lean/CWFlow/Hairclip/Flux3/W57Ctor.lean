import CWFlow.Hairclip.Flux3.Window
import CWFlow.Hairclip.Flux3.W57Final

/-!
# Constructor of `FluxShellNumW` from `FluxShellNum` (task CERTL, part B)

The only field of `Flux3.FluxShellNumW` beyond `FluxShellNum` is `W57 : ∀ x ∈ Icc xOR0 xOR1, wW x ≤ FWL.W57`
(`FWL.W57 = 1.3403048e-18`).  It is now a Lean theorem (`W57.wW_le_W57`, `Flux3/W57Final.lean`), so the
certificate premise reduces to `FluxShellNum`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-- The `W(57)` weight bound on `OR`, proved in Lean. -/
theorem wW_le_FWL_W57 : ∀ x ∈ Icc xOR0 xOR1, wW x ≤ FWL.W57 := by
  intro x hx
  have h57 : (57 : ℝ) ≤ x := by simpa [xOR0] using hx.1
  unfold FWL.W57
  exact W57.wW_le_W57 h57

/-- `FluxShellNumW` from the `W57`-free certificate `FluxShellNum`. -/
theorem fluxShellNumW_of {S : Shrinker} {D : SlowData} {B : Finset ℝ} (h : FluxShellNum S D B) :
    FluxShellNumW S D B := { toFluxShellNum := h, W57 := wW_le_FWL_W57 }

/-- info: 'CWFlow.Hairclip.Flux3.wW_le_FWL_W57' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wW_le_FWL_W57
/-- info: 'CWFlow.Hairclip.Flux3.fluxShellNumW_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fluxShellNumW_of

end CWFlow.Hairclip.Flux3
