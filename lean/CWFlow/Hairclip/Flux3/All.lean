import CWFlow.Hairclip.Flux3.Traj
import CWFlow.Hairclip.Flux3.K2

/-!
# W1C: the flux unit's one-time lemmas assembled into `FluxTraj`

`fluxTraj_of_pt` with the proved `k0_of_pt` (F5) and `k2_of_pt` (F6) substituted: per trajectory, `FluxTraj` follows
from `FluxShellNum`, the closed arithmetic `K0Arith`, `K2Arith`, `FluxPtHyp` at every time, and the three window
bounds (units F3/F4, not yet written).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Flux2

/-- `FluxTraj` from `FluxPtHyp` at every time and the window bounds. -/
theorem fluxTraj_of_ptHyp {S : Shrinker} {D : Step3.SlowData} {B : Finset ℝ} {FC : Flux2Consts} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hS : FluxShellNum S D B) (hA0 : K0Arith FC) (hA2 : K2Arith FC)
    (hP : ∀ τ ∈ Icc τ₁ τ', FluxPtHyp S D B FC (α τ) (a τ) (b τ) (w τ))
    (h3 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.NOR (w u) 3 ^ 2 ≤ FC.n3c + FC.n3s * (τ - σ))
    (h4 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.NOR (w u) 4 ^ 2 ≤ FC.n4c + FC.n4s * (τ - σ))
    (hs : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ)) :
    FluxTraj S D FC τ₁ τ' α a b w :=
  fluxTraj_of_pt k0_of_pt k2_of_pt hS hA0 hA2 hP h3 h4 hs

/-- info: 'CWFlow.Hairclip.Flux3.fluxTraj_of_ptHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fluxTraj_of_ptHyp

end CWFlow.Hairclip.Flux3
