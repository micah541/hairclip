import CWFlow.Hairclip.Glue.EndConv

/-!
# G5c: `physEnd = T_max` from the limit of `t` at the right end of the modulation interval

If `t(τ) → T_max` as `τ ↑ τ_r` (in `EReal`) and `t` stays below `T_max` on `J = [τ₁, τ_r)`, then
`T_f = physEnd = T_max`. Pure real analysis; no statement about the trajectory beyond these two hypotheses.
-/

open Set Filter Topology
open scoped ENNReal

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip.M1

theorem physEnd_eq_of_tendsto {τ₁ τr : ℝ} {t : ℝ → ℝ} {Tmax : ℝ≥0∞} (hτ : τ₁ < τr)
    (hlim : Tendsto (fun τ => ((t τ : ℝ) : EReal)) (𝓝[<] τr) (𝓝 (Tmax : EReal)))
    (hin : ∀ τ ∈ modDom τ₁ (ENNReal.ofReal (τr - τ₁)), ENNReal.ofReal (t τ) < Tmax) :
    physEnd τ₁ (ENNReal.ofReal (τr - τ₁)) t = Tmax := by
  refine le_antisymm (ModLaw.physEnd_le hin) ?_
  have h1 : Tendsto (fun τ => ENNReal.ofReal (t τ)) (𝓝[<] τr) (𝓝 Tmax) := by
    have := (EReal.continuous_toENNReal.tendsto _).comp hlim
    simpa only [Function.comp_def, EReal.real_coe_toENNReal, EReal.toENNReal_coe] using this
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hτ] with τ hτ'
  exact ModLaw.le_physEnd ⟨hτ'.1.le, (ENNReal.ofReal_lt_ofReal_iff (by linarith [hτ'.1, hτ'.2])).2
    (by linarith [hτ'.1, hτ'.2])⟩

/-- info: 'CWFlow.Hairclip.Glue.physEnd_eq_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms physEnd_eq_of_tendsto

end CWFlow.Hairclip.Glue
