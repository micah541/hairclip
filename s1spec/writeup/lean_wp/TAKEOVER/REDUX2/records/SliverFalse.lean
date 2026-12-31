import CWFlow.Hairclip.SAD1.NumD1

/-!
# REDUX2 finding: `NumD1.NumSliver` as committed is false
It quantifies over every shift `c ≥ X0lo`; at `c = 60` the cutoff `ζ(σ + c)` vanishes, so `(ζ)⁻¹ = 0` and `G0` reads `1 ≤ 1.95e-14`.
-/

open Set
namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.SA CWFlow.Hairclip.Step3.SA.D1

theorem not_numSliver : ¬ NumD1.NumSliver := by
  intro h
  have he : (0 : ℝ) ≤ eR := by unfold eR; norm_num
  have h0 := h.G0 60 (by unfold NumD1.X0lo; norm_num) 14 ⟨by linarith, by unfold NumD1.X0lo; norm_num⟩
  have z : Step3.zeta ((14 : ℝ) + 60) = 0 := Step3.zeta_of_ge (by norm_num)
  have e : sDer 0 (fun σ' => (Step3.zeta (σ' + 60))⁻¹) (Real.log 14) = 0 := by
    simp [sDer, Real.exp_log, z]
  rw [e] at h0
  norm_num at h0

/-- info: 'CWFlow.Hairclip.Redux2.not_numSliver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_numSliver
end CWFlow.Hairclip.Redux2
