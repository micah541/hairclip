import CWFlow.Hairclip.F3Ex.Main

/-! R_SAT: the committed premise `hC3` of `hairclip_blowup_finiteFH` is false (own proof, not using `Redux2`).
Witness `c = 46, σ = 14`: `x = σ + c = 60`, `ζ 60 = 0`, Lean's `0⁻¹ = 0`, so `G0` reads `|0 - 1| ≤ 1.95e-14`. -/

namespace CWFlow.Hairclip.RSat
open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.SA CWFlow.Hairclip.Step3.SA.D1

theorem not_cert3 : ¬ Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3 := by
  intro h
  have he : (0 : ℝ) ≤ eR := by unfold eR; norm_num
  have h0 := h.hND1.sliver.G0 46 (by unfold NumD1.X0lo; norm_num) 14
    ⟨by linarith, by unfold NumD1.X0lo; norm_num⟩
  have z : Step3.zeta ((14 : ℝ) + 46) = 0 := Step3.zeta_of_ge (by norm_num)
  have e : sDer 0 (fun σ' => (Step3.zeta (σ' + 46))⁻¹) (Real.log 14) = 0 := by
    simp [sDer, Real.exp_log, z]
  rw [e] at h0
  norm_num at h0

#print axioms not_cert3
end CWFlow.Hairclip.RSat
