import CWFlow.Hairclip.M1Assemble

/-!
# Sonnet S4: concrete headline endgame inequalities

Human-readable numeric consequences of the constants in `M1.hairclipConsts`.
No definitions or statements of existing files are touched.
-/

namespace CWFlow.Hairclip.Sonnet

open CWFlow.Hairclip

theorem Cp_le (Cray Kfar : ℝ) : (M1.hairclipConsts Cray Kfar).Cp ≤ 4.000017e-6 := by
  show (1e-6 : ℝ) / (1 / 4 - 1e-6) ≤ 4.000017e-6
  rw [div_le_iff₀ (by norm_num)]
  norm_num

theorem tip_radius_le (Cray Kfar : ℝ) :
    13.2 + (M1.hairclipConsts Cray Kfar).Cp ≤ 13.200005 := by
  have h := Cp_le Cray Kfar
  linarith

theorem blowup_window_le {lam1 : ℝ} (h0 : 0 ≤ lam1) (h1 : lam1 ≤ 6.75e-5) :
    lam1 ^ 4 / (1 - 4 * (1e-6 : ℝ)) ≤ 2.1e-17 := by
  rw [div_le_iff₀ (by norm_num)]
  have h4 : lam1 ^ 4 ≤ (6.75e-5 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1 4
  have : (6.75e-5 : ℝ) ^ 4 ≤ 2.1e-17 * (1 - 4 * (1e-6 : ℝ)) := by norm_num
  linarith

theorem tip_energy_coeff_ge : (6.782 : ℝ) ^ 2 / 20.53 ≥ 2.24 := by
  rw [ge_iff_le, le_div_iff₀ (by norm_num)]
  norm_num

theorem curv_rate_coeff_ge :
    (6.782 : ℝ) / (20.53 * (1 + 4 * (1e-6 : ℝ)) ^ (1 / 4 : ℝ)) ≥ 0.33 := by
  have hb : (1 + 4 * (1e-6 : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 + (1 / 4 : ℝ) * (4 * 1e-6) := by
    have := rpow_one_add_le_one_add_mul_self (s := 4 * (1e-6 : ℝ)) (by norm_num)
      (p := 1 / 4) (by norm_num) (by norm_num)
    simpa using this
  have hpos : (0 : ℝ) < (1 + 4 * (1e-6 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [ge_iff_le, le_div_iff₀ (by positivity)]
  nlinarith [hb, hpos]

end CWFlow.Hairclip.Sonnet

/-- info: 'CWFlow.Hairclip.Sonnet.curv_rate_coeff_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Sonnet.curv_rate_coeff_ge
