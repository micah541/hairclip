import CWFlow.Hairclip.LemmaU.QHDefs

/-!
# Lemma U, unit QH: `K_jk`, `c₂₂₃`, `c₃₃` from the `Kraw`/`Kz` fields (closed arithmetic, no fields)

The fold of `u_export.py:308–329` (mirror of `g_K.fold`, `GK:220–234`): every cutoff × jet class `Kz_j_X` is reduced by the
box sups of its low indices (`|z₀| ≤ 0.11` on the ramp, `|z₁| ≤ M₁^z = 0.534`, `LU:324–326`) and put into the pair
columns with share `1` (diagonal) or `1/2` (Young); the two classes with three indices `≥ 2` are the cubic classes
`(2,2,2)` (into `c₃₃`, with the S33 foot `W₃₃ C_η/3`, `LU:326, 331`) and `(2,2,3)` (`c₂₂₃`). The fold list is the
export's `notes.K_fold`. `Kf_jk Q` is the true-route value at a record `Q`; `Kf_jk_le` gives `≤ lit_K_jk` from
`NumUHair Q` (all coefficients are nonnegative, so `linarith` suffices).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.NumUHair

def M1zU : ℝ := 267 / 500
def Z0ramp : ℝ := 11 / 100

def Kf_00 (Q : UHairTrue) : ℝ := Q.Kraw_00
def Kf_01 (Q : UHairTrue) : ℝ := Q.Kraw_01
def Kf_10 (Q : UHairTrue) : ℝ := Q.Kraw_10
def Kf_11 (Q : UHairTrue) : ℝ :=
  Q.Kraw_11 + Z0ramp * Q.Kz_1_012 / 2 + M1zU * Q.Kz_1_112 / 2 + M1zU * Q.Kz_1_113 / 2
def Kf_12 (Q : UHairTrue) : ℝ :=
  Q.Kraw_12 + Z0ramp * Q.Kz_1_012 / 2 + M1zU * Q.Kz_1_112 / 2 + M1zU * Q.Kz_1_122
def Kf_13 (Q : UHairTrue) : ℝ := M1zU * Q.Kz_1_113 / 2
def Kf_20 (Q : UHairTrue) : ℝ := Q.Kraw_20
def Kf_21 (Q : UHairTrue) : ℝ := Q.Kraw_21
def Kf_22 (Q : UHairTrue) : ℝ :=
  Q.Kraw_22 + Z0ramp * Q.Kz_2_022 + Z0ramp * Q.Kz_2_023 / 2 + M1zU * Q.Kz_2_122 + M1zU * Q.Kz_2_123 / 2
def Kf_23 (Q : UHairTrue) : ℝ :=
  Q.Kraw_23 + Z0ramp * Q.Kz_2_023 / 2 + M1zU * Q.Kz_2_123 / 2 + M1zU * Q.Kz_2_133
/-- `c₂₂₃` = the `(2,2,3)` class (`LU:327`). -/
def c223f (Q : UHairTrue) : ℝ := Q.Kz_2_223
/-- `c₃₃ = W₃₃ C_η/3 + (2,2,2)` (`LU:326`); `W` = the true-route `W₃₃` (`QHGhat.E_W33`). -/
def c33f (Q : UHairTrue) (W : ℝ) : ℝ := W * Q.C_eta / 3 + Q.Kz_2_222

section
variable {Q : UHairTrue} (h : NumUHair Q)
include h

theorem Kf_00_le : Kf_00 Q ≤ lit_K_00 := by have := h.Kraw_00; unfold Kf_00 lit_K_00; linarith
theorem Kf_01_le : Kf_01 Q ≤ lit_K_01 := by have := h.Kraw_01; unfold Kf_01 lit_K_01; linarith
theorem Kf_10_le : Kf_10 Q ≤ lit_K_10 := by have := h.Kraw_10; unfold Kf_10 lit_K_10; linarith
theorem Kf_11_le : Kf_11 Q ≤ lit_K_11 := by
  have := h.Kraw_11; have := h.Kz_1_012; have := h.Kz_1_112; have := h.Kz_1_113
  unfold Kf_11 lit_K_11 Z0ramp M1zU; linarith
theorem Kf_12_le : Kf_12 Q ≤ lit_K_12 := by
  have := h.Kraw_12; have := h.Kz_1_012; have := h.Kz_1_112; have := h.Kz_1_122
  unfold Kf_12 lit_K_12 Z0ramp M1zU; linarith
theorem Kf_13_le : Kf_13 Q ≤ lit_K_13 := by
  have := h.Kz_1_113; unfold Kf_13 lit_K_13 M1zU; linarith
theorem Kf_20_le : Kf_20 Q ≤ lit_K_20 := by have := h.Kraw_20; unfold Kf_20 lit_K_20; linarith
theorem Kf_21_le : Kf_21 Q ≤ lit_K_21 := by have := h.Kraw_21; unfold Kf_21 lit_K_21; linarith
theorem Kf_22_le : Kf_22 Q ≤ lit_K_22 := by
  have := h.Kraw_22; have := h.Kz_2_022; have := h.Kz_2_023; have := h.Kz_2_122; have := h.Kz_2_123
  unfold Kf_22 lit_K_22 Z0ramp M1zU; linarith
theorem Kf_23_le : Kf_23 Q ≤ lit_K_23 := by
  have := h.Kraw_23; have := h.Kz_2_023; have := h.Kz_2_123; have := h.Kz_2_133
  unfold Kf_23 lit_K_23 Z0ramp M1zU; linarith
theorem c223f_le : c223f Q ≤ lit_c223 := by have := h.Kz_2_223; unfold c223f lit_c223; linarith

theorem c33f_le {W : ℝ} (hW : W ≤ lit_W33) (hW0 : 0 ≤ W) (hC0 : 0 ≤ Q.C_eta) : c33f Q W ≤ lit_c33 := by
  have hC := h.C_eta; have := h.Kz_2_222
  have : W * Q.C_eta ≤ lit_W33 * 13.376 := mul_le_mul hW hC hC0 (hW0.trans hW)
  unfold c33f; unfold lit_W33 lit_c33 at *; linarith

end

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.Kf_22_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kf_22_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.c33f_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c33f_le

end CWFlow.Hairclip.Step3.LemmaU.NumUHair
