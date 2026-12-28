import CWFlow.Hairclip.Cert4Split.Glue

/-!
# Convention checks for the split premises (unit CERT4S)

* `gauge_X0Curve`: `Γ₀(b₂)` is in the gauge with exactly `(L₀, th0 b₂)` and `a = id`: the data of `P1Sol` are those of `X0Curve`.
* `P1Gauge.tangent_pi`: in the gauge the tangent at the tip parameter `π` is `+i` (at `0` it is `-i`: `P1Gauge.tangent_zero`).
* `end96_centre`: the end set contains its centre (`End96` is satisfiable).
-/

open Set Real Function
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1

theorem gauge_X0Curve (b2 : ℝ) : P1Gauge (X0Curve b2) (L0_q : ℝ) (th0 b2) id where
  L_pos := L0_pos
  a_smooth := contDiff_id
  a_pos θ := by simp
  a_odd θ := rfl
  a_period θ := rfl
  th_smooth := contDiff_th0 b2
  th_odd := th0_neg b2
  th_periodic := th0_periodic b2
  tangent θ := by
    have h := hasDerivAt_X0Curve b2 θ
    rw [deriv_id, mul_one]
    convert h using 3
    unfold unitCis theta0 phi0
    simp only [id]
    congr 3
    ring

theorem P1Gauge.tangent_zero {c : ℝ → ℂ} {L : ℝ} {th a : ℝ → ℝ} (h : P1Gauge c L th a) :
    deriv c 0 = ((L / (2 * π) * deriv a 0 : ℝ) : ℂ) * (-Complex.I) := by
  have h0 : th 0 = 0 := by have := h.th_odd 0; rw [neg_zero] at this; linarith
  rw [(h.tangent 0).deriv, h.a_pi.1, h0]
  congr 1
  rw [show -(π / 2) + (0 + 0) = -(π / 2) by ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp
  · rw [Complex.exp_ofReal_mul_I_im]; simp

theorem P1Gauge.tangent_pi {c : ℝ → ℂ} {L : ℝ} {th a : ℝ → ℝ} (h : P1Gauge c L th a) :
    deriv c π = ((L / (2 * π) * deriv a π : ℝ) : ℂ) * Complex.I := by
  have h0 : th π = 0 := by
    have h1 := h.th_periodic (-π)
    rw [show -π + 2 * π = π by ring, h.th_odd π] at h1
    linarith
  rw [(h.tangent π).deriv, h.a_pi.2, h0]
  congr 1
  rw [show -(π / 2) + (π + 0) = π / 2 by ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp
  · rw [Complex.exp_ofReal_mul_I_im]; simp

theorem end96_centre : End96 (L96_lo_q : ℝ) thbar96 where
  len := by
    refine ⟨le_rfl, ?_⟩
    have h : L96_lo_q ≤ L96_hi_q := by decide +kernel
    exact_mod_cast h
  ball j α := by
    have h0 : (fun β => thbar96 β - thbar96 β) = fun _ => (0 : ℝ) := funext fun β => sub_self _
    have he : (0 : ℚ) ≤ e96 j := by fin_cases j <;> norm_num [e96]
    rw [h0, iteratedDeriv_const]
    split_ifs <;> simpa using (by exact_mod_cast he : (0 : ℝ) ≤ (e96 j : ℝ))

/-- info: 'CWFlow.Hairclip.Cert4Split.gauge_X0Curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gauge_X0Curve
/-- info: 'CWFlow.Hairclip.Cert4Split.P1Gauge.tangent_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P1Gauge.tangent_pi
/-- info: 'CWFlow.Hairclip.Cert4Split.end96_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms end96_centre

end CWFlow.Hairclip.Cert4Split
