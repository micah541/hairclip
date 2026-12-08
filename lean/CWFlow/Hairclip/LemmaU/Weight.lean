import CWFlow.Hairclip.Defs2Far

/-!
# Lemma U, M1: facts about the weight `Ψ_ρ` (`SCOPE_LEMMA_U.md` §4, M1)

Support of `PsiU` (`lemmaU_v44.tex:102`), the lower bounds `D, φ ≥ 1`, and the window lower bound
`Ψ_ρ ≥ w_min = 0.73492` on `{y ≥ 56, r ≤ r_χ λ₁, s − s_ρ ∈ [0, ℓ₁]}` (`lemmaU_v44.tex:93`).
`w_min ≤ W(σ)` on `[0, ℓ₁]` uses `e^{6/5} ≥ 3.3201` (a Taylor partial sum) and the convexity of the
denominator of `W` (`Q(0) = Q(ℓ₁)`). The weight definition is `Step3.PsiU` of `Defs2Far`.
-/

open Set Real

namespace CWFlow.Hairclip

namespace Step3

namespace LemmaU

/-- `w_min = 0.73492` (`lemmaU_v44.tex:93`; certificate `launch.wmin = 0.7349215962…`). -/
noncomputable def wminU : ℝ := 73492 / 100000

theorem DU_ge_one (s : ℝ) : 1 ≤ DU s := by
  unfold DU gU
  have := Real.exp_pos (-(4 * s))
  nlinarith

theorem phiU_ge_one (s : ℝ) : 1 ≤ phiU s := by
  unfold phiU
  apply Real.one_le_exp
  unfold Kb
  have := Real.exp_pos (-s)
  positivity

/-- `e^{6/5} ≥ 3.3201` (true value `3.3201169…`). -/
theorem exp_six_fifths_ge : (3.3201 : ℝ) ≤ Real.exp (6 / 5) := by
  have h := Real.sum_le_exp_of_nonneg (x := 6 / 5) (by norm_num) 11
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_four_ell1 : Real.exp (4 * ell1) = 81 / 16 := by
  unfold ell1
  rw [← Real.exp_log (show (0 : ℝ) < 81 / 16 by norm_num)]
  congr 1
  have : (81 / 16 : ℝ) = (3 / 2) ^ 4 := by norm_num
  rw [this, Real.log_pow]; push_cast; ring

/-- `W` in terms of `c = e^{−6/5}` and `x = e^{4σ}`. -/
theorem WU_eq (σ : ℝ) :
    WU σ = (Real.exp (-(6 / 5)) / Real.exp (4 * σ) + 1 + Real.exp (-(6 / 5)) * (16 / 81) * Real.exp (4 * σ))⁻¹ := by
  unfold WU
  congr 1
  have e1 : Real.exp (-(4 * (σ + 3 / 10))) = Real.exp (-(6 / 5)) / Real.exp (4 * σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e2 : Real.exp (4 * (σ - ell1 - 3 / 10)) = Real.exp (-(6 / 5)) * (16 / 81) * Real.exp (4 * σ) := by
    have : 4 * (σ - ell1 - 3 / 10) = -(6 / 5) + 4 * σ - 4 * ell1 := by ring
    rw [this, Real.exp_sub, Real.exp_add, exp_four_ell1]
    field_simp
  rw [e1, e2]

theorem WU_zero_ge : wminU ≤ WU 0 := by
  rw [WU_eq]
  simp only [mul_zero, Real.exp_zero, div_one, mul_one]
  have hc : Real.exp (-(6 / 5)) ≤ 0.301196 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos (6 / 5)) (by norm_num : (0 : ℝ) < 0.301196)]
    refine le_trans ?_ exp_six_fifths_ge
    norm_num
  unfold wminU
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  have := Real.exp_pos (-(6 / 5))
  nlinarith

theorem WU_ge_wmin {σ : ℝ} (hσ : σ ∈ Icc 0 ell1) : wminU ≤ WU σ := by
  have h0 := WU_zero_ge
  have hx1 : 1 ≤ Real.exp (4 * σ) := Real.one_le_exp (by linarith [hσ.1])
  have hx2 : Real.exp (4 * σ) ≤ 81 / 16 := by
    rw [← exp_four_ell1]; exact Real.exp_le_exp.mpr (by linarith [hσ.2])
  have hc := Real.exp_pos (-(6 / 5))
  set c := Real.exp (-(6 / 5))
  set x := Real.exp (4 * σ)
  have hxp : 0 < x := by linarith
  have hQ : c / x + 1 + c * (16 / 81) * x ≤ c + 1 + c * (16 / 81) := by
    have : c / x + c * (16 / 81) * x ≤ c + c * (16 / 81) := by
      rw [div_add' _ _ _ hxp.ne', div_le_iff₀ hxp]
      nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2))]
    linarith
  have hW0 : WU 0 = (c + 1 + c * (16 / 81))⁻¹ := by
    rw [WU_eq]; simp [c]
  rw [WU_eq]
  refine le_trans h0 ?_
  rw [hW0]
  exact inv_anti₀ (by positivity) hQ

theorem PsiU_eq_zero_of_le (lam1 lam ρ : ℝ) {s : ℝ} (hs : s ≤ Real.log 28) :
    PsiU lam1 lam ρ s = 0 := by
  have : Real.exp s ≤ 28 := by
    calc Real.exp s ≤ Real.exp (Real.log 28) := Real.exp_le_exp.mpr hs
      _ = 28 := Real.exp_log (by norm_num)
  unfold PsiU
  rw [etaU_of_le (Real.exp_pos s) this]
  simp

theorem PsiU_eq_zero_of_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hs : Real.log (379.5 * lam1 / lam) ≤ s) : PsiU lam1 lam ρ s = 0 := by
  have hpos : 0 < 379.5 * lam1 / lam := by positivity
  have h : 379.5 * lam1 / lam ≤ Real.exp s := by
    calc 379.5 * lam1 / lam = Real.exp (Real.log (379.5 * lam1 / lam)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
  have h' : 379.5 * lam1 ≤ lam * Real.exp s := by
    rw [div_le_iff₀ hl] at h; linarith
  unfold PsiU
  rw [chiU_of_ge h1 h']
  simp

theorem PsiU_window_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (h56 : 56 ≤ Real.exp s) (hr : lam * Real.exp s ≤ rChi * lam1)
    (hσ : s - Real.log (ρ / lam) ∈ Icc 0 ell1) : wminU ≤ PsiU lam1 lam ρ s := by
  unfold PsiU
  rw [etaU_of_ge h56, chiU_of_le h1 (by positivity) hr]
  have hW := WU_ge_wmin hσ
  have hD := DU_ge_one s
  have hp := phiU_ge_one s
  have hw : 0 ≤ wminU := by unfold wminU; norm_num
  calc wminU ≤ WU (s - Real.log (ρ / lam)) := hW
    _ = 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * 1 * 1 := by ring
    _ ≤ 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * DU s * phiU s := by
      have := (WU_pos (s - Real.log (ρ / lam))).le
      gcongr

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WU_ge_wmin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WU_ge_wmin

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PsiU_window_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PsiU_window_ge

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PsiU_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PsiU_eq_zero_of_ge

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PsiU_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PsiU_eq_zero_of_le

end LemmaU

end Step3

end CWFlow.Hairclip
