import CWFlow.Hairclip.S1Fine.Final

/-!
# S1Fine: the values `k(0)`, `p(0)` of `S1`, to about `10⁻¹⁸`
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.S1Fine

open S1Ex

/-- One coordinate of the mean of the two runs near `τ₀`. -/
theorem mean_val {a c : Pol} {s M : ℤ} (hs : evB (sum1 a c) T0 (2 ^ 80) s (s + 1) = true)
    (ha : compB (padd (der 1 a) [-0]) T0 (2 ^ 60) (2 ^ 80) M = true)
    (hc : compB (padd (der 1 c) [-0]) T0 (2 ^ 60) (2 ^ 80) M = true) {τ : ℝ}
    (hτ : |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)| ≤ ((2 ^ 60 : ℤ) : ℝ) / ((2 ^ 80 : ℤ) : ℝ)) :
    |(evalR a τ / B + evalR c τ / B) / 2 - (s : ℝ) / (2 * B)| ≤ (1 + M * |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)|) / B := by
  have hB := B_pos
  have h1 := mix_le (δ := 1 / 2) (by norm_num) (by norm_num) (lin_pol d80 ha hτ) (lin_pol d80 hc hτ)
  rw [max_self] at h1
  obtain ⟨s1, s2⟩ := evB_sound hs
  rw [sum1, evalR_padd] at s1 s2
  push_cast at s1 s2 h1 hτ ⊢
  have h2 := abs_le.1 h1
  have h3 := mul_nonneg ((abs_nonneg _).trans ((lin_pol d80 ha (by push_cast; exact hτ)).trans le_rfl)) zero_le_one
  have e : (evalR a τ / B + evalR c τ / B) / 2 - (s : ℝ) / (2 * B) = ((evalR a τ + evalR c τ - s) / 2) / B := by
    field_simp
  rw [e, abs_div, abs_of_pos hB]
  refine div_le_div_of_nonneg_right ?_ hB.le
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

theorem tip_vals {S : Shrinker} (h : S1Facts Tail.TailSet S) :
    |S.k 0 - (sk : ℝ) / (2 * B)| ≤ 4.0e-19 ∧ |S.p 0 - (sp : ℝ) / (2 * B)| ≤ 1.1e-18 := by
  have hB := B_pos
  have f := fine_of_facts h
  have hsig := abs_le.1 h.sig
  have hSx : Sx = 3375 / 128 := rfl
  obtain ⟨Q, hQ, q0, q2⟩ : ∃ Q, Rad[114]? = some Q ∧ vR Q 0 ≤ 3.98e-19 ∧ vR Q 2 ≤ 1.09e-18 :=
    ⟨_, rfl, by rw [vR_0]; norm_num [B], by rw [vR_2]; norm_num [B]⟩
  have t := f.tube 114 _ _ Q last_PM last_PP hQ S.sigmaTip le_rfl
    ⟨by rw [hSx]; push_cast; linarith [hsig.1], by rw [hSx]; push_cast; linarith [hsig.2]⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 8 * (Sx - S.sigmaTip) - (2 * ((114 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hτ] at t
  have hy : |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)| ≤ (DT : ℝ) / 2 ^ 100 := by
    have e : τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ) = -(S.sigmaTip - (Sx - (229 + (T0 : ℝ) / 2 ^ 80) / 8)) * 8 := by
      rw [hτ]; push_cast; ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := mul_le_mul_of_nonneg_right f.sig (by norm_num : (0 : ℝ) ≤ 8)
    refine this.trans (le_of_eq ?_)
    ring
  have hy' : |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)| ≤ ((2 ^ 60 : ℤ) : ℝ) / ((2 ^ 80 : ℤ) : ℝ) :=
    hy.trans (by norm_num [DT])
  have z0 : prof S S.sigmaTip 0 = S.k 0 := by
    show S.k (S.sigmaTip - S.sigmaTip) = _
    rw [sub_self]
  have z2 : prof S S.sigmaTip 2 = S.p 0 := by
    show S.p (S.sigmaTip - S.sigmaTip) = _
    rw [sub_self]
  have t0 := t 0
  have t2 := t 2
  rw [z0, Pv_0, Pv_0] at t0
  rw [z2, Pv_2, Pv_2] at t2
  have v0 := mean_val sk_ok dkM dkP hy'
  have v2 := mean_val sp_ok dpM dpP hy'
  have w0 : (1 + (Mk : ℝ) * |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)|) / B ≤ 1e-24 := by
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ Mk by norm_num [Mk])
    refine (add_le_add_right this 1).trans ?_
    norm_num [Mk, DT, B]
  have w2 : (1 + (Mp : ℝ) * |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)|) / B ≤ 1e-24 := by
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ Mp by norm_num [Mp])
    refine (add_le_add_right this 1).trans ?_
    norm_num [Mp, DT, B]
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add t0 (v0.trans w0)).trans (by linarith))
  · exact (abs_sub_le _ _ _).trans ((add_le_add t2 (v2.trans w2)).trans (by linarith))

theorem S1_tip : |S1.k 0 - (sk : ℝ) / (2 * B)| ≤ 4.0e-19 ∧ |S1.p 0 - (sp : ℝ) / (2 * B)| ≤ 1.1e-18 := tip_vals S1_facts

end CWFlow.Hairclip.S1Fine

/-- info: 'CWFlow.Hairclip.S1Fine.S1_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Fine.S1_tip
