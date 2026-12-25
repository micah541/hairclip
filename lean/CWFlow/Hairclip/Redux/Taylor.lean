import CWFlow.Hairclip.Prelude

/-!
# REDUX, review R_LEAN23 F-2: bounds `|f α| ≤ C|α|` from finite statements

A field `|f(α)| ≤ C|α|` with `f(0) = 0` is an equality at `α = 0`, so no enclosure of the two sides decides it. The finite
statements below do not vanish at `0`; they are what the programs evaluate.

* `abs_le_of_deriv`: `|f′(β)| ≤ C` on `|β| ≤ A`;
* `abs_le_of_taylor2`: `|f′(0) + (α/2) f″(β)| ≤ C` for `|α|, |β| ≤ A` (sharper: first order in `A` is kept).
* `remainder2`: `f(1) − f(0) − f′(0) = f″(ξ)/2`, `ξ ∈ (0,1)` (the cubic remainder fields).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Redux

/-- **Mean value form.** -/
theorem abs_le_of_deriv {f : ℝ → ℝ} {A C : ℝ} (h0 : f 0 = 0) (hd : ∀ β, |β| ≤ A → DifferentiableAt ℝ f β)
    (hC : ∀ β, |β| ≤ A → |deriv f β| ≤ C) {α : ℝ} (hα : |α| ≤ A) : |f α| ≤ C * |α| := by
  have hmem : ∀ β ∈ Icc (-A) A, |β| ≤ A := fun β hβ => abs_le.2 hβ
  have hA : 0 ≤ A := (abs_nonneg α).trans hα
  have := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le (f := f) (C := C)
    (fun β hβ => hd β (hmem β hβ)) (fun β hβ => by simpa using hC β (hmem β hβ))
    (show (0 : ℝ) ∈ Icc (-A) A from ⟨by linarith, hA⟩) (abs_le.1 hα)
  simpa [h0] using this

/-- Second order expansion of `f` at `0`, with explicit first and second derivatives, `β` between `0` and `α`. -/
theorem exists_taylor2 {f f' f'' : ℝ → ℝ} {A : ℝ} (h1 : ∀ β, |β| ≤ A → HasDerivAt f (f' β) β)
    (h2 : ∀ β, |β| ≤ A → HasDerivAt f' (f'' β) β) {α : ℝ} (hα : |α| ≤ A) :
    ∃ β, |β| ≤ |α| ∧ f α - f 0 = α * (f' 0 + α / 2 * f'' β) := by
  rcases eq_or_ne α 0 with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  -- Cauchy's mean value argument for `g t = f α − f t − (α − t) f' t − K (α − t)²`, `g 0 = g α = 0`
  set K : ℝ := (f α - f 0 - α * f' 0) / α ^ 2 with hK
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hne
  set g : ℝ → ℝ := fun t => f (α * t) + (α - α * t) * f' (α * t) + K * (α - α * t) ^ 2 with hg
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, |α * t| ≤ |α| := by
    intro t ht
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (α * (α - α * t) * (f'' (α * t) - 2 * K)) t := by
    intro t ht
    have hs : HasDerivAt (fun t : ℝ => α * t) α t := by simpa using (hasDerivAt_id t).const_mul α
    have a1 := (h1 _ ((hmem t ht).trans hα)).comp t hs
    have a2 := (h2 _ ((hmem t ht).trans hα)).comp t hs
    have a3 := hs.const_sub α
    have := (a1.add (a3.mul a2)).add ((a3.pow 2).const_mul K)
    refine this.congr_deriv ?_
    simp only [Function.comp]
    push_cast; ring
  have g0 : g 0 = f α := by
    simp only [hg, hK, mul_zero, sub_zero]; field_simp; ring
  have g1 : g 1 = f α := by simp only [hg, mul_one, sub_self]; ring
  obtain ⟨t, ht, hts⟩ := exists_hasDerivAt_eq_zero (f := g) (a := 0) (b := 1) one_pos
    (fun t ht => (hgd t ht).continuousAt.continuousWithinAt) (by rw [g0, g1]) (fun t ht => hgd t (Ioo_subset_Icc_self ht))
  refine ⟨α * t, hmem t (Ioo_subset_Icc_self ht), ?_⟩
  have h3 : α * (α - α * t) ≠ 0 := by
    have : (1 - t) ≠ 0 := by linarith [ht.2]
    rw [show α * (α - α * t) = α ^ 2 * (1 - t) by ring]; exact mul_ne_zero hα2 this
  have h4 : f'' (α * t) = 2 * K := by
    rcases mul_eq_zero.1 hts with h | h
    · exact absurd h h3
    · linarith
  rw [h4, hK]; field_simp; ring

/-- **Second order form.** -/
theorem abs_le_of_taylor2 {f f' f'' : ℝ → ℝ} {A C : ℝ} (h0 : f 0 = 0) (h1 : ∀ β, |β| ≤ A → HasDerivAt f (f' β) β)
    (h2 : ∀ β, |β| ≤ A → HasDerivAt f' (f'' β) β)
    (hC : ∀ α β, |α| ≤ A → |β| ≤ A → |f' 0 + α / 2 * f'' β| ≤ C) {α : ℝ} (hα : |α| ≤ A) : |f α| ≤ C * |α| := by
  obtain ⟨β, hβ, e⟩ := exists_taylor2 h1 h2 hα
  rw [h0, sub_zero] at e
  rw [e, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC α β hα (hβ.trans hα)) (abs_nonneg _)

/-- **The remainder in the `u`-direction**: `f(1) − f(0) − f′(0) = f″(ξ)/2`. -/
theorem remainder2 {f f' f'' : ℝ → ℝ} (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t) :
    ∃ ξ ∈ Icc (-1 : ℝ) 1, f 1 - f 0 - f' 0 = f'' ξ / 2 := by
  obtain ⟨β, hβ, e⟩ := exists_taylor2 (A := 1) (fun β hβ => h1 β (abs_le.1 hβ)) (fun β hβ => h2 β (abs_le.1 hβ))
    (α := 1) (by norm_num)
  exact ⟨β, abs_le.1 (hβ.trans (by norm_num)), by linarith⟩

/-- info: 'CWFlow.Hairclip.Redux.abs_le_of_taylor2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_le_of_taylor2

end CWFlow.Hairclip.Redux
