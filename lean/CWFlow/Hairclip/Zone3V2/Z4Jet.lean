import CWFlow.Hairclip.Zone3V2.FrameChangeCore

/-!
# Z4 (v2c), step 4: the ray → cylinder jets at a point and the pointwise bounds

Unit Z4P. `jets_base`: the frame-change jets of `FC.frame_jets` on a small closed neighbourhood of `x` in the base
`[−X, X]`, rewritten with the derivatives **within the base** (`LemmaO.dx`). `jets_bounds`: from the jets, with
`|u| ≤ F`, `|s| ≤ A|c|` (`c + is` the rotation, `A` the axis angle), `(F + A)/(1 − FA) ≤ s_S`:
`|G′| ≤ s_S`, `|G″| ≤ (1 + s_S²)^{3/2} λ|g″|`, `|G‴| ≤ (1 + s_S²)² λ² (|g‴| + 3(|u| + s_S) g″²)`, `D² ≤ 1 + u²`.
No sign assumption on `c` (the member axis may point either way along the ray).
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

theorem iteratedDerivWithin_inter_nhds {G : ℝ → ℝ} {T U : Set ℝ} {x : ℝ} (n : ℕ) (hU : U ∈ 𝓝 x) :
    iteratedDerivWithin n G (T ∩ U) x = iteratedDerivWithin n G T x := by
  simp only [iteratedDerivWithin]
  rw [iteratedFDerivWithin_inter' (mem_nhdsWithin_of_mem_nhds hU)]

/-- **Frame-change jets with derivatives within the base.** -/
theorem jets_base {G X g : ℝ → ℝ} {A B c s lam Xc x δ : ℝ} (hXc : 0 < Xc) (hx : x ∈ Icc (-Xc) Xc)
    (hδ : 0 < δ) (hG : ContDiffOn ℝ 3 G (Icc (-Xc) Xc))
    (hg : ∀ y ∈ Icc (-Xc) Xc, |y - x| ≤ δ → ContDiffAt ℝ 3 g (X y))
    (hX : ∀ y ∈ Icc (-Xc) Xc, X y = A + lam * (c * y - s * G y))
    (hgX : ∀ y ∈ Icc (-Xc) Xc, g (X y) = B + lam * (s * y + c * G y))
    (hcs : c ^ 2 + s ^ 2 = 1) (hlam : lam ≠ 0) :
    derivWithin G (Icc (-Xc) Xc) x * (c + s * deriv g (X x)) = c * deriv g (X x) - s ∧
      (c - s * derivWithin G (Icc (-Xc) Xc) x) * (c + s * deriv g (X x)) = 1 ∧
      iteratedDerivWithin 2 G (Icc (-Xc) Xc) x * (c + s * deriv g (X x)) ^ 3 =
        lam * iteratedDeriv 2 g (X x) ∧
      iteratedDerivWithin 3 G (Icc (-Xc) Xc) x * (c + s * deriv g (X x)) ^ 5 =
        lam ^ 2 * (iteratedDeriv 3 g (X x) * (c + s * deriv g (X x)) - 3 * s * iteratedDeriv 2 g (X x) ^ 2) := by
  set T := Icc (-Xc) Xc
  set U := Icc (x - δ) (x + δ)
  have hU : U ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hSeq : T ∩ U = Icc (max (-Xc) (x - δ)) (min Xc (x + δ)) := Icc_inter_Icc
  have hlt : max (-Xc) (x - δ) < min Xc (x + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
  have hSu : UniqueDiffOn ℝ (T ∩ U) := by rw [hSeq]; exact uniqueDiffOn_Icc hlt
  have hxS : x ∈ T ∩ U := ⟨hx, ⟨by linarith, by linarith⟩⟩
  have J := FC.frame_jets hSu (hG.mono inter_subset_left)
    (fun y hy => hg y hy.1 (abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩))
    (fun y hy => hX y hy.1) (fun y hy => hgX y hy.1) hcs hlam x hxS
  have e1 : derivWithin G (T ∩ U) x = derivWithin G T x := derivWithin_inter hU
  have e2 := iteratedDerivWithin_inter_nhds (G := G) (T := T) 2 hU
  have e3 := iteratedDerivWithin_inter_nhds (G := G) (T := T) 3 hU
  rw [e1, e2, e3] at J
  exact ⟨J.2.1, J.2.2.1, J.2.2.2.1, J.2.2.2.2⟩

/-- **The pointwise bounds from the jets** (sign-free). -/
theorem jets_bounds {c s u D g1 g2 g3 t2 t3 lam A F sS : ℝ} (hDd : D = c + s * u)
    (hcs : c ^ 2 + s ^ 2 = 1) (h1 : g1 * D = c * u - s) (h2 : g2 * D ^ 3 = lam * t2)
    (h3 : g3 * D ^ 5 = lam ^ 2 * (t3 * D - 3 * s * t2 ^ 2)) (hlam : 0 < lam)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hu : |u| ≤ F) (hs : |s| ≤ A * |c|) (hFA : F * A < 1)
    (hsS : (F + A) / (1 - F * A) ≤ sS) :
    |g1| ≤ sS ∧ |g2| ≤ (1 + sS ^ 2) * √(1 + sS ^ 2) * (lam * |t2|) ∧
      |g3| ≤ (1 + sS ^ 2) ^ 2 * (lam ^ 2 * (|t3| + 3 * (|u| + sS) * t2 ^ 2)) ∧ D ^ 2 ≤ 1 + u ^ 2 ∧
      D ≠ 0 := by
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, abs_zero, mul_zero] at hs
    have : s = 0 := abs_nonpos_iff.1 hs
    rw [h0, this] at hcs; norm_num at hcs
  have hcp : 0 < |c| := abs_pos.2 hc0
  have h1FA : 0 < 1 - F * A := by linarith
  -- `|D| ≥ |c|(1 − FA)`
  have hsu : |s * u| ≤ A * |c| * F := by
    rw [abs_mul]; exact mul_le_mul hs hu (abs_nonneg _) (by positivity)
  have hDlo : |c| * (1 - F * A) ≤ |D| := by
    rw [hDd]
    have := abs_sub_abs_le_abs_sub c (-(s * u))
    rw [abs_neg, sub_neg_eq_add] at this
    nlinarith
  have hDp : 0 < |D| := lt_of_lt_of_le (mul_pos hcp h1FA) hDlo
  have hD0 : D ≠ 0 := abs_pos.1 hDp
  -- slope
  have hnum : |c * u - s| ≤ |c| * (F + A) := by
    have h := abs_sub (c * u) s
    rw [abs_mul] at h
    have : |c| * |u| ≤ |c| * F := mul_le_mul_of_nonneg_left hu hcp.le
    nlinarith
  have hg1 : |g1| ≤ sS := by
    have e : |g1| * |D| = |c * u - s| := by rw [← abs_mul, h1]
    have hq : |g1| ≤ (F + A) / (1 - F * A) := by
      rw [le_div_iff₀ h1FA]
      have h3' : |g1| * (|c| * (1 - F * A)) ≤ |g1| * |D| := mul_le_mul_of_nonneg_left hDlo (abs_nonneg _)
      have h4 : |g1| * (1 - F * A) * |c| ≤ (F + A) * |c| := by nlinarith
      exact le_of_mul_le_mul_right h4 hcp
    exact hq.trans hsS
  have hsS0 : 0 ≤ sS := (abs_nonneg _).trans hg1
  -- `(1 + g1²) D² = 1 + u²`
  have hQP : (1 + g1 ^ 2) * D ^ 2 = 1 + u ^ 2 := by
    linear_combination (g1 * D + c * u - s) * h1 + (D + c + s * u) * hDd + (1 + u ^ 2) * hcs
  have hQ : 1 + g1 ^ 2 ≤ 1 + sS ^ 2 := by
    have : g1 ^ 2 ≤ sS ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg1 2
    linarith
  have hD2 : 1 ≤ (1 + sS ^ 2) * D ^ 2 := by
    have : 1 ≤ (1 + g1 ^ 2) * D ^ 2 := by rw [hQP]; nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg D]
  have hD2p : 0 < D ^ 2 := by positivity
  set Q := 1 + sS ^ 2 with hQdef
  have hQp : 0 < Q := by positivity
  refine ⟨hg1, ?_, ?_, ?_, hD0⟩
  · -- `g2² D⁶ = λ² t2²`, `D⁶ Q³ ≥ 1`
    have e : g2 ^ 2 * (D ^ 2) ^ 3 = (lam * t2) ^ 2 := by rw [← h2]; ring
    have hD6 : 1 ≤ Q ^ 3 * (D ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hD2 3
      rw [one_pow, mul_pow] at this; exact this
    have hb : g2 ^ 2 ≤ Q ^ 3 * (lam * t2) ^ 2 := by
      have h0 := mul_le_mul_of_nonneg_left hD6 (sq_nonneg g2)
      have e' : g2 ^ 2 * (Q ^ 3 * (D ^ 2) ^ 3) = Q ^ 3 * (lam * t2) ^ 2 := by rw [← e]; ring
      linarith
    have hR : (Q * √Q * (lam * |t2|)) ^ 2 = Q ^ 3 * (lam * t2) ^ 2 := by
      rw [show (Q * √Q * (lam * |t2|)) ^ 2 = Q ^ 2 * (√Q) ^ 2 * (lam ^ 2 * |t2| ^ 2) by ring,
        Real.sq_sqrt hQp.le, sq_abs]; ring
    rw [← hR] at hb
    rw [← Real.sqrt_sq_eq_abs]
    calc √(g2 ^ 2) ≤ √((Q * √Q * (lam * |t2|)) ^ 2) := Real.sqrt_le_sqrt hb
      _ = Q * √Q * (lam * |t2|) := Real.sqrt_sq (by positivity)
  · -- `g3 D⁴ = λ² (t3 − 3 (s/D) t2²)`, `s (1 + u²) = D (u − g1)`
    have hsig : s * (1 + u ^ 2) = D * (u - g1) := by
      linear_combination h1 - u * hDd
    have hσ : |s / D| ≤ |u| + |g1| := by
      have e : s / D = (u - g1) / (1 + u ^ 2) := by
        rw [div_eq_div_iff hD0 (by positivity)]
        linear_combination hsig
      rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + u ^ 2)]
      have h1u : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
      calc |u - g1| / (1 + u ^ 2) ≤ |u - g1| := div_le_self (abs_nonneg _) h1u
        _ ≤ |u| + |g1| := abs_sub _ _
    have hsD : s / D * D = s := div_mul_cancel₀ s hD0
    have e4 : g3 * D ^ 4 = lam ^ 2 * (t3 - 3 * (s / D) * t2 ^ 2) := by
      have e5 : lam ^ 2 * (t3 - 3 * (s / D) * t2 ^ 2) * D = lam ^ 2 * (t3 * D - 3 * s * t2 ^ 2) := by
        linear_combination (-3 * lam ^ 2 * t2 ^ 2) * hsD
      apply mul_right_cancel₀ hD0
      rw [e5, ← h3]; ring
    have hrhs : |lam ^ 2 * (t3 - 3 * (s / D) * t2 ^ 2)| ≤ lam ^ 2 * (|t3| + 3 * (|u| + sS) * t2 ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : |s / D| ≤ |u| + sS := hσ.trans (by linarith)
      have h6 : |3 * (s / D) * t2 ^ 2| = 3 * |s / D| * t2 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_nonneg (sq_nonneg t2)]
      have h7 : 3 * |s / D| * t2 ^ 2 ≤ 3 * (|u| + sS) * t2 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t2)
      calc |t3 - 3 * (s / D) * t2 ^ 2| ≤ |t3| + |3 * (s / D) * t2 ^ 2| := abs_sub _ _
        _ ≤ |t3| + 3 * (|u| + sS) * t2 ^ 2 := by rw [h6]; linarith
    have hD4 : 1 ≤ Q ^ 2 * (D ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hD2 2
      rw [one_pow, mul_pow] at this; exact this
    have hg3D : |g3| * (D ^ 2) ^ 2 ≤ lam ^ 2 * (|t3| + 3 * (|u| + sS) * t2 ^ 2) := by
      have : |g3| * (D ^ 2) ^ 2 = |g3 * D ^ 4| := by
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ D ^ 4 by positivity)]; ring
      rw [this, e4]; exact hrhs
    set R := lam ^ 2 * (|t3| + 3 * (|u| + sS) * t2 ^ 2)
    calc |g3| ≤ |g3| * (Q ^ 2 * (D ^ 2) ^ 2) := le_mul_of_one_le_right (abs_nonneg _) hD4
      _ = Q ^ 2 * (|g3| * (D ^ 2) ^ 2) := by ring
      _ ≤ Q ^ 2 * R := mul_le_mul_of_nonneg_left hg3D (sq_nonneg Q)
  · nlinarith [sq_nonneg (g1 * D)]

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.jets_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jets_bounds
/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.jets_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jets_base

end CWFlow.Hairclip.Zone3V2.Z4
