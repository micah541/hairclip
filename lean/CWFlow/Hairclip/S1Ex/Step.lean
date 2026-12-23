import CWFlow.Hairclip.S1Ex.Sys

/-!
# S1Ex: the step lemma

Reversed time `t = S − σ`: (Sys) becomes `w′ = −F(w)`, here with the clamped field `G 100`. Near a `C¹` approximation
`P` with defect `|P′ + F(P)| ≤ d`, the componentwise error obeys the rational recursion of the certificate, without
exponentials. Proof by first exit (hand proof: `S1EX_L/LOG.md`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- The algebra of the error equation: bounds of `−(F w − F P)` for `|w − P| ≤ W`, `W 0 ≤ R`. -/
theorem F_sub_le {w p W : E4} {K Pb Q R : ℝ} (hK : |p 0| ≤ K) (hP : |p 2| ≤ Pb) (hQ : |p 3| ≤ Q) (hR : W 0 ≤ R)
    (h : ∀ j, |w j - p j| ≤ W j) :
    |F w 0 - F p 0| ≤ W 1 ∧ |F w 1 - F p 1| ≤ W 2 / 4 ∧ |F w 2 - F p 2| ≤ Q * W 0 + (K + R) * W 3 ∧
      |F w 3 - F p 3| ≤ Pb * W 0 + (K + R) * W 2 := by
  have hw : |w 0| ≤ K + R := by
    have e : w 0 = p 0 + (w 0 - p 0) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hK ((h 0).trans hR))
  have pr : ∀ {x y u v : ℝ}, |x| ≤ u → |y| ≤ v → |x * y| ≤ u * v := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  refine ⟨h 1, ?_, ?_, ?_⟩
  · have e : F w 1 - F p 1 = (w 2 - p 2) / 4 := by simp only [F_1]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (h 2) (by norm_num)
  · have e : F w 2 - F p 2 = -(p 3 * (w 0 - p 0) + w 0 * (w 3 - p 3)) := by simp only [F_2]; ring
    rw [e, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (pr hQ (h 0)) (pr hw (h 3)))
  · have e : F w 3 - F p 3 = p 2 * (w 0 - p 0) + w 0 * (w 2 - p 2) := by simp only [F_3]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (pr hP (h 0)) (pr hw (h 2)))

/-- **The step lemma.** -/
theorem step_lemma {w P P' : ℝ → E4} {a h K Pb Q R : ℝ} {E W d : E4} (hh : 0 ≤ h)
    (hw : ∀ t ∈ Icc a (a + h), HasDerivWithinAt w (-(G 100 (w t))) (Icc a (a + h)) t)
    (hP : ∀ t ∈ Icc a (a + h), HasDerivWithinAt P (P' t) (Icc a (a + h)) t)
    (hd : ∀ t ∈ Icc a (a + h), ∀ j, |P' t j + F (P t) j| ≤ d j)
    (hK : ∀ t ∈ Icc a (a + h), |P t 0| ≤ K) (hPb : ∀ t ∈ Icc a (a + h), |P t 2| ≤ Pb)
    (hQ : ∀ t ∈ Icc a (a + h), |P t 3| ≤ Q) (h99 : ∀ t ∈ Icc a (a + h), ∀ j, |P t j| ≤ 99)
    (hW0 : ∀ j, 0 < W j) (hR : W 0 ≤ R) (hW1 : ∀ j, W j ≤ 1) (hE : ∀ j, |w a j - P a j| ≤ E j)
    (h0 : E 0 + h * (W 1 + d 0) < W 0) (h1 : E 1 + h * (W 2 / 4 + d 1) < W 1)
    (h2 : E 2 + h * (Q * W 0 + (K + R) * W 3 + d 2) < W 2)
    (h3 : E 3 + h * (Pb * W 0 + (K + R) * W 2 + d 3) < W 3) :
    ∀ t ∈ Icc a (a + h), ∀ j, |w t j - P t j| < W j := by
  by_contra hcon
  push Not at hcon
  have hab : a ≤ a + h := by linarith
  have haI : a ∈ Icc a (a + h) := ⟨le_rfl, hab⟩
  have hwc : ContinuousOn w (Icc a (a + h)) := fun t ht => (hw t ht).continuousWithinAt
  have hPc : ContinuousOn P (Icc a (a + h)) := fun t ht => (hP t ht).continuousWithinAt
  have hec : ∀ j, ContinuousOn (fun t => |w t j - P t j|) (Icc a (a + h)) := fun j =>
    (((continuous_apply j).comp_continuousOn hwc).sub ((continuous_apply j).comp_continuousOn hPc)).abs
  -- the exit set and its first point
  set Z : Set ℝ := ⋃ j, {t ∈ Icc a (a + h) | W j ≤ |w t j - P t j|} with hZ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun j =>
    (hec j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZsub : Z ⊆ Icc a (a + h) := iUnion_subset fun j t ht => ht.1
  obtain ⟨t₁, ht₁, j₁, hj₁⟩ := hcon
  have hZne : Z.Nonempty := ⟨t₁, mem_iUnion.2 ⟨j₁, ht₁, hj₁⟩⟩
  obtain ⟨s, hs, hsmin⟩ := (isCompact_Icc.of_isClosed_subset hZc hZsub).exists_isLeast hZne
  have hsI := hZsub hs
  have hbef : ∀ t ∈ Ico a s, ∀ j, |w t j - P t j| ≤ W j := fun t ht j => by
    by_contra hlt
    push Not at hlt
    have : t ∈ Z := mem_iUnion.2 ⟨j, ⟨ht.1, ht.2.le.trans hsI.2⟩, hlt.le⟩
    exact absurd (hsmin this) (not_le.2 ht.2)
  have hIs : ∀ {t}, t ∈ Ico a s → t ∈ Icc a (a + h) := fun ht => ⟨ht.1, ht.2.le.trans hsI.2⟩
  have hdiff : ∀ t ∈ Ico a s, |F (w t) 0 - F (P t) 0| ≤ W 1 ∧ |F (w t) 1 - F (P t) 1| ≤ W 2 / 4 ∧
      |F (w t) 2 - F (P t) 2| ≤ Q * W 0 + (K + R) * W 3 ∧
      |F (w t) 3 - F (P t) 3| ≤ Pb * W 0 + (K + R) * W 2 := fun t ht =>
    F_sub_le (hK t (hIs ht)) (hPb t (hIs ht)) (hQ t (hIs ht)) hR (hbef t ht)
  -- one component: if the derivative of the error is at most `C + d j`, the bound at `s` is strict
  have key : ∀ (j : Fin 4) (C : ℝ), (∀ t ∈ Ico a s, |F (w t) j - F (P t) j| ≤ C) → 0 ≤ C →
      E j + h * (C + d j) < W j → |w s j - P s j| < W j := by
    intro j C hC hC0 hlt
    have hd0 : 0 ≤ d j := (abs_nonneg _).trans (hd a haI j)
    have hder : ∀ t ∈ Ico a s, HasDerivWithinAt (fun t => w t j - P t j) (-(G 100 (w t)) j - P' t j) (Ici t) t := by
      intro t ht
      have hn : Icc a (a + h) ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hsI.2⟩
      have e1 := (hasDerivWithinAt_pi.1 (hw t (hIs ht)) j).mono_of_mem_nhdsWithin hn
      have e2 := (hasDerivWithinAt_pi.1 (hP t (hIs ht)) j).mono_of_mem_nhdsWithin hn
      exact e1.sub e2
    have hbd : ∀ t ∈ Ico a s, ‖(-(G 100 (w t)) j - P' t j)‖ ≤ C + d j := by
      intro t ht
      have h100 : ∀ i, |w t i| ≤ 100 := fun i => by
        have e : w t i = P t i + (w t i - P t i) := by ring
        rw [e]
        have := (abs_add_le (P t i) (w t i - P t i)).trans
          (add_le_add (h99 t (hIs ht) i) ((hbef t ht i).trans (hW1 i)))
        linarith
      rw [G_eq h100, Real.norm_eq_abs]
      have e : -(F (w t) j) - P' t j = -((F (w t) j - F (P t) j) + (P' t j + F (P t) j)) := by ring
      rw [e, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add (hC t ht) (hd t (hIs ht) j))
    have hcont : ContinuousOn (fun t => w t j - P t j) (Icc a s) :=
      (((continuous_apply j).comp_continuousOn hwc).sub ((continuous_apply j).comp_continuousOn hPc)).mono
        (Icc_subset_Icc_right hsI.2)
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hbd s ⟨hsI.1, le_rfl⟩
    rw [Real.norm_eq_abs] at hmv
    have h4 : (C + d j) * (s - a) ≤ h * (C + d j) := by
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_left (by linarith [hsI.2]) (by linarith)
    have e : w s j - P s j = (w a j - P a j) + ((w s j - P s j) - (w a j - P a j)) := by ring
    rw [e]
    have := (abs_add_le (w a j - P a j) ((w s j - P s j) - (w a j - P a j)))
    have := hE j
    linarith
  have hKR : 0 ≤ K + R := by
    have := (abs_nonneg _).trans (hK a haI); have := hW0 0; linarith
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ a haI)
  have hP0 : 0 ≤ Pb := (abs_nonneg _).trans (hPb a haI)
  have p0 := hW0 0; have p1 := hW0 1; have p2 := hW0 2; have p3 := hW0 3
  obtain ⟨j, -, hj⟩ := mem_iUnion.1 hs
  have hfin : ∀ j, |w s j - P s j| < W j := by
    intro j
    fin_cases j
    · exact key 0 _ (fun t ht => (hdiff t ht).1) p1.le h0
    · exact key 1 _ (fun t ht => (hdiff t ht).2.1) (by positivity) h1
    · exact key 2 _ (fun t ht => (hdiff t ht).2.2.1) (by positivity) h2
    · exact key 3 _ (fun t ht => (hdiff t ht).2.2.2) (by positivity) h3
  exact absurd hj (not_le.2 (hfin j))

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.step_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.step_lemma
