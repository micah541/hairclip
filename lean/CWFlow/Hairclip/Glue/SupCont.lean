import CWFlow.Hairclip.Glue.BootstrapInst

/-!
# B-M1: continuity in a parameter of the clipped supremum `supR`

`SCOPE_REG_CONT_SLOPE.md`, B-M1. Pure real analysis, used later (`Glue/ContTip.lean`) for `cont_left`/`cont_right`.

Deviations from the sketch in the scope document (all weakenings of hypotheses, i.e. stronger lemmas):
* `supR_Icc_continuousOn`: `a ≤ b`, `c ≤ d` are not needed (empty `Icc` gives the constant `0`) and are dropped.
* `supR_Ico_eq_Icc` needs `c < d` (for `c = d` the left side is `0` and the right side is `min (f c) 2`).
* `supR_moving_continuousOn`: `a ≤ b` is not needed and is dropped.
-/

namespace CWFlow.Hairclip.Glue

open Set

theorem supR_bddAbove {X : Type*} (s : Set X) (f : X → ℝ) :
    BddAbove (insert (0 : ℝ) ((fun x => min (f x) 2) '' s)) := by
  refine ⟨2, ?_⟩
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · norm_num
  · exact min_le_right _ _

theorem supR_nonneg {X : Type*} (s : Set X) (f : X → ℝ) : 0 ≤ supR s f :=
  le_csSup (supR_bddAbove s f) (Or.inl rfl)

/-- One-sided Lipschitz estimate: `supR s F ≤ supR s G + ε` if `F ≤ G + ε` on `s`. -/
theorem supR_le_supR_add {X : Type*} {s : Set X} {F G : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ s, F x ≤ G x + ε) : supR s F ≤ supR s G + ε := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · linarith [supR_nonneg s G]
  · have h1 : min (F x) 2 ≤ min (G x) 2 + ε := by
      rcases le_total (G x) 2 with hG | hG
      · rw [min_eq_left hG]; exact (min_le_left _ _).trans (h x hx)
      · rw [min_eq_right hG]; linarith [min_le_right (F x) 2]
    have h2 : min (G x) 2 ≤ supR s G := le_csSup (supR_bddAbove s G) (Or.inr ⟨x, hx, rfl⟩)
    linarith

theorem abs_supR_sub_le {X : Type*} {s : Set X} {F G : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ s, |F x - G x| ≤ ε) : |supR s F - supR s G| ≤ ε := by
  rw [abs_le]
  constructor
  · have := supR_le_supR_add (s := s) (F := G) (G := F) hε
      (fun x hx => by have := (abs_le.1 (h x hx)).1; linarith)
    linarith
  · have := supR_le_supR_add (s := s) (F := F) (G := G) hε
      (fun x hx => by have := (abs_le.1 (h x hx)).2; linarith)
    linarith

/-- Uniform-in-`x` continuity of `τ ↦ F τ x` on `J` gives continuity of the capped supremum on `J`. -/
theorem supR_continuousOn_of_unif {X : Type*} {s : Set X} {F : ℝ → X → ℝ} {J : Set ℝ}
    (h : ∀ τ ∈ J, ∀ ε > 0, ∃ δ > 0, ∀ τ' ∈ J, |τ' - τ| < δ → ∀ x ∈ s, |F τ' x - F τ x| ≤ ε) :
    ContinuousOn (fun τ => supR s (F τ)) J := by
  intro τ hτ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h τ hτ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun τ' hτ' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have := abs_supR_sub_le (s := s) (F := F τ') (G := F τ) (ε := ε / 2) (by positivity)
    (hδ' τ' hτ' hd)
  linarith

/-- Continuity of the capped sup over a fixed compact rectangle of a jointly continuous function.
(`a ≤ b`, `c ≤ d` not needed.) -/
theorem supR_Icc_continuousOn {F : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ => supR (Icc c d) fun x => F (τ, x)) (Icc a b) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hF
  refine supR_continuousOn_of_unif (F := fun τ x => F (τ, x)) ?_
  intro τ hτ ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun τ' hτ' hd x hx => ?_⟩
  have hd' : dist ((τ', x) : ℝ × ℝ) (τ, x) < δ := by
    rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq]
    exact max_lt hd hδ
  have := hδ' _ ⟨hτ', hx⟩ _ ⟨hτ, hx⟩ hd'
  rw [Real.dist_eq] at this
  exact this.le

/-- For `f` continuous on `[c, d]`, `c < d`, the capped sups over `[c, d)` and `[c, d]` agree. -/
theorem supR_Ico_eq_Icc {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (hf : ContinuousOn f (Icc c d)) :
    supR (Ico c d) f = supR (Icc c d) f := by
  apply le_antisymm
  · apply csSup_le_csSup (supR_bddAbove _ _) (insert_nonempty _ _)
    exact insert_subset_insert (image_mono Ico_subset_Icc_self)
  · apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact supR_nonneg _ _
    · rcases hx.2.eq_or_lt with rfl | hxd
      · -- the endpoint `x = d` lies in the closure of the image of `Ico c d`
        have hg : ContinuousWithinAt (fun x => min (f x) 2) (Ico c x) x :=
          (((continuous_id.min continuous_const).comp_continuousOn hf) x ⟨hx.1, le_rfl⟩).mono Ico_subset_Icc_self
        have hcl : x ∈ closure (Ico c x) := by rw [closure_Ico hcd.ne]; exact ⟨hcd.le, le_rfl⟩
        have hmem := hg.mem_closure_image hcl
        have hsub : closure ((fun x => min (f x) 2) '' Ico c x) ⊆
            Iic (supR (Ico c x) f) := by
          apply closure_minimal _ isClosed_Iic
          rintro _ ⟨y, hy, rfl⟩
          exact le_csSup (supR_bddAbove _ _) (Or.inr ⟨y, hy, rfl⟩)
        exact hsub hmem
      · exact le_csSup (supR_bddAbove _ _) (Or.inr ⟨x, ⟨hx.1, hxd⟩, rfl⟩)

/-- Moving half-open upper endpoint `Yb τ` (continuous), integrand jointly continuous on the closed slab
`{(τ, y) | τ ∈ [a, b], y ∈ [y₀, Yb τ]}`. -/
theorem supR_moving_continuousOn {g : ℝ × ℝ → ℝ} {Yb : ℝ → ℝ} {a b y₀ : ℝ}
    (hYc : ContinuousOn Yb (Icc a b)) (hY : ∀ τ ∈ Icc a b, y₀ < Yb τ)
    (hg : ContinuousOn g {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc y₀ (Yb p.1)}) :
    ContinuousOn (fun τ => supR {y | y₀ ≤ y ∧ y < Yb τ} fun y => g (τ, y)) (Icc a b) := by
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, y₀ + p.2 * (Yb p.1 - y₀)) with hφ
  set G : ℝ × ℝ → ℝ := fun p => g (φ p) with hG
  have hφc : ContinuousOn φ (Icc a b ×ˢ Icc (0:ℝ) 1) := by
    refine continuousOn_fst.prodMk ?_
    refine continuousOn_const.add (continuousOn_snd.mul ?_)
    exact (hYc.comp continuousOn_fst (fun p hp => hp.1)).sub continuousOn_const
  have hmaps : MapsTo φ (Icc a b ×ˢ Icc (0:ℝ) 1)
      {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc y₀ (Yb p.1)} := by
    rintro ⟨τ, s⟩ ⟨hτ, hs⟩
    have h := hY τ hτ
    refine ⟨hτ, ?_, ?_⟩
    · simp only [hφ]; nlinarith [hs.1, mul_nonneg hs.1 (sub_nonneg.2 h.le)]
    · simp only [hφ]; nlinarith [hs.2, mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h.le)]
  have hGc : ContinuousOn G (Icc a b ×ˢ Icc (0:ℝ) 1) := hg.comp hφc hmaps
  have key := supR_Icc_continuousOn (c := 0) (d := 1) hGc
  refine key.congr (fun τ hτ => ?_)
  have hpos := sub_pos.2 (hY τ hτ)
  have hset : {y | y₀ ≤ y ∧ y < Yb τ} =
      (fun s => y₀ + s * (Yb τ - y₀)) '' Ico (0:ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(y - y₀) / (Yb τ - y₀), ⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_⟩
      · rw [div_lt_one hpos]; linarith
      · simp only; field_simp; ring
    · rintro ⟨s, hs, rfl⟩
      constructor
      · nlinarith [hs.1, mul_nonneg hs.1 hpos.le]
      · nlinarith [hs.2, mul_pos (sub_pos.2 hs.2) hpos]
  have hcont : ContinuousOn (fun s => G (τ, s)) (Icc (0:ℝ) 1) :=
    hGc.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hτ, hs⟩)
  show supR _ _ = supR (Icc (0:ℝ) 1) (fun s => G (τ, s))
  rw [← supR_Ico_eq_Icc zero_lt_one hcont, hset]
  simp only [supR, Set.image_image, hG, hφ]

/-- info: 'CWFlow.Hairclip.Glue.supR_continuousOn_of_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supR_continuousOn_of_unif

/-- info: 'CWFlow.Hairclip.Glue.supR_Icc_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supR_Icc_continuousOn

/-- info: 'CWFlow.Hairclip.Glue.supR_Ico_eq_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supR_Ico_eq_Icc

/-- info: 'CWFlow.Hairclip.Glue.supR_moving_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supR_moving_continuousOn

end CWFlow.Hairclip.Glue
