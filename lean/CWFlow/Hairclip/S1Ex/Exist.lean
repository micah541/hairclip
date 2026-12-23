import CWFlow.Hairclip.S1Ex.Finite

/-!
# S1Ex: existence of the solution with `m = q = 0` at the tip, for each truncation length

`exists_LSol`: from the far-field family on `[S, L]` to a solution of (Sys) on `[s, L]` with all the bounds of `LSol`.
Steps: the reversed solutions started from `U ε S`; the abstract zero `ivt_zero`; gluing at `σ = S`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- The sign of `m` at the zero of `q`, from the values at an approximate zero. -/
theorem sign_m {w : ℝ → E4} (h : LastR w) {t t' η : ℝ} (ht : t ∈ J) (ht' : t' ∈ J) (h0 : w t 3 = 0)
    (hη : |w t' 3| ≤ η) : |w t 1 - w t' 1| ≤ η / (27 / 10) := by
  have := h.lm t' ht' t ht
  rw [one_mul] at this
  exact this.trans (h.near ht ht' h0 hη)

/-- **The zero, for one truncation length.** -/
theorem exists_tip {𝒞 : Set (ℝ × ℝ × E4)} {L : ℝ} {U : ℝ → ℝ → E4} (hU : TailFamily 𝒞 L U) :
    ∃ ε ∈ Icc em ep, ∃ w : ℝ → E4, IsW w TT ∧ w 0 = U ε Sx ∧ InTube PM Data.Ew4 w ∧
      ∃ t ∈ J, w t 1 = 0 ∧ w t 3 = 0 := by
  have hB := B_pos
  choose W hW0 hW using fun ε => exists_W (U ε Sx)
  have hwide : ∀ ε ∈ Icc em ep, InTube PM Data.Ew4 (W ε) := fun ε hε =>
    inTube_of_run (hW ε) defs_PM joins_PM run_Ww length_PM end_Ww head_PM fun j => by
      rw [hW0]; exact start_wide hU ε hε j
  have hlast : ∀ ε ∈ Icc em ep, LastR (W ε) := fun ε hε => lastR_of_tube (hW ε) (hwide ε hε)
  have htm : InTube PM Data.Em4 (W em) :=
    inTube_of_run (hW em) defs_PM joins_PM run_Wm length_PM end_Wm head_PM fun j => by
      rw [hW0]; exact start_m hU j
  have htp : InTube PP Data.Ep4 (W ep) :=
    inTube_of_run (hW ep) defs_PP joins_PP run_Wp length_PP end_Wp head_PP fun j => by
      rw [hW0]; exact start_p hU j
  have hzero : ∃ ε ∈ Icc em ep, ∃ t ∈ Icc (57 / 2 : ℝ) (115 / 4), W ε t 1 = 0 ∧ W ε t 3 = 0 := by
    refine ivt_zero (c := 27 / 10) em_le_ep (by norm_num) (by norm_num) (fun ε hε => (hlast ε hε).cont) ?_
      (fun ε hε => (hlast ε hε).left) (fun ε hε => (hlast ε hε).right) (fun ε hε => (hlast ε hε).slope) ?_ ?_
    · intro ε₀ hε₀ η hη
      have hK : 0 < Real.exp (KG 100 * TT) := Real.exp_pos _
      have := Metric.tendsto_nhds.1 (hU.cont ε₀ hε₀) (η / Real.exp (KG 100 * TT)) (by positivity)
      filter_upwards [this] with ε hε t ht
      refine ((hW ε).dist_le (hW ε₀) t (J_sub ht)).trans_lt ?_
      rw [hW0, hW0]
      exact (lt_div_iff₀ hK).1 hε
    · intro t ht h0
      have q1 := at_tip last_PM htm tm_mem tau_tm 3 (fun τ => rfl) tip_qM
      have m1 := at_tip last_PM htm tm_mem tau_tm 1 (fun τ => rfl) tip_mM
      have e3 := Em4_le 3
      have e1 := Em4_le 1
      have hq : |W em tm 3| ≤ 1.2e-18 := by
        rw [abs_le]
        constructor
        · refine le_trans ?_ q1.1
          have : -(1e-19 : ℝ) ≤ ((-106269995085189245356744409 : ℤ) : ℝ) / B := by norm_num [B]
          linarith
        · refine q1.2.trans ?_
          have : ((-106269995085189245356744408 : ℤ) : ℝ) / B ≤ 0 := by norm_num [B]
          linarith
      have := abs_le.1 (sign_m (hlast em (left_mem_Icc.2 em_le_ep)) ht tm_mem h0 hq)
      have h5 : (6.6e-16 : ℝ) ≤ ((943560510548935635358430930895 : ℤ) : ℝ) / B := by norm_num [B]
      linarith [this.1, m1.1]
    · intro t ht h0
      have q1 := at_tip last_PP htp tp_mem tau_tp 3 (fun τ => rfl) tip_qP
      have m1 := at_tip last_PP htp tp_mem tau_tp 1 (fun τ => rfl) tip_mP
      have e3 := Ep4_le 3
      have e1 := Ep4_le 1
      have hq : |W ep tp 3| ≤ 1.2e-18 := by
        rw [abs_le]
        constructor
        · refine le_trans ?_ q1.1
          have : -(1e-19 : ℝ) ≤ ((-24181052133569222013378988 : ℤ) : ℝ) / B := by norm_num [B]
          linarith
        · refine q1.2.trans ?_
          have : ((-24181052133569222013378987 : ℤ) : ℝ) / B ≤ 0 := by norm_num [B]
          linarith
      have := abs_le.1 (sign_m (hlast ep (right_mem_Icc.2 em_le_ep)) ht tp_mem h0 hq)
      have h5 : ((-943589119499534278334930277293 : ℤ) : ℝ) / B ≤ -(6.6e-16 : ℝ) := by norm_num [B]
      linarith [this.2, m1.2]
  obtain ⟨ε, hε, t, ht, h1, h3⟩ := hzero
  exact ⟨ε, hε, W ε, hW ε, hW0 ε, hwide ε hε, t, ht, h1, h3⟩

/-- Position and data of the tip, from the wide tube. -/
theorem tip_box {w : ℝ → E4} (hw : IsW w TT) (h : InTube PM Data.Ew4 w) {t : ℝ} (ht : t ∈ J) (h3 : w t 3 = 0) :
    |t - tm| ≤ 3.4e-13 ∧ |w t 0 - 1.539820637871967| ≤ 2e-13 ∧ |w t 2 + 2.500806276619851| ≤ 2e-12 := by
  have hL := lastR_of_tube hw h
  have q1 := at_tip last_PM h tm_mem tau_tm 3 (fun τ => rfl) tip_qM
  have k1 := at_tip last_PM h tm_mem tau_tm 0 (fun τ => rfl) tip_kM
  have p1 := at_tip last_PM h tm_mem tau_tm 2 (fun τ => rfl) tip_pM
  have e3 : vR Data.Ew4 3 ≤ 8.93e-13 := by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]
  have e0 : vR Data.Ew4 0 ≤ 1e-13 := by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]
  have e2 : vR Data.Ew4 2 ≤ 8.5e-13 := by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]
  have hq : |w tm 3| ≤ 8.94e-13 := by
    rw [abs_le]
    constructor
    · refine le_trans ?_ q1.1
      have : -(1e-19 : ℝ) ≤ ((-106269995085189245356744409 : ℤ) : ℝ) / B := by norm_num [B]
      linarith
    · refine q1.2.trans ?_
      have : ((-106269995085189245356744408 : ℤ) : ℝ) / B ≤ 0 := by norm_num [B]
      linarith
  have hn : |t - tm| ≤ 3.4e-13 := (hL.near ht tm_mem h3 hq).trans (by norm_num)
  refine ⟨hn, ?_, ?_⟩
  · have a := abs_le.1 ((hL.lk tm tm_mem t ht).trans (mul_le_mul_of_nonneg_left hn (by norm_num)))
    have b1 : (1.539820637871967 : ℝ) - 1e-15 ≤ ((2197705452583784586495191438719375429317121312 : ℤ) : ℝ) / B := by
      norm_num [B]
    have b2 : ((2197705452583784586495191438719375429317121313 : ℤ) : ℝ) / B ≤ 1.539820637871967 + 1e-15 := by
      norm_num [B]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, k1.1, k1.2]
  · have a := abs_le.1 ((hL.lp tm tm_mem t ht).trans (mul_le_mul_of_nonneg_left hn (by norm_num)))
    have b1 : (-2.500806276619851 : ℝ) - 1e-14 ≤ ((-3569269988210265769300373692957921961923925985 : ℤ) : ℝ) / B := by
      norm_num [B]
    have b2 : ((-3569269988210265769300373692957921961923925984 : ℤ) : ℝ) / B ≤ -2.500806276619851 + 1e-14 := by
      norm_num [B]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, p1.1, p1.2]

/-! ### Gluing at `σ = S` -/

/-- Two solutions on `[s, S]` and `[S, L]` that agree at `S` glue. -/
theorem glue {v u₂ : ℝ → E4} {s S L : ℝ} (hs : s ≤ S) (hL : S ≤ L) (he : v S = u₂ S)
    (h1 : ∀ σ ∈ Icc s S, HasDerivWithinAt v (F (v σ)) (Icc s S) σ)
    (h2 : ∀ σ ∈ Icc S L, HasDerivWithinAt u₂ (F (u₂ σ)) (Icc S L) σ) :
    ∃ u : ℝ → E4, (∀ σ ≤ S, u σ = v σ) ∧ (∀ σ, S ≤ σ → u σ = u₂ σ) ∧
      ∀ σ ∈ Icc s L, HasDerivWithinAt u (F (u σ)) (Icc s L) σ := by
  classical
  set u : ℝ → E4 := fun σ => if σ ≤ S then v σ else u₂ σ with hu
  have ul : ∀ σ ≤ S, u σ = v σ := fun σ h => by rw [hu]; exact if_pos h
  have ur : ∀ σ, S ≤ σ → u σ = u₂ σ := fun σ h => by
    rcases eq_or_lt_of_le h with h | h
    · subst h; rw [ul S le_rfl, he]
    · rw [hu]; exact if_neg (not_le.2 h)
  refine ⟨u, ul, ur, fun σ hσ => ?_⟩
  have d1 : ∀ σ ∈ Icc s S, HasDerivWithinAt u (F (u σ)) (Icc s S) σ := fun σ hσ => by
    rw [ul σ hσ.2]
    exact (h1 σ hσ).congr (fun x hx => ul x hx.2) (ul σ hσ.2)
  have d2 : ∀ σ ∈ Icc S L, HasDerivWithinAt u (F (u σ)) (Icc S L) σ := fun σ hσ => by
    rw [ur σ hσ.1]
    exact (h2 σ hσ).congr (fun x hx => ur x hx.1) (ur σ hσ.1)
  rcases lt_trichotomy σ S with h | h | h
  · refine (d1 σ ⟨hσ.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx hx'
    exact ⟨hx.1, le_of_lt hx'⟩
  · subst h
    have := (d1 σ ⟨hs, le_rfl⟩).union (d2 σ ⟨le_rfl, hL⟩)
    rwa [Icc_union_Icc_eq_Icc hs hL] at this
  · refine (d2 σ ⟨h.le, hσ.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx hx'
    exact ⟨le_of_lt hx', hx.2⟩

/-- **The finite part, for one truncation length.** -/
theorem exists_LSol {𝒞 : Set (ℝ × ℝ × E4)} {L : ℝ} {U : ℝ → ℝ → E4} (hL : Sx ≤ L) (hU : TailFamily 𝒞 L U) :
    ∃ ε s u, LSol 𝒞 L ε s u := by
  obtain ⟨ε, hε, w, hw, hw0, htube, t, ht, h1, h3⟩ := exists_tip hU
  obtain ⟨hn, hk0, hp0⟩ := tip_box hw htube ht h3
  have hb := bdd_of_tube length_PM defs_PM (fun j => (Ew4_le j).trans (by norm_num)) htube
  have htT := J_sub ht
  have ht0 : 0 ≤ t := htT.1
  have hmaps : ∀ σ ∈ Icc (Sx - t) Sx, Sx - σ ∈ Icc 0 TT := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1, htT.2]⟩
  obtain ⟨u, ul, ur, hu⟩ := glue (v := fun σ => w (Sx - σ)) (u₂ := U ε) (s := Sx - t) (by linarith) hL
    (by simp [hw0]) (fun σ hσ => by
      have d := hw (Sx - σ) (hmaps σ hσ)
      rw [G_eq (hb _ (hmaps σ hσ))] at d
      have h' : HasDerivWithinAt (fun σ : ℝ => Sx - σ) (-1) (Icc (Sx - t) Sx) σ := by
        simpa using ((hasDerivAt_id σ).const_sub Sx).hasDerivWithinAt
      have := HasDerivWithinAt.scomp σ d h' hmaps
      rw [neg_smul, one_smul, neg_neg] at this
      exact this) (hU.ode ε hε)
  have hst : u (Sx - t) = w t := by rw [ul _ (by linarith)]; simp
  have hexp : ∀ σ, Sx ≤ σ → Real.exp (-(σ - Sx)) ≤ 1 := fun σ h => Real.exp_le_one_iff.2 (by linarith)
  have hS0 : (0 : ℝ) < Sx := by norm_num [Sx]
  refine ⟨ε, Sx - t, u, hε, ?_, hu, by rw [hst]; exact h1, by rw [hst]; exact h3, by rw [hst]; exact hk0,
    by rw [hst]; exact hp0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz : |Sx - tm + 2.249077651121065| ≤ 1e-15 := by
      rw [abs_le]; constructor <;> norm_num [Sx, tm, taum]
    rw [abs_le] at *
    constructor <;> linarith [hz.1, hz.2, hn.1, hn.2]
  · intro n x hx σ hσ hσn j
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [ul σ (by linarith [hσn.2])]
    exact htube n x hx (Sx - σ) ⟨by linarith [hσn.2], by linarith [hσn.1]⟩ j
  · intro σ hσ h; rw [ur σ h]; exact hU.hk ε hε σ ⟨h, hσ.2⟩
  · intro σ hσ h; rw [ur σ h]; exact hU.hm ε hε σ ⟨h, hσ.2⟩
  · intro σ hσ h; rw [ur σ h]; exact hU.hp ε hε σ ⟨h, hσ.2⟩
  · intro σ hσ h; rw [ur σ h]; exact hU.hq ε hε σ ⟨h, hσ.2⟩
  · intro σ hσ h; rw [ur σ h]; exact hU.mem ε hε σ ⟨h, hσ.2⟩
  · intro σ hσ j
    rcases le_total σ Sx with h | h
    · rw [ul σ h]
      have := hb _ (hmaps σ ⟨hσ.1, h⟩) j
      have := abs_nonneg σ
      linarith
    · rw [ur σ h]
      have e := hexp σ h
      have hσ' : σ ∈ Icc Sx L := ⟨h, hσ.2⟩
      have b0 := hU.hk ε hε σ hσ'
      have b1 := hU.hm ε hε σ hσ'
      have b2 := hU.hp ε hε σ hσ'
      have b3 := hU.hq ε hε σ hσ'
      have a0 := abs_nonneg σ
      have b3' : |U ε σ 3| ≤ |σ| + |U ε σ 3 - σ| := by
        have e : U ε σ 3 = σ + (U ε σ 3 - σ) := by ring
        calc |U ε σ 3| = |σ + (U ε σ 3 - σ)| := by rw [← e]
          _ ≤ _ := abs_add_le _ _
      exact forall4 (P := fun j => |U ε σ j| ≤ 101 + |σ|) (by linarith) (by linarith) (by linarith)
        (by linarith) j

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.exists_LSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_LSol
