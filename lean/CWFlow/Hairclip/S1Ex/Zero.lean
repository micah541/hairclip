import CWFlow.Hairclip.S1Ex.Cert

/-!
# S1Ex: the zero of `(m, q)` by a one-dimensional intermediate value argument

`ivt_zero` is the abstract statement: a family of curves on a time interval on which `q` is strictly increasing with a
sign change; `m` has opposite signs at the zero of `q` for the two end parameters; then some parameter has `m = q = 0`.
`exists_tip` applies it to the reversed solutions `W ε` started from the far-field family.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- **Abstract zero.** `f ε t`, `ε ∈ [a, b]`, `t ∈ [t₀, t₁]`. -/
theorem ivt_zero {f : ℝ → ℝ → E4} {a b t₀ t₁ c : ℝ} (hab : a ≤ b) (ht : t₀ ≤ t₁) (hc : 0 < c)
    (hf : ∀ ε ∈ Icc a b, ContinuousOn (f ε) (Icc t₀ t₁))
    (hu : ∀ ε₀ ∈ Icc a b, ∀ η > 0, ∀ᶠ ε in 𝓝[Icc a b] ε₀, ∀ t ∈ Icc t₀ t₁, dist (f ε t) (f ε₀ t) < η)
    (h0 : ∀ ε ∈ Icc a b, f ε t₀ 3 ≤ 0) (h1 : ∀ ε ∈ Icc a b, 0 ≤ f ε t₁ 3)
    (hs : ∀ ε ∈ Icc a b, ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, s ≤ t → c * (t - s) ≤ f ε t 3 - f ε s 3)
    (ha : ∀ t ∈ Icc t₀ t₁, f a t 3 = 0 → 0 ≤ f a t 1) (hb : ∀ t ∈ Icc t₀ t₁, f b t 3 = 0 → f b t 1 ≤ 0) :
    ∃ ε ∈ Icc a b, ∃ t ∈ Icc t₀ t₁, f ε t 1 = 0 ∧ f ε t 3 = 0 := by
  have hz : ∀ ε ∈ Icc a b, ∃ t ∈ Icc t₀ t₁, f ε t 3 = 0 := fun ε hε =>
    intermediate_value_Icc ht ((continuous_apply 3).comp_continuousOn (hf ε hε)) ⟨h0 ε hε, h1 ε hε⟩
  choose! τ hτ hτ0 using hz
  -- the slope bound, symmetric form
  have hsa : ∀ ε ∈ Icc a b, ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, c * |t - s| ≤ |f ε t 3 - f ε s 3| := by
    intro ε hε s hs' t ht'
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hs ε hε s hs' t ht' h).trans (le_abs_self _)
    · rw [abs_sub_comm t s, abs_sub_comm (f ε t 3), abs_of_nonneg (sub_nonneg.2 h)]
      exact (hs ε hε t ht' s hs' h).trans (le_abs_self _)
  have hco : ∀ (u v : E4) (j : Fin 4), |u j - v j| ≤ dist u v := fun u v j => by
    simpa [Real.dist_eq] using dist_le_pi_dist u v j
  have hτc : ContinuousOn τ (Icc a b) := by
    intro ε₀ hε₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hu ε₀ hε₀ (c * η) (mul_pos hc hη), self_mem_nhdsWithin] with ε hε hεI
    have e1 := hsa ε hεI (τ ε₀) (hτ _ hε₀) (τ ε) (hτ _ hεI)
    have e2 := (hco (f ε (τ ε₀)) (f ε₀ (τ ε₀)) 3).trans_lt (hε _ (hτ _ hε₀))
    rw [hτ0 ε hεI, zero_sub, abs_neg] at e1
    rw [hτ0 ε₀ hε₀, sub_zero] at e2
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left (e1.trans_lt e2) hc.le
  have hg : ContinuousOn (fun ε => f ε (τ ε) 1) (Icc a b) := by
    intro ε₀ hε₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro η hη
    have h2 : 0 < η / 2 := by linarith
    have ht' : Tendsto τ (𝓝[Icc a b] ε₀) (𝓝[Icc t₀ t₁] (τ ε₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hτc ε₀ hε₀, by filter_upwards [self_mem_nhdsWithin] with ε hε using hτ ε hε⟩
    have h3 : Tendsto (fun ε => f ε₀ (τ ε)) (𝓝[Icc a b] ε₀) (𝓝 (f ε₀ (τ ε₀))) :=
      (hf ε₀ hε₀ (τ ε₀) (hτ _ hε₀)).tendsto.comp ht'
    filter_upwards [hu ε₀ hε₀ _ h2, self_mem_nhdsWithin, Metric.tendsto_nhds.1 h3 _ h2] with ε hε hεI h4
    rw [Real.dist_eq]
    have e1 := (hco (f ε (τ ε)) (f ε₀ (τ ε)) 1).trans_lt (hε _ (hτ _ hεI))
    have e2 := (hco (f ε₀ (τ ε)) (f ε₀ (τ ε₀)) 1).trans_lt h4
    have e3 := abs_add_le (f ε (τ ε) 1 - f ε₀ (τ ε) 1) (f ε₀ (τ ε) 1 - f ε₀ (τ ε₀) 1)
    rw [sub_add_sub_cancel] at e3
    linarith
  have hla := left_mem_Icc.2 hab
  have hlb := right_mem_Icc.2 hab
  obtain ⟨ε, hε, h⟩ := intermediate_value_Icc' hab hg
    ⟨hb _ (hτ b hlb) (hτ0 b hlb), ha _ (hτ a hla) (hτ0 a hla)⟩
  exact ⟨ε, hε, τ ε, hτ ε hε, h, hτ0 ε hε⟩

/-! ### Reversed solutions -/

/-- The time horizon of the 115 pieces. -/
def TT : ℝ := 115 / 4

theorem lip_neg : LipschitzWith (KG 100) fun u : E4 => -(G 100 u) := (lipschitz_G (by norm_num)).neg

theorem exists_W (y : E4) : ∃ w : ℝ → E4, w 0 = y ∧ IsW w TT := by
  obtain ⟨w, h0, hw⟩ := exists_sol lip_neg (C := 100 ^ 2 + 100 + 1)
    (fun y => by rw [norm_neg]; exact norm_G_le (by norm_num) y) (show (0 : ℝ) ≤ TT by norm_num [TT]) y
  exact ⟨w, h0, hw⟩

theorem IsW.continuousOn {w : ℝ → E4} {T : ℝ} (h : IsW w T) : ContinuousOn w (Icc 0 T) :=
  fun t ht => (h t ht).continuousWithinAt

theorem IsW.dist_le {w w' : ℝ → E4} {T : ℝ} (h : IsW w T) (h' : IsW w' T) :
    ∀ t ∈ Icc 0 T, dist (w t) (w' t) ≤ dist (w 0) (w' 0) * Real.exp (KG 100 * T) := by
  intro t ht
  have hr : ∀ {v : ℝ → E4}, IsW v T → ∀ t ∈ Ico 0 T, HasDerivWithinAt v (-(G 100 (v t))) (Ici t) t :=
    fun hv t ht => (hv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have := dist_le_of_trajectories_ODE (v := fun _ u => -(G 100 u)) (fun _ => lip_neg) h.continuousOn (hr h)
    h'.continuousOn (hr h') le_rfl t ht
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)

/-- The tube around the polynomials of the list `l`, with radius `E`, in reversed time. -/
def InTube (l : List Piece) (E : V4) (w : ℝ → E4) : Prop :=
  ∀ (n : ℕ) (x : Piece), l[n]? = some x → ∀ t ∈ Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4), ∀ j,
    |w t j - Pv x.1 (8 * t - (2 * (n : ℝ) + 1)) j| ≤ vR E j

theorem inTube_of_run {l : List Piece} {Ws : List (List V4)} {E E' : V4} {x₀ : Piece} {w : ℝ → E4} (hw : IsW w TT)
    (hd : defsOk l = true) (hj : joins l = true) (hr : run l Ws E = true) (hl : l.length = 115)
    (hE : endW Ws E = E') (hh : l.head? = some x₀) (h0 : ∀ j, |w 0 j - Pv x₀.1 (-1) j| ≤ vR E j) :
    InTube l E' w := by
  intro n x hx t ht j
  have := run_tube hw l Ws E 0 hd hj hr (by rw [hl]; norm_num [TT]) (by
    intro x hx j
    rw [hh, Option.some.injEq] at hx
    subst hx
    simpa using h0 j) n x hx t (by simpa using ht) j
  rw [hE] at this
  simpa using this

/-! ### Start boxes -/

theorem at2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
theorem at3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl
theorem at2' (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) (Fin.castSucc 2) = c := rfl

theorem Pv_neg_one {x : Pc} {a c d e : ℤ} (h : evm x.k = a ∧ evm x.m = c ∧ evm x.p = d ∧ evm x.q = e) :
    Pv x (-1) = ![a / B, c / B, d / B, e / B] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  funext j
  refine forall4 (P := fun j => Pv x (-1) j = _) ?_ ?_ ?_ ?_ j <;>
    simp only [Pv_0, Pv_1, Pv_2, Pv_3, evalR_neg_one, h0, h1, h2, h3] <;> rfl

theorem em_le_ep : em ≤ ep := by norm_num [em, ep]

/-- One coordinate of a start box, for a parameter between `em` and `ep`. -/
theorem start_box {u ε y s e r : ℝ} (hε : ε ∈ Icc em ep) (h : |u - ε * y| ≤ e)
    (h1 : |em * y - s| ≤ r - e) (h2 : |ep * y - s| ≤ r - e) : |u - s| ≤ r := by
  have hc : |ε * y - s| ≤ r - e := by
    rw [abs_le] at *
    rcases le_total 0 y with hy | hy
    · have a1 := mul_le_mul_of_nonneg_right hε.1 hy
      have a2 := mul_le_mul_of_nonneg_right hε.2 hy
      constructor <;> linarith
    · have a1 := mul_le_mul_of_nonpos_right hε.1 hy
      have a2 := mul_le_mul_of_nonpos_right hε.2 hy
      constructor <;> linarith
  have e1 : u - s = (u - ε * y) + (ε * y - s) := by ring
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

theorem start_wide {𝒞 : Set (ℝ × ℝ × E4)} {L : ℝ} {U : ℝ → ℝ → E4} (hU : TailFamily 𝒞 L U) :
    ∀ ε ∈ Icc em ep, ∀ j, |U ε Sx j - Pv Data.pM0.1 (-1) j| ≤ vR Data.Ew0 j := by
  intro ε hε
  rw [Pv_neg_one start_PM]
  refine forall4 ?_ ?_ ?_ ?_
  · refine start_box hε (hU.start ε hε 0) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [em, ep, Yq, eS, vR, Data.Ew0, B, at2, at3, at2']
  · refine start_box hε (hU.start ε hε 1) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [em, ep, Yq, eS, vR, Data.Ew0, B, at2, at3, at2']
  · refine start_box hε (hU.start ε hε 2) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [em, ep, Yq, eS, vR, Data.Ew0, B, at2, at3, at2']
  · refine (le_of_eq ?_).trans ((hU.start_q ε hε).trans ?_)
    · congr 2; norm_num [Sx, B, at2, at3, at2']
    · norm_num [eS, vR, Data.Ew0, B, at2, at3, at2']

theorem start_m {𝒞 : Set (ℝ × ℝ × E4)} {L : ℝ} {U : ℝ → ℝ → E4} (hU : TailFamily 𝒞 L U) :
    ∀ j, |U em Sx j - Pv Data.pM0.1 (-1) j| ≤ vR Data.Em0 j := by
  have hε : em ∈ Icc em ep := left_mem_Icc.2 em_le_ep
  have go : ∀ {u y s e r : ℝ}, |u - em * y| ≤ e → |em * y - s| ≤ r - e → |u - s| ≤ r := fun h h1 =>
    (abs_sub_le _ _ _).trans (by linarith)
  rw [Pv_neg_one start_PM]
  refine forall4 ?_ ?_ ?_ ?_
  · refine go (hU.start em hε 0) ?_; rw [abs_le]; constructor <;> norm_num [em, Yq, eS, vR, Data.Em0, B, at2, at3, at2']
  · refine go (hU.start em hε 1) ?_; rw [abs_le]; constructor <;> norm_num [em, Yq, eS, vR, Data.Em0, B, at2, at3, at2']
  · refine go (hU.start em hε 2) ?_; rw [abs_le]; constructor <;> norm_num [em, Yq, eS, vR, Data.Em0, B, at2, at3, at2']
  · refine (le_of_eq ?_).trans ((hU.start_q em hε).trans ?_)
    · congr 2; norm_num [Sx, B, at2, at3, at2']
    · norm_num [eS, vR, Data.Em0, B, at2, at3, at2']

theorem start_p {𝒞 : Set (ℝ × ℝ × E4)} {L : ℝ} {U : ℝ → ℝ → E4} (hU : TailFamily 𝒞 L U) :
    ∀ j, |U ep Sx j - Pv Data.pP0.1 (-1) j| ≤ vR Data.Ep0 j := by
  have hε : ep ∈ Icc em ep := right_mem_Icc.2 em_le_ep
  have go : ∀ {u y s e r : ℝ}, |u - ep * y| ≤ e → |ep * y - s| ≤ r - e → |u - s| ≤ r := fun h h1 =>
    (abs_sub_le _ _ _).trans (by linarith)
  rw [Pv_neg_one start_PP]
  refine forall4 ?_ ?_ ?_ ?_
  · refine go (hU.start ep hε 0) ?_; rw [abs_le]; constructor <;> norm_num [ep, Yq, eS, vR, Data.Ep0, B, at2, at3, at2']
  · refine go (hU.start ep hε 1) ?_; rw [abs_le]; constructor <;> norm_num [ep, Yq, eS, vR, Data.Ep0, B, at2, at3, at2']
  · refine go (hU.start ep hε 2) ?_; rw [abs_le]; constructor <;> norm_num [ep, Yq, eS, vR, Data.Ep0, B, at2, at3, at2']
  · refine (le_of_eq ?_).trans ((hU.start_q ep hε).trans ?_)
    · congr 2; norm_num [Sx, B, at2, at3, at2']
    · norm_num [eS, vR, Data.Ep0, B, at2, at3, at2']

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.ivt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.ivt_zero
