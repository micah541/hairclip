import CWFlow.Hairclip.S1Ex.Zero

/-!
# S1Ex: the finite part, for each truncation length `L`

`LSol 𝒞 L ε s u`: `u` solves (Sys) on `[s, L]`, `m(s) = q(s) = 0`, `s` and `k(s), p(s)` in small explicit boxes, `u` in the
tube of the certificate on `[s, S]` and under the far-field bounds on `[S, L]`. `exists_LSol`: the far-field family of
length `L` gives such a solution. All bounds are independent of `L`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- What the finite part delivers for one truncation length. -/
structure LSol (𝒞 : Set (ℝ × ℝ × E4)) (L ε s : ℝ) (u : ℝ → E4) : Prop where
  hε : ε ∈ Icc em ep
  hs : |s + 2.249077651121065| ≤ 4e-13
  ode : ∀ σ ∈ Icc s L, HasDerivWithinAt u (F (u σ)) (Icc s L) σ
  m0 : u s 1 = 0
  q0 : u s 3 = 0
  k0 : |u s 0 - 1.539820637871967| ≤ 2e-13
  p0 : |u s 2 + 2.500806276619851| ≤ 2e-12
  tube : ∀ (n : ℕ) (x : Piece), PM[n]? = some x → ∀ σ ∈ Icc s L,
    σ ∈ Icc (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) →
    ∀ j, |u σ j - Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j| ≤ vR Data.Ew4 j
  hk : ∀ σ ∈ Icc s L, Sx ≤ σ → |u σ 0| ≤ 1.57e-17 * Real.exp (-(σ - Sx))
  hm : ∀ σ ∈ Icc s L, Sx ≤ σ → |u σ 1| ≤ 2.94e-17 * Real.exp (-(σ - Sx))
  hp : ∀ σ ∈ Icc s L, Sx ≤ σ → |u σ 2| ≤ 2.21e-16 * Real.exp (-(σ - Sx))
  hq : ∀ σ ∈ Icc s L, Sx ≤ σ → |u σ 3 - σ| ≤ 9.3e-34 * Real.exp (-(σ - Sx))
  mem : ∀ σ ∈ Icc s L, Sx ≤ σ → (ε, σ, u σ) ∈ 𝒞
  bdd : ∀ σ ∈ Icc s L, ∀ j, |u σ j| ≤ 101 + |σ|

/-! ### Consequences of the tube -/

theorem defR_of_getElem? : ∀ {l : List Piece} {n : ℕ} {x : Piece}, defsOk l = true → l[n]? = some x → DefR x.1 x.2
  | [], _, _, _, h => by simp at h
  | y :: l, 0, x, hd, h => by
    simp only [defsOk, Bool.and_eq_true] at hd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ defOk_sound hd.1
  | y :: l, n + 1, x, hd, h => by
    simp only [defsOk, Bool.and_eq_true] at hd
    simp only [List.getElem?_cons_succ] at h
    exact defR_of_getElem? hd.2 h

/-- Every time in `[0, TT]` lies in a piece. -/
theorem exists_piece {l : List Piece} (hl : l.length = 115) {t : ℝ} (ht : t ∈ Icc 0 TT) :
    ∃ (n : ℕ) (x : Piece), l[n]? = some x ∧ t ∈ Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4) := by
  have h2 : t ≤ 115 / 4 := ht.2
  by_cases h : t < 115 / 4
  · have h4 : 0 ≤ 4 * t := by linarith [ht.1]
    have hn : ⌊4 * t⌋₊ < l.length := by
      rw [hl, Nat.floor_lt h4]; push_cast; linarith
    refine ⟨⌊4 * t⌋₊, l[⌊4 * t⌋₊], List.getElem?_eq_getElem hn, ?_, ?_⟩
    · have := Nat.floor_le h4; linarith
    · have := (Nat.lt_floor_add_one (4 * t)).le; linarith
  · have hn : 114 < l.length := by rw [hl]; norm_num
    refine ⟨114, l[114], List.getElem?_eq_getElem hn, ?_, ?_⟩ <;> push_cast <;> linarith

theorem tau_le {n t : ℝ} (ht : t ∈ Icc (n / 4) ((n + 1) / 4)) : |8 * t - (2 * n + 1)| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

theorem bdd_of_tube {l : List Piece} {E : V4} {w : ℝ → E4} (hl : l.length = 115) (hd : defsOk l = true)
    (hE : ∀ j, vR E j ≤ 1) (h : InTube l E w) : ∀ t ∈ Icc 0 TT, ∀ j, |w t j| ≤ 100 := by
  intro t ht j
  obtain ⟨n, x, hx, hn⟩ := exists_piece hl ht
  have h1 := h n x hx t hn j
  have h2 := (defR_of_getElem? hd hx).h99 _ (tau_le hn) j
  have e : w t j = Pv x.1 (8 * t - (2 * (n : ℝ) + 1)) j + (w t j - Pv x.1 (8 * t - (2 * (n : ℝ) + 1)) j) := by ring
  rw [e]
  have := hE j
  exact (abs_add_le _ _).trans (by linarith)

/-- The slope of `q` on the last piece. -/
theorem slope_sound {x : Pc} {f : Df} {W : V4} (h : slopeOk x f W = true) (hD : DefR x f)
    (hW : 0 ≤ vR W 0) {τ : ℝ} (hτ : |τ| ≤ 1) {w : E4} (hw : ∀ j, |w j - Pv x τ j| ≤ vR W j) :
    1 + w 0 * w 2 ≤ -(27 / 10) := by
  have hB := B_pos
  unfold slopeOk at h
  split at h
  · simp at h
  · rename_i c l hcl
    rw [decide_eq_true_eq] at h
    have h' : 10 * (B * B + c + l1 l + f.kk * W.c + f.pp * W.a + W.a * W.c) ≤ -(27 * (B * B)) := by
      rw [← b_cast]; exact_mod_cast h
    have e := evalR_pmul x.k x.p τ
    rw [hcl, evalR_cons] at e
    have b1 : τ * evalR l τ ≤ l1 l := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |τ| * |evalR l τ| ≤ 1 * |evalR l τ| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact abs_evalR_le l hτ
    have e0 := hw 0
    have e2 := hw 2
    have pr : ∀ {x y u v : ℝ}, |x| ≤ u → |y| ≤ v → x * y ≤ u * v := fun hx hy =>
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
    have g1 := pr (hD.hk τ hτ) e2
    have g2 := pr (hD.hp τ hτ) e0
    have g3 := pr e0 e2
    have eq : w 0 * w 2 = Pv x τ 0 * Pv x τ 2 + Pv x τ 0 * (w 2 - Pv x τ 2) + Pv x τ 2 * (w 0 - Pv x τ 0) +
        (w 0 - Pv x τ 0) * (w 2 - Pv x τ 2) := by ring
    have e4 : Pv x τ 0 * Pv x τ 2 = (c + τ * evalR l τ) / (B * B) := by
      rw [e, Pv_0, Pv_2]; field_simp
    have h2 : (c + l1 l) / (B * B) + (f.kk / B * (W.c / B) + f.pp / B * (W.a / B) + W.a / B * (W.c / B)) ≤
        -(37 / 10) := by
      have : (c + l1 l) / (B * B) + (f.kk / B * (W.c / B) + f.pp / B * (W.a / B) + W.a / B * (W.c / B)) =
          (c + l1 l + f.kk * W.c + f.pp * W.a + W.a * W.c) / (B * B) := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have h3 : (c + τ * evalR l τ) / (B * B) ≤ (c + l1 l) / (B * B) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [eq, e4]
    simp only [vR_0, vR_2] at g1 g2 g3
    linarith

/-! ### The last piece `t ∈ [57/2, 115/4]` -/

/-- The last time interval. -/
def J : Set ℝ := Icc (57 / 2) (115 / 4)

theorem J_sub : J ⊆ Icc 0 TT := Icc_subset_Icc (by norm_num) le_rfl

theorem tau_J {t : ℝ} (ht : t ∈ J) : |8 * t - 229| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

theorem last_tube {l : List Piece} {x : Piece} {E : V4} {w : ℝ → E4} (hx : l[114]? = some x) (h : InTube l E w) :
    ∀ t ∈ J, ∀ j, |w t j - Pv x.1 (8 * t - 229) j| ≤ vR E j := by
  intro t ht j
  have := h 114 x hx t ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩ j
  have e : 8 * t - (2 * ((114 : ℕ) : ℝ) + 1) = 8 * t - 229 := by push_cast; ring
  rwa [e] at this

theorem comp_deriv {w : ℝ → E4} (hw : IsW w TT) (hb : ∀ t ∈ Icc 0 TT, ∀ j, |w t j| ≤ 100) (j : Fin 4) :
    ∀ t ∈ Icc 0 TT, HasDerivWithinAt (fun t => w t j) (-(F (w t) j)) (Icc 0 TT) t := by
  intro t ht
  have := hasDerivWithinAt_pi.1 (hw t ht) j
  rw [G_eq (hb t ht)] at this
  exact this

theorem Ew4_le : ∀ j, vR Data.Ew4 j ≤ 1e-12 :=
  forall4 (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B])
    (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B])
theorem Em4_le : ∀ j, vR Data.Em4 j ≤ 1.1e-18 :=
  forall4 (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Em4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Em4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Em4, B])
    (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Em4, B])
theorem Ep4_le : ∀ j, vR Data.Ep4 j ≤ 1.1e-18 :=
  forall4 (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ep4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ep4, B]) (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ep4, B])
    (by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ep4, B])

/-- Everything about one solution in the wide tube, on the last piece. -/
structure LastR (w : ℝ → E4) : Prop where
  cont : ContinuousOn w J
  left : w (57 / 2) 3 ≤ 0
  right : 0 ≤ w (115 / 4) 3
  slope : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → 27 / 10 * (t - s) ≤ w t 3 - w s 3
  lk : ∀ s ∈ J, ∀ t ∈ J, |w t 0 - w s 0| ≤ 91 / 1000 * |t - s|
  lm : ∀ s ∈ J, ∀ t ∈ J, |w t 1 - w s 1| ≤ 1 * |t - s|
  lp : ∀ s ∈ J, ∀ t ∈ J, |w t 2 - w s 2| ≤ 7 / 10 * |t - s|

theorem crude_J {t : ℝ} (ht : t ∈ J) {w : ℝ → E4} (h : InTube PM Data.Ew4 w) :
    |w t 0| ≤ 161 / 100 ∧ |w t 1| ≤ 91 / 1000 ∧ |w t 2| ≤ 27 / 10 ∧ |w t 3| ≤ 41 / 100 := by
  have hB := B_pos
  have hD := defR_of_getElem? defs_PM last_PM
  have hl := last_tube last_PM h t ht
  have hτ := tau_J ht
  obtain ⟨c1, c0, c2, c3⟩ := crude_M
  have c0' : (5 : ℝ) * Data.pM114.2.kk ≤ 8 * B := by rw [← b_cast]; exact_mod_cast c0
  have c1' : (100 : ℝ) * Data.pM114.2.mm ≤ 9 * B := by rw [← b_cast]; exact_mod_cast c1
  have c2' : (5 : ℝ) * Data.pM114.2.pp ≤ 13 * B := by rw [← b_cast]; exact_mod_cast c2
  have c3' : (5 : ℝ) * Data.pM114.2.qq ≤ 2 * B := by rw [← b_cast]; exact_mod_cast c3
  have go : ∀ (j : Fin 4) (M : ℤ) (r z : ℝ), |Pv Data.pM114.1 (8 * t - 229) j| ≤ M / B → (M : ℝ) ≤ z * B →
      z + 1e-12 ≤ r → |w t j| ≤ r := by
    intro j M r z h1 h2 h3
    have h4 : (M : ℝ) / B ≤ z := by rw [div_le_iff₀ hB]; exact h2
    have e : w t j = Pv Data.pM114.1 (8 * t - 229) j + (w t j - Pv Data.pM114.1 (8 * t - 229) j) := by ring
    rw [e]
    have := Ew4_le j
    exact (abs_add_le _ _).trans (by linarith [hl j])
  exact ⟨go 0 _ _ (8 / 5) (hD.hk _ hτ) (by linarith) (by norm_num),
    go 1 _ _ (9 / 100) (hD.hm _ hτ) (by linarith) (by norm_num),
    go 2 _ _ (13 / 5) (hD.hp _ hτ) (by linarith) (by norm_num),
    go 3 _ _ (2 / 5) (hD.hq _ hτ) (by linarith) (by norm_num)⟩

theorem lastR_of_tube {w : ℝ → E4} (hw : IsW w TT) (h : InTube PM Data.Ew4 w) : LastR w := by
  have hB := B_pos
  have hb := bdd_of_tube length_PM defs_PM (fun j => (Ew4_le j).trans (by norm_num)) h
  have hd := comp_deriv hw hb
  have hD := defR_of_getElem? defs_PM last_PM
  have hl := last_tube last_PM h
  have hE0 : 0 ≤ vR Data.Ew4 0 := by norm_num [vR_0, vR_1, vR_2, vR_3, Data.Ew4, B]
  have hlip : ∀ (j : Fin 4) (C : ℝ), (∀ t ∈ J, |F (w t) j| ≤ C) → ∀ s ∈ J, ∀ t ∈ J,
      |w t j - w s j| ≤ C * |t - s| := by
    intro j C hC s hs t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => w t j)
      (fun t ht => (hd j t (J_sub ht)).mono J_sub) (fun t ht => by
        rw [Real.norm_eq_abs, abs_neg]; exact hC t ht) (convex_Icc _ _) hs ht
    simpa [Real.norm_eq_abs] using this
  refine ⟨hw.continuousOn.mono J_sub, ?_, ?_, ?_, hlip 0 _ fun t ht => (crude_J ht h).2.1, hlip 1 _ fun t ht => ?_,
    hlip 2 _ fun t ht => ?_⟩
  · have h1 := (abs_le.1 (hl (57 / 2) ⟨le_rfl, by norm_num⟩ 3)).2
    have e : (8 : ℝ) * (57 / 2) - 229 = -1 := by norm_num
    have h2 : (evm Data.pM114.1.q : ℝ) + Data.Ew4.d < 0 := by exact_mod_cast q_left
    rw [e, Pv_3, evalR_neg_one, vR_3] at h1
    have h3 := div_neg_of_neg_of_pos h2 hB
    rw [add_div] at h3
    linarith
  · have h1 := (abs_le.1 (hl (115 / 4) ⟨by norm_num, le_rfl⟩ 3)).1
    have e : (8 : ℝ) * (115 / 4) - 229 = 1 := by norm_num
    have h2 : (0 : ℝ) < ev1 Data.pM114.1.q - Data.Ew4.d := by exact_mod_cast q_right
    rw [e, Pv_3, evalR_one, vR_3] at h1
    have h3 := div_pos h2 hB
    rw [sub_div] at h3
    linarith
  · have hin : ∀ t ∈ interior J, HasDerivAt (fun t => w t 3) (-(F (w t) 3)) t := by
      intro t ht
      rw [J, interior_Icc] at ht
      exact (hd 3 t (J_sub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (by linarith [ht.1]) (by rw [TT]; exact ht.2))
    exact Convex.mul_sub_le_image_sub_of_le_deriv (f := fun t => w t 3) (convex_Icc _ _)
      ((continuous_apply 3).comp_continuousOn (hw.continuousOn.mono J_sub))
      (fun t ht => (hin t ht).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(hin t ht).deriv, F_3]
        have ht' := interior_subset ht
        linarith [slope_sound slope_w hD hE0 (tau_J ht') (hl t ht')])
  · obtain ⟨_, _, h2, _⟩ := crude_J ht h
    rw [F_1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · obtain ⟨h0, _, _, h3⟩ := crude_J ht h
    rw [F_2, abs_neg, abs_mul]
    calc |w t 0| * |w t 3| ≤ 161 / 100 * (41 / 100) := by gcongr
      _ ≤ 7 / 10 := by norm_num

/-- A zero of `q` is close to any point where `q` is small. -/
theorem LastR.near {w : ℝ → E4} (h : LastR w) {t t' η : ℝ} (ht : t ∈ J) (ht' : t' ∈ J) (h0 : w t 3 = 0)
    (hη : |w t' 3| ≤ η) : |t - t'| ≤ η / (27 / 10) := by
  rw [le_div_iff₀ (by norm_num), mul_comm]
  have := abs_le.1 hη
  rcases le_total t' t with hh | hh
  · rw [abs_of_nonneg (sub_nonneg.2 hh)]
    have := h.slope t' ht' t ht hh
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hh)]
    have := h.slope t ht t' ht' hh
    linarith

/-- The abscissae `(229 + τ)/8` of the approximate zeros. -/
def tm : ℝ := (229 + (taum : ℝ) / 2 ^ 60) / 8
def tp : ℝ := (229 + (taup : ℝ) / 2 ^ 60) / 8

theorem tm_mem : tm ∈ J := by constructor <;> norm_num [tm, taum]
theorem tp_mem : tp ∈ J := by constructor <;> norm_num [tp, taup]
theorem tau_tm : 8 * tm - 229 = (taum : ℝ) / ((2 ^ 60 : ℤ) : ℝ) := by rw [tm]; push_cast; ring
theorem tau_tp : 8 * tp - 229 = (taup : ℝ) / ((2 ^ 60 : ℤ) : ℝ) := by rw [tp]; push_cast; ring

/-- One coordinate at an approximate zero, from the evaluation of the polynomial. -/
theorem at_tip {l : List Piece} {x : Piece} {E : V4} {w : ℝ → E4} (hx : l[114]? = some x) (h : InTube l E w)
    {t : ℝ} {a : ℤ} (ht : t ∈ J) (hta : 8 * t - 229 = (a : ℝ) / ((2 ^ 60 : ℤ) : ℝ)) {P : Pol} {lo hi : ℤ} (j : Fin 4)
    (hP : ∀ τ, Pv x.1 τ j = evalR P τ / B) (he : evB P a (2 ^ 60) lo hi = true) :
    (lo : ℝ) / B - vR E j ≤ w t j ∧ w t j ≤ hi / B + vR E j := by
  have hB := B_pos
  have h1 := abs_le.1 (last_tube hx h t ht j)
  rw [hta, hP] at h1
  obtain ⟨e1, e2⟩ := evB_sound he
  have e1' := div_le_div_of_nonneg_right e1 hB.le
  have e2' := div_le_div_of_nonneg_right e2 hB.le
  constructor <;> linarith [h1.1, h1.2]

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.lastR_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.lastR_of_tube
