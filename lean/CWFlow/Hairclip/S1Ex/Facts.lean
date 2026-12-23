import CWFlow.Hairclip.S1Ex.Cert2
import CWFlow.Hairclip.S1Ex.Limit

/-!
# S1Ex: consequences of the tube and the tail for the solution on `[s, ∞)`

* `FinSol.bdd`: `|u| ≤ 100` on `[s, S]`;
* `FinSol.far8`: for all `σ ≥ 8`: `|p| ≤ 1.01·10⁻³`, `|k p| ≤ 10⁻³`, `q ≥ 7.9999` (review F-1);
* `FinSol.turning`: `∫_s^8 k ≥ 3.4321`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.S1Ex

variable {𝒞 : Set (ℝ × ℝ × E4)} {ε s : ℝ} {u : ℝ → E4}

theorem FinSol.s_mem (h : FinSol 𝒞 ε s u) : -2.2490776511215 ≤ s ∧ s ≤ -2.2490776511206 := by
  have := abs_le.1 h.hs
  constructor <;> linarith [this.1, this.2]

/-- The tube at a given `σ ∈ [s, S]`. -/
theorem FinSol.piece (h : FinSol 𝒞 ε s u) {σ : ℝ} (hs : s ≤ σ) (hS : σ ≤ Sx) :
    ∃ (n : ℕ) (x : Piece), PM[n]? = some x ∧ Sx - σ ∈ Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4) ∧
      ∀ j, |u σ j - Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j| ≤ vR Data.Ew4 j := by
  have h1 := h.s_mem
  have hT : Sx - σ ∈ Icc 0 TT := ⟨by linarith, by rw [TT, Sx]; linarith [h1.1]⟩
  obtain ⟨n, x, hx, hn⟩ := exists_piece length_PM hT
  exact ⟨n, x, hx, hn, h.tube n x hx σ hs ⟨by linarith [hn.2], by linarith [hn.1]⟩⟩

theorem FinSol.bdd (h : FinSol 𝒞 ε s u) {σ : ℝ} (hs : s ≤ σ) (hS : σ ≤ Sx) (j : Fin 4) : |u σ j| ≤ 100 := by
  obtain ⟨n, x, hx, hn, ht⟩ := h.piece hs hS
  have h2 := (defR_of_getElem? defs_PM hx).h99 _ (tau_le hn) j
  have e : u σ j = Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j +
      (u σ j - Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j) := by ring
  rw [e]
  have := Ew4_le j
  exact (abs_add_le _ _).trans (by linarith [ht j])

/-! ### `σ ≥ 8` -/

theorem farOk_sound {K P D : ℤ} : ∀ (l : List Piece) (n i : ℕ) (x : Piece), farOk K P D n l = true → l[i]? = some x →
    x.2.kk ≤ K ∧ x.2.pp ≤ P ∧
      l1 (padd x.1.q [-((3375 - 16 * (2 * ((n + i : ℕ) : ℤ) + 1)) * 2 ^ 143), 2 ^ 147]) ≤ D
  | [], _, _, _, _, h => by simp at h
  | y :: l, n, 0, x, hf, h => by
    simp only [farOk, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2⟩
  | y :: l, n, i + 1, x, hf, h => by
    simp only [farOk, Bool.and_eq_true] at hf
    simp only [List.getElem?_cons_succ] at h
    have := farOk_sound l (n + 1) i x hf.2 h
    rwa [show n + 1 + i = n + (i + 1) by ring] at this

/-- `|Q − σ|` on a piece. -/
theorem q_dev {x : Piece} {n : ℕ} {D : ℤ}
    (h : l1 (padd x.1.q [-((3375 - 16 * (2 * (n : ℤ) + 1)) * 2 ^ 143), 2 ^ 147]) ≤ D) {σ : ℝ}
    (hτ : |8 * (Sx - σ) - (2 * (n : ℝ) + 1)| ≤ 1) :
    |Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 3 - σ| ≤ D / B := by
  have h1 := (abs_evalR_le _ hτ).trans (Int.cast_le (R := ℝ).2 h)
  refine abs_div_le B_pos h1 ?_
  rw [evalR_padd]
  simp only [evalR_cons, evalR_nil, Pv_3]
  have hB : B = 128 * 2 ^ 143 := by norm_num [B]
  have hB' : B = 8 * 2 ^ 147 := by norm_num [B]
  rw [eq_div_iff B_pos.ne', sub_mul, div_mul_cancel₀ _ B_pos.ne']
  push_cast
  have e : σ * B = (3375 - 16 * (2 * (n : ℝ) + 1)) * 2 ^ 143 - (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) * 2 ^ 147 := by
    rw [Sx, B]; ring
  rw [e]; ring

/-- **Bounds for all `σ ≥ 8`** (the hypotheses of the cone lemma of the external link; review F-1). -/
theorem FinSol.far8 (h : FinSol 𝒞 ε s u) {σ : ℝ} (hσ : 8 ≤ σ) :
    |u σ 0| ≤ 2.1e-4 ∧ |u σ 2| ≤ 1.01e-3 ∧ |u σ 3 - σ| ≤ 1.1e-6 := by
  have hB := B_pos
  have h1 := h.s_mem
  rcases le_total σ Sx with hS | hS
  · obtain ⟨n, x, hx, hn, ht⟩ := h.piece (by linarith [h1.2]) hS
    have hτ := tau_le hn
    have hD := defR_of_getElem? defs_PM hx
    have hSx : Sx = 3375 / 128 := rfl
    have hn73 : n ≤ 73 := by
      by_contra hc
      have : (74 : ℝ) ≤ n := by exact_mod_cast not_le.1 hc
      have := hn.1
      linarith
    -- the polynomial bounds
    have hP : |Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 0| ≤ 2e-4 ∧
        |Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 2| ≤ 1.005e-3 ∧
        |Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 3 - σ| ≤ 1e-6 := by
      have hdiv : ∀ {M : ℤ} {c z : ℝ}, |z| ≤ M / B → (M : ℝ) ≤ c * B → |z| ≤ c := fun h1 h2 =>
        h1.trans ((div_le_iff₀ hB).2 h2)
      have cK : ((285449538541191976211657193889899027276549 : ℤ) : ℝ) ≤ 2e-4 * B := by norm_num [B]
      have cP : ((1434383931169489680463577399296742612064660 : ℤ) : ℝ) ≤ 1.005e-3 * B := by norm_num [B]
      have cD : ((1427247692705959881058285969449495136382 : ℤ) : ℝ) ≤ 1e-6 * B := by norm_num [B]
      rcases Nat.lt_or_ge n 73 with hlt | hge
      · have hx' : (PM.take 73)[n]? = some x := by rw [List.getElem?_take_of_lt hlt]; exact hx
        obtain ⟨a, c, d⟩ := farOk_sound _ 0 n x far_a hx'
        rw [zero_add] at d
        exact ⟨hdiv (hD.hk _ hτ) (le_trans (by exact_mod_cast a) cK),
          hdiv (hD.hp _ hτ) (le_trans (by exact_mod_cast c) cP), hdiv (q_dev d hτ) cD⟩
      · have hn' : n = 73 := le_antisymm hn73 hge
        subst hn'
        have hx73 : x = Data.pM73 := by rw [get_73] at hx; exact (Option.some.inj hx).symm
        subst hx73
        obtain ⟨a, -, d⟩ := farOk_sound _ 73 0 Data.pM73 far_b rfl
        rw [add_zero] at d
        refine ⟨hdiv (hD.hk _ hτ) (le_trans (by exact_mod_cast a) cK), ?_, hdiv (q_dev d hτ) cD⟩
        set τ : ℝ := 8 * (Sx - σ) - (2 * ((73 : ℕ) : ℝ) + 1) with hτd
        have hτ1 : τ ≤ -(1 / 16) := by rw [hτd, hSx]; push_cast; linarith
        have hτ0 := (abs_le.1 hτ).1
        have hc := compB_sound far_c (s := (32 * τ + 17) / 15) (by rw [abs_le]; constructor <;> linarith)
        have e : (((-17 : ℤ) : ℝ) + (32 * τ + 17) / 15 * ((15 : ℤ) : ℝ)) / ((32 : ℤ) : ℝ) = τ := by push_cast; ring
        rw [e] at hc
        exact hdiv (abs_div_le hB hc rfl) cP
    have go : ∀ {a c z e r : ℝ}, |c - z| ≤ e → |a - c| ≤ 1e-12 → e + 1e-12 ≤ r → |a - z| ≤ r := fun h1 h2 h3 =>
      (abs_sub_le _ _ _).trans (by linarith)
    have t := fun j => (ht j).trans (Ew4_le j)
    refine ⟨?_, ?_, go hP.2.2 (t 3) (by norm_num)⟩
    · have := go (z := 0) (by rw [sub_zero]; exact hP.1) (t 0) (show (2e-4 : ℝ) + 1e-12 ≤ 2.1e-4 by norm_num)
      rwa [sub_zero] at this
    · have := go (z := 0) (by rw [sub_zero]; exact hP.2.1) (t 2) (show (1.005e-3 : ℝ) + 1e-12 ≤ 1.01e-3 by norm_num)
      rwa [sub_zero] at this
  · have e : Real.exp (-(σ - Sx)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have b0 := h.hk σ hS
    have b2 := h.hp σ hS
    have b3 := h.hq σ hS
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The turning -/

theorem DL_pos : (0 : ℝ) < DL := by norm_num [DL]

/-- The integral of `k` over a part of one piece. -/
theorem FinSol.piece_int (h : FinSol 𝒞 ε s u) {n : ℕ} {x : Piece} (hx : PM[n]? = some x)
    (hp : primOk DL x.1.k = true) {a c : ℝ} (hac : a ≤ c) (hsa : s ≤ a) (ha : Sx - ((n : ℝ) + 1) / 4 ≤ a)
    (hc : c ≤ Sx - (n : ℝ) / 4) :
    (evalR (prim DL x.1.k) (8 * (Sx - a) - (2 * (n : ℝ) + 1)) -
        evalR (prim DL x.1.k) (8 * (Sx - c) - (2 * (n : ℝ) + 1))) / (8 * DL * B) - 1e-12 * (c - a) ≤
      ∫ σ in a..c, u σ 0 := by
  have hB := B_pos
  have hD := DL_pos
  have hd : ∀ σ : ℝ, HasDerivAt (fun σ => -(evalR (prim DL x.1.k) (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) / (8 * DL * B)) -
      1e-12 * σ) (Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 0 - 1e-12) σ := fun σ => by
    have h1 : HasDerivAt (fun σ : ℝ => 8 * (Sx - σ) - (2 * (n : ℝ) + 1)) (-8) σ := by
      have := (((hasDerivAt_id σ).const_sub Sx).const_mul 8).sub_const (2 * (n : ℝ) + 1)
      refine this.congr_deriv (by norm_num)
    have h2 := (((hasDerivAt_evalR (prim DL x.1.k) _).comp σ h1).div_const (8 * DL * B)).neg.sub
      ((hasDerivAt_id σ).const_mul (1e-12 : ℝ))
    refine h2.congr_deriv ?_
    rw [evalD_prim hp, Pv_0]
    field_simp
  have hcont : Continuous fun σ => Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) 0 - 1e-12 := by
    simp only [Pv_0]
    exact (((continuous_evalR _).comp (by fun_prop)).div_const _).sub continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := c) (fun σ _ => hd σ)
    (hcont.intervalIntegrable _ _)
  have huc : ContinuousOn (fun σ => u σ 0) (Icc a c) := fun σ hσ =>
    ((continuous_apply 0).continuousAt.comp_continuousWithinAt (h.ode σ (hsa.trans hσ.1)).continuousWithinAt).mono
      fun t ht => hsa.trans ht.1
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hac (hcont.intervalIntegrable _ _)
    (huc.intervalIntegrable_of_Icc hac) fun σ hσ => by
      have := (abs_le.1 (h.tube n x hx σ (hsa.trans hσ.1) ⟨ha.trans hσ.1, hσ.2.trans hc⟩ 0)).1
      have := Ew4_le 0
      linarith
  rw [hint] at hmono
  refine le_trans (le_of_eq ?_) hmono
  ring

/-- The integral of `k` over consecutive full pieces. -/
theorem FinSol.turn_sum (h : FinSol 𝒞 ε s u) : ∀ (l : List Piece) (n : ℕ), (∀ i x, l[i]? = some x → PM[n + i]? = some x) →
    primsOk l = true → s ≤ Sx - ((n : ℝ) + l.length) / 4 →
    (turnSum l : ℝ) / (8 * DL * B) - 1e-12 * (l.length / 4) ≤
      ∫ σ in (Sx - ((n : ℝ) + l.length) / 4)..(Sx - (n : ℝ) / 4), u σ 0 := by
  intro l
  induction l with
  | nil => intro n _ _ _; simp [turnSum]
  | cons y l ih =>
    intro n hl hp hs
    simp only [primsOk, Bool.and_eq_true] at hp
    have hlen : (((y :: l).length : ℕ) : ℝ) = l.length + 1 := by push_cast [List.length_cons]; ring
    have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    rw [hlen] at hs ⊢
    have h1 := ih (n + 1) (fun i x hx => by
      have := hl (i + 1) x (by simpa using hx)
      rwa [show n + 1 + i = n + (i + 1) by ring]) hp.2 (by push_cast; linarith)
    have h2 := h.piece_int (n := n) (hl 0 y rfl) hp.1 (a := Sx - ((n : ℝ) + 1) / 4) (c := Sx - (n : ℝ) / 4) (by linarith)
      (by linarith) le_rfl le_rfl
    have e1 : 8 * (Sx - (Sx - ((n : ℝ) + 1) / 4)) - (2 * (n : ℝ) + 1) = 1 := by ring
    have e2 : 8 * (Sx - (Sx - (n : ℝ) / 4)) - (2 * (n : ℝ) + 1) = -1 := by ring
    rw [e1, e2, evalR_one, evalR_neg_one] at h2
    have huc : ContinuousOn (fun σ => u σ 0) (Ici s) := fun σ hσ =>
      (continuous_apply 0).continuousAt.comp_continuousWithinAt (h.ode σ hσ).continuousWithinAt
    have hii : ∀ {a c : ℝ}, s ≤ a → a ≤ c → IntervalIntegrable (fun σ => u σ 0) volume a c := fun ha hac =>
      (huc.mono fun t ht => ha.trans ht.1).intervalIntegrable_of_Icc hac
    have e3 : Sx - (((n + 1 : ℕ) : ℝ) + l.length) / 4 = Sx - ((n : ℝ) + (l.length + 1)) / 4 := by push_cast; ring
    have e4 : Sx - ((n + 1 : ℕ) : ℝ) / 4 = Sx - ((n : ℝ) + 1) / 4 := by push_cast; ring
    rw [e3, e4] at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii hs (by linarith))
      (hii (by linarith : s ≤ Sx - ((n : ℝ) + 1) / 4) (by linarith))]
    have e5 : (turnSum (y :: l) : ℝ) = (ev1 (prim DL y.1.k) - evm (prim DL y.1.k)) + turnSum l := by
      simp only [turnSum, iadd, isub]; push_cast; ring
    rw [e5, add_div]
    linarith

/-- **The turning of the tangent between the tip and `σ = 8`.** -/
theorem FinSol.turning (h : FinSol 𝒞 ε s u) : 3.4321 ≤ ∫ σ in s..8, u σ 0 := by
  have hB := B_pos
  have h1 := h.s_mem
  have hSx : Sx = 3375 / 128 := rfl
  have huc : ContinuousOn (fun σ => u σ 0) (Ici s) := fun σ hσ =>
    (continuous_apply 0).continuousAt.comp_continuousWithinAt (h.ode σ hσ).continuousWithinAt
  have hii : ∀ {a c : ℝ}, s ≤ a → a ≤ c → IntervalIntegrable (fun σ => u σ 0) volume a c := fun ha hac =>
    (huc.mono fun t ht => ha.trans ht.1).intervalIntegrable_of_Icc hac
  -- the four parts
  have p0 : -(1e-6 : ℝ) ≤ ∫ σ in s..(-2.24907765), u σ 0 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := -2.24907765) (C := 100)
      (f := fun σ => u σ 0) fun σ hσ => by
        rw [uIoc_of_le (by linarith)] at hσ
        exact h.bdd hσ.1.le (by rw [hSx]; linarith [hσ.2]) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ -2.24907765 - s)] at hb
    linarith [(abs_le.1 hb).1]
  have p1 := h.piece_int last_PM prim_114 (a := -2.24907765) (c := Sx - 57 / 2) (by rw [hSx]; norm_num) (by linarith)
    (by rw [hSx]; norm_num) (by push_cast; linarith)
  have p2 := h.turn_sum mids 74 (fun i x hx => by
    rw [mids, List.getElem?_take] at hx
    split at hx
    · rw [List.getElem?_drop] at hx; exact hx
    · simp at hx) prims_mids (by
      rw [show mids.length = 40 by simp [mids, length_PM], hSx]; push_cast; linarith)
  have p3 := h.piece_int get_73 prim_73 (a := Sx - 37 / 2) (c := 8) (by rw [hSx]; norm_num) (by rw [hSx]; linarith)
    (by push_cast; linarith) (by rw [hSx]; norm_num)
  rw [show mids.length = 40 by simp [mids, length_PM]] at p2
  have f1 : Sx - (((74 : ℕ) : ℝ) + ((40 : ℕ) : ℝ)) / 4 = Sx - 57 / 2 := by push_cast; ring
  have f2 : Sx - ((74 : ℕ) : ℝ) / 4 = Sx - 37 / 2 := by push_cast; ring
  rw [f1, f2] at p2
  have g1 : 8 * (Sx - (-2.24907765)) - (2 * ((114 : ℕ) : ℝ) + 1) = ((-698788 : ℤ) : ℝ) / ((10 ^ 7 : ℤ) : ℝ) := by
    rw [hSx]; norm_num
  have g2 : 8 * (Sx - (Sx - 57 / 2)) - (2 * ((114 : ℕ) : ℝ) + 1) = -1 := by push_cast; ring
  have g3 : 8 * (Sx - (Sx - 37 / 2)) - (2 * ((73 : ℕ) : ℝ) + 1) = 1 := by push_cast; ring
  have g4 : 8 * (Sx - 8) - (2 * ((73 : ℕ) : ℝ) + 1) = ((-1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ) := by rw [hSx]; norm_num
  rw [g1, g2, evalR_neg_one] at p1
  rw [g3, g4, evalR_one] at p3
  -- the numbers
  have n1 := (evB_sound cut_114).1
  have n2 : (evm (prim DL Data.pM114.1.k) : ℝ) ≤ ((-11757014014152500176073633665102274577807440659189486244 : ℤ) : ℝ) :=
    Int.cast_le.2 neg_114
  have n3 : (((198903145696444814967164348237629337285309083799159074176 : ℤ)) : ℝ) ≤ turnSum mids := Int.cast_le.2 sum_mids
  have n4 : (((1259572238935420156061239775834394546689869827773376 : ℤ)) : ℝ) ≤ ev1 (prim DL Data.pM73.1.k) := Int.cast_le.2 one_73
  have n5 := (evB_sound cut_73).2
  have hden : (0 : ℝ) < 8 * DL * B := by have := DL_pos; positivity
  have m1 := div_le_div_of_nonneg_right (sub_le_sub n1 n2) hden.le
  have m2 := div_le_div_of_nonneg_right n3 hden.le
  have m3 := div_le_div_of_nonneg_right (sub_le_sub n4 n5) hden.le
  have tot : ∫ σ in s..8, u σ 0 = (∫ σ in s..(-2.24907765), u σ 0) + ((∫ σ in (-2.24907765)..(Sx - 57 / 2), u σ 0) +
      ((∫ σ in (Sx - 57 / 2)..(Sx - 37 / 2), u σ 0) + ∫ σ in (Sx - 37 / 2)..8, u σ 0)) := by
    have k1 : (-2.24907765 : ℝ) ≤ Sx - 57 / 2 := by rw [hSx]; norm_num
    have k2 : Sx - 37 / 2 ≤ 8 := by rw [hSx]; norm_num
    have k0 : s ≤ -2.24907765 := by linarith
    rw [intervalIntegral.integral_add_adjacent_intervals (hii (by linarith) (by linarith)) (hii (by linarith) k2),
      intervalIntegral.integral_add_adjacent_intervals (hii k0 k1) (hii (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (hii le_rfl k0) (hii k0 (by linarith))]
  have fin : (3.4322 : ℝ) ≤ ((-822260852297480763294775168991650673499847025136023100 : ℤ) - (-11757014014152500176073633665102274577807440659189486244 : ℤ) : ℝ) / (8 * DL * B) + ((198903145696444814967164348237629337285309083799159074176 : ℤ) : ℝ) / (8 * DL * B) +
      ((1259572238935420156061239775834394546689869827773376 : ℤ) - (-72150634521171627498447527231050768487149796291009 : ℤ) : ℝ) / (8 * DL * B) := by
    norm_num [DL, B]
  have w1 : 1e-12 * (Sx - 57 / 2 - -2.24907765) ≤ 1e-9 := by rw [hSx]; norm_num
  have w3 : 1e-12 * (8 - (Sx - 37 / 2)) ≤ (1e-9 : ℝ) := by rw [hSx]; norm_num
  have w2 : 1e-12 * (((40 : ℕ) : ℝ) / 4) ≤ (1e-9 : ℝ) := by norm_num
  rw [tot]
  push_cast at fin m1 m2 m3 p1 p2 p3 w2 ⊢
  linarith

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.FinSol.far8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.FinSol.far8
/-- info: 'CWFlow.Hairclip.S1Ex.FinSol.turning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.FinSol.turning
