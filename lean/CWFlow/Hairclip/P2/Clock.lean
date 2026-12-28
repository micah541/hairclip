import CWFlow.Hairclip.Prelude
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# P2: scale and clock (unit P2L1, KC5; `P2NEW/PROOF_v2.md` §2)

`λ′ = -λ G(τ, t, λ)`, `t′ = λ⁴`.  `G` is continuous in `τ`, bounded and Lipschitz in `(t, λ)` on boxes `[t₀, T'] × [m, M]` with `T' < T`, `0 < m`.
If every solution satisfies `|log (λ/λ̃)| ≤ 1`, then the solution exists up to the end with `t < T`, or for every `T' < T` there is a solution
whose clock reaches `T'` (the flow time runs up to its end `T` before the end of the interval).  `clock` is one slab, `clock_slabs` a chain of
slabs; the function `G` may change at the joints.
-/

open Set Real Filter
open scoped Topology NNReal

noncomputable section

namespace CWFlow.Hairclip.P2

/-- Solution of the scale–clock system on `[a, s]`. -/
structure ClockSol (G : ℝ → ℝ → ℝ → ℝ) (T t0 l0 a s : ℝ) (tc lam : ℝ → ℝ) : Prop where
  ct : ContinuousOn tc (Icc a s)
  cl : ContinuousOn lam (Icc a s)
  st : tc a = t0
  sl : lam a = l0
  pos : ∀ τ ∈ Icc a s, 0 < lam τ
  ge : ∀ τ ∈ Icc a s, t0 ≤ tc τ
  lt : ∀ τ ∈ Icc a s, tc τ < T
  dt : ∀ τ ∈ Ioo a s, HasDerivAt tc (lam τ ^ 4) τ
  dl : ∀ τ ∈ Ioo a s, HasDerivAt lam (-lam τ * G τ (tc τ) (lam τ)) τ

/-- What is needed of the right side on `[a, b]`. -/
structure ClockRHS (G : ℝ → ℝ → ℝ → ℝ) (T t0 a b : ℝ) : Prop where
  cont : ∀ t, t0 ≤ t → t < T → ∀ l, 0 < l → ContinuousOn (fun τ => G τ t l) (Icc a b)
  bdd : ∀ T' < T, ∀ m > 0, ∀ M, ∃ B, ∀ τ ∈ Icc a b, ∀ t ∈ Icc t0 T', ∀ l ∈ Icc m M, |G τ t l| ≤ B
  lip : ∀ T' < T, ∀ m > 0, ∀ M, ∃ L, ∀ τ ∈ Icc a b, ∀ t ∈ Icc t0 T', ∀ l ∈ Icc m M, ∀ t' ∈ Icc t0 T', ∀ l' ∈ Icc m M,
    |G τ t l - G τ t' l'| ≤ L * (|t - t'| + |l - l'|)

/-- Clamp to `[m, M]`. -/
def clp (m M x : ℝ) : ℝ := max m (min x M)

theorem clp_mem {m M : ℝ} (h : m ≤ M) (x : ℝ) : clp m M x ∈ Icc m M := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩
theorem clp_eq {m M x : ℝ} (h : x ∈ Icc m M) : clp m M x = x := by unfold clp; rw [min_eq_left h.2, max_eq_right h.1]
theorem clp_lip (m M x y : ℝ) : |clp m M x - clp m M y| ≤ |x - y| := by
  unfold clp
  have a := abs_max_sub_max_le_max m (min x M) m (min y M)
  have b := abs_min_sub_min_le_max x M y M
  rw [sub_self, abs_zero] at a b
  exact a.trans (max_le (abs_nonneg _) (b.trans (max_le le_rfl (abs_nonneg _))))

theorem log_one_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |log (x / y)| ≤ 1) : y / 4 < x ∧ x < 4 * y := by
  have h1 := abs_le.1 h
  have q : 0 < x / y := div_pos hx hy
  have e3 : exp 1 < 4 := by have := exp_one_lt_d9; linarith
  have a : x / y ≤ exp 1 := (log_le_iff_le_exp q).1 h1.2
  have b : exp (-1) ≤ x / y := (le_log_iff_exp_le q).1 h1.1
  have c : 1 / 4 < exp (-1) := by
    rw [exp_neg, one_div]; exact inv_strictAnti₀ (exp_pos 1) e3
  rw [div_le_iff₀ hy] at a
  rw [le_div_iff₀ hy] at b
  constructor <;> nlinarith

/-- **KC5, one slab.** -/
theorem clock {a b T t0 l0 : ℝ} (hab : a ≤ b) (ht : t0 < T) (hl : 0 < l0) {G : ℝ → ℝ → ℝ → ℝ} (hG : ClockRHS G T t0 a b) {lt : ℝ → ℝ}
    (cb : ContinuousOn lt (Icc a b)) (pb : ∀ τ ∈ Icc a b, 0 < lt τ)
    (H : ∀ s ∈ Icc a b, ∀ tc lam, ClockSol G T t0 l0 a s tc lam → ∀ τ ∈ Icc a s, |log (lam τ / lt τ)| ≤ 1) :
    (∃ tc lam, ClockSol G T t0 l0 a b tc lam) ∨
      ∀ T', t0 < T' → T' < T → ∃ s ∈ Icc a b, ∃ tc lam, ClockSol G T t0 l0 a s tc lam ∧ tc s = T' := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha⟩ cb
  obtain ⟨q, hq, hqM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ cb
  have hpm' : ∀ τ ∈ Icc a b, lt p ≤ lt τ := fun τ h => hpm h
  have hqM' : ∀ τ ∈ Icc a b, lt τ ≤ lt q := fun τ h => hqM h
  set m := lt p / 4 with hm
  set M := 4 * lt q with hM
  have m0 : 0 < m := by have := pb p hp; positivity
  have mM : m ≤ M := by have := pb p hp; have := hpm' q hq; rw [hm, hM]; linarith
  have M0 : 0 < M := m0.trans_le mM
  -- for each `T'`: a solution up to the end, or up to the time where the clock is `T'`
  have key : ∀ T', t0 < T' → T' < T → ∃ s ∈ Icc a b, ∃ tc lam, ClockSol G T t0 l0 a s tc lam ∧ (s = b ∨ tc s = T') := by
    intro T' h0 h1
    obtain ⟨B, hB⟩ := hG.bdd T' h1 m m0 M
    obtain ⟨L, hL⟩ := hG.lip T' h1 m m0 M
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hB a ha t0 ⟨le_rfl, h0.le⟩ m ⟨le_rfl, mM⟩)
    set L' := max L 0
    have L0 : 0 ≤ L' := le_max_right _ _
    set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ x => (clp m M x.2 ^ 4, -clp m M x.2 * G τ (clp t0 T' x.1) (clp m M x.2)) with hf
    have ct := fun x => clp_mem h0.le x
    have cm := fun x => clp_mem mM x
    set C := max (M ^ 4) (M * B)
    have C0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ M ^ 4).trans (le_max_left _ _)
    set K := max (4 * M ^ 3) (B + M * (L' * 2))
    have K0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ 4 * M ^ 3).trans (le_max_left _ _)
    have hP : IsPicardLindelof f (⟨a, ha⟩ : Icc a b) (t0, l0) (Real.toNNReal (C * (b - a))) 0 (Real.toNNReal C) (Real.toNNReal K) := by
      refine ⟨fun τ hτ => ?_, fun x _ => ?_, fun τ hτ x _ => ?_, ?_⟩
      · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
        rw [Real.coe_toNNReal _ K0]
        have d1 : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
        have d2 : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
        have D0 : 0 ≤ dist x y := dist_nonneg
        have g1 := (clp_lip t0 T' x.1 y.1).trans d1
        have g2 := (clp_lip m M x.2 y.2).trans d2
        set u := clp m M x.2
        set v := clp m M y.2
        have hu : u ∈ Icc m M := cm _
        have hv : v ∈ Icc m M := cm _
        have u0 : 0 ≤ u := m0.le.trans hu.1
        have v0 : 0 ≤ v := m0.le.trans hv.1
        refine max_le ?_ ?_
        · rw [Real.dist_eq]
          have e : u ^ 4 - v ^ 4 = (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) * (u - v) := by ring
          have b1 : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * M ^ 3 := by
            have a1 := pow_le_pow_left₀ u0 hu.2 3
            have a2 := mul_le_mul (pow_le_pow_left₀ u0 hu.2 2) hv.2 v0 (by positivity)
            have a3 := mul_le_mul hu.2 (pow_le_pow_left₀ v0 hv.2 2) (by positivity) M0.le
            have a4 := pow_le_pow_left₀ v0 hv.2 3
            nlinarith
          show |u ^ 4 - v ^ 4| ≤ _
          rw [e, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul (b1.trans (le_max_left _ _)) g2 (abs_nonneg _) K0
        · rw [Real.dist_eq]
          show |-u * G τ (clp t0 T' x.1) u - -v * G τ (clp t0 T' y.1) v| ≤ _
          have e : -u * G τ (clp t0 T' x.1) u - -v * G τ (clp t0 T' y.1) v =
              -((u - v) * G τ (clp t0 T' x.1) u + v * (G τ (clp t0 T' x.1) u - G τ (clp t0 T' y.1) v)) := by ring
          rw [e, abs_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg v0]
          have a1 := mul_le_mul g2 (hB τ hτ _ (ct x.1) u hu) (abs_nonneg _) D0
          have a2 : |G τ (clp t0 T' x.1) u - G τ (clp t0 T' y.1) v| ≤ L' * (dist x y + dist x y) :=
            (hL τ hτ _ (ct x.1) u hu _ (ct y.1) v hv).trans
              (mul_le_mul (le_max_left _ _) (add_le_add g1 g2) (by positivity) L0)
          have a3 := mul_le_mul hv.2 a2 (abs_nonneg _) M0.le
          have a4 := mul_le_mul_of_nonneg_right (le_max_right (4 * M ^ 3) (B + M * (L' * 2))) D0
          show _ ≤ K * dist x y
          linarith
      · refine ContinuousOn.prodMk continuousOn_const (continuousOn_const.mul ?_)
        exact hG.cont _ (ct x.1).1 ((ct x.1).2.trans_lt h1) _ (m0.trans_le (cm x.2).1)
      · rw [Real.coe_toNNReal _ C0]
        have hu := cm x.2
        have u0 : 0 ≤ clp m M x.2 := m0.le.trans hu.1
        refine max_le ?_ ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact (pow_le_pow_left₀ u0 hu.2 4).trans (le_max_left _ _)
        · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg u0]
          exact (mul_le_mul hu.2 (hB τ hτ _ (ct x.1) _ hu) (abs_nonneg _) M0.le).trans (le_max_right _ _)
      · have hba : 0 ≤ b - a := sub_nonneg.2 hab
        rw [Real.coe_toNNReal _ C0, Real.coe_toNNReal _ (mul_nonneg C0 hba)]
        simp [max_eq_left hba]
    obtain ⟨w, hw0, hw⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hw0' : w a = (t0, l0) := hw0
    set tc : ℝ → ℝ := fun τ => (w τ).1 with htc
    set lam : ℝ → ℝ := fun τ => (w τ).2 with hlam
    have wc : ContinuousOn w (Icc a b) := fun τ hτ => (hw τ hτ).continuousWithinAt
    have tcc : ContinuousOn tc (Icc a b) := continuous_fst.comp_continuousOn wc
    have lcc : ContinuousOn lam (Icc a b) := continuous_snd.comp_continuousOn wc
    have ta : tc a = t0 := by simp only [htc, hw0']
    have la : lam a = l0 := by simp only [hlam, hw0']
    have wd : ∀ τ ∈ Ioo a b, HasDerivAt w (f τ (w τ)) τ := fun τ hτ =>
      (hw τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have td : ∀ τ ∈ Ioo a b, HasDerivAt tc (clp m M (lam τ) ^ 4) τ := fun τ hτ =>
      (hasFDerivAt_fst (𝕜 := ℝ) (p := w τ)).comp_hasDerivAt τ (wd τ hτ)
    have ld : ∀ τ ∈ Ioo a b, HasDerivAt lam (-clp m M (lam τ) * G τ (clp t0 T' (tc τ)) (clp m M (lam τ))) τ := fun τ hτ =>
      (hasFDerivAt_snd (𝕜 := ℝ) (p := w τ)).comp_hasDerivAt τ (wd τ hτ)
    have mono : MonotoneOn tc (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) tcc ?_ ?_
      · rw [interior_Icc]; exact fun τ hτ => (td τ hτ).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro τ hτ; rw [(td τ hτ).deriv]; exact pow_nonneg (m0.le.trans (cm _).1) 4
    have tge : ∀ τ ∈ Icc a b, t0 ≤ tc τ := fun τ hτ => by rw [← ta]; exact mono ha hτ hτ.1
    have sol : ∀ s ∈ Icc a b, tc s ≤ T' → (∀ τ ∈ Icc a s, lam τ ∈ Icc m M) → ClockSol G T t0 l0 a s tc lam := by
      intro s hs hts hls
      have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
      have tle : ∀ τ ∈ Icc a s, tc τ ≤ T' := fun τ hτ => (mono (sub hτ) hs hτ.2).trans hts
      refine ⟨tcc.mono sub, lcc.mono sub, ta, la, fun τ hτ => m0.trans_le (hls τ hτ).1, fun τ hτ => tge τ (sub hτ),
        fun τ hτ => (tle τ hτ).trans_lt h1, fun τ hτ => ?_, fun τ hτ => ?_⟩
      · have := td τ ⟨hτ.1, hτ.2.trans_le hs.2⟩
        rwa [clp_eq (hls τ (Ioo_subset_Icc_self hτ))] at this
      · have := ld τ ⟨hτ.1, hτ.2.trans_le hs.2⟩
        rwa [clp_eq (hls τ (Ioo_subset_Icc_self hτ)),
          clp_eq ⟨tge τ (sub (Ioo_subset_Icc_self hτ)), tle τ (Ioo_subset_Icc_self hτ)⟩] at this
    have strict : ∀ s ∈ Icc a b, ClockSol G T t0 l0 a s tc lam → ∀ τ ∈ Icc a s, lam τ ∈ Ioo m M := by
      intro s hs hS τ hτ
      have hτ' : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans hs.2⟩
      have := log_one_lt (hS.pos τ hτ) (pb τ hτ') (H s hs tc lam hS τ hτ)
      have h3 := hpm' τ hτ'
      have h4 := hqM' τ hτ'
      exact ⟨by rw [hm]; linarith, by rw [hM]; linarith⟩
    have sola : ClockSol G T t0 l0 a a tc lam := by
      refine ⟨by simp, by simp, ta, la, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
      · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
        rw [la]; exact hl
      · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
        rw [ta]
      · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
        rw [ta]; exact ht
      · exact absurd (hτ.1.trans hτ.2) (lt_irrefl _)
      · exact absurd (hτ.1.trans hτ.2) (lt_irrefl _)
    -- the clamp of `lam` is never active before the clock reaches `T'`
    have inside : ∀ s ∈ Icc a b, tc s ≤ T' → ∀ τ ∈ Icc a s, lam τ ∈ Icc m M := by
      intro s hs hts
      by_contra hcon
      push Not at hcon
      obtain ⟨τ1, hτ1, hbad⟩ := hcon
      have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
      set A := Icc a s ∩ lam ⁻¹' (Ioo m M)ᶜ with hA
      have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
        ((lcc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl) inter_subset_left
      obtain ⟨σ, hσ, hmin⟩ := hAc.exists_isLeast ⟨τ1, hτ1, fun h => hbad (Ioo_subset_Icc_self h)⟩
      have aσ : a < σ := by
        rcases hσ.1.1.eq_or_lt with h | h
        · exact absurd (strict a ha sola a (left_mem_Icc.2 le_rfl)) (by rw [h]; exact hσ.2)
        · exact h
      have before : MapsTo lam (Ico a σ) (Icc m M) := fun τ hτ => by
        by_contra hh
        exact absurd (hmin ⟨⟨hτ.1, hτ.2.le.trans hσ.1.2⟩, fun h => hh (Ioo_subset_Icc_self h)⟩) (not_le.2 hτ.2)
      have hcl := before.closure_of_continuousOn (by
        rw [closure_Ico aσ.ne]; exact lcc.mono (Icc_subset_Icc_right (hσ.1.2.trans hs.2)))
      rw [closure_Ico aσ.ne, isClosed_Icc.closure_eq] at hcl
      have hσb : σ ∈ Icc a b := sub hσ.1
      exact hσ.2 (strict σ hσb (sol σ hσb ((mono hσb hs hσ.1.2).trans hts) hcl) σ (right_mem_Icc.2 aσ.le))
    rcases le_total (tc b) T' with h | h
    · exact ⟨b, right_mem_Icc.2 hab, tc, lam, sol b (right_mem_Icc.2 hab) h (inside b (right_mem_Icc.2 hab) h), Or.inl rfl⟩
    · obtain ⟨s, hs, hsT⟩ := intermediate_value_Icc hab tcc ⟨by rw [ta]; exact h0.le, h⟩
      exact ⟨s, hs, tc, lam, sol s hs hsT.le (inside s hs hsT.le), Or.inr hsT⟩
  by_cases hb : ∃ tc lam, ClockSol G T t0 l0 a b tc lam
  · exact Or.inl hb
  · refine Or.inr fun T' h0 h1 => ?_
    obtain ⟨s, hs, tc, lam, hS, h | h⟩ := key T' h0 h1
    · exact absurd ⟨tc, lam, h ▸ hS⟩ hb
    · exact ⟨s, hs, tc, lam, hS, h⟩

/-! ### Chain of slabs -/

/-- Solution on `[tg 0, s]` through the slabs `[tg i, tg (i+1)]`, `i < n`. -/
structure MSol (n : ℕ) (tg : ℕ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℝ) (T t0 l0 s : ℝ) (tc lam : ℝ → ℝ) : Prop where
  ct : ContinuousOn tc (Icc (tg 0) s)
  cl : ContinuousOn lam (Icc (tg 0) s)
  st : tc (tg 0) = t0
  sl : lam (tg 0) = l0
  pos : ∀ τ ∈ Icc (tg 0) s, 0 < lam τ
  ge : ∀ τ ∈ Icc (tg 0) s, t0 ≤ tc τ
  lt : ∀ τ ∈ Icc (tg 0) s, tc τ < T
  dt : ∀ i < n, ∀ τ ∈ Ioo (tg i) (tg (i + 1)), τ < s → HasDerivAt tc (lam τ ^ 4) τ
  dl : ∀ i < n, ∀ τ ∈ Ioo (tg i) (tg (i + 1)), τ < s → HasDerivAt lam (-lam τ * G i τ (tc τ) (lam τ)) τ

theorem grid_mono {n : ℕ} {tg : ℕ → ℝ} (hg : ∀ i < n, tg i < tg (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : tg i ≤ tg j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hg j (by omega)).le

theorem MSol.restrict {n : ℕ} {tg : ℕ → ℝ} {G : ℕ → ℝ → ℝ → ℝ → ℝ} {T t0 l0 s s' : ℝ} {tc lam : ℝ → ℝ} (h : MSol n tg G T t0 l0 s tc lam)
    (hs : s' ≤ s) : MSol n tg G T t0 l0 s' tc lam := by
  have sub : Icc (tg 0) s' ⊆ Icc (tg 0) s := Icc_subset_Icc_right hs
  exact ⟨h.ct.mono sub, h.cl.mono sub, h.st, h.sl, fun τ hτ => h.pos τ (sub hτ), fun τ hτ => h.ge τ (sub hτ), fun τ hτ => h.lt τ (sub hτ),
    fun i hi τ hτ h1 => h.dt i hi τ hτ (h1.trans_le hs), fun i hi τ hτ h1 => h.dl i hi τ hτ (h1.trans_le hs)⟩

/-- Continuation of a solution into the next slab. -/
theorem MSol.glue {n m : ℕ} {tg : ℕ → ℝ} (hg : ∀ i < n, tg i < tg (i + 1)) (hm : m < n) {G : ℕ → ℝ → ℝ → ℝ → ℝ} {T t0 l0 s : ℝ}
    {tc lam tc' lam' : ℝ → ℝ} (h : MSol n tg G T t0 l0 (tg m) tc lam) (hs : s ∈ Icc (tg m) (tg (m + 1)))
    (h' : ClockSol (G m) T (tc (tg m)) (lam (tg m)) (tg m) s tc' lam') :
    MSol n tg G T t0 l0 s (fun τ => if τ ≤ tg m then tc τ else tc' τ) (fun τ => if τ ≤ tg m then lam τ else lam' τ) := by
  have h0m : tg 0 ≤ tg m := grid_mono hg (Nat.zero_le _) hm.le
  have cont : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc (tg 0) (tg m)) → ContinuousOn g (Icc (tg m) s) → g (tg m) = f (tg m) →
      ContinuousOn (fun τ => if τ ≤ tg m then f τ else g τ) (Icc (tg 0) s) := by
    intro f g hf hg' e
    rw [← Icc_union_Icc_eq_Icc h0m hs.1]
    refine ContinuousOn.union_of_isClosed (hf.congr fun τ hτ => if_pos hτ.2) (hg'.congr fun τ hτ => ?_) isClosed_Icc isClosed_Icc
    show (if τ ≤ tg m then f τ else g τ) = g τ
    split_ifs with h3
    · rw [le_antisymm h3 hτ.1, e]
    · rfl
  have split : ∀ τ ∈ Icc (tg 0) s, τ ∈ Icc (tg 0) (tg m) ∨ (¬ τ ≤ tg m ∧ τ ∈ Icc (tg m) s) := fun τ hτ => by
    rcases le_or_gt τ (tg m) with h3 | h3
    · exact Or.inl ⟨hτ.1, h3⟩
    · exact Or.inr ⟨not_le.2 h3, h3.le, hτ.2⟩
  have loc : ∀ {f g : ℝ → ℝ} {i : ℕ}, i < n → ∀ τ ∈ Ioo (tg i) (tg (i + 1)), τ < s →
      (i < m ∧ τ < tg m ∧ (fun τ => if τ ≤ tg m then f τ else g τ) =ᶠ[𝓝 τ] f) ∨
        (i = m ∧ tg m < τ ∧ (fun τ => if τ ≤ tg m then f τ else g τ) =ᶠ[𝓝 τ] g) := by
    intro f g i hi τ hτ hτs
    rcases lt_trichotomy i m with h3 | h3 | h3
    · have : τ < tg m := hτ.2.trans_le (grid_mono hg h3 hm.le)
      exact Or.inl ⟨h3, this, eventually_of_mem (Iio_mem_nhds this) fun y hy => if_pos (le_of_lt hy)⟩
    · subst h3
      exact Or.inr ⟨rfl, hτ.1, eventually_of_mem (Ioi_mem_nhds hτ.1) fun y hy => if_neg (not_le.2 hy)⟩
    · have : tg (m + 1) ≤ tg i := grid_mono hg h3 hi.le
      linarith [hτ.1, hs.2]
  refine ⟨cont h.ct h'.ct h'.st, cont h.cl h'.cl h'.sl, ?_, ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i hi τ hτ hτs => ?_,
    fun i hi τ hτ hτs => ?_⟩
  · simp only [if_pos h0m, h.st]
  · simp only [if_pos h0m, h.sl]
  · rcases split τ hτ with h3 | ⟨h3, h4⟩
    · simp only [if_pos h3.2]; exact h.pos τ h3
    · simp only [if_neg h3]; exact h'.pos τ h4
  · rcases split τ hτ with h3 | ⟨h3, h4⟩
    · simp only [if_pos h3.2]; exact h.ge τ h3
    · simp only [if_neg h3]; exact (h.ge (tg m) (right_mem_Icc.2 h0m)).trans (h'.ge τ h4)
  · rcases split τ hτ with h3 | ⟨h3, h4⟩
    · simp only [if_pos h3.2]; exact h.lt τ h3
    · simp only [if_neg h3]; exact h'.lt τ h4
  · rcases loc (f := tc) (g := tc') hi τ hτ hτs with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · simp only [if_pos h4.le]; exact (h.dt i hi τ hτ h4).congr_of_eventuallyEq h5
    · simp only [if_neg (not_le.2 h4)]; exact (h'.dt τ ⟨h4, hτs⟩).congr_of_eventuallyEq h5
  · rcases loc (f := lam) (g := lam') hi τ hτ hτs with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · simp only [if_pos h4.le]; exact (h.dl i hi τ hτ h4).congr_of_eventuallyEq h5
    · simp only [if_neg (not_le.2 h4)]; subst h3; exact (h'.dl τ ⟨h4, hτs⟩).congr_of_eventuallyEq h5

/-- **KC5 on a chain of slabs.** -/
theorem clock_slabs {n : ℕ} {tg : ℕ → ℝ} (hg : ∀ i < n, tg i < tg (i + 1)) {T t0 l0 : ℝ} (ht : t0 < T) (hl : 0 < l0)
    {G : ℕ → ℝ → ℝ → ℝ → ℝ} (hG : ∀ i < n, ClockRHS (G i) T t0 (tg i) (tg (i + 1))) {lt : ℕ → ℝ → ℝ}
    (cb : ∀ i < n, ContinuousOn (lt i) (Icc (tg i) (tg (i + 1)))) (pb : ∀ i < n, ∀ τ ∈ Icc (tg i) (tg (i + 1)), 0 < lt i τ)
    (H : ∀ s ∈ Icc (tg 0) (tg n), ∀ tc lam, MSol n tg G T t0 l0 s tc lam → ∀ i < n, ∀ τ ∈ Icc (tg i) (tg (i + 1)), τ ≤ s →
      |log (lam τ / lt i τ)| ≤ 1) :
    (∃ tc lam, MSol n tg G T t0 l0 (tg n) tc lam) ∨
      ∀ T', t0 < T' → T' < T → ∃ s ∈ Icc (tg 0) (tg n), ∃ tc lam, MSol n tg G T t0 l0 s tc lam ∧ tc s = T' := by
  have main : ∀ m ≤ n, (∃ tc lam, MSol n tg G T t0 l0 (tg m) tc lam) ∨
      ∀ T', t0 < T' → T' < T → ∃ s ∈ Icc (tg 0) (tg m), ∃ tc lam, MSol n tg G T t0 l0 s tc lam ∧ tc s = T' := by
    intro m
    induction m with
    | zero =>
      intro _
      refine Or.inl ⟨fun _ => t0, fun _ => l0, continuousOn_const, continuousOn_const, rfl, rfl, fun _ _ => hl, fun _ _ => le_rfl,
        fun _ _ => ht, fun i hi τ hτ h1 => ?_, fun i hi τ hτ h1 => ?_⟩
      · exact absurd (h1.trans_le (grid_mono hg (Nat.zero_le i) hi.le)) (not_lt.2 hτ.1.le)
      · exact absurd (h1.trans_le (grid_mono hg (Nat.zero_le i) hi.le)) (not_lt.2 hτ.1.le)
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      have h0m : tg 0 ≤ tg m := grid_mono hg (Nat.zero_le _) hmn.le
      have hmm := (hg m hmn).le
      rcases ih hmn.le with ⟨tc, lam, hS⟩ | h
      · have hr : tg m ∈ Icc (tg 0) (tg m) := right_mem_Icc.2 h0m
        have hge := hS.ge _ hr
        have hG' : ClockRHS (G m) T (tc (tg m)) (tg m) (tg (m + 1)) := by
          have g := hG m hmn
          refine ⟨fun t h1 => g.cont t (hge.trans h1), fun T' h1 μ h2 M => ?_, fun T' h1 μ h2 M => ?_⟩
          · obtain ⟨B, hB⟩ := g.bdd T' h1 μ h2 M
            exact ⟨B, fun τ hτ t h3 => hB τ hτ t ⟨hge.trans h3.1, h3.2⟩⟩
          · obtain ⟨L, hL⟩ := g.lip T' h1 μ h2 M
            exact ⟨L, fun τ hτ t h3 l h4 t' h5 => hL τ hτ t ⟨hge.trans h3.1, h3.2⟩ l h4 t' ⟨hge.trans h5.1, h5.2⟩⟩
        have hend : tg (m + 1) ≤ tg n := grid_mono hg hm le_rfl
        rcases clock hmm (hS.lt _ hr) (hS.pos _ hr) hG' (cb m hmn) (pb m hmn) (fun s hs tc' lam' hS' τ hτ => by
          have hgl := hS.glue hg hmn hs hS'
          have := H s ⟨h0m.trans hs.1, hs.2.trans hend⟩ _ _ hgl m hmn τ ⟨hτ.1, hτ.2.trans hs.2⟩ hτ.2
          rcases hτ.1.eq_or_lt with h3 | h3
          · subst h3; simp only [le_refl, if_true] at this; rw [hS'.sl]; exact this
          · simp only [if_neg (not_le.2 h3)] at this; exact this) with ⟨tc', lam', hS'⟩ | h2
        · exact Or.inl ⟨_, _, hS.glue hg hmn (right_mem_Icc.2 hmm) hS'⟩
        · refine Or.inr fun T' h3 h4 => ?_
          rcases le_or_gt T' (tc (tg m)) with h5 | h5
          · obtain ⟨s, hs, e⟩ := intermediate_value_Icc h0m hS.ct ⟨by rw [hS.st]; exact h3.le, h5⟩
            exact ⟨s, ⟨hs.1, hs.2.trans hmm⟩, tc, lam, hS.restrict hs.2, e⟩
          · obtain ⟨s, hs, tc', lam', hS', e⟩ := h2 T' h5 h4
            refine ⟨s, ⟨h0m.trans hs.1, hs.2⟩, _, _, hS.glue hg hmn hs hS', ?_⟩
            have : ¬ s ≤ tg m := fun h6 => by
              have := le_antisymm h6 hs.1
              rw [this, hS'.st] at e; exact absurd e h5.ne
            simp only [if_neg this, e]
      · refine Or.inr fun T' h3 h4 => ?_
        obtain ⟨s, hs, r⟩ := h T' h3 h4
        exact ⟨s, ⟨hs.1, hs.2.trans hmm⟩, r⟩
  exact main n le_rfl

/-- info: 'CWFlow.Hairclip.P2.clock_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clock_slabs

end CWFlow.Hairclip.P2
