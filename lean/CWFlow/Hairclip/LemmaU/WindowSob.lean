import CWFlow.Hairclip.LemmaU.Weight
import CWFlow.Hairclip.Toolkit2.WindowSobolev

/-!
# Lemma U, M2: Lemma W (window Sobolev) for `energyU` (`SCOPE_LEMMA_U.md` §4, M2; `lemmaU_v44.tex:374`)

On a window `[ln(ρ/λ), ln(ρ/λ) + ℓ₁]` inside the region where `Ψ_ρ ≥ w_min` (`LemmaU.PsiU_window_ge`), the
unweighted energy `∫ z_j²` is at most `𝔈^ρ_j / w_min`, and `Toolkit2.abs_le_of_energy` then gives
`|z_0| ≤ S₀(B)`, `|z_1| ≤ S₁(B)` with `S_k(B) = (B_k/(w_min ℓ₁) + 2√(B_k B_{k+1})/w_min)^{1/2}`.
-/

open Set Real MeasureTheory intervalIntegral

namespace CWFlow.Hairclip

namespace Step3

namespace LemmaU

/-- `S₀(B) = (B₀/(w_min ℓ₁) + 2√(B₀B₁)/w_min)^{1/2}` (`lemmaU_v44.tex:374`). -/
noncomputable def S0U (B : ℕ → ℝ) : ℝ := √(B 0 / (wminU * ell1) + 2 * √(B 0 * B 1) / wminU)

/-- `S₁(B) = (B₁/(w_min ℓ₁) + 2√(B₁B₂)/w_min)^{1/2}`. -/
noncomputable def S1U (B : ℕ → ℝ) : ℝ := √(B 1 / (wminU * ell1) + 2 * √(B 1 * B 2) / wminU)

theorem wminU_pos : 0 < wminU := by unfold wminU; norm_num

/-- Iterated derivatives of a `C^{n+k}` function are `C^n`. -/
theorem contDiffAt_iteratedDeriv_aux :
    ∀ (k n : ℕ) (g : ℝ → ℝ) (x : ℝ), ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) g x →
      ContDiffAt ℝ (n : WithTop ℕ∞) (iteratedDeriv k g) x := by
  intro k
  induction k with
  | zero => intro n g x h; simpa using h
  | succ k ih =>
    intro n g x h
    rw [iteratedDeriv_succ']
    refine ih n (deriv g) x ?_
    refine h.derivWithin (m := ((n + k : ℕ) : WithTop ℕ∞)) ?_
    have : (n + k + 1 : ℕ) = n + (k + 1) := by omega
    exact_mod_cast this.le

section regularity

variable {v : ℝ → ℝ} {x : ℝ}

theorem sDer_contDiffAt {n k : ℕ} (hk : n + k ≤ 3) (hv : ContDiffAt ℝ 3 (fun s => v (Real.exp s)) x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun s => sDer k v s) x := by
  have := contDiffAt_iteratedDeriv_aux k n (fun s => v (Real.exp s)) x
    (hv.of_le (by exact_mod_cast hk))
  exact this

theorem sDer_continuousAt {k : ℕ} (hk : k ≤ 3) (hv : ContDiffAt ℝ 3 (fun s => v (Real.exp s)) x) :
    ContinuousAt (sDer k v) x :=
  (sDer_contDiffAt (n := 0) (k := k) (by omega) hv).continuousAt

theorem sDer_hasDerivAt {k : ℕ} (hk : k ≤ 2) (hv : ContDiffAt ℝ 3 (fun s => v (Real.exp s)) x) :
    HasDerivAt (sDer k v) (sDer (k + 1) v x) x := by
  have h1 : ContDiffAt ℝ 1 (sDer k v) x := by
    have := sDer_contDiffAt (n := 1) (k := k) (by omega) hv
    simpa using this
  have hd : DifferentiableAt ℝ (sDer k v) x := h1.differentiableAt (by norm_num)
  have : sDer (k + 1) v x = deriv (sDer k v) x := by
    exact congrFun iteratedDeriv_succ x
  rw [this]
  exact hd.hasDerivAt

end regularity

/-- The window energy bound: `∫_{s_ρ}^{s_ρ+ℓ₁} z_j² ≤ 𝔈^ρ_j / w_min`. -/
theorem window_energy_le {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {j : ℕ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hρ56 : 56 * lam ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hG : ContinuousOn (sDer j v) (Icc (Real.log (ρ / lam)) (Real.log (ρ / lam) + ell1)))
    (hint : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam))) :
    (∫ s in Real.log (ρ / lam)..Real.log (ρ / lam) + ell1, sDer j v s ^ 2)
      ≤ energyU lam1 lam ρ v j / wminU := by
  have hρ : 0 < ρ := by linarith [mul_pos (show (0 : ℝ) < 56 by norm_num) hl]
  have hρl : 0 < ρ / lam := div_pos hρ hl
  set a := Real.log (ρ / lam) with ha
  have hell : 0 < ell1 := ell1_pos
  have hexpell : Real.exp ell1 = 3 / 2 := Real.exp_log (by norm_num)
  have hexpa : Real.exp a = ρ / lam := Real.exp_log hρl
  have hexpb : Real.exp (a + ell1) = 3 / 2 * (ρ / lam) := by rw [Real.exp_add, hexpa, hexpell]; ring
  have h56 : 56 ≤ ρ / lam := by rw [le_div_iff₀ hl]; linarith
  have ha28 : Real.log 28 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have hb : a + ell1 ≤ Real.log (379.5 * lam1 / lam) := by
    rw [ha, ell1, ← Real.log_mul hρl.ne' (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
    have := rChi_mul
    nlinarith
  have hab : a ≤ a + ell1 := by linarith
  have hsub : Set.uIcc a (a + ell1) ⊆ Set.uIcc (Real.log 28) (Real.log (379.5 * lam1 / lam)) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc ha28 hb
  have hint' : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume a (a + ell1) :=
    hint.mono_set hsub
  have hG2 : IntervalIntegrable (fun s => sDer j v s ^ 2) volume a (a + ell1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (hG.pow 2)
  have hw := wminU_pos
  -- pointwise comparison on the window
  have hpt : ∀ s ∈ Icc a (a + ell1), wminU * sDer j v s ^ 2 ≤ PsiU lam1 lam ρ s * sDer j v s ^ 2 := by
    intro s hs
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine PsiU_window_ge h1 hl ?_ ?_ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · calc (56 : ℝ) ≤ ρ / lam := h56
        _ = Real.exp a := hexpa.symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
    · calc lam * Real.exp s ≤ lam * Real.exp (a + ell1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hl.le
        _ = 3 / 2 * ρ := by rw [hexpb]; field_simp
        _ ≤ rChi * lam1 := hρχ
  have hmono : (∫ s in a..a + ell1, wminU * sDer j v s ^ 2)
      ≤ ∫ s in a..a + ell1, PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
    intervalIntegral.integral_mono_on hab (hG2.const_mul wminU) hint' hpt
  have hbig : (∫ s in a..a + ell1, PsiU lam1 lam ρ s * sDer j v s ^ 2) ≤ energyU lam1 lam ρ v j := by
    unfold energyU
    have hnn : ∀ s, 0 ≤ PsiU lam1 lam ρ s * sDer j v s ^ 2 := fun s =>
      mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)
    have hi2 : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
        (a + ell1) (Real.log (379.5 * lam1 / lam)) := hint.mono_set (by
      rw [Set.uIcc_of_le hb, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
    have hi3 : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
        (Real.log 28) a := hint.mono_set (by
      rw [Set.uIcc_of_le ha28, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have e1 := intervalIntegral.integral_add_adjacent_intervals hi3 hint'
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi3.trans hint') hi2
    have n1 : 0 ≤ ∫ s in Real.log 28..a, PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
      intervalIntegral.integral_nonneg ha28 fun s _ => hnn s
    have n2 : 0 ≤ ∫ s in a + ell1..Real.log (379.5 * lam1 / lam), PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
      intervalIntegral.integral_nonneg hb fun s _ => hnn s
    linarith
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [le_div_iff₀ hw]
  linarith

theorem windowSobolev {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {B : ℕ → ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hρ56 : 56 * lam ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hv : ∀ s ∈ Icc (Real.log (ρ / lam)) (Real.log (ρ / lam) + ell1),
      ContDiffAt ℝ 3 (fun s => v (Real.exp s)) s)
    (hint : ∀ j < 3, IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam)))
    (hE : ∀ j < 3, energyU lam1 lam ρ v j ≤ B j) :
    ∀ y ∈ Icc (ρ / lam) (3 / 2 * ρ / lam), |v y| ≤ S0U B ∧ |sDer 1 v (Real.log y)| ≤ S1U B := by
  have hρ : 0 < ρ := by linarith [mul_pos (show (0 : ℝ) < 56 by norm_num) hl]
  have hρl : 0 < ρ / lam := div_pos hρ hl
  set a := Real.log (ρ / lam) with ha
  have hell : 0 < ell1 := ell1_pos
  have hw := wminU_pos
  have hab : a < a + ell1 := by linarith
  have hwin : ∀ k, k ≤ 2 → (∫ s in a..a + ell1, sDer k v s ^ 2) ≤ B k / wminU := by
    intro k hk
    refine (window_energy_le h1 hl hρ56 hρχ ?_ (hint k (by omega))).trans ?_
    · intro s hs
      exact (sDer_continuousAt (k := k) (by omega) (hv s hs)).continuousWithinAt
    · exact div_le_div_of_nonneg_right (hE k (by omega)) hw.le
  have key : ∀ k, k ≤ 1 → ∀ s ∈ Icc a (a + ell1),
      |sDer k v s| ≤ √(B k / (wminU * ell1) + 2 * √(B k * B (k + 1)) / wminU) := by
    intro k hk s hs
    have := Toolkit2.abs_le_of_energy (G := sDer k v) (G1 := sDer (k + 1) v) (a := a) (b := a + ell1)
      (B0 := B k / wminU) (B1 := B (k + 1) / wminU) hab
      (fun s hs => (sDer_continuousAt (k := k) (by omega) (hv s hs)).continuousWithinAt)
      (fun s hs => (sDer_continuousAt (k := k + 1) (by omega) (hv s hs)).continuousWithinAt)
      (fun z hz => sDer_hasDerivAt (k := k) (by omega) (hv z (Ioo_subset_Icc_self hz)))
      (hwin k (by omega)) (hwin (k + 1) (by omega)) s hs
    refine this.trans (le_of_eq ?_)
    congr 1
    have e : B k / wminU * (B (k + 1) / wminU) = B k * B (k + 1) / wminU ^ 2 := by field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hw.le]
    rw [show a + ell1 - a = ell1 by ring]
    field_simp
  intro y hy
  have hyp : 0 < y := lt_of_lt_of_le hρl hy.1
  have hexpell : Real.exp ell1 = 3 / 2 := Real.exp_log (by norm_num)
  have hs : Real.log y ∈ Icc a (a + ell1) := by
    constructor
    · exact Real.log_le_log hρl hy.1
    · rw [ha, ell1, ← Real.log_mul hρl.ne' (by norm_num)]
      refine Real.log_le_log hyp ?_
      calc y ≤ 3 / 2 * ρ / lam := hy.2
        _ = ρ / lam * (3 / 2) := by ring
  constructor
  · have := key 0 (by norm_num) _ hs
    simpa [S0U, Real.exp_log hyp] using this
  · have := key 1 (by norm_num) _ hs
    simpa [S1U] using this

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.window_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_energy_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.windowSobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms windowSobolev

end LemmaU

end Step3

end CWFlow.Hairclip
