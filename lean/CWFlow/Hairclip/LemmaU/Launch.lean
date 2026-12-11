import CWFlow.Hairclip.LemmaU.Spec
import CWFlow.Hairclip.LemmaU.LaunchDefs

/-!
# Lemma U, unit U2: Lemma launch (a) + (K2) at `τ₁` (`launch_statement` at `NumUHair`)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.

**Main result** `launch_holds`: for every record `Q : UHairTrue` whose 36 launch fields are linked to the true
quantities (`LaunchLink Q`), every `B : BSData` and every `K` with `K.Bh ≥ B̂ = (4.92217e-6, 5.64998e-4, 0.370787)`
(levels `j < 3`), `launch_statement (NumUHair Q) B K` holds. `Spec.lean` is not edited: `NumU := NumUHair Q`.

Proof (`LU:150`): at `τ₁` the integration range of `𝔈^ρ_j` is `s ∈ [ln 28, ln 379.5]`; it is covered by
`[28, 60]` and the five (H3) windows `[y_k, 1.5y_k]`, `y_k = 50·1.5^k` (`1.5y₄ = 379.6875`). On each piece
`Ψ_ρ ≤ W D φ` (`η, χ ∈ [0,1]`) and `Ψ_ρ z_j² = (Ψ_ρ y/28)·ω z_j²`, `ω = 28/y`; `Ψ_ρ y/28 ≤ c₂` on `[28, 60]`
(`le_c2True`), and `≤ c3Term k` on window `k` (`W ≤ wSup`, `D, φ` nonincreasing, `y ≤ 1.5y_k`). The `ω`-integrals
are `shellE`; (H2) bounds `shellE 28 60 ≤ shellE 14 60`, (H3) the windows. (K2) is closed arithmetic per cell
(`num_i`), from the `NumUHair` literals.

Regularity: `smooth_input B τ₁` gives `s ↦ v(τ₁, e^s)` `C^∞` on `[ln 14, ln 700]`; the integrands agree on the open
interval with continuous ones (`weighted_intervalIntegrable`), which is all the integral comparisons use.
-/

open Set Real MeasureTheory Filter
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open NumUHair

/-- The re-tuned `B̂` (`lemmaU_bhat101_cert.json` `facts.Bhat`; the literals of `Glue.hairK.Bh`). -/
def BhU : ℕ → ℝ
  | 0 => 4.92217e-6
  | 1 => 5.64998e-4
  | _ => 0.370787

/-! ### Generic 1D facts -/

theorem iterWithin_Icc_eq' {g : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n g (Icc a b) x = iteratedDeriv n g x := by
  have e : iteratedDerivWithin n g (Icc a b) x = iteratedDerivWithin n g (Icc a b ∩ Ioo a b) x := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_inter_open isOpen_Ioo hx]
  rw [e, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

theorem intervalIntegrable_congr_Ioo' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : EqOn f g (Ioo a b)) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo] at hf ⊢
  exact hf.congr_fun h measurableSet_Ioo

/-- A weighted level-`j` integrand `φ (∂_s^j v)²` is integrable on `[p, q] ⊆ [A, C]` when `v ∘ exp` is `C^∞` on
`[A, C]` and `φ` is continuous there (endpoint values of `sDer` are junk; the integrand agrees on `(p, q)` with a
continuous one). -/
theorem weighted_intervalIntegrable {v : ℝ → ℝ} {A C p q : ℝ} (hAC : A < C)
    (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc A C)) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc A C))
    (hp : A ≤ p) (hpq : p ≤ q) (hq : q ≤ C) (j : ℕ) :
    IntervalIntegrable (fun s => φ s * sDer j v s ^ 2) volume p q := by
  have hc : ContinuousOn (fun s => φ s * iteratedDerivWithin j (fun s => v (Real.exp s)) (Icc A C) s ^ 2)
      (uIcc p q) := by
    rw [uIcc_of_le hpq]
    exact (hφ.mul ((hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top)
      (uniqueDiffOn_Icc hAC)).pow 2)).mono (Icc_subset_Icc hp hq)
  refine intervalIntegrable_congr_Ioo' hpq hc.intervalIntegrable fun s hs => ?_
  have hs' : s ∈ Ioo A C := ⟨lt_of_le_of_lt hp hs.1, lt_of_lt_of_le hs.2 hq⟩
  simp only [sDer, iterWithin_Icc_eq' j hs']

/-- One piece: `∫ φ z² ≤ c ∫ ω z²` when `φ y/28 ≤ c` on the piece. -/
theorem piece_le {v : ℝ → ℝ} {j : ℕ} {p q c : ℝ} {φ : ℝ → ℝ} (hpq : p ≤ q)
    (hF : IntervalIntegrable (fun s => φ s * sDer j v s ^ 2) volume p q)
    (hG : IntervalIntegrable (fun s => 28 / Real.exp s * sDer j v s ^ 2) volume p q)
    (hb : ∀ s ∈ Icc p q, φ s * (Real.exp s / 28) ≤ c) :
    ∫ s in p..q, φ s * sDer j v s ^ 2 ≤ c * ∫ s in p..q, 28 / Real.exp s * sDer j v s ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hpq hF (hG.const_mul c) fun s hs => ?_
  have hE := (Real.exp_pos s).ne'
  have e : φ s * sDer j v s ^ 2 = (φ s * (Real.exp s / 28)) * (28 / Real.exp s * sDer j v s ^ 2) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (hb s hs) (by positivity)

/-- `Ψ_ρ ≤ W D φ` (`η, χ ∈ [0, 1]`). -/
theorem PsiU_le_WDphi (lam1 lam ρ s : ℝ) :
    PsiU lam1 lam ρ s ≤ WU (s - Real.log (ρ / lam)) * DU s * phiU s := by
  have hη0 := LemmaO.sstep_nonneg (Real.log (Real.exp s / 28) / Real.log 2)
  have hη1 := LemmaO.sstep_le_one (Real.log (Real.exp s / 28) / Real.log 2)
  have hχ0 := LemmaO.sstep_nonneg (Real.log (lam * Real.exp s / (rChi * lam1)) / ell1)
  have hχ1 := LemmaO.sstep_le_one (Real.log (lam * Real.exp s / (rChi * lam1)) / ell1)
  have hη : etaU (Real.exp s) ^ 2 ≤ 1 := by unfold etaU; exact pow_le_one₀ hη0 hη1
  have hχ : chiU lam1 (lam * Real.exp s) ^ 2 ≤ 1 := by
    unfold chiU; exact pow_le_one₀ (by linarith) (by linarith)
  have h1 : etaU (Real.exp s) ^ 2 * chiU lam1 (lam * Real.exp s) ^ 2 ≤ 1 :=
    mul_le_one₀ hη (sq_nonneg _) hχ
  have hX : 0 ≤ WU (s - Real.log (ρ / lam)) * DU s * phiU s :=
    mul_nonneg (mul_nonneg (WU_pos _).le (DU_pos s).le) (phiU_pos s).le
  calc PsiU lam1 lam ρ s
      = (etaU (Real.exp s) ^ 2 * chiU lam1 (lam * Real.exp s) ^ 2) *
          (WU (s - Real.log (ρ / lam)) * DU s * phiU s) := by unfold PsiU; ring
    _ ≤ 1 * (WU (s - Real.log (ρ / lam)) * DU s * phiU s) := mul_le_mul_of_nonneg_right h1 hX
    _ = _ := one_mul _

theorem log_exp_div {s yc : ℝ} (hyc : 0 < yc) : Real.log (Real.exp s / yc) = s - Real.log yc := by
  rw [Real.log_div (Real.exp_pos s).ne' hyc.ne', Real.log_exp]

/-- The `c₂` bound on `[ln 28, ln 60]`. -/
theorem psi_c2 {lam1 lam ρ a b : ℝ} (ha : 0 < a) (hyc : ρ / lam ∈ Icc a b) {s : ℝ}
    (hs : s ∈ Icc (Real.log 28) (Real.log 60)) :
    PsiU lam1 lam ρ s * (Real.exp s / 28) ≤ c2True a b := by
  have hy0 : 0 < ρ / lam := ha.trans_le hyc.1
  have hy : Real.exp s ∈ Icc (28 : ℝ) 60 := by
    constructor
    · have := Real.exp_le_exp.2 hs.1; rwa [Real.exp_log (by norm_num)] at this
    · have := Real.exp_le_exp.2 hs.2; rwa [Real.exp_log (by norm_num)] at this
  have hc := le_c2True ha hyc hy
  unfold c2Fun at hc
  rw [log_exp_div hy0, Real.log_exp] at hc
  have hE : 0 ≤ Real.exp s / 28 := by positivity
  calc PsiU lam1 lam ρ s * (Real.exp s / 28)
      ≤ WU (s - Real.log (ρ / lam)) * DU s * phiU s * (Real.exp s / 28) :=
        mul_le_mul_of_nonneg_right (PsiU_le_WDphi lam1 lam ρ s) hE
    _ = WU (s - Real.log (ρ / lam)) * DU s * phiU s * Real.exp s / 28 := by ring
    _ ≤ c2True a b := hc

/-- The `c₃` window-`k` bound on `[ln y_k, ln 1.5y_k]`. -/
theorem psi_c3 {lam1 lam ρ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hyc : ρ / lam ∈ Icc a b) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (Real.log (yWk k)) (Real.log (3 / 2 * yWk k))) :
    PsiU lam1 lam ρ s * (Real.exp s / 28) ≤ c3Term a b k := by
  have hy0 : 0 < ρ / lam := ha.trans_le hyc.1
  have hk := yWk_pos k
  have hy : Real.exp s ∈ Icc (yWk k) (3 / 2 * yWk k) := by
    constructor
    · have := Real.exp_le_exp.2 hs.1; rwa [Real.exp_log hk] at this
    · have := Real.exp_le_exp.2 hs.2; rwa [Real.exp_log (by positivity)] at this
  have hW := le_wSup (y0 := yWk k) (y1 := 3 / 2 * yWk k) ha hk hyc hy
  rw [log_exp_div hy0] at hW
  have hD : DU s ≤ DU (Real.log (yWk k)) := DU_anti hs.1
  have hφ : phiU s ≤ phiU (Real.log (yWk k)) := phiU_anti hs.1
  have hS0 := wSup_nonneg (y0 := yWk k) (y1 := 3 / 2 * yWk k) ha hab hk (by linarith)
  have hE : Real.exp s / 28 ≤ 3 / 2 * yWk k / 28 := by linarith [hy.2]
  have hE0 : 0 ≤ Real.exp s / 28 := by positivity
  have hW0 := (WU_pos (s - Real.log (ρ / lam))).le
  have hD0 := (DU_pos s).le
  have hφ0 := (phiU_pos s).le
  calc PsiU lam1 lam ρ s * (Real.exp s / 28)
      ≤ WU (s - Real.log (ρ / lam)) * DU s * phiU s * (Real.exp s / 28) :=
        mul_le_mul_of_nonneg_right (PsiU_le_WDphi lam1 lam ρ s) hE0
    _ = WU (s - Real.log (ρ / lam)) * (Real.exp s / 28) * DU s * phiU s := by ring
    _ ≤ wSup a b (yWk k) (3 / 2 * yWk k) * (3 / 2 * yWk k / 28) * DU (Real.log (yWk k)) *
          phiU (Real.log (yWk k)) := by
        apply mul_le_mul _ hφ hφ0 (by have := DU_pos (Real.log (yWk k)); positivity)
        apply mul_le_mul _ hD hD0 (by positivity)
        exact mul_le_mul hW hE hE0 hS0
    _ = c3Term a b k := rfl

/-! ### Lemma launch (a) on one `y_c`-cell -/

/-- **Lemma launch (a)** (`LU:143–150`) for a centre `ρ` with `ρ/λ₁` in the cell `[a, b]`. -/
theorem launch_cell {B : BSData} (h1 : lam1Pos_input B) (hsm : smooth_input B B.τ₁)
    (h2 : handoffH2_input B) (h3 : handoffH3_input B) {a b ρ : ℝ} (ha : 0 < a)
    (hyc : ρ / B.lam1 ∈ Icc a b) {j : ℕ} (hj : j < 3) :
    energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ c2True a b * H2thr j + c3True a b * H3thr j := by
  have hl1 : 0 < B.lam1 := h1
  have hlam : B.lam B.τ₁ = B.lam1 := rfl
  have hab : a ≤ b := hyc.1.trans hyc.2
  -- regularity of the slice
  have hY : B.Ymax B.τ₁ = 700 := by
    unfold BSData.Ymax; rw [hlam]; field_simp
  have hg : ContDiffOn ℝ ∞ (fun s => B.v B.τ₁ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) := by
    have := (fexp_contDiffOn hsm ⟨le_rfl, le_rfl⟩).sub
      (U1exp_contDiff (α₁ := B.alpha B.τ₁) hl1 (hlam ▸ hl1)).contDiffOn
    rw [hY] at this
    exact this
  have h147 : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hFi : ∀ p q : ℝ, Real.log 14 ≤ p → p ≤ q → q ≤ Real.log 700 →
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam B.τ₁) ρ s * sDer j (B.v B.τ₁) s ^ 2) volume p q :=
    fun p q hp hpq hq => weighted_intervalIntegrable h147 hg
      (continuous_PsiU hl1 (hlam ▸ hl1)).continuousOn hp hpq hq j
  have hGi : ∀ p q : ℝ, Real.log 14 ≤ p → p ≤ q → q ≤ Real.log 700 →
      IntervalIntegrable (fun s => 28 / Real.exp s * sDer j (B.v B.τ₁) s ^ 2) volume p q :=
    fun p q hp hpq hq => weighted_intervalIntegrable h147 hg
      (continuousOn_const.div Real.continuous_exp.continuousOn fun s _ => (Real.exp_pos s).ne') hp hpq hq j
  have hF0 : ∀ s, 0 ≤ PsiU B.lam1 (B.lam B.τ₁) ρ s * sDer j (B.v B.τ₁) s ^ 2 :=
    fun s => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)
  have hG0 : ∀ s, 0 ≤ 28 / Real.exp s * sDer j (B.v B.τ₁) s ^ 2 := fun s => by positivity
  -- the break points
  have L : ∀ x y : ℝ, 0 < x → x ≤ y → Real.log x ≤ Real.log y := fun x y hx h => Real.log_le_log hx h
  have hk : ∀ k < 5, 50 ≤ yWk k ∧ 3 / 2 * yWk k ≤ 379.6875 ∧ yWk k ∈ Icc yWin0 yWin1 := by
    intro k hk
    interval_cases k <;> norm_num [yWk, yWin0, yWin1]
  -- one window
  have hwin : ∀ k < 5, ∫ s in Real.log (yWk k)..Real.log (3 / 2 * yWk k),
      PsiU B.lam1 (B.lam B.τ₁) ρ s * sDer j (B.v B.τ₁) s ^ 2 ≤ c3Term a b k * H3thr j := by
    intro k hk5
    obtain ⟨hk0, hk1, hkw⟩ := hk k hk5
    have hpk := yWk_pos k
    have e1 : Real.log 14 ≤ Real.log (yWk k) := L _ _ (by norm_num) (by linarith)
    have e2 : Real.log (yWk k) ≤ Real.log (3 / 2 * yWk k) := L _ _ hpk (by linarith)
    have e3 : Real.log (3 / 2 * yWk k) ≤ Real.log 700 := L _ _ (by positivity) (by linarith)
    have hP := piece_le e2 (hFi _ _ e1 e2 e3) (hGi _ _ e1 e2 e3)
      (fun s hs => psi_c3 (lam1 := B.lam1) ha hab (hlam ▸ hyc) k hs)
    have hH := h3 (yWk k) hkw j hj
    unfold shellE at hH
    exact hP.trans (mul_le_mul_of_nonneg_left hH (c3Term_nonneg ha hab k))
  -- the c₂ piece
  have l28 : Real.log 14 ≤ Real.log 28 := L _ _ (by norm_num) (by norm_num)
  have l60 : Real.log 28 ≤ Real.log 60 := L _ _ (by norm_num) (by norm_num)
  have l607 : Real.log 60 ≤ Real.log 700 := L _ _ (by norm_num) (by norm_num)
  have hc2 : ∫ s in Real.log 28..Real.log 60,
      PsiU B.lam1 (B.lam B.τ₁) ρ s * sDer j (B.v B.τ₁) s ^ 2 ≤ c2True a b * H2thr j := by
    have hP := piece_le l60 (hFi _ _ l28 l60 l607) (hGi _ _ l28 l60 l607)
      (fun s hs => psi_c2 (lam1 := B.lam1) ha (hlam ▸ hyc) hs)
    have hS : ∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.v B.τ₁) s ^ 2 ≤ shellE (B.v B.τ₁) j 14 60 :=
      intervalIntegral.integral_mono_interval l28 l60 le_rfl (Eventually.of_forall fun s => hG0 s)
        (hGi _ _ le_rfl (l28.trans l60) l607)
    exact hP.trans (mul_le_mul_of_nonneg_left (hS.trans (h2 j hj)) (c2True_nonneg ha hab))
  -- assembly
  set F := fun s => PsiU B.lam1 (B.lam B.τ₁) ρ s * sDer j (B.v B.τ₁) s ^ 2 with hFdef
  have y0 : yWk 0 = 50 := by norm_num [yWk]
  have y1 : yWk 1 = 75 := by norm_num [yWk]
  have y2 : yWk 2 = 225 / 2 := by norm_num [yWk]
  have y3 : yWk 3 = 675 / 4 := by norm_num [yWk]
  have y4 : yWk 4 = 2025 / 8 := by norm_num [yWk]
  have w0 := hwin 0 (by norm_num)
  have w1 := hwin 1 (by norm_num)
  have w2 := hwin 2 (by norm_num)
  have w3 := hwin 3 (by norm_num)
  have w4 := hwin 4 (by norm_num)
  rw [y0, show (3 / 2 * 50 : ℝ) = 75 by norm_num] at w0
  rw [y1, show (3 / 2 * 75 : ℝ) = 225 / 2 by norm_num] at w1
  rw [y2, show (3 / 2 * (225 / 2) : ℝ) = 675 / 4 by norm_num] at w2
  rw [y3, show (3 / 2 * (675 / 4) : ℝ) = 2025 / 8 by norm_num] at w3
  rw [y4, show (3 / 2 * (2025 / 8) : ℝ) = 6075 / 16 by norm_num] at w4
  have b50 : Real.log 14 ≤ Real.log 50 := L _ _ (by norm_num) (by norm_num)
  have b5060 : Real.log 50 ≤ Real.log 60 := L _ _ (by norm_num) (by norm_num)
  have b75 : Real.log 60 ≤ Real.log 75 := L _ _ (by norm_num) (by norm_num)
  have b112 : Real.log 75 ≤ Real.log (225 / 2) := L _ _ (by norm_num) (by norm_num)
  have b168 : Real.log (225 / 2) ≤ Real.log (675 / 4) := L _ _ (by norm_num) (by norm_num)
  have b253 : Real.log (675 / 4) ≤ Real.log (2025 / 8) := L _ _ (by norm_num) (by norm_num)
  have b379 : Real.log (2025 / 8) ≤ Real.log (6075 / 16) := L _ _ (by norm_num) (by norm_num)
  have b3795 : Real.log 379.5 ≤ Real.log (6075 / 16) := L _ _ (by norm_num) (by norm_num)
  have b28_3795 : Real.log 28 ≤ Real.log 379.5 := L _ _ (by norm_num) (by norm_num)
  have b7 : Real.log (6075 / 16) ≤ Real.log 700 := L _ _ (by norm_num) (by norm_num)
  have i : ∀ p q : ℝ, Real.log 14 ≤ p → p ≤ q → q ≤ Real.log 700 → IntervalIntegrable F volume p q := hFi
  -- ∫_{28}^{379.5} ≤ ∫_{28}^{379.6875} = the six pieces
  have hU : Real.log (379.5 * B.lam1 / B.lam B.τ₁) = Real.log 379.5 := by rw [hlam]; field_simp
  have hmono : ∫ s in Real.log 28..Real.log 379.5, F s ≤ ∫ s in Real.log 28..Real.log (6075 / 16), F s :=
    intervalIntegral.integral_mono_interval le_rfl b28_3795 b3795 (Eventually.of_forall fun s => hF0 s)
      (i _ _ l28 (l60.trans (b75.trans (b112.trans (b168.trans (b253.trans b379))))) b7)
  have p60 : Real.log 60 ≤ Real.log 700 := l607
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i _ _ l28 l60 p60)
    (i _ _ (l28.trans l60) (b75.trans (b112.trans (b168.trans (b253.trans b379)))) b7)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i _ _ (l28.trans l60) b75 (L _ _ (by norm_num) (by norm_num)))
    (i _ _ ((l28.trans l60).trans b75) (b112.trans (b168.trans (b253.trans b379))) b7)
  have s3 := intervalIntegral.integral_add_adjacent_intervals
    (i _ _ ((l28.trans l60).trans b75) b112 (L _ _ (by norm_num) (by norm_num)))
    (i _ _ (((l28.trans l60).trans b75).trans b112) (b168.trans (b253.trans b379)) b7)
  have s4 := intervalIntegral.integral_add_adjacent_intervals
    (i _ _ (((l28.trans l60).trans b75).trans b112) b168 (L _ _ (by norm_num) (by norm_num)))
    (i _ _ ((((l28.trans l60).trans b75).trans b112).trans b168) (b253.trans b379) b7)
  have s5 := intervalIntegral.integral_add_adjacent_intervals
    (i _ _ ((((l28.trans l60).trans b75).trans b112).trans b168) b253 (L _ _ (by norm_num) (by norm_num)))
    (i _ _ (((((l28.trans l60).trans b75).trans b112).trans b168).trans b253) b379 b7)
  -- ∫_{60}^{75} ≤ ∫_{50}^{75}
  have h6075 : ∫ s in Real.log 60..Real.log 75, F s ≤ ∫ s in Real.log 50..Real.log 75, F s :=
    intervalIntegral.integral_mono_interval b5060 b75 le_rfl (Eventually.of_forall fun s => hF0 s)
      (i _ _ b50 (b5060.trans b75) (L _ _ (by norm_num) (by norm_num)))
  have hc3 : c3True a b = c3Term a b 0 + c3Term a b 1 + c3Term a b 2 + c3Term a b 3 + c3Term a b 4 := by
    simp [c3True, Finset.sum_range_succ]
  unfold energyU
  rw [hU, hc3]
  calc ∫ s in Real.log 28..Real.log 379.5, F s
      ≤ ∫ s in Real.log 28..Real.log (6075 / 16), F s := hmono
    _ = (∫ s in Real.log 28..Real.log 60, F s) + ((∫ s in Real.log 60..Real.log 75, F s) +
          ((∫ s in Real.log 75..Real.log (225 / 2), F s) + ((∫ s in Real.log (225 / 2)..Real.log (675 / 4), F s) +
          ((∫ s in Real.log (675 / 4)..Real.log (2025 / 8), F s) +
            ∫ s in Real.log (2025 / 8)..Real.log (6075 / 16), F s)))) := by
        rw [s5, s4, s3, s2, s1]
    _ ≤ c2True a b * H2thr j + (c3Term a b 0 * H3thr j + (c3Term a b 1 * H3thr j +
          (c3Term a b 2 * H3thr j + (c3Term a b 3 * H3thr j + c3Term a b 4 * H3thr j)))) := by
        exact add_le_add hc2 (add_le_add (h6075.trans w0) (add_le_add w1 (add_le_add w2 (add_le_add w3 w4))))
    _ = c2True a b * H2thr j +
          (c3Term a b 0 + c3Term a b 1 + c3Term a b 2 + c3Term a b 3 + c3Term a b 4) * H3thr j := by ring

/-! ### (K2) at the launch: closed arithmetic per cell (from the `NumUHair` literals) -/

/-- (K2) per cell: `lit(c₂) H_{2,j} + lit(c₃) H_{3,j} ≤ B̂_j` (one theorem per cell; GENERATED by
`U12/tools/gen_launch.py`). -/
theorem num_0 : ∀ j < 3, (1.6853e0 : ℝ) * H2thr j + (1.14674e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_1 : ∀ j < 3, (1.61875e0 : ℝ) * H2thr j + (1.24184e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_2 : ∀ j < 3, (1.534e0 : ℝ) * H2thr j + (1.38321e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_3 : ∀ j < 3, (1.38519e0 : ℝ) * H2thr j + (1.51614e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_4 : ∀ j < 3, (1.22472e0 : ℝ) * H2thr j + (1.68138e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_5 : ∀ j < 3, (1.01384e0 : ℝ) * H2thr j + (1.82366e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_6 : ∀ j < 3, (8.23195e-1 : ℝ) * H2thr j + (1.95119e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_7 : ∀ j < 3, (6.61099e-1 : ℝ) * H2thr j + (2.09667e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_8 : ∀ j < 3, (4.99698e-1 : ℝ) * H2thr j + (2.20634e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_9 : ∀ j < 3, (3.78272e-1 : ℝ) * H2thr j + (2.28669e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_10 : ∀ j < 3, (2.88286e-1 : ℝ) * H2thr j + (2.33974e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_11 : ∀ j < 3, (2.21814e-1 : ℝ) * H2thr j + (2.37551e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_12 : ∀ j < 3, (1.72525e-1 : ℝ) * H2thr j + (2.38797e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_13 : ∀ j < 3, (1.38925e-1 : ℝ) * H2thr j + (2.39315e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_14 : ∀ j < 3, (1.11181e-1 : ℝ) * H2thr j + (2.3981e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_15 : ∀ j < 3, (7.80425e-2 : ℝ) * H2thr j + (2.34029e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_16 : ∀ j < 3, (5.76826e-2 : ℝ) * H2thr j + (2.27371e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]
theorem num_17 : ∀ j < 3, (3.97281e-2 : ℝ) * H2thr j + (2.18525e1 : ℝ) * H3thr j ≤ BhU j := by
  intro j hj; interval_cases j <;> norm_num [H2thr, H3thr, BhU]

theorem H2thr_nonneg (j : ℕ) : 0 ≤ H2thr j := by unfold H2thr; split <;> norm_num
theorem H3thr_nonneg (j : ℕ) : 0 ≤ H3thr j := by unfold H3thr; split <;> norm_num

/-- Chaining one cell: true ≤ field (link) ≤ literal (`NumUHair`), then the (K2) arithmetic. -/
theorem cell_close {E c2T c3T q2 q3 l2 l3 X Y : ℝ} {j : ℕ}
    (hE : E ≤ c2T * H2thr j + c3T * H3thr j) (hq2 : c2T ≤ q2) (hq3 : c3T ≤ q3) (hl2 : q2 ≤ l2) (hl3 : q3 ≤ l3)
    (hnum : l2 * H2thr j + l3 * H3thr j ≤ X) (hX : X ≤ Y) : E ≤ Y := by
  have h2 := H2thr_nonneg j
  have h3 := H3thr_nonneg j
  have := mul_le_mul_of_nonneg_right (hq2.trans hl2) h2
  have := mul_le_mul_of_nonneg_right (hq3.trans hl3) h3
  linarith

/-- **U2: Lemma launch (a) + (K2) at `τ₁`** (`LU:143–148, 159, 460`), i.e. `launch_statement` with
`NumU := NumUHair Q`, for every record `Q` whose launch fields are linked to the true quantities, every `B`, and
every `K` with `B̂ ≤ K.Bh` on `j < 3`. -/
theorem launch_holds (Q : UHairTrue) (hQ : LaunchLink Q) (B : BSData) (K : BSConsts)
    (hK : ∀ j < 3, BhU j ≤ K.Bh j) : launch_statement (NumUHair Q) B K := by
  intro hN h1 hsm h2 h3 ρ hρ j hj
  have hl1 : 0 < B.lam1 := h1
  set yc := ρ / B.lam1 with hyc
  have hlo : (56 : ℝ) ≤ yc := by rw [hyc, le_div_iff₀ hl1]; linarith [hρ.1]
  have hhi : yc ≤ (253 : ℝ) := by
    rw [hyc, div_le_iff₀ hl1]; have := hρ.2; unfold rChi at this; linarith
  -- GENERATED by `U12/tools/gen_launch.py` (18 cells)
  obtain ⟨q2_0, q3_0, q2_1, q3_1, q2_2, q3_2, q2_3, q3_3, q2_4, q3_4, q2_5, q3_5, q2_6, q3_6, q2_7, q3_7, q2_8, q3_8, q2_9, q3_9, q2_10, q3_10, q2_11, q3_11, q2_12, q3_12, q2_13, q3_13, q2_14, q3_14, q2_15, q3_15, q2_16, q3_16, q2_17, q3_17⟩ := hQ
  rcases le_or_gt yc (60 : ℝ) with hb0 | hb0
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (56 : ℝ)) (b := (60 : ℝ)) (by norm_num) ⟨hlo, hb0⟩ hj) q2_0 q3_0
      hN.c2_c56_60 hN.c3_c56_60 (num_0 j hj) (hK j hj)
  rcases le_or_gt yc (64 : ℝ) with hb1 | hb1
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (60 : ℝ)) (b := (64 : ℝ)) (by norm_num) ⟨hb0.le, hb1⟩ hj) q2_1 q3_1
      hN.c2_c60_64 hN.c3_c60_64 (num_1 j hj) (hK j hj)
  rcases le_or_gt yc (70 : ℝ) with hb2 | hb2
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (64 : ℝ)) (b := (70 : ℝ)) (by norm_num) ⟨hb1.le, hb2⟩ hj) q2_2 q3_2
      hN.c2_c64_70 hN.c3_c64_70 (num_2 j hj) (hK j hj)
  rcases le_or_gt yc (76 : ℝ) with hb3 | hb3
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (70 : ℝ)) (b := (76 : ℝ)) (by norm_num) ⟨hb2.le, hb3⟩ hj) q2_3 q3_3
      hN.c2_c70_76 hN.c3_c70_76 (num_3 j hj) (hK j hj)
  rcases le_or_gt yc (84 : ℝ) with hb4 | hb4
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (76 : ℝ)) (b := (84 : ℝ)) (by norm_num) ⟨hb3.le, hb4⟩ hj) q2_4 q3_4
      hN.c2_c76_84 hN.c3_c76_84 (num_4 j hj) (hK j hj)
  rcases le_or_gt yc (92 : ℝ) with hb5 | hb5
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (84 : ℝ)) (b := (92 : ℝ)) (by norm_num) ⟨hb4.le, hb5⟩ hj) q2_5 q3_5
      hN.c2_c84_92 hN.c3_c84_92 (num_5 j hj) (hK j hj)
  rcases le_or_gt yc (100 : ℝ) with hb6 | hb6
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (92 : ℝ)) (b := (100 : ℝ)) (by norm_num) ⟨hb5.le, hb6⟩ hj) q2_6 q3_6
      hN.c2_c92_100 hN.c3_c92_100 (num_6 j hj) (hK j hj)
  rcases le_or_gt yc (110 : ℝ) with hb7 | hb7
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (100 : ℝ)) (b := (110 : ℝ)) (by norm_num) ⟨hb6.le, hb7⟩ hj) q2_7 q3_7
      hN.c2_c100_110 hN.c3_c100_110 (num_7 j hj) (hK j hj)
  rcases le_or_gt yc (120 : ℝ) with hb8 | hb8
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (110 : ℝ)) (b := (120 : ℝ)) (by norm_num) ⟨hb7.le, hb8⟩ hj) q2_8 q3_8
      hN.c2_c110_120 hN.c3_c110_120 (num_8 j hj) (hK j hj)
  rcases le_or_gt yc (130 : ℝ) with hb9 | hb9
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (120 : ℝ)) (b := (130 : ℝ)) (by norm_num) ⟨hb8.le, hb9⟩ hj) q2_9 q3_9
      hN.c2_c120_130 hN.c3_c120_130 (num_9 j hj) (hK j hj)
  rcases le_or_gt yc (140 : ℝ) with hb10 | hb10
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (130 : ℝ)) (b := (140 : ℝ)) (by norm_num) ⟨hb9.le, hb10⟩ hj) q2_10 q3_10
      hN.c2_c130_140 hN.c3_c130_140 (num_10 j hj) (hK j hj)
  rcases le_or_gt yc (150 : ℝ) with hb11 | hb11
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (140 : ℝ)) (b := (150 : ℝ)) (by norm_num) ⟨hb10.le, hb11⟩ hj) q2_11 q3_11
      hN.c2_c140_150 hN.c3_c140_150 (num_11 j hj) (hK j hj)
  rcases le_or_gt yc (159 : ℝ) with hb12 | hb12
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (150 : ℝ)) (b := (159 : ℝ)) (by norm_num) ⟨hb11.le, hb12⟩ hj) q2_12 q3_12
      hN.c2_c150_159 hN.c3_c150_159 (num_12 j hj) (hK j hj)
  rcases le_or_gt yc (16867 / 100 : ℝ) with hb13 | hb13
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (159 : ℝ)) (b := (16867 / 100 : ℝ)) (by norm_num) ⟨hb12.le, hb13⟩ hj) q2_13 q3_13
      hN.c2_c159_16867o100 hN.c3_c159_16867o100 (num_13 j hj) (hK j hj)
  rcases le_or_gt yc (185 : ℝ) with hb14 | hb14
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (16867 / 100 : ℝ)) (b := (185 : ℝ)) (by norm_num) ⟨hb13.le, hb14⟩ hj) q2_14 q3_14
      hN.c2_c16867o100_185 hN.c3_c16867o100_185 (num_14 j hj) (hK j hj)
  rcases le_or_gt yc (200 : ℝ) with hb15 | hb15
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (185 : ℝ)) (b := (200 : ℝ)) (by norm_num) ⟨hb14.le, hb15⟩ hj) q2_15 q3_15
      hN.c2_c185_200 hN.c3_c185_200 (num_15 j hj) (hK j hj)
  rcases le_or_gt yc (220 : ℝ) with hb16 | hb16
  · exact cell_close (launch_cell h1 hsm h2 h3 (a := (200 : ℝ)) (b := (220 : ℝ)) (by norm_num) ⟨hb15.le, hb16⟩ hj) q2_16 q3_16
      hN.c2_c200_220 hN.c3_c200_220 (num_16 j hj) (hK j hj)
  exact cell_close (launch_cell h1 hsm h2 h3 (a := (220 : ℝ)) (b := (253 : ℝ)) (by norm_num) ⟨hb16.le, hhi⟩ hj) q2_17 q3_17
      hN.c2_c220_253 hN.c3_c220_253 (num_17 j hj) (hK j hj)


/-- info: 'CWFlow.Hairclip.Step3.LemmaU.launch_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_cell

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.launch_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_holds

end CWFlow.Hairclip.Step3.LemmaU
