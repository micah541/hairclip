import CWFlow.Hairclip.LemmaU.WindowSob
import CWFlow.Hairclip.Zone3V2.Strip

/-!
# Z4 (v2c), step 3: the extended U-fine windows

Unit Z4P. On the window `[s_ρ − ε, s_ρ + ℓ₁]`, `s_ρ = ln(ρ/λ)`, `ε = ln(150/145)`, with `150λ₁ ≤ ρ`,
`(3/2)ρ ≤ 253λ₁`, `λ ≤ λ₁`, the weight of Lemma U is `≥ wminExt` (`η = χ = 1`, `D, φ ≥ 1`, N2
`wminExt_le_WU`). Hence `∫ z_j² ≤ 𝔈^ρ_j/wminExt` on every sub-interval, and the window Sobolev bound gives
`|z₀| ≤ S0X`, `|z₁| ≤ S1X` on the whole extended window when `𝔈^ρ_j ≤ B̂^fine_j`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Hairclip Step3 Step3.LemmaU

/-- `ε = ln(150/145)`. -/
def epsW : ℝ := Real.log (150 / 145)

theorem epsW_pos : 0 < epsW := Real.log_pos (by norm_num)

theorem exp_epsW : Real.exp epsW = 150 / 145 := Real.exp_log (by norm_num)

theorem wminExt_pos : 0 < wminExt := by norm_num [wminExt]

/-- The weight on the extended window. -/
theorem PsiU_ext_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hll : lam ≤ lam1)
    (hρlo : 150 * lam1 ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hσ : s - Real.log (ρ / lam) ∈ Icc (-epsW) ell1) : wminExt ≤ PsiU lam1 lam ρ s := by
  have hρ : 0 < ρ := by linarith
  have hρl : 0 < ρ / lam := div_pos hρ hl
  have hlo : ρ / lam * (145 / 150) ≤ Real.exp s := by
    have : Real.log (ρ / lam) - epsW ≤ s := by linarith [hσ.1]
    calc ρ / lam * (145 / 150) = Real.exp (Real.log (ρ / lam) - epsW) := by
          rw [Real.exp_sub, Real.exp_log hρl, exp_epsW]; ring
      _ ≤ Real.exp s := Real.exp_le_exp.mpr this
  have hhi : Real.exp s ≤ ρ / lam * (3 / 2) := by
    have : s ≤ Real.log (ρ / lam) + ell1 := by linarith [hσ.2]
    calc Real.exp s ≤ Real.exp (Real.log (ρ / lam) + ell1) := Real.exp_le_exp.mpr this
      _ = ρ / lam * (3 / 2) := by rw [Real.exp_add, Real.exp_log hρl, ell1, Real.exp_log (by norm_num)]
  have h56 : 56 ≤ Real.exp s := by
    refine le_trans ?_ hlo
    have : 150 * lam1 / lam ≤ ρ / lam := div_le_div_of_nonneg_right hρlo hl.le
    have h2 : 150 ≤ 150 * lam1 / lam := by rw [le_div_iff₀ hl]; nlinarith
    nlinarith
  have hr : lam * Real.exp s ≤ rChi * lam1 := by
    calc lam * Real.exp s ≤ lam * (ρ / lam * (3 / 2)) := mul_le_mul_of_nonneg_left hhi hl.le
      _ = 3 / 2 * ρ := by field_simp
      _ ≤ rChi * lam1 := hρχ
  unfold PsiU
  rw [etaU_of_ge h56, chiU_of_le h1 (by positivity) hr]
  have hW := wminExt_le_WU hσ
  have hD := DU_ge_one s
  have hp := phiU_ge_one s
  have hw : 0 ≤ wminExt := wminExt_pos.le
  calc wminExt ≤ WU (s - Real.log (ρ / lam)) := hW
    _ = 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * 1 * 1 := by ring
    _ ≤ 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * DU s * phiU s := by
      have := (WU_pos (s - Real.log (ρ / lam))).le
      gcongr

/-- **Sub-interval energy on the extended window**: `∫_c^d z_j² ≤ 𝔈^ρ_j / wminExt`. -/
theorem win_energy_ext {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {j : ℕ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hll : lam ≤ lam1) (hρlo : 150 * lam1 ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hint : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam)))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc (Real.log (ρ / lam) - epsW) (Real.log (ρ / lam) + ell1))
    (hG : ContinuousOn (sDer j v) (Icc c d)) :
    (∫ s in c..d, sDer j v s ^ 2) ≤ energyU lam1 lam ρ v j / wminExt := by
  have hρ : 0 < ρ := by linarith
  have hρl : 0 < ρ / lam := div_pos hρ hl
  set a := Real.log (ρ / lam) with ha
  have hc : a - epsW ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd : d ≤ a + ell1 := (hsub ⟨hcd, le_rfl⟩).2
  have h28 : Real.log 28 ≤ a - epsW := by
    rw [ha, epsW, ← Real.log_div hρl.ne' (by norm_num)]
    refine Real.log_le_log (by norm_num) ?_
    have : 150 * lam1 / lam ≤ ρ / lam := div_le_div_of_nonneg_right hρlo hl.le
    have h2 : 150 ≤ 150 * lam1 / lam := by rw [le_div_iff₀ hl]; nlinarith
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hL : a + ell1 ≤ Real.log (379.5 * lam1 / lam) := by
    rw [ha, ell1, ← Real.log_mul hρl.ne' (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
    have := rChi_mul
    nlinarith
  have hw := wminExt_pos
  have hpt : ∀ s ∈ Icc c d, wminExt * sDer j v s ^ 2 ≤ PsiU lam1 lam ρ s * sDer j v s ^ 2 := by
    intro s hs
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact PsiU_ext_ge h1 hl hll hρlo hρχ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint' : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume c d :=
    hint.mono_set (by
      rw [uIcc_of_le hcd, uIcc_of_le (h28.trans (hc.trans (hcd.trans (hd.trans hL))))]
      exact Icc_subset_Icc (by linarith) (by linarith))
  have hmono : (∫ s in c..d, wminExt * sDer j v s ^ 2) ≤ ∫ s in c..d, PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
    integral_mono_on hcd (((hG.pow 2).intervalIntegrable_of_Icc hcd).const_mul _) hint' hpt
  have hbig : (∫ s in c..d, PsiU lam1 lam ρ s * sDer j v s ^ 2) ≤ energyU lam1 lam ρ v j := by
    unfold energyU
    refine integral_mono_interval (by linarith) hcd (by linarith)
      (Filter.Eventually.of_forall fun s => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)) hint
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [le_div_iff₀ hw]
  linarith

/-- **Window Sobolev bound on the extended window** (`S0X`, `S1X` of N3). -/
theorem win_sob_ext {lam1 lam ρ : ℝ} {v : ℝ → ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hll : lam ≤ lam1) (hρlo : 150 * lam1 ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hv : ∀ s ∈ Icc (Real.log (ρ / lam) - epsW) (Real.log (ρ / lam) + ell1),
      ContDiffAt ℝ 3 (fun s => v (Real.exp s)) s)
    (hint : ∀ j < 3, IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam)))
    (hE : ∀ j < 3, energyU lam1 lam ρ v j ≤ Bf j) :
    ∀ s ∈ Icc (Real.log (ρ / lam) - epsW) (Real.log (ρ / lam) + ell1),
      |sDer 0 v s| ≤ S0X ∧ |sDer 1 v s| ≤ S1X := by
  set a := Real.log (ρ / lam) - epsW
  set b := Real.log (ρ / lam) + ell1
  have hab : a < b := by have := epsW_pos; have := ell1_pos; simp only [a, b]; linarith
  have hw := wminExt_pos
  have hBf : ∀ j, 0 ≤ Bf j := fun j => by unfold Bf; split <;> norm_num
  have hwin : ∀ k, k ≤ 2 → (∫ s in a..b, sDer k v s ^ 2) ≤ Bf k / wminExt := fun k hk =>
    (win_energy_ext h1 hl hll hρlo hρχ (hint k (by omega)) hab.le le_rfl
      fun s hs => (sDer_continuousAt (k := k) (by omega) (hv s hs)).continuousWithinAt).trans
      (div_le_div_of_nonneg_right (hE k (by omega)) hw.le)
  have hlen : ell1 ≤ b - a := by have := epsW_pos; simp only [a, b]; linarith
  have key : ∀ k, k ≤ 1 → ∀ s ∈ Icc a b,
      |sDer k v s| ≤ √(Bf k / (wminExt * ell1) + 2 * √(Bf k * Bf (k + 1)) / wminExt) := by
    intro k hk s hs
    have := Toolkit2.abs_le_of_energy (G := sDer k v) (G1 := sDer (k + 1) v) (a := a) (b := b)
      (B0 := Bf k / wminExt) (B1 := Bf (k + 1) / wminExt) hab
      (fun s hs => (sDer_continuousAt (k := k) (by omega) (hv s hs)).continuousWithinAt)
      (fun s hs => (sDer_continuousAt (k := k + 1) (by omega) (hv s hs)).continuousWithinAt)
      (fun z hz => sDer_hasDerivAt (k := k) (by omega) (hv z (Ioo_subset_Icc_self hz)))
      (hwin k (by omega)) (hwin (k + 1) (by omega)) s hs
    refine this.trans (Real.sqrt_le_sqrt ?_)
    have e : Bf k / wminExt * (Bf (k + 1) / wminExt) = Bf k * Bf (k + 1) / wminExt ^ 2 := by field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hw.le]
    have hell := ell1_pos
    have h1' : Bf k / wminExt / (b - a) ≤ Bf k / (wminExt * ell1) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (hBf k) (by positivity) (mul_le_mul_of_nonneg_left hlen hw.le)
    have h2' : 2 * (√(Bf k * Bf (k + 1)) / wminExt) = 2 * √(Bf k * Bf (k + 1)) / wminExt := by ring
    linarith
  intro s hs
  exact ⟨key 0 (by norm_num) s hs, key 1 (by norm_num) s hs⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.win_sob_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms win_sob_ext

end CWFlow.Hairclip.Zone3V2.Z4
