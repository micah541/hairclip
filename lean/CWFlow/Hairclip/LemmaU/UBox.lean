import CWFlow.Hairclip.LemmaU.ForcingNorm
import CWFlow.Hairclip.LemmaU.QOuterConsumer

/-!
# Lemma U, unit M10: the coefficient box (U1) on the whole support (`LU:101–104, 250, 367–368`)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`; plan `LU_PLAN.md` §2 (M10).

The box `𝓑` (`LU:102`): `|f| ≤ M₀ = 0.15`, `|y f_y| ≤ M₁ = 0.52`, `|z₀| ≤ 0.16`, `|z₁| ≤ M₁ᶻ = 0.534`,
`|U₁| ≤ U_max = 0.09`, on the support `{y ≥ 28, λy ≤ 379.5λ₁}` of `Ψ_ρ`, at every `τ ∈ [τ₁, σ]`
(`uBox`). Region by region (`LU:250, 368`):

* **core / inner ramp** `y ∈ [28, 60]` (`uBox_core`): B2′ (`MemB2.f0/f1/s0`) gives `|f| ≤ 0.11`, `|y f_y| ≤ 0.52`,
  `|v_A| ≤ 0.0153`; Lemma dU adds `|δU| ≤ 1.46343·10⁻⁸·60²`, so `|z₀| ≤ 0.0154`; `z₁ = y f_y − pU₁`
  (`fD_eq`) with `|U₁| ≤ 1.9584·10⁻⁴·60·1.11` gives `|z₁| ≤ 0.534`. On `y ≤ 56`: `|U₁| ≤ 1/80` (the ramp box of
  `u_export`: `M₀ = 0.11`, `U = 1/80`, `z₀` sup `0.11`, `z₁` sup `0.534`).
* **zones I/II** `y ≥ 56`, `λy < 253λ₁` (`uBox_zone12`): B3U(b,c) (`MemB3Ubc`) gives `f`, `y f_y`, `z₀`; for `z₁`
  Lemma W (`windowSobolev`) on the covering windows of `B3bcStrict.b3bc_strict_of_energy` with the B3U(a) bound
  `𝔈 ≤ 2B̂` (`MemB3Ua`): `|z₁| ≤ S₁(2B̂) ≤ 0.29` at `B̂ ≤ (4.92217e-6, 5.64998e-4, 0.370787)`.
* **zone III** `253λ₁ ≤ λy ≤ 379.5λ₁` (`uBox_zone3`): `zoneIIIBox_input` (`0.10032`, `0.42016`, `0.014306`) and
  `|z₁| ≤ 0.42016 + pU₁(379.5) ≤ Z1R = 0.508289` (`uBox_zone3_Z1R`, needs `QLink.pU1_3795`; without it
  `|z₁| ≤ 0.42016 + p·0.09 ≤ 0.534`).

`U_max`: `|U₁| ≤ 0.09` on the support (`U1s_abs_le`). All premises are Spec inputs (`UInputs`) and `BS σ`, plus the
certified value of `B̂` (as in `b3bc_strict_048`).
-/

open Set Real Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

/-- **The box `𝓑` of `LU:102` at one point** (`z₀ = v`, `z₁ = ∂_s v`, `U = U₁`). -/
structure UBox (f fD z0 z1 U : ℝ) : Prop where
  f_le : |f| ≤ 0.15
  fD_le : |fD| ≤ 0.52
  z0_le : |z0| ≤ 0.16
  z1_le : |z1| ≤ 0.534
  U_le : |U| ≤ 9 / 100

section box

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}

/-- `S₁(B) ≤ 0.29` for `0 ≤ B ≤ 2 · (4.92217e-6, 5.64998e-4, 0.370787)`. -/
theorem S1_le_2Bh {Bc : ℕ → ℝ} (h1 : 0 ≤ Bc 1) (h2 : 0 ≤ Bc 2) (hB1 : Bc 1 ≤ 2 * 5.64998e-4)
    (hB2 : Bc 2 ≤ 2 * 0.370787) : S1U Bc ≤ 0.29 :=
  sobConst_le h1 h2 hB1 hB2 (m := 0.02895) (by norm_num) (by norm_num) (by norm_num) (by unfold wminU; norm_num)

/-- **Lemma W covering for `z₁`** (zones I/II): energy bounds `Bc` on all launched centres give `|z₁| ≤ S₁(Bc)` at
every `y ≥ 56` with `λy < r_χλ₁` (the covering of `b3bc_strict_of_energy`, all windows crude). -/
theorem z1_window {τ : ℝ} {Bc : ℕ → ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1)
    (hτ : B.τ₁ ≤ τ) (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bc j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 → |sDer 1 (B.v τ) (Real.log y)| ≤ S1U Bc := by
  intro y hy hr
  set lam := B.lam τ with hlam
  have hrχ : rChi = 253 := rfl
  have hvwin : ∀ ρ, 56 * lam ≤ ρ → 3 / 2 * ρ ≤ rChi * B.lam1 →
      ∀ s ∈ Icc (Real.log (ρ / lam)) (Real.log (ρ / lam) + ell1),
        ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s := by
    intro ρ h56 hχ s hs
    have hρl : 0 < ρ / lam := div_pos (by nlinarith) hl
    refine hv s ⟨le_trans (Real.log_le_log (by norm_num) ?_) hs.1, le_trans hs.2 ?_⟩
    · rw [le_div_iff₀ hl]; linarith
    · rw [ell1, ← Real.log_mul hρl.ne' (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]; linarith
  by_cases hcase : lam * y < 150 * B.lam1
  · set ρ := lam * y with hρ
    have hρ56 : 56 * lam ≤ ρ := by rw [hρ]; nlinarith
    have hρχ : 3 / 2 * ρ ≤ rChi * B.lam1 := by rw [hrχ]; linarith
    have hL : Launched B.lam1 B.lam B.τ₁ τ ρ := by
      refine ⟨by positivity, by linarith, ?_⟩
      by_cases hp56 : 56 * B.lam1 ≤ ρ
      · exact Or.inl hp56
      · right
        have hmem : ρ ∈ Icc ((fun σ => 56 * B.lam σ) τ) ((fun σ => 56 * B.lam σ) B.τ₁) :=
          ⟨hρ56, le_of_lt (not_le.mp hp56)⟩
        obtain ⟨σ', hσ', hσe⟩ := intermediate_value_Icc' hτ (hlamc.const_smul (56 : ℝ)) hmem
        exact ⟨σ', hσ', hσe.symm⟩
    exact (windowSobolev h1 hl hρ56 hρχ (hvwin ρ hρ56 hρχ) (hint ρ hL) (hE ρ hL) y
      ⟨by rw [hρ]; field_simp; rfl, by rw [hρ, le_div_iff₀ hl]; nlinarith⟩).2
  · push_neg at hcase
    set ρ := min (lam * y) (506 / 3 * B.lam1) with hρ
    have hρle : ρ ≤ lam * y := min_le_left _ _
    have hρle' : ρ ≤ 506 / 3 * B.lam1 := min_le_right _ _
    have hρge : 150 * B.lam1 ≤ ρ := le_min hcase (by linarith)
    have hρ56 : 56 * lam ≤ ρ := by linarith
    have hρχ : 3 / 2 * ρ ≤ rChi * B.lam1 := by rw [hrχ]; linarith
    have hL : Launched B.lam1 B.lam B.τ₁ τ ρ :=
      Launched.of_present (by linarith) (by rw [hrχ]; linarith) (by linarith)
    have hy2 : y ≤ 3 / 2 * ρ / lam := by
      rw [le_div_iff₀ hl]
      rcases min_choice (lam * y) (506 / 3 * B.lam1) with h | h
      · rw [hρ, h]; nlinarith
      · rw [hρ, h]; rw [hrχ] at hr; linarith
    exact (windowSobolev h1 hl hρ56 hρχ (hvwin ρ hρ56 hρχ) (hint ρ hL) (hE ρ hL) y
      ⟨by rw [div_le_iff₀ hl]; linarith, hy2⟩).2

/-- `|z₀| = |v| ≤ |v_A| + |δU|` and Lemma dU at `k = 0`. -/
theorem v_abs_le_vA (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : 1 ≤ y) :
    |B.v τ y| ≤ |B.vA τ y| + 1.46343e-8 * y ^ 2 := by
  have hd := lemma_dU_num hF hpos hab hαm hτ 0 (by linarith : (0 : ℝ) < y)
  simp only [sDer_zero, Real.exp_log (by linarith : (0 : ℝ) < y), pow_zero, one_mul] at hd
  have hyp : y ^ pExp ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num [pExp])
  rw [show y ^ (2 : ℝ) = y ^ 2 by norm_cast] at hyp
  have e : B.v τ y = B.vA τ y - deltaU B τ y := by rw [← vA_sub_v]; ring
  rw [e]
  calc |B.vA τ y - deltaU B τ y| ≤ |B.vA τ y| + |deltaU B τ y| := abs_sub _ _
    _ ≤ _ := by gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hyp (by norm_num))

/-- `z₁ = y f_y − pU₁` on the support (from `smooth_input`). -/
theorem z1_eq (hsm : smooth_input B σ) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (h1 : 0 < B.lam1)
    (hl : 0 < B.lam τ) (hy : 28 ≤ y) (hr : B.lam τ * y ≤ 379.5 * B.lam1) :
    sDer 1 (B.v τ) (Real.log y) = B.fD τ y - pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y := by
  have hy0 : 0 < y := by linarith
  have hyI : y ∈ Ioo yG0 (B.Ymax τ) := by
    refine ⟨by unfold yG0; linarith, ?_⟩
    unfold BSData.Ymax; rw [lt_div_iff₀ hl]; linarith
  have hlog : Real.log y ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)) :=
    ⟨Real.log_lt_log (by norm_num) (by unfold yG0 at hyI; linarith [hyI.1]),
      Real.log_lt_log hy0 hyI.2⟩
  have hv : ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) (Real.log y) :=
    ((vexp_contDiffOn hsm hτ h1 hl).contDiffAt (isOpen_Ioo.mem_nhds hlog)).of_le (WithTop.coe_le_coe.2 le_top)
  rw [fD_eq h1 hl hyI hv]; ring

theorem U1At_abs_le_T {τ y T c : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hα : |B.alpha B.τ₁| ≤ alpha1)
    (hy : 0 < y) (hT : B.lam τ * y ≤ T * B.lam1) (hT1 : 1 ≤ T) (hc : 0 ≤ c) (hTc : T ≤ c ^ (40 : ℕ)) :
    |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| ≤ 816 / 625 * 1.5e-4 * (T * c) :=
  abs_U1At_le40 (hα.trans (by norm_num [alpha1])) h1 hl hy hT hT1 hc hTc

/-- **The core / inner-ramp box** `y ∈ [28, 60]` (`LU:250`: "on the inner ramp and core from B2′"). -/
theorem uBox_core (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hy : 28 ≤ y) (hy60 : y ≤ 60) :
    |B.f τ y| ≤ 0.11 ∧ |B.fD τ y| ≤ 0.52 ∧ |B.v τ y| ≤ 0.0154 ∧
      |sDer 1 (B.v τ) (Real.log y)| ≤ 0.534 ∧ (y ≤ 56 → |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| ≤ 1 / 80) := by
  obtain ⟨h1, hα, -, -, hpos, hF, hab, hαm, hsm, -⟩ := hIn
  have hl := hpos τ hτ
  have hle := lam_le_lam1 hF hpos hab hτ
  have hM := (hBS τ hτ).2.1.2.2.1
  have hyI : y ∈ Icc (28 : ℝ) 60 := ⟨hy, hy60⟩
  have hvA : |B.vA τ y| ≤ 0.0153 := by
    have := hM.s0 y hyI y hyI; linarith [abs_nonneg (dProf Ds (B.alpha τ) y)]
  have hv := v_abs_le_vA hF hpos hab hαm hτ (by linarith : (1 : ℝ) ≤ y)
  have hy2 : y ^ 2 ≤ 3600 := by nlinarith
  have hr : B.lam τ * y ≤ 379.5 * B.lam1 := by nlinarith
  have hz := z1_eq hsm hτ h1 hl hy hr
  have hU60 := U1At_abs_le_T (y := y) (T := 60) (c := 1.11) h1 hl hα (by linarith) (by nlinarith) (by norm_num)
    (by norm_num) (by norm_num)
  have hδ := mul_le_mul_of_nonneg_left hy2 (by norm_num : (0 : ℝ) ≤ 1.46343e-8)
  refine ⟨hM.f0 y hyI, hM.f1 y hyI, by linarith, ?_, fun h56 => ?_⟩
  · rw [hz]
    have hp : (0 : ℝ) < pExp := by norm_num [pExp]
    calc |B.fD τ y - pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y|
        ≤ |B.fD τ y| + |pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| := abs_sub _ _
      _ = |B.fD τ y| + pExp * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| := by rw [abs_mul, abs_of_pos hp]
      _ ≤ 0.52 + pExp * (816 / 625 * 1.5e-4 * (60 * 1.11)) :=
          add_le_add (hM.f1 y hyI) (mul_le_mul_of_nonneg_left hU60 hp.le)
      _ ≤ 0.534 := by norm_num [pExp]
  · exact (U1At_abs_le_T (y := y) (T := 56) (c := 1.106) h1 hl hα (by linarith) (by nlinarith) (by norm_num)
      (by norm_num) (by norm_num)).trans (by norm_num)

/-- **Zones I/II** (`LU:250`: "from B3U(b,c) and, for `|z₁| ≤ M₁ᶻ`, from B3U(a) via Lemma W"). -/
theorem uBox_zone12 (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hy : 56 ≤ y) (hr : B.lam τ * y < rChi * B.lam1) :
    |B.f τ y| ≤ 0.15 ∧ |B.fD τ y| ≤ 0.52 ∧ |B.v τ y| ≤ 0.16 ∧ |sDer 1 (B.v τ) (Real.log y)| ≤ 0.29 := by
  obtain ⟨h1, hα, -, -, hpos, hF, hab, hαm, hsm, -⟩ := hIn
  have hl := hpos τ hτ
  have hle := lam_le_lam1 hF hpos hab hτ
  have hmem := hBS τ hτ
  obtain ⟨hf, hfD, hvv⟩ := hmem.2.1.2.2.2.1 y hy hr
  have hUa : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j := hmem.2.2.1.2
  obtain ⟨hvr, hint⟩ := regularity_of_smooth hsm hτ h1 hl hle
  have hz := z1_window (Bc := fun j => 2 * K.Bh j) h1 hl hle hτ.1
    ((lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2)) hUa hvr hint y hy hr
  have hEc : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j := fun ρ hρ =>
    hUa ρ (Launched.of_present (by nlinarith [hρ.1]) (by unfold rChi; nlinarith [hρ.2]) (by nlinarith [hρ.1]))
  have nc := bound_nonneg_of (Bc := fun j => 2 * K.Bh j) h1 hl hy hr hEc
  refine ⟨hf, hfD, hvv, hz.trans (S1_le_2Bh (nc 1 (by norm_num)) (nc 2 (by norm_num)) ?_ ?_)⟩
  · show 2 * K.Bh 1 ≤ 2 * 5.64998e-4; linarith [hBh.1]
  · show 2 * K.Bh 2 ≤ 2 * 0.370787; linarith [hBh.2]

/-- `|pU₁| ≤ pU₁(379.5)` on the support (`|α(τ₁)| ≤ α₁`). -/
theorem pU1_abs_le {τ y : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hα : |B.alpha B.τ₁| ≤ alpha1)
    (hy : 0 < y) (hr : B.lam τ * y ≤ 379.5 * B.lam1) :
    |pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| ≤ NumUHair.T_pU1_3795 := by
  have ht : 0 < B.lam τ * y / B.lam1 := by positivity
  have htT : B.lam τ * y / B.lam1 ≤ 379.5 := by rw [div_le_iff₀ h1]; exact hr
  have hrp : (B.lam τ * y / B.lam1) ^ pExp ≤ (379.5 : ℝ) ^ pExp := Real.rpow_le_rpow ht.le htT (by norm_num [pExp])
  unfold NumUHair.T_pU1_3795 U1At U1
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos (by norm_num [pExp] : (0 : ℝ) < pExp),
    abs_of_pos (by norm_num [cU] : (0 : ℝ) < cU)]
  have : pExp * cU * |B.alpha B.τ₁| ≤ pExp * cU * alpha1 := mul_le_mul_of_nonneg_left hα (by norm_num [pExp, cU])
  calc pExp * (cU * |B.alpha B.τ₁| * (B.lam τ * y / B.lam1) ^ pExp)
      = (pExp * cU * |B.alpha B.τ₁|) * (B.lam τ * y / B.lam1) ^ pExp := by ring
    _ ≤ (pExp * cU * alpha1) * (379.5 : ℝ) ^ pExp :=
        mul_le_mul this hrp (Real.rpow_nonneg ht.le _) (by norm_num [pExp, cU, alpha1])

/-- **Zone III** (`LU:250, 341`: "from Z1"), crude `z₁` bound (`|z₁| ≤ 0.42016 + p·0.09 ≤ 0.534`). -/
theorem uBox_zone3 (hIn : UInputs B K σ) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hr0 : rChi * B.lam1 ≤ B.lam τ * y) (hr : B.lam τ * y ≤ 379.5 * B.lam1) :
    |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.42016 ∧ |B.v τ y| ≤ 0.014306 ∧
      |sDer 1 (B.v τ) (Real.log y)| ≤ 0.534 := by
  obtain ⟨h1, hα, -, -, hpos, hF, hab, -, hsm, -, -, hZ, -⟩ := hIn
  have hl := hpos τ hτ
  have hle := lam_le_lam1 hF hpos hab hτ
  obtain ⟨hf, hfD, hvv⟩ := hZ τ hτ y hr0 hr
  have hy : 28 ≤ y := by unfold rChi at hr0; nlinarith
  refine ⟨hf, hfD, hvv, ?_⟩
  rw [z1_eq hsm hτ h1 hl hy hr]
  have hU := U1s_abs_le (τ := τ) (s := Real.log y) h1 hl hα (Real.log_le_log (by linarith)
    (by rw [le_div_iff₀ hl]; linarith))
  simp only [U1s, Real.exp_log (by linarith : (0 : ℝ) < y)] at hU
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  calc |B.fD τ y - pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y|
      ≤ |B.fD τ y| + |pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| := abs_sub _ _
    _ = |B.fD τ y| + pExp * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| := by rw [abs_mul, abs_of_pos hp]
    _ ≤ 0.42016 + pExp * (9 / 100) := add_le_add hfD (mul_le_mul_of_nonneg_left hU hp.le)
    _ ≤ 0.534 := by norm_num [pExp]

/-- **Zone III, the `Z1R` form** (`LU:303`; `u_export` `zone3_pad/Z1R`): `|z₁| ≤ b₁ + pU₁(379.5) ≤ 0.508289`
(from `QLink.pU1_3795`, `pU1_3795 ≤ 0.0881284521`). -/
theorem uBox_zone3_Z1R (hQ : NumUHair.QLink NumUHair.QHair) (hIn : UInputs B K σ) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hr0 : rChi * B.lam1 ≤ B.lam τ * y) (hr : B.lam τ * y ≤ 379.5 * B.lam1) :
    |sDer 1 (B.v τ) (Real.log y)| ≤ 0.508289 := by
  obtain ⟨h1, hα, -, -, hpos, hF, hab, -, hsm, -, -, hZ, -⟩ := hIn
  have hl := hpos τ hτ
  have hle := lam_le_lam1 hF hpos hab hτ
  obtain ⟨-, hfD, -⟩ := hZ τ hτ y hr0 hr
  have hy : 28 ≤ y := by unfold rChi at hr0; nlinarith
  rw [z1_eq hsm hτ h1 hl hy hr]
  have hb := pU1_abs_le h1 hl hα (by linarith) hr
  have hp := NumUHair.pU1_3795_le hQ
  calc _ ≤ |B.fD τ y| + |pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| := abs_sub _ _
    _ ≤ 0.42016 + 8.81284521e-2 := add_le_add hfD (hb.trans hp)
    _ ≤ 0.508289 := by norm_num

/-- **The box (U1) on the whole support** (`LU:250`), at every `τ ∈ [τ₁, σ]`, given `BS(σ)`, the Spec inputs, and
the certified `B̂` (used only through B3U(a) `≤ 2B̂` for the `z₁` bound of zones I/II). -/
theorem uBox (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787) {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hy : 28 ≤ y) (hr : B.lam τ * y ≤ 379.5 * B.lam1) :
    UBox (B.f τ y) (B.fD τ y) (B.v τ y) (sDer 1 (B.v τ) (Real.log y))
      (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y) := by
  have hIn' := hIn
  obtain ⟨h1, hα, -, -, hpos, hF, hab, -⟩ := hIn'
  have hl := hpos τ hτ
  have hU : |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y| ≤ 9 / 100 := by
    have := U1s_abs_le (τ := τ) (s := Real.log y) h1 hl hα (Real.log_le_log (by linarith)
      (by rw [le_div_iff₀ hl]; linarith))
    simpa only [U1s, Real.exp_log (by linarith : (0 : ℝ) < y)] using this
  by_cases h60 : y ≤ 60
  · obtain ⟨a, b, c, d, -⟩ := uBox_core hBS hIn hτ hy h60
    exact ⟨a.trans (by norm_num), b, c.trans (by norm_num), d, hU⟩
  push Not at h60
  by_cases hrc : B.lam τ * y < rChi * B.lam1
  · obtain ⟨a, b, c, d⟩ := uBox_zone12 hBS hIn hBh hτ (by linarith) hrc
    exact ⟨a, b, c, d.trans (by norm_num), hU⟩
  · push_neg at hrc
    obtain ⟨a, b, c, d⟩ := uBox_zone3 hIn hτ hrc hr
    exact ⟨a.trans (by norm_num), b.trans (by norm_num), c.trans (by norm_num), d, hU⟩

end box

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.uBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uBox
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.uBox_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uBox_core
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.uBox_zone3_Z1R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uBox_zone3_Z1R

end CWFlow.Hairclip.Step3.LemmaU
