import CWFlow.Hairclip.LemmaU.WindowSob
import CWFlow.Hairclip.Glue.BootstrapInst

/-!
# Lemma U, M3: the strict B3U(b,c) bound from energy bounds (`SCOPE_LEMMA_U.md` §4, M3)

Covering (`lemmaU_v44.tex:374–383`): a point `y ≥ 56` with `r = λ y < r_χ λ₁` lies in the window
`[ρ/λ, 3ρ/(2λ)]` of the centre `ρ = λ y` if `r < 150 λ₁` (launched: present if `r ≥ 56 λ₁`, otherwise late,
by the intermediate value theorem for `λ`), and of the centre `ρ = min(λ y, (2/3) r_χ λ₁) ∈ [150, 168.67] λ₁`
otherwise. Lemma W (`windowSobolev`) gives `|v| ≤ S₀`, `|z₁| ≤ S₁` there; with `f = v + U₁`,
`y f_y = z₁ + p U₁` (`fD_eq`) and `|U₁| ≤ 0.0353` (`r ≤ 150 λ₁`), `|U₁| ≤ 0.06` (`r < 253 λ₁`) this gives the
three B3U(b,c) quantities.

## Arithmetic (real constants: `S0U`, `S1U` of `WindowSob.lean`, `w_min = 0.73492`, `ℓ₁ ≥ 1/3` used)

* Uniform `B̂ = (4.92217e-6, 5.64998e-4, 0.370787)` alone (re-tune bhat101: `B̂ = 1.01 · B̂_cert`,
  `s1spec/step3nl_v4c_lemmaU_bhat101/RETUNE_REPORT.md`; before: `(4.8735e-6, 5.5941e-4, 0.36712)`, true ratio
  `≈ 0.5007`): with the Lean bounds `S₀ ≤ 0.0128`, `S₁ ≤ 0.204196` we prove ratio `0.52` (`b3bc_strict_crude`;
  `0.51` fails: `p·0.06 + 0.204196 = 0.265672 > 0.51·0.52`). So **0.48 is not reachable with the uniform crude
  bound alone**.
* With U-fine (certified `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)`; the hypotheses below allow any
  `Bf ≤ (4.8722e-6, 2.6267e-4, 0.025848)`) on the centres `[150, 168.67] λ₁`, whose windows
  cover `r ∈ [150, 253) λ₁`): worst true ratio **0.4543** (`|y f_y|`, `r ↑ 150 λ₁`: `p U₁(150λ₁) + S₁(B̂) ≈ 0.2362`);
  near `r_χ λ₁` the `|f|` ratio is `(0.056774 + 0.010663)/0.15 = 0.4496`. Ratio `0.48` is proved
  (`b3bc_strict_048`, `qB3bc_le_048`).
-/

open Set Real MeasureTheory

namespace CWFlow.Hairclip

namespace Step3

namespace LemmaU

/-! ### Numerics: `ℓ₁`, `S₀`, `S₁`, `U₁` -/

theorem ell1_ge_third : (1 / 3 : ℝ) ≤ ell1 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  unfold ell1; norm_num at this ⊢; linarith

/-- Upper bound for the Lemma W constant `√(x/(w ℓ₁) + 2√(x y)/w)`. -/
theorem sobConst_le {x y a b m S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ a) (hb : y ≤ b)
    (hm0 : 0 ≤ m) (hm : a * b ≤ m ^ 2) (hS0 : 0 ≤ S) (hS : 3 * a / wminU + 2 * m / wminU ≤ S ^ 2) :
    √(x / (wminU * ell1) + 2 * √(x * y) / wminU) ≤ S := by
  have hw := wminU_pos
  have hell := ell1_ge_third
  have h1 : √(x * y) ≤ m := by
    calc √(x * y) ≤ √(m ^ 2) :=
          Real.sqrt_le_sqrt ((mul_le_mul ha hb hy (hx.trans ha)).trans hm)
      _ = m := Real.sqrt_sq hm0
  have h2 : x / (wminU * ell1) ≤ 3 * a / wminU := by
    rw [div_le_div_iff₀ (by positivity) hw]
    have : x * wminU ≤ a * wminU := mul_le_mul_of_nonneg_right ha hw.le
    nlinarith [mul_le_mul_of_nonneg_left hell (mul_nonneg hx hw.le)]
  have h3 : 2 * √(x * y) / wminU ≤ 2 * m / wminU :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  calc √(x / (wminU * ell1) + 2 * √(x * y) / wminU) ≤ √(S ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = S := Real.sqrt_sq hS0

/-- `t^p ≤ T c` for `0 ≤ t ≤ T`, `1 ≤ T ≤ c³²`. -/
theorem rpow_pExp_le {t T c : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hT1 : 1 ≤ T) (hc : 0 ≤ c)
    (hTc : T ≤ c ^ (32 : ℕ)) : t ^ pExp ≤ T * c := by
  have e1 : t ^ pExp ≤ T ^ pExp := Real.rpow_le_rpow ht htT (by norm_num [pExp])
  have e2 : T ^ pExp ≤ T ^ (1 + 1 / 32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num [pExp])
  have e3 : T ^ (1 + 1 / 32 : ℝ) = T * T ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have e4 : T ^ (1 / 32 : ℝ) ≤ c := by
    have hle := Real.rpow_le_rpow (by linarith) hTc (by norm_num : (0 : ℝ) ≤ 1 / 32)
    have hpow : (c ^ (32 : ℕ)) ^ (1 / 32 : ℝ) = c := by
      rw [← Real.rpow_natCast c 32, ← Real.rpow_mul hc]
      norm_num
    linarith
  calc t ^ pExp ≤ T * T ^ (1 / 32 : ℝ) := by linarith
    _ ≤ T * c := mul_le_mul_of_nonneg_left e4 (by linarith)

/-- `|U₁(λ y)| ≤ 1.3056 · 1.5e-4 · T · 6/5` for `λ y ≤ T λ₁`, `1 ≤ T ≤ (6/5)³²`. -/
theorem abs_U1At_le_of {α₁ lam1 lam y T : ℝ} (hα : |α₁| ≤ 1.5e-4) (h1 : 0 < lam1) (hl : 0 < lam)
    (hy : 0 < y) (hT : lam * y ≤ T * lam1) (hT1 : 1 ≤ T) (hT2 : T ≤ (6 / 5 : ℝ) ^ (32 : ℕ)) :
    |U1At α₁ lam1 lam y| ≤ 816 / 625 * 1.5e-4 * (T * (6 / 5)) := by
  have ht_pos : 0 < lam * y / lam1 := div_pos (mul_pos hl hy) h1
  have htT : lam * y / lam1 ≤ T := by rw [div_le_iff₀ h1]; exact hT
  have hrp := rpow_pExp_le ht_pos.le htT hT1 (by norm_num) hT2
  have hnn : 0 ≤ (lam * y / lam1) ^ pExp := Real.rpow_nonneg ht_pos.le _
  unfold U1At U1
  rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_pos (by norm_num [cU] : 0 < cU)]
  have hcU : cU * |α₁| ≤ 816 / 625 * 1.5e-4 := by
    rw [show cU = 816 / 625 from rfl]
    exact mul_le_mul_of_nonneg_left hα (by norm_num)
  exact mul_le_mul hcU hrp hnn (by norm_num)

/-! ### `y f_y = z₁ + p U₁` -/

theorem hasDerivAt_U1At {α₁ lam1 lam y : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hy : 0 < y) :
    HasDerivAt (U1At α₁ lam1 lam)
      (cU * α₁ * (pExp * (lam * y / lam1) ^ (pExp - 1) * (lam / lam1))) y := by
  have ht_pos : 0 < lam * y / lam1 := div_pos (mul_pos hl hy) h1
  have hlin : HasDerivAt (fun z : ℝ => lam * z / lam1) (lam / lam1) y :=
    (((hasDerivAt_id y).const_mul lam).div_const lam1).congr_deriv (by simp)
  have hrp : HasDerivAt (fun z : ℝ => (lam * z / lam1) ^ pExp)
      (pExp * (lam * y / lam1) ^ (pExp - 1) * (lam / lam1)) y :=
    (hlin.rpow_const (Or.inl ht_pos.ne')).congr_deriv (by ring)
  exact hrp.const_mul (cU * α₁)

/-- On the interior of the chart interval, `y f_y = ∂_s v + p U₁` (`v = f − U₁`), given `v ∘ exp` is `C³` at
`ln y`. -/
theorem fD_eq {B : BSData} {τ y : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hy : y ∈ Ioo yG0 (B.Ymax τ))
    (hv : ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) (Real.log y)) :
    B.fD τ y = sDer 1 (B.v τ) (Real.log y) + pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y := by
  have hy0 : 0 < y := lt_trans (by unfold yG0; norm_num) hy.1
  set g : ℝ → ℝ := fun s => B.v τ (Real.exp s) with hg
  have hgd : DifferentiableAt ℝ g (Real.log y) := hv.differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun z => g (Real.log z)) (deriv g (Real.log y) * y⁻¹) y :=
    hgd.hasDerivAt.comp y (Real.hasDerivAt_log hy0.ne')
  have hev : B.v τ =ᶠ[nhds y] fun z => g (Real.log z) := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    simp [hg, Real.exp_log (show (0 : ℝ) < z from hz)]
  have hvd : HasDerivAt (B.v τ) (deriv g (Real.log y) * y⁻¹) y := hcomp.congr_of_eventuallyEq hev
  have hU := hasDerivAt_U1At (α₁ := B.alpha B.τ₁) h1 hl hy0
  have hfe : B.f τ = fun z => B.v τ z + U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) z := by
    funext z; simp [BSData.v]
  have hfd : HasDerivAt (B.f τ) (deriv g (Real.log y) * y⁻¹ +
      cU * B.alpha B.τ₁ * (pExp * (B.lam τ * y / B.lam1) ^ (pExp - 1) * (B.lam τ / B.lam1))) y := by
    rw [hfe]; exact hvd.add hU
  have hnhds : Icc yG0 (B.Ymax τ) ∈ nhds y := Icc_mem_nhds hy.1 hy.2
  have hfD : B.fD τ y = y * deriv (B.f τ) y := by
    unfold BSData.fD slopeD
    rw [derivWithin_of_mem_nhds hnhds]
    rfl
  rw [hfD, hfd.deriv]
  have hs1 : sDer 1 (B.v τ) (Real.log y) = deriv g (Real.log y) := by
    simp [sDer, hg, iteratedDeriv_one]
  have ht_pos : 0 < B.lam τ * y / B.lam1 := div_pos (mul_pos hl hy0) h1
  have hmul : (B.lam τ * y / B.lam1) ^ (pExp - 1) * (B.lam τ * y / B.lam1) =
      (B.lam τ * y / B.lam1) ^ pExp := by
    rw [Real.rpow_sub_one ht_pos.ne']
    field_simp
  rw [hs1]
  have hU1 : U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y = cU * B.alpha B.τ₁ * (B.lam τ * y / B.lam1) ^ pExp := rfl
  rw [hU1, ← hmul]
  field_simp

/-! ### The main theorem, with the ratio as a parameter -/

/-- **Strict B3U(b,c), parametric form.** Energy bounds `Bc` on all launched centres (U-crude) and `Bf` on the
U-fine centres `[150, 168.67] λ₁`, `C³` regularity of `v ∘ exp` on `[ln 56, ln(r_χ λ₁/λ)]`, integrability of the
energy integrands, continuity of `λ` on `[τ₁, τ]` and `λ(τ) ≤ λ₁`, `|α(τ₁)| ≤ 1.5e-4`; then on the B3U(b,c) domain
the three quantities are `≤ r ×` their thresholds, under the six numeric side conditions `hc*`, `hf*`. -/
theorem b3bc_strict_of_energy {B : BSData} {τ r : ℝ} {Bc Bf : ℕ → ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bc j)
    (hEf : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bf j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)))
    (hc0 : 0.0353 + S0U Bc ≤ r * 0.15) (hc1 : pExp * 0.0353 + S1U Bc ≤ r * 0.52)
    (hc2 : S0U Bc ≤ r * 0.16)
    (hf0 : 0.06 + S0U Bf ≤ r * 0.15) (hf1 : pExp * 0.06 + S1U Bf ≤ r * 0.52)
    (hf2 : S0U Bf ≤ r * 0.16) :
    ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.f τ y| ≤ r * 0.15 ∧ |B.fD τ y| ≤ r * 0.52 ∧ |B.v τ y| ≤ r * 0.16 := by
  intro y hy hr
  have hy0 : 0 < y := by linarith
  set lam := B.lam τ with hlam
  have hrχ : rChi = 253 := rfl
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  -- window regularity on any centre with `56 λ ≤ ρ`, `3/2 ρ ≤ r_χ λ₁`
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
  -- the point `y` and the interior of the chart interval
  have hyI : y ∈ Ioo yG0 (B.Ymax τ) := by
    refine ⟨by unfold yG0; linarith, ?_⟩
    unfold BSData.Ymax
    rw [lt_div_iff₀ hl]
    rw [hrχ] at hr
    linarith
  have hlogy : Real.log y ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / lam)) :=
    ⟨Real.log_le_log (by norm_num) hy,
      Real.log_le_log hy0 (by rw [le_div_iff₀ hl]; linarith)⟩
  have hfDe := fD_eq h1 hl hyI (hv _ hlogy)
  have hfe : B.f τ y = B.v τ y + U1At (B.alpha B.τ₁) B.lam1 lam y := by simp [BSData.v, hlam]
  -- combine window bounds with a `U₁` bound
  have finish : ∀ (u s0 s1 : ℝ), |U1At (B.alpha B.τ₁) B.lam1 lam y| ≤ u →
      |B.v τ y| ≤ s0 → |sDer 1 (B.v τ) (Real.log y)| ≤ s1 →
      u + s0 ≤ r * 0.15 → pExp * u + s1 ≤ r * 0.52 → s0 ≤ r * 0.16 →
      |B.f τ y| ≤ r * 0.15 ∧ |B.fD τ y| ≤ r * 0.52 ∧ |B.v τ y| ≤ r * 0.16 := by
    intro u s0 s1 hu h0 h1' e0 e1 e2
    refine ⟨?_, ?_, h0.trans e2⟩
    · rw [hfe]; exact (abs_add_le _ _).trans (by linarith)
    · rw [hfDe]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hp]
      nlinarith [mul_le_mul_of_nonneg_left hu hp.le]
  by_cases hcase : lam * y < 150 * B.lam1
  · -- centre `ρ = λ y`
    set ρ := lam * y with hρ
    have hρ56 : 56 * lam ≤ ρ := by rw [hρ]; nlinarith
    have hρχ : 3 / 2 * ρ ≤ rChi * B.lam1 := by rw [hrχ]; linarith
    have hL : Launched B.lam1 B.lam B.τ₁ τ ρ := by
      refine ⟨by positivity, by linarith, ?_⟩
      by_cases hp56 : 56 * B.lam1 ≤ ρ
      · exact Or.inl hp56
      · right
        have hmem : ρ ∈ Icc ((fun σ => 56 * B.lam σ) τ) ((fun σ => 56 * B.lam σ) B.τ₁) :=
          ⟨hρ56, le_of_lt (not_le.mp hp56)⟩
        obtain ⟨σ, hσ, hσe⟩ := intermediate_value_Icc' hτ (hlamc.const_smul (56 : ℝ)) hmem
        exact ⟨σ, hσ, hσe.symm⟩
    have hW := windowSobolev h1 hl hρ56 hρχ (hvwin ρ hρ56 hρχ) (hint ρ hL) (hE ρ hL) y
      ⟨by rw [hρ]; field_simp; rfl, by rw [hρ, le_div_iff₀ hl]; nlinarith⟩
    have hU := abs_U1At_le_of hα h1 hl hy0 (T := 150) hcase.le (by norm_num) (by norm_num)
    exact finish 0.0353 (S0U Bc) (S1U Bc) (hU.trans (by norm_num)) hW.1 hW.2
      hc0 hc1 hc2
  · -- centre `ρ = min(λ y, (2/3) r_χ λ₁)`, a U-fine centre
    push_neg at hcase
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
    have hW := windowSobolev h1 hl hρ56 hρχ (hvwin ρ hρ56 hρχ) (hint ρ hL)
      (hEf ρ ⟨hρge, by linarith⟩) y ⟨by rw [div_le_iff₀ hl]; linarith, hy2⟩
    have hU := abs_U1At_le_of hα h1 hl hy0 (T := 253) (by rw [hrχ] at hr; linarith)
      (by norm_num) (by norm_num)
    exact finish 0.06 (S0U Bf) (S1U Bf) (hU.trans (by norm_num)) hW.1 hW.2
      hf0 hf1 hf2

/-! ### Concrete corollaries -/

theorem energyU_nonneg {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {j : ℕ} (h : 28 * lam ≤ 379.5 * lam1)
    (hl : 0 < lam) : 0 ≤ energyU lam1 lam ρ v j := by
  unfold energyU
  refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) ?_) fun s _ =>
    mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)
  rw [le_div_iff₀ hl]; linarith

/-- Numeric: `S₀(B) ≤ 0.0128`, `S₁(B) ≤ 0.204196` for `0 ≤ B ≤ B̂ = (4.92217e-6, 5.64998e-4, 0.370787)`
(re-tune bhat101). -/
theorem S_le_crude {Bc : ℕ → ℝ} (h0 : 0 ≤ Bc 0) (h1 : 0 ≤ Bc 1) (h2 : 0 ≤ Bc 2)
    (hB0 : Bc 0 ≤ 4.92217e-6) (hB1 : Bc 1 ≤ 5.64998e-4) (hB2 : Bc 2 ≤ 0.370787) :
    S0U Bc ≤ 0.0128 ∧ S1U Bc ≤ 0.204196 := by
  constructor
  · exact sobConst_le h0 h1 hB0 hB1 (m := 5.27354e-5) (by norm_num) (by norm_num) (by norm_num)
      (by unfold wminU; norm_num)
  · exact sobConst_le h1 h2 hB1 hB2 (m := 0.014474) (by norm_num) (by norm_num) (by norm_num)
      (by unfold wminU; norm_num)

/-- Numeric: `S₀(B) ≤ 0.0109`, `S₁(B) ≤ 0.0905` for `0 ≤ B ≤ (4.8722e-6, 2.6267e-4, 0.025848)`; this covers the
certified `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)` (`BhFine`, `Bfine`). -/
theorem S_le_fine {Bf : ℕ → ℝ} (h0 : 0 ≤ Bf 0) (h1 : 0 ≤ Bf 1) (h2 : 0 ≤ Bf 2)
    (hB0 : Bf 0 ≤ 4.8722e-6) (hB1 : Bf 1 ≤ 2.6267e-4) (hB2 : Bf 2 ≤ 0.025848) :
    S0U Bf ≤ 0.0109 ∧ S1U Bf ≤ 0.0905 := by
  constructor
  · exact sobConst_le h0 h1 hB0 hB1 (m := 3.58e-5) (by norm_num) (by norm_num) (by norm_num)
      (by unfold wminU; norm_num)
  · exact sobConst_le h1 h2 hB1 hB2 (m := 2.6058e-3) (by norm_num) (by norm_num) (by norm_num)
      (by unfold wminU; norm_num)

/-- Nonnegativity of an energy bound from one launched centre. -/
theorem bound_nonneg_of {B : BSData} {τ : ℝ} {Bc : ℕ → ℝ} {y : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hy : 56 ≤ y) (hr : B.lam τ * y < rChi * B.lam1)
    (hEf : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bc j) : ∀ j < 3, 0 ≤ Bc j := by
  intro j hj
  have hrχ : rChi = 253 := rfl
  rw [hrχ] at hr
  exact (energyU_nonneg (by nlinarith) hl).trans
    (hEf (150 * B.lam1) ⟨le_rfl, by linarith⟩ j hj)

/-- **Strict B3U(b,c) at ratio `0.48`** from U-crude (`≤ B̂`, uniform, all launched centres) and U-fine
(`≤ B̂^fine` on `[150, 168.67] λ₁`). The numeric premises on `K.Bh` and `Bf` are the certified values
(`K.Bh ≤ B̂ = 1.01 · B̂_cert`, re-tune bhat101; `Bf ≤ (4.8722e-6, 2.6267e-4, 0.025848)`, which covers the certified
`BhFine`/`Bfine = (4.87165e-6, 2.62614e-4, 0.02582)`). -/
theorem b3bc_strict_048 {B : BSData} {K : BSConsts} {τ : ℝ} {Bf : ℕ → ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hBf : Bf 0 ≤ 4.8722e-6 ∧ Bf 1 ≤ 2.6267e-4 ∧ Bf 2 ≤ 0.025848)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j)
    (hEf : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bf j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.f τ y| ≤ 0.48 * 0.15 ∧ |B.fD τ y| ≤ 0.48 * 0.52 ∧ |B.v τ y| ≤ 0.48 * 0.16 := by
  intro y hy hr
  have hEc : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j := fun ρ hρ =>
    hE ρ (Launched.of_present (by nlinarith [hρ.1]) (by unfold rChi; nlinarith [hρ.2])
      (by nlinarith [hρ.1]))
  have nc := bound_nonneg_of h1 hl hy hr hEc
  have nf := bound_nonneg_of h1 hl hy hr hEf
  obtain ⟨c0, c1⟩ := S_le_crude (nc 0 (by norm_num)) (nc 1 (by norm_num)) (nc 2 (by norm_num))
    hBh.1 hBh.2.1 hBh.2.2
  obtain ⟨f0, f1⟩ := S_le_fine (nf 0 (by norm_num)) (nf 1 (by norm_num)) (nf 2 (by norm_num))
    hBf.1 hBf.2.1 hBf.2.2
  have hpE : pExp = 5123 / 5000 := rfl
  exact b3bc_strict_of_energy (r := 0.48) h1 hl hle hτ hlamc hα hE hEf hv hint
    (by linarith) (by rw [hpE]; linarith) (by linarith)
    (by linarith) (by rw [hpE]; linarith) (by linarith) y hy hr

/-- **Uniform U-crude alone** (no U-fine): ratio `0.52` at the re-tuned `B̂` (`0.51` fails after the re-tune:
`p·0.06 + 0.204196 = 0.265672 > 0.2652`; `0.48` is not reachable from the uniform `B̂` alone). -/
theorem b3bc_strict_crude {B : BSData} {K : BSConsts} {τ : ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.f τ y| ≤ 0.52 * 0.15 ∧ |B.fD τ y| ≤ 0.52 * 0.52 ∧ |B.v τ y| ≤ 0.52 * 0.16 := by
  intro y hy hr
  have hEc : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j := fun ρ hρ =>
    hE ρ (Launched.of_present (by nlinarith [hρ.1]) (by unfold rChi; nlinarith [hρ.2])
      (by nlinarith [hρ.1]))
  have nc := bound_nonneg_of h1 hl hy hr hEc
  obtain ⟨c0, c1⟩ := S_le_crude (nc 0 (by norm_num)) (nc 1 (by norm_num)) (nc 2 (by norm_num))
    hBh.1 hBh.2.1 hBh.2.2
  have hpE : pExp = 5123 / 5000 := rfl
  exact b3bc_strict_of_energy (r := 0.52) h1 hl hle hτ hlamc hα hE hEc hv hint
    (by linarith) (by rw [hpE]; linarith) (by linarith)
    (by linarith) (by rw [hpE]; linarith) (by linarith) y hy hr

/-- **The `.b3bc` component of `improve_statement`, sharp form**: `Q .b3bc τ = qB3bc B τ ≤ 0.48` (below
`c' .b3bc = 0.52`, see `b3bc_improve_of_uCrude`). -/
theorem qB3bc_le_048 {S : Shrinker} {Ds : SlowData} {B : BSData} {K : BSConsts} {τ : ℝ} {Bf : ℕ → ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hBf : Bf 0 ≤ 4.8722e-6 ∧ Bf 1 ≤ 2.6267e-4 ∧ Bf 2 ≤ 0.025848)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j)
    (hEf : ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bf j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    Glue.bsQ S Ds B .b3bc τ ≤ 0.48 := by
  have H := b3bc_strict_048 h1 hl hle hτ hlamc hα hBh hBf hE hEf hv hint
  show Glue.qB3bc B τ ≤ 0.48
  unfold Glue.qB3bc
  rw [Glue.supR_le_iff (by norm_num) (by norm_num)]
  rintro y ⟨hy, hr⟩
  obtain ⟨a, b, c⟩ := H y hy hr
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- **The `.b3bc` component of `improve_statement` from U-crude alone**: `Q .b3bc τ = qB3bc B τ ≤ 0.52 = c' .b3bc`
(`b3bc_strict_crude`; no U-fine premise). -/
theorem qB3bc_le_052 {S : Shrinker} {Ds : SlowData} {B : BSData} {K : BSConsts} {τ : ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by
  have H := b3bc_strict_crude h1 hl hle hτ hlamc hα hBh hE hv hint
  show Glue.qB3bc B τ ≤ 0.52
  unfold Glue.qB3bc
  rw [Glue.supR_le_iff (by norm_num) (by norm_num)]
  rintro y ⟨hy, hr⟩
  obtain ⟨a, b, c⟩ := H y hy hr
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.b3bc_strict_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b3bc_strict_of_energy

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.b3bc_strict_048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b3bc_strict_048

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.b3bc_strict_crude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b3bc_strict_crude

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.qB3bc_le_048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB3bc_le_048

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.qB3bc_le_052' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB3bc_le_052

end LemmaU

end Step3

end CWFlow.Hairclip
