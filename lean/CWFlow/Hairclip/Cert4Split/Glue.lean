import CWFlow.Hairclip.Cert4Split.Statements

/-!
# From the split premises to the hand-off: links A4 and A5 (unit CERT4S)

* `P1Gauge.bendingEnergy_le`: `∫ κ² ds ≤ (2π)² C² / L` when `|1 + th'| ≤ C`.
* `reach96` (A4, `C1:prop:P1`): with `EnclosureCert` and `GaugeLink`, the maximal flow from `Γ₀(b₂)` reaches a time `ts` at which
  its curve is in `P1End`. The blow-up criterion is `MaxCDF.crit`.
* `handOff_of_P2` (A5, `C1:prop:P2`): `Cert4P2` and `MaxCDF.crit` give the hand-off for the maximal flow.
-/

open Set Real Function MeasureTheory intervalIntegral
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1 U1 U1P

/-! ## Curvature and bending energy in the gauge -/

theorem P1Gauge.curv_eq {c : ℝ → ℂ} {L : ℝ} {th a : ℝ → ℝ} (h : P1Gauge c L th a) (θ : ℝ) :
    curv c θ = 2 * π / L * (1 + deriv th (a θ)) ∧ ‖deriv c θ‖ = L / (2 * π) * deriv a θ := by
  set r : ℝ := L / (2 * π) with hr
  have hr0 : 0 < r := div_pos h.L_pos Real.two_pi_pos
  set E : ℝ → ℂ := fun θ => Complex.exp (((-(π / 2) + (a θ + th (a θ)) : ℝ) : ℂ) * Complex.I) with hE
  have hdc : deriv c = fun θ => ((r * deriv a θ : ℝ) : ℂ) * E θ := funext fun θ => (h.tangent θ).deriv
  have hEn : ∀ θ, ‖E θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I _
  have ha1 : HasDerivAt a (deriv a θ) θ := (h.a_smooth.differentiable (by simp) θ).hasDerivAt
  have ha2 : HasDerivAt (deriv a) (deriv (deriv a) θ) θ :=
    (((contDiff_infty_iff_deriv.mp h.a_smooth).2).differentiable (by simp) θ).hasDerivAt
  have hth : HasDerivAt th (deriv th (a θ)) (a θ) := (h.th_smooth.differentiable (by simp) (a θ)).hasDerivAt
  have hang : HasDerivAt (fun θ => -(π / 2) + (a θ + th (a θ))) (deriv a θ + deriv th (a θ) * deriv a θ) θ :=
    (ha1.add (hth.comp θ ha1)).const_add _
  have hEd : HasDerivAt E (E θ * (((deriv a θ + deriv th (a θ) * deriv a θ : ℝ) : ℂ) * Complex.I)) θ :=
    (hang.ofReal_comp.mul_const Complex.I).cexp
  have hap := h.a_pos θ
  have hn : ‖deriv c θ‖ = r * deriv a θ := by
    rw [hdc]
    show ‖((r * deriv a θ : ℝ) : ℂ) * E θ‖ = r * deriv a θ
    rw [norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hr0 hap)]
  have hdd : deriv (deriv c) θ = ((r * deriv a θ * (deriv a θ * (1 + deriv th (a θ))) : ℝ) : ℂ) * (Complex.I * E θ) +
      ((r * deriv (deriv a) θ : ℝ) : ℂ) * E θ := by
    rw [hdc]
    have := ((ha2.const_mul r).ofReal_comp.mul hEd).deriv
    refine this.trans ?_
    push_cast
    ring
  have hic : Complex.I * deriv c θ = ((r * deriv a θ : ℝ) : ℂ) * (Complex.I * E θ) + ((0 : ℝ) : ℂ) * E θ := by
    rw [hdc]; push_cast; ring
  refine ⟨?_, hn⟩
  unfold curv
  rw [hn, hic, hdd, inner_frame (hEn θ)]
  have hr1 : 2 * π / L = r⁻¹ := by rw [hr, inv_div]
  rw [hr1]
  field_simp
  ring

theorem P1Gauge.bendingEnergy_le {c : ℝ → ℂ} {L : ℝ} {th a : ℝ → ℝ} (h : P1Gauge c L th a) {C : ℝ}
    (hC : ∀ α, |1 + deriv th α| ≤ C) : bendingEnergy c ≤ (2 * π) ^ 2 * C ^ 2 / L := by
  have hL := h.L_pos
  have hda : Continuous (deriv a) := (contDiff_infty_iff_deriv.mp h.a_smooth).2.continuous
  have hdth : Continuous (deriv th) := (contDiff_infty_iff_deriv.mp h.th_smooth).2.continuous
  have hEq : (fun θ => curv c θ ^ 2 * ‖deriv c θ‖) =
      fun θ => 2 * π / L * (1 + deriv th (a θ)) ^ 2 * deriv a θ := by
    funext θ
    rw [(h.curv_eq θ).1, (h.curv_eq θ).2]
    field_simp
  have hint : ∫ θ in (0 : ℝ)..(2 * π), deriv a θ = 2 * π := by
    rw [integral_deriv_eq_sub (fun x _ => h.a_smooth.differentiable (by simp) x) (hda.intervalIntegrable _ _)]
    have := h.a_period 0
    rw [zero_add] at this
    rw [this]; ring
  unfold bendingEnergy
  rw [hEq]
  calc ∫ θ in (0 : ℝ)..(2 * π), 2 * π / L * (1 + deriv th (a θ)) ^ 2 * deriv a θ
      ≤ ∫ θ in (0 : ℝ)..(2 * π), 2 * π / L * C ^ 2 * deriv a θ := by
        refine integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ => ?_
        · exact ((continuous_const.mul ((continuous_const.add
            (hdth.comp h.a_smooth.continuous)).pow 2)).mul hda).intervalIntegrable _ _
        · exact (continuous_const.mul hda).intervalIntegrable _ _
        · have h1 : (1 + deriv th (a θ)) ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs (1 + deriv th (a θ))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (div_pos Real.two_pi_pos hL).le) (h.a_pos θ).le
    _ = (2 * π) ^ 2 * C ^ 2 / L := by
        rw [intervalIntegral.integral_const_mul, hint]; ring

/-! ## A4: the maximal flow reaches the P1 end set -/

theorem sigma96_pos : (0 : ℝ) < (sigma96_q : ℝ) := by
  have h : (0 : ℚ) < sigma96_q := by decide +kernel
  exact_mod_cast h

/-- `L` is nonincreasing along a P1 solution. -/
theorem P1Sol.L_le {b2 s : ℝ} {th : ℝ × ℝ → ℝ} {L : ℝ → ℝ} (h : P1Sol b2 s th L) {σ : ℝ} (hσ : σ ∈ Icc 0 s) :
    L σ ≤ (L0_q : ℝ) := by
  have hanti : AntitoneOn L (Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) h.L_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (h.L_eq x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(h.L_eq x hx).deriv]
      have hm : 0 ≤ meanPer (fun α => iteratedDeriv 2 (fun β => th (x, β)) α ^ 2) := by
        unfold meanPer
        exact mul_nonneg (by positivity) (integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)
      have := mul_nonneg (h.L_pos x (Ioo_subset_Icc_self hx)).le hm
      linarith
  rw [← h.L_init]
  exact hanti ⟨le_rfl, h.s_pos.le⟩ hσ hσ.1

/-- The clock runs at least at the rate `(2π/L₀)⁴`. -/
theorem clock_ge {T : ℝ} (hT : 0 < T) {S L : ℝ → ℝ} (h0 : S 0 = 0) (hc : ContinuousOn S (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt S ((2 * π / L (S t)) ^ 4) t)
    (hL : ∀ t ∈ Ioo 0 T, 0 < L (S t) ∧ L (S t) ≤ (L0_q : ℝ)) : (2 * π / (L0_q : ℝ)) ^ 4 * T ≤ S T := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope S (fun t => (2 * π / L (S t)) ^ 4) hT hc hd
  obtain ⟨hp, hle⟩ := hL x hx
  rw [h0, sub_zero, sub_zero, eq_div_iff hT.ne'] at he
  rw [← he]
  refine mul_le_mul_of_nonneg_right ?_ hT.le
  exact pow_le_pow_left₀ (div_pos Real.two_pi_pos L0_pos).le (div_le_div_of_nonneg_left Real.two_pi_pos.le hp hle) 4

/-- **A4.** The maximal flow from `Γ₀(b₂)` reaches the P1 end set. -/
theorem reach96 (hE : EnclosureCert) (hG : GaugeLink) {b2 : ℝ} (hb2 : b2 ∈ Icc (b2_lo_q : ℝ) (b2_hi_q : ℝ))
    (hcl : closureInt b2 = 0) {Tstar : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} (hpos : 0 < Tstar) (hmc : MaxCDF Tstar γ)
    (hsf : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → SymFlow T γ) (h0 : ∀ θ, γ (0, θ) = X0Curve b2 θ) :
    ∃ ts : ℝ, 0 < ts ∧ ENNReal.ofReal ts < Tstar ∧ P1End (fun θ => γ (ts, θ)) := by
  obtain ⟨C, Lmin, hLmin, hE⟩ := hE
  by_contra hno
  push Not at hno
  -- for every `T < Tstar` the clock is still below `σ₉₆`
  have key : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar →
      (2 * π / (L0_q : ℝ)) ^ 4 * T ≤ (sigma96_q : ℝ) ∧
        bendingEnergy (fun θ => γ (T, θ)) ≤ (2 * π) ^ 2 * C ^ 2 / Lmin := by
    intro T hT hTT
    obtain ⟨th, L, S, a, hS0, hSc, hSd, hsol, hg⟩ := hG b2 hcl T γ (hsf T hT hTT) h0
    obtain ⟨hway, hend⟩ := hE b2 hb2 hcl (S T) th L hsol
    have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have hmono : MonotoneOn S (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hSc ?_ ?_
      · rw [interior_Icc]
        exact fun x hx => (hSd x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hSd x hx).deriv]
        positivity
    have hlt : S T < (sigma96_q : ℝ) := by
      by_contra hge
      push Not at hge
      obtain ⟨ts, hts, hSts⟩ := intermediate_value_Icc hT.le hSc
        (show (sigma96_q : ℝ) ∈ Icc (S 0) (S T) from ⟨by rw [hS0]; exact sigma96_pos.le, hge⟩)
      have hts0 : 0 < ts := by
        rcases hts.1.lt_or_eq with h | h
        · exact h
        · rw [← h, hS0] at hSts
          exact absurd hSts sigma96_pos.ne
      refine hno ts hts0 ((ENNReal.ofReal_le_ofReal hts.2).trans_lt hTT) ?_
      have h1 := hg ts hts
      rw [hSts] at h1
      exact ⟨_, _, _, h1, hend hge⟩
    have hSTm : S T ∈ Icc 0 (S T) := ⟨hsol.s_pos.le, le_rfl⟩
    refine ⟨?_, ?_⟩
    · refine (clock_ge hT hS0 hSc hSd fun t ht => ?_).trans hlt.le
      have hti := Ioo_subset_Icc_self ht
      have hm : S t ∈ Icc 0 (S T) := ⟨by rw [← hS0]; exact hmono ⟨le_rfl, hT.le⟩ hti hti.1, hmono hti hTm hti.2⟩
      exact ⟨hsol.L_pos _ hm, hsol.L_le hm⟩
    · obtain ⟨hC, hL⟩ := hway (S T) hSTm hlt.le
      refine ((hg T hTm).bendingEnergy_le hC).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hLmin hL
  by_cases htop : Tstar = ⊤
  · have hr : 0 < (2 * π / (L0_q : ℝ)) ^ 4 := pow_pos (div_pos Real.two_pi_pos L0_pos) 4
    have hT : 0 < ((sigma96_q : ℝ) + 1) / (2 * π / (L0_q : ℝ)) ^ 4 := div_pos (by linarith [sigma96_pos]) hr
    have h1 := (key _ hT (by rw [htop]; exact ENNReal.ofReal_lt_top)).1
    rw [mul_div_cancel₀ _ hr.ne'] at h1
    linarith
  · have hTr : 0 < Tstar.toReal := ENNReal.toReal_pos hpos.ne' htop
    have hhalf : ENNReal.ofReal (Tstar.toReal / 2) < Tstar := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop]; linarith
    obtain ⟨t, ht, hK⟩ := hmc.crit _ (by linarith) hhalf htop ((2 * π) ^ 2 * C ^ 2 / Lmin)
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    have := (key t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0.le htop).2 ht.2)).2
    linarith

/-! ## A5: the hand-off for the maximal flow -/

theorem Step4HandOffPi.mono {S : Shrinker} {D : SlowData6} {T T' : ℝ≥0∞} (hle : T ≤ T') {γ : ℝ × ℝ → ℂ}
    (h : Main.Step4HandOffPi S D T γ) : Main.Step4HandOffPi S D T' γ := by
  obtain ⟨P₁, u, θ, h', ϑ, θend, h1, h2, h3⟩ := h
  exact ⟨P₁, u, θ, h', ϑ, θend, h1, h2.trans_le hle, h3⟩

/-- **A5.** -/
theorem handOff_of_P2 {S : Shrinker} {D : SlowData6} (hP2 : Cert4P2 S D) {Tstar : ℝ≥0∞} {γ : ℝ × ℝ → ℂ}
    (hmc : MaxCDF Tstar γ)
    (hsym : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → U1.SymAbout (Ioo 0 T) γ 0)
    {ts : ℝ} (hts : 0 < ts) (htsT : ENNReal.ofReal ts < Tstar) (hend : P1End (fun θ => γ (ts, θ))) :
    Main.Step4HandOffPi S D Tstar γ := by
  by_cases htop : Tstar = ⊤
  · have hd : (0 : ℝ) ≤ (dtP2_q : ℝ) := by
      have : (0 : ℚ) ≤ dtP2_q := by decide +kernel
      exact_mod_cast this
    have hT : 0 < ts + (dtP2_q : ℝ) + 1 := by linarith
    have hlt : ENNReal.ofReal (ts + (dtP2_q : ℝ) + 1) < Tstar := by rw [htop]; exact ENNReal.ofReal_lt_top
    rcases hP2 _ γ (hmc.cdf _ hT hlt.le) (hsym _ hT hlt) ts ⟨hts, by linarith⟩ hend with h | ⟨h, -⟩
    · exact Step4HandOffPi.mono hlt.le h
    · linarith
  · have htr : ts < Tstar.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hts.le htop).1 htsT
    have hT : 0 < Tstar.toReal := hts.trans htr
    have he : ENNReal.ofReal Tstar.toReal = Tstar := ENNReal.ofReal_toReal htop
    have hs : U1.SymAbout (Ioo 0 Tstar.toReal) γ 0 := by
      intro s hs θ
      obtain ⟨r, hsr, hrT⟩ := exists_between hs.2
      have hr0 : 0 < r := hs.1.trans hsr
      exact hsym r hr0 ((ENNReal.ofReal_lt_iff_lt_toReal hr0.le htop).2 hrT) s ⟨hs.1, hsr⟩ θ
    rcases hP2 _ γ (hmc.cdf _ hT he.le) hs ts ⟨hts, htr⟩ hend with h | ⟨-, C, hC⟩
    · exact Step4HandOffPi.mono he.le h
    · obtain ⟨t, ht, hK⟩ := hmc.crit ts hts.le htsT htop C
      exact absurd (hC t ht) (not_le.2 hK)

/-- info: 'CWFlow.Hairclip.Cert4Split.reach96' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach96

/-- info: 'CWFlow.Hairclip.Cert4Split.handOff_of_P2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handOff_of_P2

end CWFlow.Hairclip.Cert4Split
