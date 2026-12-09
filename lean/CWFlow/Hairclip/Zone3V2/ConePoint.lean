import CWFlow.Hairclip.Zone3V2.ConeLocal
import CWFlow.Hairclip.Toolkit.WL2

/-!
# Zone III v2, unit Z5a (cone regime), part 5: angles, curvature and drift (pure real/complex lemmas)

Unit Z5AP.

* `ang_mul`: `arctan tq(ab) = arctan tq a + arctan tq b` for `Re a, Re b > 0`, `tq a tq b < 1`;
* `arctan_lip`, `abs_le_tan`: `arctan` is 1-Lipschitz; `|arctan T| ≤ B < π/2 ⟹ |T| ≤ tan B`;
* `slope_transfer`: **the slope at a covered point** (step 4 of the H6 proof): if the tangent `v` makes, in the
  member frame, an angle within `d` of that of a tangent `v_e` whose slope in the base frame is `≤ s₀`, then the
  slope of `v` in the base frame is `≤ tan(arctan s₀ + d)`;
* `abs_curv_le`, `abs_g2_le`: `|κ| ≤ |h″|` and `|h″| ≤ (1 + s²)^{3/2}|κ|` for `κ = h″/(1 + h′²)^{3/2}`;
* `drift_real`: a monotone coordinate `φ` with `|φ(x₁)| ≤ R + δ`, `|φ(x₀)| ≤ R` reaches `|φ| ≤ R` within `δ/k`;
* `deriv_lip`, `deriv_cs`: `|h′(b) − h′(a)| ≤ M|b − a|` from `|h″| ≤ M`, and
  `|h″(b) − h″(a)| ≤ √|b − a| · ‖h‴‖_{L²(−X, X)}` (Cauchy–Schwarz).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Hairclip.H6

/-! ### Angles -/

theorem ang_mul {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hab : tq a * tq b < 1) :
    0 < (a * b).re ∧ Real.arctan (tq (a * b)) = Real.arctan (tq a) + Real.arctan (tq b) := by
  have hre : (a * b).re = a.re * b.re * (1 - tq a * tq b) := by
    unfold tq; rw [Complex.mul_re]; field_simp
  have h1 : 0 < 1 - tq a * tq b := sub_pos.2 hab
  have hpos : 0 < (a * b).re := by rw [hre]; positivity
  refine ⟨hpos, ?_⟩
  rw [Real.arctan_add hab]
  congr 1
  have hden : a.re * b.re - a.im * b.im ≠ 0 := by
    have : (a * b).re = a.re * b.re - a.im * b.im := Complex.mul_re a b
    rw [← this]; exact hpos.ne'
  unfold tq at h1 ⊢
  rw [Complex.mul_im, Complex.mul_re, div_eq_div_iff hden h1.ne']
  field_simp
  ring

theorem arctan_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
    (C := 1) (fun x _ => Real.differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]) (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

theorem abs_arctan (T : ℝ) : |Real.arctan T| = Real.arctan |T| := by
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h),
      Real.arctan_neg]

theorem abs_le_tan {T B : ℝ} (hB : B < π / 2) (h : |Real.arctan T| ≤ B) : |T| ≤ Real.tan B := by
  rw [abs_arctan] at h
  have h0 : 0 ≤ Real.arctan |T| := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (abs_nonneg _)
  have hmem1 : Real.arctan |T| ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], Real.arctan_lt_pi_div_two _⟩
  have hmem2 : B ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hB⟩
  have := Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 h
  rwa [Real.tan_arctan] at this

/-- **Slope transfer at a covered point.** `r = e_m ē_C`; `v`, `v_e` tangents; angles in the member frame within
`d`; slope of `v_e` in the base frame `≤ s₀`. -/
theorem slope_transfer {v ve eC em : ℂ} (hm : ‖em‖ = 1) (hr0 : 0 < (em * conj eC).re)
    (hr : |tq (em * conj eC)| ≤ 1 / 2) (hv0 : 0 < (v * conj em).re) (hv : |tq (v * conj em)| ≤ 1)
    (hve0 : 0 < (ve * conj em).re) (hve : |tq (ve * conj em)| ≤ 1) {s0 d : ℝ} (hs00 : 0 ≤ s0)
    (hs0 : |tq (ve * conj eC)| ≤ s0)
    (hd : |Real.arctan (tq (v * conj em)) - Real.arctan (tq (ve * conj em))| ≤ d)
    (hB : Real.arctan s0 + d < π / 2) :
    |tq (v * conj eC)| ≤ Real.tan (Real.arctan s0 + d) := by
  have hmm : conj em * em = 1 := by rw [mul_comm]; exact mul_conj_unit hm
  have e1 : v * conj eC = (v * conj em) * (em * conj eC) := by
    calc v * conj eC = v * (conj em * em) * conj eC := by rw [hmm, mul_one]
      _ = _ := by ring
  have e2 : ve * conj eC = (ve * conj em) * (em * conj eC) := by
    calc ve * conj eC = ve * (conj em * em) * conj eC := by rw [hmm, mul_one]
      _ = _ := by ring
  have hprod : ∀ w : ℂ, |tq w| ≤ 1 → tq w * tq (em * conj eC) < 1 := by
    intro w hw
    have : |tq w * tq (em * conj eC)| ≤ 1 * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul hw hr (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (tq w * tq (em * conj eC))]
  obtain ⟨-, a1⟩ := ang_mul hv0 hr0 (hprod _ hv)
  obtain ⟨-, a2⟩ := ang_mul hve0 hr0 (hprod _ hve)
  rw [← e1] at a1
  rw [← e2] at a2
  have hkey : Real.arctan (tq (v * conj eC)) = Real.arctan (tq (ve * conj eC)) +
      (Real.arctan (tq (v * conj em)) - Real.arctan (tq (ve * conj em))) := by
    rw [a1, a2]; ring
  have hb1 : |Real.arctan (tq (ve * conj eC))| ≤ Real.arctan s0 := by
    rw [abs_arctan]; exact Real.arctan_strictMono.monotone hs0
  apply abs_le_tan hB
  rw [hkey]
  exact (abs_add_le _ _).trans (add_le_add hb1 hd)

/-! ### Curvature -/

theorem one_le_rpow32 (g1 : ℝ) : 1 ≤ (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) :=
  Real.one_le_rpow (by nlinarith [sq_nonneg g1]) (by norm_num)

theorem abs_curv_le (g1 g2 : ℝ) : |g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2)| ≤ |g2| := by
  have h := one_le_rpow32 g1
  rw [abs_div, abs_of_pos (show (0 : ℝ) < (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) by linarith)]
  exact div_le_self (abs_nonneg _) h

theorem abs_g2_le {g1 g2 s k : ℝ} (hs : |g1| ≤ s) (hk : |g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2)| ≤ k) :
    |g2| ≤ p32 (sq1 s) * k := by
  have hQ : 0 < (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) := by linarith [one_le_rpow32 g1]
  have e : g2 = g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) * (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) := by field_simp
  have hq : (1 + g1 ^ 2) ^ ((3 : ℝ) / 2) ≤ p32 (sq1 s) := by
    rw [FC.rpow32 (by positivity)]
    unfold p32 sq1
    have h1 : 1 + g1 ^ 2 ≤ 1 + s ^ 2 := by nlinarith [sq_abs g1, abs_nonneg g1]
    exact mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by positivity)
  rw [e, abs_mul, abs_of_pos hQ, mul_comm]
  have hk0 : 0 ≤ k := (abs_nonneg _).trans hk
  exact mul_le_mul hq hk (abs_nonneg _) (by unfold p32 sq1; positivity)

/-! ### Drift along a monotone coordinate -/

theorem drift_real {φ : ℝ → ℝ} {a b x0 x1 R δ k : ℝ} (hc : ContinuousOn φ (Icc a b))
    (hmono : ∀ y1 ∈ Icc a b, ∀ y2 ∈ Icc a b, y1 ≤ y2 → k * (y2 - y1) ≤ φ y2 - φ y1) (hk : 0 < k)
    (hx0 : x0 ∈ Icc a b) (hx1 : x1 ∈ Icc a b) (h0 : |φ x0| ≤ R) (h1 : |φ x1| ≤ R + δ) (hδ : 0 ≤ δ) :
    ∃ xe ∈ Icc a b, |φ xe| ≤ R ∧ |x1 - xe| ≤ δ / k := by
  by_cases hin : |φ x1| ≤ R
  · refine ⟨x1, hx1, hin, ?_⟩
    rw [sub_self, abs_zero]
    positivity
  push Not at hin
  obtain ⟨h0l, h0r⟩ := abs_le.1 h0
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  rcases lt_abs.1 hin with hp | hn
  · -- `φ x1 > R`: `x0 < x1`, IVT on `[x0, x1]` at `R`
    have hlt : x0 ≤ x1 := by
      by_contra h; push Not at h
      have := hmono x1 hx1 x0 hx0 h.le
      nlinarith
    have hsub : Icc x0 x1 ⊆ Icc a b := Icc_subset_Icc hx0.1 hx1.2
    obtain ⟨xe, hxe, hφe⟩ := intermediate_value_Icc hlt (hc.mono hsub) ⟨h0r, hp.le⟩
    refine ⟨xe, hsub hxe, by rw [hφe, abs_le]; constructor <;> linarith, ?_⟩
    have := hmono xe (hsub hxe) x1 hx1 hxe.2
    rw [abs_of_nonneg (by linarith [hxe.2]), le_div_iff₀ hk]
    linarith
  · -- `φ x1 < −R`
    have hlt : x1 ≤ x0 := by
      by_contra h; push Not at h
      have := hmono x0 hx0 x1 hx1 h.le
      nlinarith
    have hsub : Icc x1 x0 ⊆ Icc a b := Icc_subset_Icc hx1.1 hx0.2
    have hnR : φ x1 ≤ -R := by linarith
    obtain ⟨xe, hxe, hφe⟩ := intermediate_value_Icc hlt (hc.mono hsub) ⟨hnR, h0l⟩
    refine ⟨xe, hsub hxe, by rw [hφe, abs_le]; constructor <;> linarith, ?_⟩
    have := hmono x1 hx1 xe (hsub hxe) hxe.1
    rw [abs_of_nonpos (by linarith [hxe.1]), le_div_iff₀ hk]
    linarith

/-! ### Derivatives of a smooth slice -/

theorem iDW_one_one {f : ℝ → ℝ} {s : Set ℝ} :
    iteratedDerivWithin 1 (iteratedDerivWithin 1 f s) s = iteratedDerivWithin 2 f s := by
  rw [iteratedDerivWithin_one, iteratedDerivWithin_one, FC.iDW_two]

theorem iDW_one_two {f : ℝ → ℝ} {s : Set ℝ} :
    iteratedDerivWithin 1 (iteratedDerivWithin 2 f s) s = iteratedDerivWithin 3 f s := by
  rw [iteratedDerivWithin_one, FC.iDW_three]

theorem deriv_lip {f : ℝ → ℝ} {X M : ℝ} (hX : 0 < X) (hf : ContDiffOn ℝ ∞ f (Icc (-X) X))
    (h2 : ∀ y ∈ Icc (-X) X, |iteratedDerivWithin 2 f (Icc (-X) X) y| ≤ M) {a b : ℝ}
    (ha : a ∈ Icc (-X) X) (hb : b ∈ Icc (-X) X) :
    |iteratedDerivWithin 1 f (Icc (-X) X) b - iteratedDerivWithin 1 f (Icc (-X) X) a| ≤ M * |b - a| := by
  have hU : UniqueDiffOn ℝ (Icc (-X) X) := uniqueDiffOn_Icc (by linarith)
  have hg : ContDiffOn ℝ ∞ (iteratedDerivWithin 1 f (Icc (-X) X)) (Icc (-X) X) := by
    rw [iteratedDerivWithin_one]; exact hf.derivWithin (m := ∞) hU (by simp)
  exact slice_lip hg (fun y hy => by rw [iDW_one_one]; exact h2 y hy) ha hb

/-- `|h″(b) − h″(a)| ≤ √|b − a| · n` when `∫_{−X}^{X} (h‴)² ≤ n²`. -/
theorem deriv_cs {f : ℝ → ℝ} {X n : ℝ} (hX : 0 < X) (hf : ContDiffOn ℝ ∞ f (Icc (-X) X)) (hn : 0 ≤ n)
    (h3 : ∫ x in (-X)..X, iteratedDerivWithin 3 f (Icc (-X) X) x ^ 2 ≤ n ^ 2) {a b : ℝ}
    (ha : a ∈ Icc (-X) X) (hb : b ∈ Icc (-X) X) (hab : a ≤ b) :
    |iteratedDerivWithin 2 f (Icc (-X) X) b - iteratedDerivWithin 2 f (Icc (-X) X) a| ≤ √(b - a) * n := by
  have hU : UniqueDiffOn ℝ (Icc (-X) X) := uniqueDiffOn_Icc (by linarith)
  set g := iteratedDerivWithin 2 f (Icc (-X) X) with hg
  have hgc : ContDiffOn ℝ ∞ g (Icc (-X) X) := by
    rw [hg, FC.iDW_two]
    exact (hf.derivWithin (m := ∞) hU (by simp)).derivWithin (m := ∞) hU (by simp)
  have hsub : Icc a b ⊆ Icc (-X) X := Icc_subset_Icc ha.1 hb.2
  have hg3 : ∀ y ∈ Icc (-X) X, derivWithin g (Icc (-X) X) y = iteratedDerivWithin 3 f (Icc (-X) X) y := by
    intro y _; rw [← iDW_one_two, iteratedDerivWithin_one]
  have h3c : ContinuousOn (iteratedDerivWithin 3 f (Icc (-X) X)) (Icc (-X) X) := by
    rw [← iDW_one_two, iteratedDerivWithin_one]
    exact (hgc.derivWithin (m := 0) hU (by simp)).continuousOn
  set g3 := iteratedDerivWithin 3 f (Icc (-X) X) with hg3def
  have hint : IntervalIntegrable g3 volume a b := (h3c.mono hsub).intervalIntegrable_of_Icc hab
  have hftc : ∫ x in a..b, g3 x = g b - g a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hgc.continuousOn.mono hsub) _ hint
    intro x hx
    have hxI : x ∈ Icc (-X) X := hsub (Ioo_subset_Icc_self hx)
    have hd := ((hgc.differentiableOn (by simp)) x hxI).hasDerivWithinAt
    rw [hg3 x hxI] at hd
    have hnhds : Icc (-X) X ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith [ha.1, hx.1]) (by linarith [hb.2, hx.2])
    exact (hd.hasDerivAt hnhds).hasDerivWithinAt
  have hsq : IntervalIntegrable (fun x => (1 : ℝ) * g3 x ^ 2) volume (-X) X :=
    ((continuous_const.continuousOn).mul (h3c.pow 2)).intervalIntegrable_of_Icc (by linarith)
  have hsq' : IntervalIntegrable (fun x => (1 : ℝ) * g3 x ^ 2) volume a b :=
    ((continuous_const.continuousOn).mul ((h3c.mono hsub).pow 2)).intervalIntegrable_of_Icc hab
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) * (1 : ℝ) ^ 2) volume a b := intervalIntegrable_const
  have h12 : IntervalIntegrable (fun x => (1 : ℝ) * (1 : ℝ) * g3 x) volume a b := by
    simpa using hint
  have hcs := Toolkit.abs_integral_W_mul_le (W := fun _ => 1) (f := fun _ => 1) (g := g3) hab
    (fun _ _ => zero_le_one) h1 hsq' h12
  have hw1 : K6.wl2 (fun _ => (1 : ℝ)) a b (fun _ => 1) = √(b - a) := by
    unfold K6.wl2; simp [intervalIntegral.integral_const]
  have hw2 : K6.wl2 (fun _ => (1 : ℝ)) a b g3 ≤ n := by
    refine (Toolkit.wl2_mono_interval ha.1 hab hb.2 (fun _ _ => zero_le_one) hsq).trans ?_
    unfold K6.wl2
    rw [Real.sqrt_le_left hn]
    simpa using h3
  rw [← hftc]
  have e : (∫ x in a..b, g3 x) = ∫ x in a..b, (fun _ => (1 : ℝ)) x * (fun _ => (1 : ℝ)) x * g3 x := by
    simp
  rw [e]
  refine hcs.trans ?_
  rw [hw1]
  exact mul_le_mul_of_nonneg_left hw2 (Real.sqrt_nonneg _)

end CWFlow.Hairclip.Zone3V2.Cone
