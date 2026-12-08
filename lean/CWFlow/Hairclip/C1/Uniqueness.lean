import CWFlow.Hairclip.C1.GaugePDE

/-!
# C-1 §§2–4: Unconditional `L²`-Grönwall uniqueness for P1 and continuation past `t₁`
(`C1_identification_v44.tex`, Lemma `C1:lem:uniq`, Proposition `C1:prop:P1`, Proposition `C1:prop:P2`)

1. **`p1_uniqueness` (`C1:lem:uniq`)**: Any two `2π`-periodic solutions `u, ũ` of `∂_σ u = P1RHS u` on `[0, S]` with
   `C⁴` slices, bounded `(u', u'')` on `[0, S] × [0, 2π]`, differentiable `L²`-difference energy
   `f(σ) = ∫₀^{2π} (u − ũ)² dα`, and `u(0) = ũ(0)` agree identically on `[0, S] × ℝ` — **without** any isolating-box
   restriction.
2. **`Tstar_gt_of_bendingEnergy_bdd` (`C1:prop:P1` & `C1:prop:P2` blow-up exclusion)**: If `MaxCDF Tstar γ` has
   `bendingEnergy` bounded by some `Kmax` on `[0, min(Tstar, t_end))` (delivered by P1 on `[0, t₉₆]` and P2 on
   `[t₉₆, t(27.15)]`), then `ENNReal.ofReal t_end < Tstar`.
-/

open Set Real MeasureTheory intervalIntegral Function
open scoped ContDiff ENNReal

noncomputable section

namespace CWFlow.Hairclip.C1

/-! ### 1. Elementary periodic IBP, interpolation, and `L¹–L²` helpers -/

/-- Periodic integration by parts on `[0, 2π]`. -/
theorem periodic_ibp {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : f (2 * Real.pi) = f 0) (hgp : g (2 * Real.pi) = g 0) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), deriv f α * g α) =
      -∫ α in (0 : ℝ)..(2 * Real.pi), f α * deriv g α := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hdf : Continuous (deriv f) := (hf.deriv' (n := 0)).continuous
  have hdg : Continuous (deriv g) := (hg.deriv' (n := 0)).continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun α => f α * g α)
    (fun α _ => ((hf.differentiable one_ne_zero α).hasDerivAt).mul ((hg.differentiable one_ne_zero α).hasDerivAt))
    (((hdf.mul hgc).add (hfc.mul hdg)).intervalIntegrable 0 (2 * Real.pi))
  rw [hfp, hgp, sub_self,
    intervalIntegral.integral_add (f := fun α => deriv f α * g α) (g := fun α => f α * deriv g α)
      ((hdf.mul hgc).intervalIntegrable 0 (2 * Real.pi))
      ((hfc.mul hdg).intervalIntegrable 0 (2 * Real.pi))] at hftc
  linarith

/-- Periodic linear operator identity: `∫₀^{2π} (−δ'''' − δ'') δ = −∫ (δ'')² + ∫ (δ')²`. -/
theorem periodic_lin_identity {δ : ℝ → ℝ} (hδ : ContDiff ℝ 4 δ) (hper : Periodic δ (2 * Real.pi)) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α) =
      -(∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2) +
        ∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2 := by
  have hp_iter : ∀ k ≤ 3, Periodic (iteratedDeriv k δ) (2 * Real.pi) := by
    intro k hk
    induction k with
    | zero => simpa using hper
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      intro x
      rw [iteratedDeriv_succ]
      have hcd : Differentiable ℝ (iteratedDeriv k δ) :=
        hδ.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < 4))
      have h1 : HasDerivAt (fun y => iteratedDeriv k δ (y + 2 * Real.pi))
          (deriv (iteratedDeriv k δ) (x + 2 * Real.pi)) x := by
        simpa [Function.comp_def] using
          ((hcd (x + 2 * Real.pi)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
      have h2 : HasDerivAt (iteratedDeriv k δ) (deriv (iteratedDeriv k δ) x) x := (hcd x).hasDerivAt
      rw [show (fun y => iteratedDeriv k δ (y + 2 * Real.pi)) = iteratedDeriv k δ from funext ihk] at h1
      exact h1.unique h2
  have hp0 : δ (2 * Real.pi) = δ 0 := by simpa using hper 0
  have hp1 : deriv δ (2 * Real.pi) = deriv δ 0 := by
    have := hp_iter 1 (by omega) 0; simpa [iteratedDeriv_one] using this
  have hp2 : iteratedDeriv 2 δ (2 * Real.pi) = iteratedDeriv 2 δ 0 := by simpa using hp_iter 2 (by omega) 0
  have hp3 : iteratedDeriv 3 δ (2 * Real.pi) = iteratedDeriv 3 δ 0 := by simpa using hp_iter 3 (by omega) 0
  have hc0 : ContDiff ℝ 1 δ := hδ.of_le (by norm_num)
  have hδ2' : ContDiff ℝ 2 δ := hδ.of_le (by norm_num)
  have hδ3' : ContDiff ℝ 3 δ := hδ.of_le (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv δ) := hδ2'.deriv' (n := 1)
  have hc2 : ContDiff ℝ 1 (iteratedDeriv 2 δ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hδ3'.deriv' (n := 2)).deriv' (n := 1)
  have hc3 : ContDiff ℝ 1 (iteratedDeriv 3 δ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hδ.deriv' (n := 3)).deriv' (n := 2)).deriv' (n := 1)
  have c_d0 : Continuous δ := hc0.continuous
  have c_d2 : Continuous (iteratedDeriv 2 δ) := hc2.continuous
  have c_d4 : Continuous (iteratedDeriv 4 δ) := hδ.continuous_iteratedDeriv 4 (by norm_num)
  -- Split integrand:
  have hsplit : (∫ α in (0 : ℝ)..(2 * Real.pi), (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α) =
      -(∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 δ α * δ α) -
        ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α * δ α := by
    have heq : (fun α => (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α) =
        fun α => -(iteratedDeriv 4 δ α * δ α) - iteratedDeriv 2 δ α * δ α := funext fun α => by ring
    have hsub := intervalIntegral.integral_sub (μ := volume) (f := fun α => -(iteratedDeriv 4 δ α * δ α))
      (g := fun α => iteratedDeriv 2 δ α * δ α)
      ((c_d4.mul c_d0).neg.intervalIntegrable 0 (2 * Real.pi))
      ((c_d2.mul c_d0).intervalIntegrable 0 (2 * Real.pi))
    rw [heq, hsub, intervalIntegral.integral_neg]
  -- Two IBPs on `∫ (δ'''') δ`:
  have hibp4 : (∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 δ α * δ α) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2 := by
    have e4 : iteratedDeriv 4 δ = deriv (iteratedDeriv 3 δ) := by rw [iteratedDeriv_succ]
    have e3 : iteratedDeriv 3 δ = deriv (iteratedDeriv 2 δ) := by rw [iteratedDeriv_succ]
    have e2 : iteratedDeriv 2 δ = deriv (deriv δ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e4, periodic_ibp hc3 hc0 hp3 hp0, e3, periodic_ibp hc2 hc1 hp2 hp1]
    simp_rw [← e2, sq]
    ring
  -- One IBP on `∫ (δ'') δ`:
  have hibp2 : (∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α * δ α) =
      -∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2 := by
    have e2 : iteratedDeriv 2 δ = deriv (deriv δ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e2, periodic_ibp hc1 hc0 hp1 hp0]
    simp_rw [sq]
  rw [hsplit, hibp4, hibp2]
  ring

/-- Periodic interpolation + Young inequality: `∫ (δ')² ≤ (η/2) ∫ (δ'')² + (1/(2η)) ∫ δ²` for any `η > 0`. -/
theorem periodic_interp_young {δ : ℝ → ℝ} (hδ : ContDiff ℝ 2 δ) (hper : Periodic δ (2 * Real.pi))
    {η : ℝ} (hη : 0 < η) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) ≤
      (η / 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2) +
        (1 / (2 * η)) * ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 := by
  have hp0 : δ (2 * Real.pi) = δ 0 := by simpa using hper 0
  have hp1 : deriv δ (2 * Real.pi) = deriv δ 0 := by
    have hdiff : Differentiable ℝ δ := hδ.differentiable (by norm_num)
    have h1 : HasDerivAt (fun y => δ (y + 2 * Real.pi)) (deriv δ (0 + 2 * Real.pi)) 0 :=
      ((hdiff (0 + 2 * Real.pi)).hasDerivAt.comp 0 ((hasDerivAt_id 0).add_const (2 * Real.pi))).congr_deriv (by ring)
    have h2 : HasDerivAt δ (deriv δ 0) 0 := (hdiff 0).hasDerivAt
    rw [show (fun y => δ (y + 2 * Real.pi)) = δ from funext hper] at h1
    simpa using h1.unique h2
  have hc0 : ContDiff ℝ 1 δ := hδ.of_le (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv δ) := hδ.deriv' (n := 1)
  have e2 : iteratedDeriv 2 δ = deriv (deriv δ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hibp : (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), -(iteratedDeriv 2 δ α * δ α) := by
    have h1 := periodic_ibp hc1 hc0 hp1 hp0
    have h2 : (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) =
        -(∫ α in (0 : ℝ)..(2 * Real.pi), deriv (deriv δ) α * δ α) := by
      simp_rw [sq]; linarith
    rw [h2, ← e2, ← intervalIntegral.integral_neg]
  rw [hibp]
  have c0 : Continuous δ := hc0.continuous
  have c2 : Continuous (iteratedDeriv 2 δ) := hδ.continuous_iteratedDeriv 2 le_rfl
  have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
      -(iteratedDeriv 2 δ α * δ α) ≤ (η / 2) * iteratedDeriv 2 δ α ^ 2 + (1 / (2 * η)) * δ α ^ 2 := by
    intro α _
    have hsq : 0 ≤ (η * iteratedDeriv 2 δ α + δ α) ^ 2 := sq_nonneg _
    have h2η : 0 < 2 * η := by linarith
    rw [← sub_nonneg]
    have : (η / 2) * iteratedDeriv 2 δ α ^ 2 + (1 / (2 * η)) * δ α ^ 2 - -(iteratedDeriv 2 δ α * δ α) =
        (η * iteratedDeriv 2 δ α + δ α) ^ 2 / (2 * η) := by
      field_simp [hη.ne']
      ring
    rw [this]
    exact div_nonneg hsq h2η.le
  calc (∫ α in (0 : ℝ)..(2 * Real.pi), -(iteratedDeriv 2 δ α * δ α))
      ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ((η / 2) * iteratedDeriv 2 δ α ^ 2 + (1 / (2 * η)) * δ α ^ 2) :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((c2.mul c0).neg.intervalIntegrable 0 (2 * Real.pi))
          ((((c2.pow 2).const_mul (η / 2)).add ((c0.pow 2).const_mul (1 / (2 * η)))).intervalIntegrable 0 (2 * Real.pi))
          hpt
    _ = (η / 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2) +
          (1 / (2 * η)) * ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 := by
        rw [intervalIntegral.integral_add (f := fun α => (η / 2) * iteratedDeriv 2 δ α ^ 2)
            (g := fun α => (1 / (2 * η)) * δ α ^ 2)
            (((c2.pow 2).const_mul (η / 2)).intervalIntegrable 0 (2 * Real.pi))
            (((c0.pow 2).const_mul (1 / (2 * η))).intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Square-root-free Cauchy–Schwarz on `[0, 2π]`: `(∫₀^{2π} |q|)² ≤ 2π ∫₀^{2π} q²`. -/
theorem sq_integral_abs_le_two_pi_mul_sq {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), |q α|) ^ 2 ≤
      (2 * Real.pi) * ∫ α in (0 : ℝ)..(2 * Real.pi), q α ^ 2 := by
  set I1 := ∫ α in (0 : ℝ)..(2 * Real.pi), |q α|
  set m := I1 / (2 * Real.pi)
  have hnn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (|q α| - m) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ => sq_nonneg _
  have hexp : (fun α => (|q α| - m) ^ 2) = fun α => q α ^ 2 - 2 * m * |q α| + m ^ 2 := by
    funext α; calc (|q α| - m) ^ 2 = |q α| ^ 2 - 2 * m * |q α| + m ^ 2 := by ring
      _ = q α ^ 2 - 2 * m * |q α| + m ^ 2 := by rw [sq_abs]
  have hi1 : IntervalIntegrable (fun α => q α ^ 2) volume 0 (2 * Real.pi) :=
    (hq.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun α => 2 * m * |q α|) volume 0 (2 * Real.pi) :=
    (hq.abs.const_mul (2 * m)).intervalIntegrable 0 (2 * Real.pi)
  rw [hexp, intervalIntegral.integral_add (f := fun α => q α ^ 2 - 2 * m * |q α|) (g := fun _ => m ^ 2)
      (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub (f := fun α => q α ^ 2) (g := fun α => 2 * m * |q α|) hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
  have hm : -2 * m * I1 + 2 * Real.pi * m ^ 2 = -(I1 ^ 2 / (2 * Real.pi)) := by
    simp only [m]
    field_simp [Real.two_pi_pos.ne']
    ring
  have hnn' : 0 ≤ (∫ α in (0 : ℝ)..(2 * Real.pi), q α ^ 2) - I1 ^ 2 / (2 * Real.pi) := by linarith
  have := mul_nonneg Real.two_pi_pos.le hnn'
  have hsimp : (2 * Real.pi) * ((∫ α in (0 : ℝ)..(2 * Real.pi), q α ^ 2) - I1 ^ 2 / (2 * Real.pi)) =
      (2 * Real.pi) * (∫ α in (0 : ℝ)..(2 * Real.pi), q α ^ 2) - I1 ^ 2 := by
    field_simp [Real.two_pi_pos.ne']
  linarith

/-- Pointwise bound on `antiZeroMean` over `[0, 2π]`: `|P(h)(α)| ≤ 2 ∫₀^{2π} |h|`. -/
theorem abs_antiZeroMean_le {h : ℝ → ℝ} (hh : Continuous h) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    |antiZeroMean h α| ≤ 2 * ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| := by
  have hprim : ∀ β ∈ Icc (0 : ℝ) (2 * Real.pi), |∫ u in (0 : ℝ)..β, h u| ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| := by
    intro β hβ
    exact (intervalIntegral.abs_integral_le_integral_abs hβ.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hβ.1 hβ.2
        (Filter.Eventually.of_forall fun u => abs_nonneg (h u)) (hh.abs.intervalIntegrable 0 (2 * Real.pi)))
  set F : ℝ → ℝ := fun β => ∫ u in (0 : ℝ)..β, h u
  have hFc : Continuous F := intervalIntegral.continuous_primitive (fun a b => hh.intervalIntegrable a b) 0
  have hmean : |meanPer F| ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| := by
    unfold meanPer
    rw [abs_mul, abs_of_pos (one_div_pos.2 Real.two_pi_pos)]
    have h1 : |∫ β in (0 : ℝ)..(2 * Real.pi), F β| ≤ ∫ β in (0 : ℝ)..(2 * Real.pi), |F β| :=
      intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le
    have h2 : (∫ β in (0 : ℝ)..(2 * Real.pi), |F β|) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (∫ u in (0 : ℝ)..(2 * Real.pi), |h u|) :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le (hFc.abs.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const hprim
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 : |∫ β in (0 : ℝ)..(2 * Real.pi), F β| ≤ (2 * Real.pi) * ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| :=
      h1.trans h2
    have := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 Real.two_pi_pos).le
    rwa [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul] at this
  unfold antiZeroMean
  calc |F α - meanPer F| ≤ |F α| + |meanPer F| := abs_sub _ _
    _ ≤ (∫ u in (0 : ℝ)..(2 * Real.pi), |h u|) + ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| :=
        add_le_add (hprim α hα) hmean
    _ = 2 * ∫ u in (0 : ℝ)..(2 * Real.pi), |h u| := by ring

/-- Elementary continuity zero-lemma: if `q` is continuous and `∫₀^{2π} q² = 0`, then `q = 0` on `[0, 2π]`. -/
theorem eq_zero_on_of_integral_sq_zero {q : ℝ → ℝ} (hq : Continuous q)
    (h0 : (∫ α in (0 : ℝ)..(2 * Real.pi), q α ^ 2) = 0) :
    ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), q α = 0 := by
  intro α₀ hα₀
  by_contra hne
  have hpos : 0 < q α₀ ^ 2 := sq_pos_of_ne_zero hne
  obtain ⟨r, hr0, hball⟩ := Metric.continuousAt_iff.1 (hq.pow 2).continuousAt (q α₀ ^ 2 / 2) (by linarith)
  set a := max 0 (α₀ - r / 2)
  set b := min (2 * Real.pi) (α₀ + r / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb2 : b ≤ 2 * Real.pi := min_le_left _ _
  have hab : a < b := by
    simp only [a, b]
    exact max_lt (lt_min Real.two_pi_pos (by linarith [hα₀.1])) (lt_min (by linarith [hα₀.2]) (by linarith))
  have hge : ∀ x ∈ Icc a b, q α₀ ^ 2 / 2 ≤ q x ^ 2 := by
    intro x hx
    have hdist : |x - α₀| < r := by
      rw [abs_lt]
      exact ⟨by linarith [le_max_right 0 (α₀ - r / 2), hx.1],
        by linarith [min_le_right (2 * Real.pi) (α₀ + r / 2), hx.2]⟩
    have hb' := hball hdist
    rw [Real.dist_eq, abs_lt] at hb'
    dsimp only [Pi.pow_apply] at hb'
    linarith
  have hint1 : (∫ x in a..b, (q α₀ ^ 2 / 2)) ≤ ∫ x in a..b, q x ^ 2 :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hq.pow 2).intervalIntegrable a b) hge
  have hint2 : (∫ x in a..b, q x ^ 2) ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), q x ^ 2 :=
    intervalIntegral.integral_mono_interval ha0 hab.le hb2
      (Filter.Eventually.of_forall fun x => sq_nonneg (q x)) ((hq.pow 2).intervalIntegrable 0 (2 * Real.pi))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint1
  rw [h0] at hint2
  nlinarith [hint1.trans hint2]

/-- Grönwall zero-lemma: `f ≥ 0` continuous on `[0, S]`, `f(0) ≤ 0`, `f' ≤ C f` on `(0, S)` implies `f = 0` on `[0, S]`. -/
theorem gronwall_zero_Icc {f : ℝ → ℝ} {S C : ℝ} (hS : 0 ≤ S) (hfc : ContinuousOn f (Icc 0 S))
    (hf0 : ∀ σ ∈ Icc 0 S, 0 ≤ f σ) (hinit : f 0 ≤ 0)
    (hode : ∀ σ ∈ Ioo 0 S, ∃ d : ℝ, HasDerivAt f d σ ∧ d ≤ C * f σ) :
    ∀ σ ∈ Icc 0 S, f σ = 0 := by
  intro σ hσ
  rcases eq_or_lt_of_le hσ.1 with rfl | hσpos
  · exact le_antisymm hinit (hf0 0 hσ)
  set g : ℝ → ℝ := fun t => Real.exp (-C * t) * f t
  have hgc : ContinuousOn g (Icc 0 S) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hfc
  let d : ℝ → ℝ := fun t => if ht : t ∈ Ioo 0 S then (hode t ht).choose else 0
  have hanti : AntitoneOn g (Icc 0 S) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 S) hgc
      (f' := fun t => Real.exp (-C * t) * (-C * f t + d t)) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      have hd := (hode t ht).choose_spec.1
      have hdt : d t = (hode t ht).choose := dif_pos ht
      have hexp : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t :=
        (Real.hasDerivAt_exp (-C * t)).comp t ((hasDerivAt_id t).const_mul (-C)) |>.congr_deriv (by ring)
      exact (hexp.mul hd).congr_deriv (by rw [hdt]; ring) |>.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hdle := (hode t ht).choose_spec.2
      have hdt : d t = (hode t ht).choose := dif_pos ht
      rw [hdt]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_le : g σ ≤ g 0 := hanti ⟨le_rfl, hS⟩ hσ hσpos.le
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hg_pos := Real.exp_pos (-C * σ)
  have hf_le : f σ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : 0 < Real.exp (-C * σ) * f σ := mul_pos hg_pos hgt
    linarith
  exact le_antisymm hf_le (hf0 σ hσ)

/-! ### 2. Single-slice `L²` difference estimate and C-1 Lemma 2.3 (`p1_uniqueness`) -/

/-- Single-time `L²` difference estimate (`C1_identification_v44.tex:87`): for any `M ≥ 0` bounding
`|u'|, |ũ'|, |u''|, |ũ''|` on `ℝ`, the `L²(0, 2π)` pairing of `P1RHS u − P1RHS ũ` with `δ = u − ũ` is bounded by
`C(M) ∫₀^{2π} δ²`. -/
theorem p1_rhs_diff_pairing_le {u uTil : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hu : ContDiff ℝ 4 u) (huT : ContDiff ℝ 4 uTil)
    (hup : Periodic u (2 * Real.pi)) (huTp : Periodic uTil (2 * Real.pi))
    (hbnd : ∀ α, |deriv u α| ≤ M ∧ |deriv uTil α| ≤ M ∧
      |iteratedDeriv 2 u α| ≤ M ∧ |iteratedDeriv 2 uTil α| ≤ M) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), (P1RHS u α - P1RHS uTil α) * (u α - uTil α)) ≤
      ((2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 +
        256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2 + 1) *
        ∫ α in (0 : ℝ)..(2 * Real.pi), (u α - uTil α) ^ 2 := by
  set δ : ℝ → ℝ := fun α => u α - uTil α
  have hδ4 : ContDiff ℝ 4 δ := hu.sub huT
  have hδ2 : ContDiff ℝ 2 δ := hδ4.of_le (by norm_num)
  have hδ1 : ContDiff ℝ 1 δ := hδ4.of_le (by norm_num)
  have hδp : Periodic δ (2 * Real.pi) := fun α => by simp only [δ, hup α, huTp α]
  have hd_sub : ∀ α, deriv δ α = deriv u α - deriv uTil α := fun α =>
    deriv_sub (hu.differentiable (by norm_num) α) (huT.differentiable (by norm_num) α)
  have hd2_sub : ∀ α, iteratedDeriv 2 δ α = iteratedDeriv 2 u α - iteratedDeriv 2 uTil α := fun α =>
    iteratedDeriv_sub (hu.contDiffAt.of_le (by norm_num)) (huT.contDiffAt.of_le (by norm_num))
  have hd4_sub : ∀ α, iteratedDeriv 4 δ α = iteratedDeriv 4 u α - iteratedDeriv 4 uTil α := fun α =>
    iteratedDeriv_sub hu.contDiffAt huT.contDiffAt
  -- Continuity of pieces:
  have cδ : Continuous δ := hδ1.continuous
  have cd1 : Continuous (deriv δ) := (hδ2.deriv' (n := 1)).continuous
  have cd2 : Continuous (iteratedDeriv 2 δ) := hδ4.continuous_iteratedDeriv 2 (by norm_num)
  have cd4 : Continuous (iteratedDeriv 4 δ) := hδ4.continuous_iteratedDeriv 4 le_rfl
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have huT2 : ContDiff ℝ 2 uTil := huT.of_le (by norm_num)
  have cu1 : Continuous (deriv u) := (hu2.deriv' (n := 1)).continuous
  have cuT1 : Continuous (deriv uTil) := (huT2.deriv' (n := 1)).continuous
  have cu2 : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 (by norm_num)
  have cuT2 : Continuous (iteratedDeriv 2 uTil) := huT.continuous_iteratedDeriv 2 (by norm_num)
  -- Flux difference `G(α) = nlFlux(u'(α)) − nlFlux(ũ'(α))`:
  set G : ℝ → ℝ := fun α => nlFlux (deriv u α) - nlFlux (deriv uTil α)
  have hu1_c1 : ContDiff ℝ 1 (deriv u) := hu2.deriv' (n := 1)
  have huT1_c1 : ContDiff ℝ 1 (deriv uTil) := huT2.deriv' (n := 1)
  have hG1 : ContDiff ℝ 1 G := by
    unfold G nlFlux
    fun_prop
  have hp_u1 : Periodic (deriv u) (2 * Real.pi) := by
    intro x
    have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
    have h1 : HasDerivAt (fun y => u (y + 2 * Real.pi)) (deriv u (x + 2 * Real.pi)) x :=
      ((hd (x + 2 * Real.pi)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
    rw [show (fun y => u (y + 2 * Real.pi)) = u from funext hup] at h1
    exact h1.unique (hd x).hasDerivAt
  have hp_uT1 : Periodic (deriv uTil) (2 * Real.pi) := by
    intro x
    have hd : Differentiable ℝ uTil := huT.differentiable (by norm_num)
    have h1 : HasDerivAt (fun y => uTil (y + 2 * Real.pi)) (deriv uTil (x + 2 * Real.pi)) x :=
      ((hd (x + 2 * Real.pi)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
    rw [show (fun y => uTil (y + 2 * Real.pi)) = uTil from funext huTp] at h1
    exact h1.unique (hd x).hasDerivAt
  have hGp : G (2 * Real.pi) = G 0 := by
    simp only [G]
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hp_u1 0, hp_uT1 0]
  have hδp0 : δ (2 * Real.pi) = δ 0 := by simpa using hδp 0
  have hdG : ∀ α, deriv (fun β => nlFlux (deriv u β)) α - deriv (fun β => nlFlux (deriv uTil β)) α = deriv G α := by
    intro α
    have f1 : DifferentiableAt ℝ (fun β => nlFlux (deriv u β)) α := by
      unfold nlFlux
      exact (((hu1_c1.pow 2).add ((hu1_c1.pow 3).div_const 3)).differentiable one_ne_zero) α
    have f2 : DifferentiableAt ℝ (fun β => nlFlux (deriv uTil β)) α := by
      unfold nlFlux
      exact (((huT1_c1.pow 2).add ((huT1_c1.pow 3).div_const 3)).differentiable one_ne_zero) α
    exact (deriv_sub f1 f2).symm
  -- Bound on `G(α) * δ'(α)`:
  have hG_pt : ∀ α, G α * deriv δ α ≤ (2 * M + M ^ 2) * deriv δ α ^ 2 := by
    intro α
    obtain ⟨hv, hvT, -, -⟩ := hbnd α
    have hfac : G α = deriv δ α * (deriv u α + deriv uTil α +
        (deriv u α ^ 2 + deriv u α * deriv uTil α + deriv uTil α ^ 2) / 3) := by
      simp only [G, nlFlux, hd_sub]; ring
    have habs : |deriv u α + deriv uTil α +
        (deriv u α ^ 2 + deriv u α * deriv uTil α + deriv uTil α ^ 2) / 3| ≤ 2 * M + M ^ 2 := by
      have h1 : |deriv u α + deriv uTil α| ≤ 2 * M := by
        calc |deriv u α + deriv uTil α| ≤ |deriv u α| + |deriv uTil α| := abs_add_le _ _
          _ ≤ M + M := add_le_add hv hvT
          _ = 2 * M := by ring
      have hsq1 : deriv u α ^ 2 ≤ M ^ 2 := sq_le_sq' (neg_le_of_abs_le hv) (le_of_abs_le hv)
      have hsq2 : deriv uTil α ^ 2 ≤ M ^ 2 := sq_le_sq' (neg_le_of_abs_le hvT) (le_of_abs_le hvT)
      have hpr : |deriv u α * deriv uTil α| ≤ M ^ 2 := by
        rw [abs_mul]; nlinarith [mul_le_mul hv hvT (abs_nonneg _) hM0]
      have h2 : |(deriv u α ^ 2 + deriv u α * deriv uTil α + deriv uTil α ^ 2) / 3| ≤ M ^ 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num : (0 : ℝ) < 3), abs_le]
        have := neg_abs_le (deriv u α * deriv uTil α)
        have := le_abs_self (deriv u α * deriv uTil α)
        constructor <;> linarith [sq_nonneg (deriv u α), sq_nonneg (deriv uTil α)]
      exact (abs_add_le _ _).trans (by linarith)
    rw [hfac, show deriv δ α * (deriv u α + deriv uTil α +
        (deriv u α ^ 2 + deriv u α * deriv uTil α + deriv uTil α ^ 2) / 3) * deriv δ α =
      (deriv u α + deriv uTil α + (deriv u α ^ 2 + deriv u α * deriv uTil α + deriv uTil α ^ 2) / 3) *
        deriv δ α ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs) (sq_nonneg _)
  have hflux_int : (∫ α in (0 : ℝ)..(2 * Real.pi), -deriv G α * δ α) ≤
      (2 * M + M ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2 := by
    have heq : (∫ α in (0 : ℝ)..(2 * Real.pi), -deriv G α * δ α) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), G α * deriv δ α := by
      have : (fun α => -deriv G α * δ α) = fun α => -(deriv G α * δ α) := funext fun α => by ring
      rw [this, intervalIntegral.integral_neg, periodic_ibp hG1 hδ1 hGp hδp0, neg_neg]
    rw [heq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hG1.continuous.mul cd1).intervalIntegrable 0 (2 * Real.pi))
      (((cd1.pow 2).const_mul (2 * M + M ^ 2)).intervalIntegrable 0 (2 * Real.pi))
      fun α _ => hG_pt α
  -- Nonlocal terms: `h1 = w² − ⟨w²⟩`, `h2 = (w² − w̃²) − ⟨w² − w̃²⟩`:
  set h1 : ℝ → ℝ := fun β => iteratedDeriv 2 u β ^ 2 - meanPer (fun γ => iteratedDeriv 2 u γ ^ 2)
  set h2 : ℝ → ℝ := fun β => (iteratedDeriv 2 u β ^ 2 - iteratedDeriv 2 uTil β ^ 2) -
    (meanPer (fun γ => iteratedDeriv 2 u γ ^ 2) - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2))
  have ch1 : Continuous h1 := (cu2.pow 2).sub continuous_const
  have ch2 : Continuous h2 := ((cu2.pow 2).sub (cuT2.pow 2)).sub continuous_const
  have cP1 : Continuous (antiZeroMean h1) :=
    (intervalIntegral.continuous_primitive (fun a b => ch1.intervalIntegrable a b) 0).sub continuous_const
  have cP2 : Continuous (antiZeroMean h2) :=
    (intervalIntegral.continuous_primitive (fun a b => ch2.intervalIntegrable a b) 0).sub continuous_const
  have hP_lin : ∀ α, antiZeroMean h1 α -
      antiZeroMean (fun β => iteratedDeriv 2 uTil β ^ 2 - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2)) α =
      antiZeroMean h2 α := by
    intro α
    set hT : ℝ → ℝ := fun β => iteratedDeriv 2 uTil β ^ 2 - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2)
    have chT : Continuous hT := (cuT2.pow 2).sub continuous_const
    have heq_h : ∀ β, h1 β - hT β = h2 β := fun β => by simp only [h1, hT, h2]; ring
    have hint_sub : ∀ β, (∫ u' in (0 : ℝ)..β, h1 u') - (∫ u' in (0 : ℝ)..β, hT u') = ∫ u' in (0 : ℝ)..β, h2 u' := by
      intro β
      rw [← intervalIntegral.integral_sub (ch1.intervalIntegrable 0 β) (chT.intervalIntegrable 0 β)]
      exact intervalIntegral.integral_congr fun u' _ => heq_h u'
    unfold antiZeroMean meanPer
    have cF1 : Continuous (fun β => ∫ u' in (0 : ℝ)..β, h1 u') :=
      intervalIntegral.continuous_primitive (fun a b => ch1.intervalIntegrable a b) 0
    have cFT : Continuous (fun β => ∫ u' in (0 : ℝ)..β, hT u') :=
      intervalIntegral.continuous_primitive (fun a b => chT.intervalIntegrable a b) 0
    have hm_sub : (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ u' in (0 : ℝ)..β, h1 u') -
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ u' in (0 : ℝ)..β, hT u') =
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ u' in (0 : ℝ)..β, h2 u' := by
      rw [← intervalIntegral.integral_sub (cF1.intervalIntegrable 0 (2 * Real.pi)) (cFT.intervalIntegrable 0 (2 * Real.pi))]
      exact intervalIntegral.integral_congr fun β _ => hint_sub β
    have h0 := hint_sub α
    linarith [congrArg ((1 / (2 * Real.pi)) * ·) hm_sub]
  -- Bound `|antiZeroMean h1 α| ≤ 4 π M²` on `[0, 2π]`:
  have hP1_bdd : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), |antiZeroMean h1 α| ≤ 4 * Real.pi * M ^ 2 := by
    intro α hα
    have hw2_le : ∀ γ, iteratedDeriv 2 u γ ^ 2 ≤ M ^ 2 := fun γ =>
      sq_le_sq' (neg_le_of_abs_le (hbnd γ).2.2.1) (le_of_abs_le (hbnd γ).2.2.1)
    have hm_nn : 0 ≤ meanPer (fun γ => iteratedDeriv 2 u γ ^ 2) :=
      mul_nonneg (one_div_pos.2 Real.two_pi_pos).le
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun γ _ => sq_nonneg _)
    have hm_le : meanPer (fun γ => iteratedDeriv 2 u γ ^ 2) ≤ M ^ 2 := by
      unfold meanPer
      have hi : (∫ γ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 u γ ^ 2) ≤
          ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le ((cu2.pow 2).intervalIntegrable 0 (2 * Real.pi))
          intervalIntegrable_const fun γ _ => hw2_le γ
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      have := mul_le_mul_of_nonneg_left hi (one_div_pos.2 Real.two_pi_pos).le
      rwa [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul] at this
    have hh1_le : ∀ β, |h1 β| ≤ M ^ 2 := fun β =>
      abs_le.2 ⟨by simp only [h1]; linarith [sq_nonneg (iteratedDeriv 2 u β)], by simp only [h1]; linarith [hw2_le β]⟩
    have hint1 : (∫ β in (0 : ℝ)..(2 * Real.pi), |h1 β|) ≤ 2 * Real.pi * M ^ 2 := by
      calc (∫ β in (0 : ℝ)..(2 * Real.pi), |h1 β|) ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le (ch1.abs.intervalIntegrable 0 (2 * Real.pi))
              intervalIntegrable_const fun β _ => hh1_le β
        _ = 2 * Real.pi * M ^ 2 := by simp [smul_eq_mul]
    linarith [abs_antiZeroMean_le ch1 hα]
  -- Bound `|antiZeroMean h2 α| ≤ 8 M ∫₀^{2π} |δ''|` on `[0, 2π]`:
  have hP2_bdd : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
      |antiZeroMean h2 α| ≤ 8 * M * ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ| := by
    intro α hα
    have hdiff_w2 : ∀ γ, |iteratedDeriv 2 u γ ^ 2 - iteratedDeriv 2 uTil γ ^ 2| ≤ 2 * M * |iteratedDeriv 2 δ γ| := by
      intro γ
      have hfac : iteratedDeriv 2 u γ ^ 2 - iteratedDeriv 2 uTil γ ^ 2 =
          iteratedDeriv 2 δ γ * (iteratedDeriv 2 u γ + iteratedDeriv 2 uTil γ) := by
        rw [hd2_sub]; ring
      rw [hfac, abs_mul, mul_comm]
      have hsum : |iteratedDeriv 2 u γ + iteratedDeriv 2 uTil γ| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [(hbnd γ).2.2.1, (hbnd γ).2.2.2])
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have hm_diff : |meanPer (fun γ => iteratedDeriv 2 u γ ^ 2) - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2)| ≤
        (2 * M / (2 * Real.pi)) * ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ| := by
      have heq_m : meanPer (fun γ => iteratedDeriv 2 u γ ^ 2) - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2) =
          (1 / (2 * Real.pi)) * ∫ γ in (0 : ℝ)..(2 * Real.pi),
            (iteratedDeriv 2 u γ ^ 2 - iteratedDeriv 2 uTil γ ^ 2) := by
        simp only [meanPer]
        rw [intervalIntegral.integral_sub (f := fun γ => iteratedDeriv 2 u γ ^ 2)
            (g := fun γ => iteratedDeriv 2 uTil γ ^ 2)
            ((cu2.pow 2).intervalIntegrable 0 (2 * Real.pi))
            ((cuT2.pow 2).intervalIntegrable 0 (2 * Real.pi))]
        ring
      rw [heq_m, abs_mul, abs_of_pos (one_div_pos.2 Real.two_pi_pos)]
      have h1 := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
          (((cu2.pow 2).sub (cuT2.pow 2)).abs.intervalIntegrable 0 (2 * Real.pi))
          ((cd2.abs.const_mul (2 * M)).intervalIntegrable 0 (2 * Real.pi)) fun γ _ => hdiff_w2 γ)
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 Real.two_pi_pos).le
      dsimp only [Pi.sub_apply, Pi.pow_apply] at h2
      linarith only [h2, show 1 / (2 * Real.pi) * (2 * M * ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ|) =
        (2 * M / (2 * Real.pi)) * ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ| by ring]
    have hh2_int : (∫ β in (0 : ℝ)..(2 * Real.pi), |h2 β|) ≤
        4 * M * ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ| := by
      set I2 := ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ|
      have hpt : ∀ β, |h2 β| ≤ 2 * M * |iteratedDeriv 2 δ β| + (2 * M / (2 * Real.pi)) * I2 := fun β =>
        (abs_sub _ _).trans (add_le_add (hdiff_w2 β) hm_diff)
      calc (∫ β in (0 : ℝ)..(2 * Real.pi), |h2 β|)
          ≤ ∫ β in (0 : ℝ)..(2 * Real.pi), (2 * M * |iteratedDeriv 2 δ β| + (2 * M / (2 * Real.pi)) * I2) :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le (ch2.abs.intervalIntegrable 0 (2 * Real.pi))
              (((cd2.abs.const_mul (2 * M)).add continuous_const).intervalIntegrable 0 (2 * Real.pi)) fun β _ => hpt β
        _ = 4 * M * I2 := by
            rw [intervalIntegral.integral_add ((cd2.abs.const_mul (2 * M)).intervalIntegrable 0 (2 * Real.pi))
              intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
              smul_eq_mul, sub_zero]
            field_simp [Real.two_pi_pos.ne']
            ring
    linarith [abs_antiZeroMean_le ch2 hα]
  -- Nonlocal term 1 integral bound:
  have hnl1_int : (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α * antiZeroMean h1 α * δ α) ≤
      (4 * Real.pi * M ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) +
        (4 * Real.pi * M ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 := by
    have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
        deriv δ α * antiZeroMean h1 α * δ α ≤
          (4 * Real.pi * M ^ 2) * deriv δ α ^ 2 + (4 * Real.pi * M ^ 2) * δ α ^ 2 := by
      intro α hα
      have hb1 := hP1_bdd α hα
      have htri : deriv δ α * antiZeroMean h1 α * δ α ≤ |antiZeroMean h1 α| * |deriv δ α * δ α| := by
        calc deriv δ α * antiZeroMean h1 α * δ α ≤ |deriv δ α * antiZeroMean h1 α * δ α| := le_abs_self _
          _ = |antiZeroMean h1 α| * |deriv δ α * δ α| := by rw [abs_mul, abs_mul, abs_mul]; ring
      have hyoung : |deriv δ α * δ α| ≤ deriv δ α ^ 2 + δ α ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|deriv δ α| - |δ α|), sq_abs (deriv δ α), sq_abs (δ α)]
      calc deriv δ α * antiZeroMean h1 α * δ α
          ≤ (4 * Real.pi * M ^ 2) * (deriv δ α ^ 2 + δ α ^ 2) :=
            htri.trans (mul_le_mul hb1 hyoung (abs_nonneg _) (by positivity))
        _ = (4 * Real.pi * M ^ 2) * deriv δ α ^ 2 + (4 * Real.pi * M ^ 2) * δ α ^ 2 := by ring
    calc (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α * antiZeroMean h1 α * δ α)
        ≤ ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((4 * Real.pi * M ^ 2) * deriv δ α ^ 2 + (4 * Real.pi * M ^ 2) * δ α ^ 2) :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (((cd1.mul cP1).mul cδ).intervalIntegrable 0 (2 * Real.pi))
            ((((cd1.pow 2).const_mul _).add ((cδ.pow 2).const_mul _)).intervalIntegrable 0 (2 * Real.pi)) hpt
      _ = _ := by
          rw [intervalIntegral.integral_add (f := fun α => (4 * Real.pi * M ^ 2) * deriv δ α ^ 2)
              (g := fun α => (4 * Real.pi * M ^ 2) * δ α ^ 2)
              (((cd1.pow 2).const_mul _).intervalIntegrable 0 (2 * Real.pi))
              (((cδ.pow 2).const_mul _).intervalIntegrable 0 (2 * Real.pi)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Nonlocal term 2 integral bound:
  have hnl2_int : (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + deriv uTil α) * antiZeroMean h2 α * δ α) ≤
      (1 / 4 : ℝ) * (∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2) +
        (256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 := by
    set I_d2 := ∫ γ in (0 : ℝ)..(2 * Real.pi), |iteratedDeriv 2 δ γ|
    set I_d0 := ∫ α in (0 : ℝ)..(2 * Real.pi), |δ α|
    have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
        (1 + deriv uTil α) * antiZeroMean h2 α * δ α ≤ (8 * (1 + M) * M * I_d2) * |δ α| := by
      intro α hα
      have hvT : |1 + deriv uTil α| ≤ 1 + M := (abs_add_le _ _).trans (by norm_num; linarith [(hbnd α).2.1])
      have hb2 := hP2_bdd α hα
      calc (1 + deriv uTil α) * antiZeroMean h2 α * δ α
          ≤ |(1 + deriv uTil α) * antiZeroMean h2 α * δ α| := le_abs_self _
        _ = (|1 + deriv uTil α| * |antiZeroMean h2 α|) * |δ α| := by rw [abs_mul, abs_mul]
        _ ≤ ((1 + M) * (8 * M * I_d2)) * |δ α| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hvT hb2 (abs_nonneg _) (by linarith)) (abs_nonneg _)
        _ = (8 * (1 + M) * M * I_d2) * |δ α| := by ring
    have hint : (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + deriv uTil α) * antiZeroMean h2 α * δ α) ≤
        8 * (1 + M) * M * I_d2 * I_d0 := by
      calc (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + deriv uTil α) * antiZeroMean h2 α * δ α)
          ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (8 * (1 + M) * M * I_d2) * |δ α| :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le
              ((((continuous_const.add cuT1).mul cP2).mul cδ).intervalIntegrable 0 (2 * Real.pi))
              ((cδ.abs.const_mul _).intervalIntegrable 0 (2 * Real.pi)) hpt
        _ = 8 * (1 + M) * M * I_d2 * I_d0 := by rw [intervalIntegral.integral_const_mul]
    -- Young + CS (`I_d2² ≤ 2π ∫ (δ'')²`, `I_d0² ≤ 2π ∫ δ²`):
    have hcs2 := sq_integral_abs_le_two_pi_mul_sq cd2
    have hcs0 := sq_integral_abs_le_two_pi_mul_sq cδ
    have hy : 8 * (1 + M) * M * I_d2 * I_d0 ≤
        (1 / (8 * Real.pi)) * I_d2 ^ 2 + (128 * Real.pi * (1 + M) ^ 2 * M ^ 2) * I_d0 ^ 2 := by
      -- avoid `√`: `0 ≤ (I_d2 − 32 π (1 + M) M I_d0)² / (8 π)`!
      have hsq2 : 0 ≤ (I_d2 - 32 * Real.pi * (1 + M) * M * I_d0) ^ 2 / (8 * Real.pi) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (1 / (8 * Real.pi)) * I_d2 ^ 2 + (128 * Real.pi * (1 + M) ^ 2 * M ^ 2) * I_d0 ^ 2 -
          8 * (1 + M) * M * I_d2 * I_d0 = (I_d2 - 32 * Real.pi * (1 + M) * M * I_d0) ^ 2 / (8 * Real.pi) := by
        field_simp [Real.pi_pos.ne']
        ring
      linarith
    have h1' : (1 / (8 * Real.pi)) * I_d2 ^ 2 ≤ (1 / 4 : ℝ) * ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcs2 (by positivity : (0 : ℝ) ≤ 1 / (8 * Real.pi))
      have he : (1 / (8 * Real.pi)) * ((2 * Real.pi) * ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2) =
          (1 / 4 : ℝ) * ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2 := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    have h2' : (128 * Real.pi * (1 + M) ^ 2 * M ^ 2) * I_d0 ^ 2 ≤
        (256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcs0 (by positivity : (0 : ℝ) ≤ 128 * Real.pi * (1 + M) ^ 2 * M ^ 2)
      linarith
    linarith
  -- Assemble the full integrand identity:
  have hpt_id : ∀ α, (P1RHS u α - P1RHS uTil α) * δ α =
      (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α + (-deriv G α * δ α) +
        (deriv δ α * antiZeroMean h1 α * δ α) + ((1 + deriv uTil α) * antiZeroMean h2 α * δ α) := by
    intro α
    unfold P1RHS P1Nl
    have hnl_alg : (1 + deriv u α) * antiZeroMean h1 α -
        (1 + deriv uTil α) * antiZeroMean (fun β => iteratedDeriv 2 uTil β ^ 2 - meanPer (fun γ => iteratedDeriv 2 uTil γ ^ 2)) α =
        deriv δ α * antiZeroMean h1 α + (1 + deriv uTil α) * antiZeroMean h2 α := by
      rw [← hP_lin α, hd_sub]; ring
    have hd_flux := hdG α
    rw [hd4_sub, hd2_sub]
    linear_combination (-hd_flux + hnl_alg) * δ α
  have iA : IntervalIntegrable (fun α => (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α) volume 0 (2 * Real.pi) :=
    (((cd4.neg.sub cd2).mul cδ).intervalIntegrable 0 (2 * Real.pi))
  have iB : IntervalIntegrable (fun α => -deriv G α * δ α) volume 0 (2 * Real.pi) :=
    ((((hG1.deriv' (n := 0)).continuous.neg).mul cδ).intervalIntegrable 0 (2 * Real.pi))
  have iC : IntervalIntegrable (fun α => deriv δ α * antiZeroMean h1 α * δ α) volume 0 (2 * Real.pi) :=
    (((cd1.mul cP1).mul cδ).intervalIntegrable 0 (2 * Real.pi))
  have iD : IntervalIntegrable (fun α => (1 + deriv uTil α) * antiZeroMean h2 α * δ α) volume 0 (2 * Real.pi) :=
    ((((continuous_const.add cuT1).mul cP2).mul cδ).intervalIntegrable 0 (2 * Real.pi))
  have hsum_int : (∫ α in (0 : ℝ)..(2 * Real.pi), (P1RHS u α - P1RHS uTil α) * δ α) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), (-iteratedDeriv 4 δ α - iteratedDeriv 2 δ α) * δ α) +
      (∫ α in (0 : ℝ)..(2 * Real.pi), -deriv G α * δ α) +
      (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α * antiZeroMean h1 α * δ α) +
      (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + deriv uTil α) * antiZeroMean h2 α * δ α) := by
    rw [intervalIntegral.integral_congr fun α _ => hpt_id α,
      intervalIntegral.integral_add ((iA.add iB).add iC) iD,
      intervalIntegral.integral_add (iA.add iB) iC,
      intervalIntegral.integral_add iA iB]
  -- Absorb `(1 + 2M + M² + 4π M²) ∫ (δ')²` into `(1/2) ∫ (δ'')²` via `periodic_interp_young`:
  set K1 := 1 + 2 * M + M ^ 2 + 4 * Real.pi * M ^ 2
  have hK1_pos : 0 < K1 := by positivity
  have hinterp := periodic_interp_young hδ2 hδp (η := 1 / K1) (one_div_pos.2 hK1_pos)
  have hinterp_mul := mul_le_mul_of_nonneg_left hinterp hK1_pos.le
  have hK1_simp1 : K1 * ((1 / K1) / 2) = 1 / 2 := by field_simp [hK1_pos.ne']
  have hK1_simp2 : K1 * (1 / (2 * (1 / K1))) = K1 ^ 2 / 2 := by field_simp [hK1_pos.ne']
  rw [mul_add, ← mul_assoc, ← mul_assoc, hK1_simp1, hK1_simp2] at hinterp_mul
  have hlin := periodic_lin_identity hδ4 hδp
  have hd2_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 δ α ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ => sq_nonneg _
  have hd0_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ => sq_nonneg _
  have hK1_sq : K1 ^ 2 / 2 + 4 * Real.pi * M ^ 2 ≤ (2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 + 1 := by
    have hpiM : 0 ≤ 4 * Real.pi * M ^ 2 := by positivity
    have hsqM : 0 ≤ M ^ 2 := sq_nonneg M
    have hK1_ge1 : 1 ≤ K1 := by simp only [K1]; linarith only [hM0, hsqM, hpiM]
    have hK1_le_sq : K1 ≤ K1 ^ 2 := by nlinarith only [hK1_ge1]
    have h4piM : 4 * Real.pi * M ^ 2 ≤ K1 := by simp only [K1]; linarith only [hM0, hsqM]
    have h2K1 : (2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 = 4 * K1 ^ 2 := by
      simp only [K1]; ring
    rw [h2K1]
    linarith only [hK1_le_sq, h4piM, hK1_ge1]
  have hcoeff := mul_le_mul_of_nonneg_right hK1_sq hd0_nn
  rw [add_mul] at hcoeff
  have hK1_def : K1 * (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) +
        (2 * M + M ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) +
        (4 * Real.pi * M ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), deriv δ α ^ 2) := by
    simp only [K1]; ring
  rw [hK1_def] at hinterp_mul
  rw [hsum_int, hlin]
  rw [show ((2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 +
        256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2 + 1) *
      (∫ α in (0 : ℝ)..(2 * Real.pi), (u α - uTil α) ^ 2) =
      ((2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 + 1) *
        (∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2) +
      (256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2) *
        (∫ α in (0 : ℝ)..(2 * Real.pi), δ α ^ 2) by simp only [δ]; ring]
  linarith only [hflux_int, hnl1_int, hnl2_int, hinterp_mul, hd2_nn, hcoeff]

/-- **C-1 Lemma 2.3 (`p1_uniqueness`, without a box)**: two `2π`-periodic solutions `u, ũ` of `∂_σ u = P1RHS u` on
`[0, S]` with `C⁴` slices, uniformly bounded first/second spatial derivatives, `C¹` `L²`-difference norm, and equal
initial data agree identically on `[0, S] × ℝ`. -/
theorem p1_uniqueness {u uTil : ℝ → ℝ → ℝ} {S M : ℝ} (hS : 0 ≤ S) (hM0 : 0 ≤ M)
    (hu_sm : ∀ σ ∈ Icc 0 S, ContDiff ℝ 4 (u σ))
    (huT_sm : ∀ σ ∈ Icc 0 S, ContDiff ℝ 4 (uTil σ))
    (hu_per : ∀ σ ∈ Icc 0 S, Periodic (u σ) (2 * Real.pi))
    (huT_per : ∀ σ ∈ Icc 0 S, Periodic (uTil σ) (2 * Real.pi))
    (hbnd : ∀ σ ∈ Icc 0 S, ∀ α, |deriv (u σ) α| ≤ M ∧ |deriv (uTil σ) α| ≤ M ∧
      |iteratedDeriv 2 (u σ) α| ≤ M ∧ |iteratedDeriv 2 (uTil σ) α| ≤ M)
    (hl2_cont : ContinuousOn (fun σ => ∫ α in (0 : ℝ)..(2 * Real.pi), (u σ α - uTil σ α) ^ 2) (Icc 0 S))
    (hl2_deriv : ∀ σ ∈ Ioo 0 S, HasDerivAt
      (fun s => ∫ α in (0 : ℝ)..(2 * Real.pi), (u s α - uTil s α) ^ 2)
      (2 * ∫ α in (0 : ℝ)..(2 * Real.pi), (P1RHS (u σ) α - P1RHS (uTil σ) α) * (u σ α - uTil σ α)) σ)
    (hinit : ∀ α, u 0 α = uTil 0 α) :
    ∀ σ ∈ Icc 0 S, ∀ α, u σ α = uTil σ α := by
  set f : ℝ → ℝ := fun σ => ∫ α in (0 : ℝ)..(2 * Real.pi), (u σ α - uTil σ α) ^ 2
  set C := 2 * ((2 + 4 * M + 2 * M ^ 2 + 8 * Real.pi * M ^ 2) ^ 2 +
    256 * Real.pi ^ 2 * (1 + M) ^ 2 * M ^ 2 + 1)
  have hf_zero : ∀ σ ∈ Icc 0 S, f σ = 0 := by
    refine gronwall_zero_Icc (C := C) hS hl2_cont
      (fun σ _ => intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ => sq_nonneg _)
      (by simp [f, hinit]) fun σ hσ => ?_
    have hσIcc : σ ∈ Icc 0 S := Ioo_subset_Icc_self hσ
    have hpair := p1_rhs_diff_pairing_le hM0 (hu_sm σ hσIcc) (huT_sm σ hσIcc)
      (hu_per σ hσIcc) (huT_per σ hσIcc) (hbnd σ hσIcc)
    exact ⟨_, hl2_deriv σ hσ, by simp only [C, f]; linarith⟩
  intro σ hσ α
  have hper_diff : Periodic (fun β => u σ β - uTil σ β) (2 * Real.pi) :=
    fun β => by simp [hu_per σ hσ β, huT_per σ hσ β]
  obtain ⟨β, hβ, heq⟩ := hper_diff.exists_mem_Ico₀ Real.two_pi_pos α
  have h0β := eq_zero_on_of_integral_sq_zero
    (((hu_sm σ hσ).sub (huT_sm σ hσ)).continuous) (hf_zero σ hσ) β (Ico_subset_Icc_self hβ)
  linarith [heq]

/-! ### 3. Continuation past any finite-bending-energy interval (`C1:prop:P1` & `C1:prop:P2`) -/

/-- If a `MaxCDF Tstar γ` has `bendingEnergy` bounded by `Kmax` on `[t₀, min(Tstar, t_end))` with `0 ≤ t₀ ≤ t_end` and
`ofReal t₀ < Tstar`, then `ENNReal.ofReal t_end < Tstar` (`MaxCDF.crit` rules out blow-up at or before `t_end`). -/
theorem Tstar_gt_of_bendingEnergy_bdd {Tstar : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} (hγ : MaxCDF Tstar γ)
    {t₀ t_end Kmax : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t_end) (ht₀T : ENNReal.ofReal t₀ < Tstar)
    (hbdd : ∀ t : ℝ, t₀ ≤ t → t ≤ t_end → ENNReal.ofReal t < Tstar →
      CWFlow.Curve.bendingEnergy (fun θ => γ (t, θ)) ≤ Kmax) :
    ENNReal.ofReal t_end < Tstar := by
  by_contra hnot
  rw [not_lt] at hnot
  have hfin : Tstar ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnot
  obtain ⟨t, ht, hgt⟩ := hγ.crit t₀ ht₀ ht₀T hfin Kmax
  have hTpos : 0 < Tstar.toReal := by
    have h0lt : 0 < Tstar := lt_of_le_of_lt (by simp) ht₀T
    exact ENNReal.toReal_pos h0lt.ne' hfin
  have htT : ENNReal.ofReal t < Tstar := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).2 ht.2
  have ht_end : t ≤ t_end := by
    have htoReal : Tstar.toReal ≤ t_end := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnot
      rwa [ENNReal.toReal_ofReal (ht₀.trans hle)] at this
    linarith [ht.2]
  linarith [hbdd t ht.1 ht_end htT]

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.C1.periodic_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms periodic_ibp
/-- info: 'CWFlow.Hairclip.C1.periodic_lin_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms periodic_lin_identity
/-- info: 'CWFlow.Hairclip.C1.periodic_interp_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms periodic_interp_young
/-- info: 'CWFlow.Hairclip.C1.sq_integral_abs_le_two_pi_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_integral_abs_le_two_pi_mul_sq
/-- info: 'CWFlow.Hairclip.C1.abs_antiZeroMean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_antiZeroMean_le
/-- info: 'CWFlow.Hairclip.C1.eq_zero_on_of_integral_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_zero_on_of_integral_sq_zero
/-- info: 'CWFlow.Hairclip.C1.gronwall_zero_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gronwall_zero_Icc
/-- info: 'CWFlow.Hairclip.C1.p1_rhs_diff_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1_rhs_diff_pairing_le
/-- info: 'CWFlow.Hairclip.C1.p1_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1_uniqueness
/-- info: 'CWFlow.Hairclip.C1.Tstar_gt_of_bendingEnergy_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tstar_gt_of_bendingEnergy_bdd

end CWFlow.Hairclip.C1
