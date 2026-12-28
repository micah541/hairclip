import CWFlow.Hairclip.P2T.Jets
import CWFlow.Hairclip.Lift.TipLift
import CWFlow.Hairclip.M1Angle

/-!
# P2T 2: Lemma T, existence of the tip chart at one time (`GS_lemma_v44.tex`, Lemma T; `P2NEW/PROOF_v2.md` T4)

The tex proof inverts the foot map `x ↦ X(x)`. Here the root is taken directly in the arc variable: for `σ` in `[-X, X]` the function
`x ↦ ⟨c(P x) − Γ(σ), T(σ)⟩` has derivative `v cos(φ(x) − ϑ(σ)) ≥ v/2` on the window `|x − r(σ)| ≤ 2δ(σ)/v` and modulus `≤ δ(σ)` at `r(σ)`, so it has
exactly one zero `y(σ)` there. No finite list of cells is needed: `δ`, `η` are arbitrary functions of `σ`, `δ > 0`, and `r` is continuous.
Nothing about a chart is assumed; `IsTipChart` is the conclusion.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Hairclip Step3

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The tangent angle of the shrinker, `-π/2` at the tip. -/
def thS (S : Shrinker) (σ : ℝ) : ℝ := S.turning σ - π / 2

theorem T_eq (S : Shrinker) (σ : ℝ) : S.T σ = Complex.exp ((thS S σ : ℂ) * Complex.I) := by
  have h : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [S.T_eq_exp, S.T_zero, thS, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, mul_comm Complex.I, div_eq_mul_inv, Complex.inv_I]

theorem inner_T (S : Shrinker) (v a σ : ℝ) :
    ⟪(v : ℂ) * Complex.exp ((a : ℂ) * Complex.I), S.T σ⟫ = v * cos (a - thS S σ) := by
  rw [T_eq, Complex.inner, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm, mul_assoc, ← Complex.exp_add, Complex.re_ofReal_mul]
  congr 1
  rw [show (starRingEnd ℂ) ((a : ℂ) * Complex.I) + (thS S σ : ℂ) * Complex.I = ((thS S σ - a : ℝ) : ℂ) * Complex.I by
    simp; ring, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
  congr 1; ring

theorem inner_nu (S : Shrinker) (v a σ : ℝ) :
    ⟪(v : ℂ) * Complex.exp ((a : ℂ) * Complex.I), S.nu σ⟫ = v * sin (a - thS S σ) := by
  rw [Shrinker.nu, T_eq, Complex.inner, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm,
    show (v : ℂ) * Complex.exp ((starRingEnd ℂ) ((a : ℂ) * Complex.I)) * (Complex.I * Complex.exp ((thS S σ : ℂ) * Complex.I))
      = (v : ℂ) * (Complex.I * (Complex.exp ((starRingEnd ℂ) ((a : ℂ) * Complex.I)) * Complex.exp ((thS S σ : ℂ) * Complex.I))) by ring,
    ← Complex.exp_add, Complex.re_ofReal_mul]
  congr 1
  rw [show (starRingEnd ℂ) ((a : ℂ) * Complex.I) + (thS S σ : ℂ) * Complex.I = ((thS S σ - a : ℝ) : ℂ) * Complex.I by
    simp; ring, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]
  congr 1; ring

theorem continuous_thS (S : Shrinker) : Continuous (thS S) :=
  (continuous_iff_continuousAt.2 fun x =>
    (intervalIntegral.integral_hasDerivAt_right (S.continuous_k.intervalIntegrable 0 x)
      (S.continuous_k.stronglyMeasurableAtFilter _ _) S.continuous_k.continuousAt).continuousAt).sub continuous_const

namespace Arc

variable {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

theorem phi_smooth (A : Arc c v P φ) (j : ℕ) : ContDiff ℝ ∞ (φ j) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing j with
  | zero => exact_mod_cast contDiff_zero.2 (A.cont j)
  | succ n ih =>
    have h : deriv (φ j) = φ (j + 1) := funext fun x => (A.jet j x).deriv
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (A.jet j x).differentiableAt, by simp, ?_⟩
    rw [h]; exact ih (j + 1)

theorem z_smooth (A : Arc c v P φ) : ContDiff ℝ ∞ (fun x => c (P x)) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (A.tan x).differentiableAt, ?_⟩
  rw [show deriv (fun x => c (P x)) = fun x => (v : ℂ) * Complex.exp ((φ 0 x : ℂ) * Complex.I) from funext fun x => (A.tan x).deriv]
  exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp (A.phi_smooth 0)).mul contDiff_const).cexp)

theorem z_lip (A : Arc c v P φ) (x y : ℝ) : ‖c (P x) - c (P y)‖ ≤ v * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => c (P x)) (C := v)
    (fun x _ => (A.tan x).hasDerivWithinAt) (fun x _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos A.v_pos])
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem P_inj (A : Arc c v P φ) : Function.Injective P := by
  have key : ∀ a b, a < b → P a ≠ P b := fun a b hab h => by
    obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero hab A.Ps.continuous.continuousOn h
    exact A.Pne x hx
  intro a b h
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (key a b h1)
  · exact h1
  · exact absurd h.symm (key b a h1)

end Arc

/-- The tangential defect `⟨c(P x) − Γ(σ), T(σ)⟩` of the point `x` of the arc against the normal line of `S` at `σ`. -/
def footF (S : Shrinker) (c : ℝ → ℂ) (P : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ⟪c (P q.2) - S.Γ q.1, S.T q.1⟫

theorem footF_smooth {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) :
    ContDiff ℝ ∞ (footF S c P) :=
  ((A.z_smooth.comp contDiff_snd).sub (S.smooth.comp contDiff_fst)).inner ℝ (S.contDiff_T.comp contDiff_fst)

theorem footF_dx {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) (σ x : ℝ) :
    HasDerivAt (fun x => footF S c P (σ, x)) (v * cos (φ 0 x - thS S σ)) x := by
  have h := ((A.tan x).sub_const (S.Γ σ)).inner ℝ (hasDerivAt_const x (S.T σ))
  refine h.congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_T]

/-- Data of Lemma T on `[-X, X]`: a continuous reference `r(σ)`, distances `δ`, angle bounds `η` on the window `|x − r(σ)| ≤ 2δ(σ)/v`. -/
structure Tube (S : Shrinker) (c : ℝ → ℂ) (v : ℝ) (P : ℝ → ℝ) (φ0 : ℝ → ℝ) (X : ℝ) (r δ η : ℝ → ℝ) : Prop where
  r_cont : Continuous r
  δ_pos : ∀ σ ∈ Icc (-X) X, 0 < δ σ
  dist : ∀ σ ∈ Icc (-X) X, ‖c (P (r σ)) - S.Γ σ‖ ≤ δ σ
  ang : ∀ σ ∈ Icc (-X) X, ∀ x, |x - r σ| ≤ 2 * δ σ / v → |φ0 x - thS S σ| ≤ η σ
  η_le : ∀ σ ∈ Icc (-X) X, η σ ≤ 9 / 10
  k_le : ∀ σ ∈ Icc (-X) X, |S.k σ| * (3 * δ σ) < 1

/-- What Lemma T gives: `y(σ)` is the arc coordinate of the foot at `σ`, `u(σ)` the normal distance. -/
structure TubeOut (S : Shrinker) (c : ℝ → ℂ) (v : ℝ) (P : ℝ → ℝ) (φ0 : ℝ → ℝ) (X : ℝ) (r δ : ℝ → ℝ) (u y : ℝ → ℝ) : Prop where
  chart : IsTipChart S c X u (fun σ => P (y σ))
  y_smooth : ContDiffOn ℝ ∞ y (Icc (-X) X)
  u_smooth : ContDiffOn ℝ ∞ u (Icc (-X) X)
  y_mono : StrictMonoOn y (Icc (-X) X)
  mem : ∀ σ ∈ Icc (-X) X, |y σ - r σ| < 2 * δ σ / v
  root : ∀ σ ∈ Icc (-X) X, footF S c P (σ, y σ) = 0
  uniq : ∀ σ ∈ Icc (-X) X, ∀ x, |x - r σ| ≤ 2 * δ σ / v → footF S c P (σ, x) = 0 → x = y σ
  u_eq : ∀ σ, u σ = ⟪c (P (y σ)) - S.Γ σ, S.nu σ⟫
  u_le : ∀ σ ∈ Icc (-X) X, |u σ| ≤ 3 * δ σ
  y_der : ∀ σ ∈ Icc (-X) X, HasDerivWithinAt y ((1 - S.k σ * u σ) / (v * cos (φ0 (y σ) - thS S σ))) (Icc (-X) X) σ
  u_der : ∀ σ ∈ Icc (-X) X, HasDerivWithinAt u ((1 - S.k σ * u σ) * Real.tan (φ0 (y σ) - thS S σ)) (Icc (-X) X) σ

theorem cos_gt_half {d : ℝ} (h : |d| ≤ 9 / 10) : 11 / 20 < cos d := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := d)
  have h2 : d ^ 2 ≤ (9 / 10) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- **Lemma T.** -/
theorem lemmaT {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) {X : ℝ} (hX : 0 < X)
    {r δ η : ℝ → ℝ} (H : Tube S c v P (φ 0) X r δ η) : ∃ u y : ℝ → ℝ, TubeOut S c v P (φ 0) X r δ u y := by
  set I := Icc (-X) X with hI
  have hv := A.v_pos
  have hFc := footF_smooth (S := S) A
  have hcos : ∀ σ ∈ I, ∀ x, |x - r σ| ≤ 2 * δ σ / v → 11 / 20 < cos (φ 0 x - thS S σ) := fun σ hσ x hx =>
    cos_gt_half ((H.ang σ hσ x hx).trans (H.η_le σ hσ))
  have hmem : ∀ σ x ρ : ℝ, x ∈ Icc (r σ - ρ) (r σ + ρ) ↔ |x - r σ| ≤ ρ := fun σ x ρ => by
    rw [abs_le]; constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hmono : ∀ σ ρ : ℝ, (∀ x, |x - r σ| ≤ ρ → 0 < cos (φ 0 x - thS S σ)) →
      StrictMonoOn (fun x => footF S c P (σ, x)) (Icc (r σ - ρ) (r σ + ρ)) := fun σ ρ h =>
    mono_of_pos (fun x _ => footF_dx A σ x) fun x hx => mul_pos hv (h x ((hmem σ x ρ).1 hx))
  -- existence of the root, strictly inside the window
  have hex : ∀ σ ∈ I, ∃ x, |x - r σ| < 2 * δ σ / v ∧ footF S c P (σ, x) = 0 := by
    intro σ hσ
    have hδ := H.δ_pos σ hσ
    set ρ := 2 * δ σ / v with hρ
    have hρ0 : 0 < ρ := by positivity
    have hvρ : v * ρ = 2 * δ σ := by rw [hρ]; field_simp
    have hlow := (convex_Icc (r σ - ρ) (r σ + ρ)).mul_sub_le_image_sub_of_le_deriv (f := fun x => footF S c P (σ, x)) (C := v * (11 / 20))
      (fun x _ => (footF_dx A σ x).continuousAt.continuousWithinAt) (fun x _ => (footF_dx A σ x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(footF_dx A σ x).deriv]
        exact mul_le_mul_of_nonneg_left (hcos σ hσ x ((hmem σ x ρ).1 (interior_subset hx))).le hv.le)
    have hr0 : |footF S c P (σ, r σ)| ≤ δ σ := by
      have h1 := abs_real_inner_le_norm (c (P (r σ)) - S.Γ σ) (S.T σ)
      rw [S.norm_T, mul_one] at h1
      exact h1.trans (H.dist σ hσ)
    have hsm := hmono σ ρ fun x hx => lt_trans (by norm_num) (hcos σ hσ x hx)
    have mL : r σ - ρ ∈ Icc (r σ - ρ) (r σ + ρ) := ⟨le_rfl, by linarith⟩
    have mR : r σ + ρ ∈ Icc (r σ - ρ) (r σ + ρ) := ⟨by linarith, le_rfl⟩
    have mC : r σ ∈ Icc (r σ - ρ) (r σ + ρ) := ⟨by linarith, by linarith⟩
    have h1 := hlow _ mL _ mC (by linarith)
    have h2 := hlow _ mC _ mR (by linarith)
    rw [abs_le] at hr0
    have hs1 : footF S c P (σ, r σ - ρ) < 0 := by nlinarith
    have hs2 : 0 < footF S c P (σ, r σ + ρ) := by nlinarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by linarith : r σ - ρ ≤ r σ + ρ)
      (fun x _ => (footF_dx (S := S) A σ x).continuousAt.continuousWithinAt) (show (0 : ℝ) ∈ Ioo _ _ from ⟨hs1, hs2⟩)
    exact ⟨x, by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2], hx0⟩
  choose! y hy hy0 using hex
  have hun : ∀ σ ∈ I, ∀ x, |x - r σ| ≤ 2 * δ σ / v → footF S c P (σ, x) = 0 → x = y σ := fun σ hσ x hx h0 =>
    (hmono σ _ fun x hx => lt_trans (by norm_num) (hcos σ hσ x hx)).injOn ((hmem σ x _).2 hx) ((hmem σ _ _).2 (hy σ hσ).le)
      (h0.trans (hy0 σ hσ).symm)
  -- smoothness of `y`: near `σ₀` it is the implicit function
  have hys : ContDiffOn ℝ ∞ y I := by
    intro σ₀ hσ₀
    set ρ₀ := 2 * δ σ₀ / v with hρ₀
    have hpz : Lift.pz (footF S c P) (σ₀, y σ₀) ≠ 0 := by
      have h1 := Lift.hasDerivAt_slice ((hFc.differentiable (by simp)).differentiableAt (x := (σ₀, y σ₀)))
      rw [h1.unique (footF_dx A σ₀ (y σ₀))]
      exact (mul_pos hv (lt_trans (by norm_num) (hcos σ₀ hσ₀ _ (hy σ₀ hσ₀).le))).ne'
    obtain ⟨ψ, hψs, hψ0, hψ⟩ := Lift.exists_implicit_E isOpen_univ hFc.contDiffOn (mem_univ (σ₀, y σ₀)) hpz
    rw [hy0 σ₀ hσ₀] at hψ
    have hgap : ∀ᶠ σ in 𝓝 σ₀, |ψ σ - r σ| < ρ₀ := by
      have h1 : ContinuousAt (fun σ => |ψ σ - r σ|) σ₀ := (hψs.continuousAt.sub H.r_cont.continuousAt).abs
      refine h1.eventually_lt continuousAt_const ?_
      rw [hψ0]; exact hy σ₀ hσ₀
    have hK : ∀ᶠ σ in 𝓝 σ₀, ∀ s ∈ Icc (-ρ₀) ρ₀, 0 < cos (φ 0 (r σ + s) - thS S σ) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hc : Continuous fun q : ℝ × ℝ => cos (φ 0 (r q.1 + q.2) - thS S q.1) :=
        Real.continuous_cos.comp (((A.cont 0).comp ((H.r_cont.comp continuous_fst).add continuous_snd)).sub
          ((continuous_thS S).comp continuous_fst))
      refine hc.continuousAt.eventually (lt_mem_nhds ?_)
      refine lt_trans (by norm_num) (hcos σ₀ hσ₀ (r σ₀ + s) ?_)
      rw [add_sub_cancel_left]; exact abs_le.2 hs
    have heq : y =ᶠ[𝓝[I] σ₀] ψ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hψ, mem_nhdsWithin_of_mem_nhds hgap, mem_nhdsWithin_of_mem_nhds hK, self_mem_nhdsWithin]
        with σ h1 h2 h3 hσ
      rcases le_total (2 * δ σ / v) ρ₀ with h4 | h4
      · refine (hmono σ ρ₀ fun x hx => ?_).injOn ((hmem σ _ _).2 ((hy σ hσ).le.trans h4)) ((hmem σ _ _).2 h2.le) ((hy0 σ hσ).trans h1.symm)
        have := h3 (x - r σ) (abs_le.1 hx)
        rwa [add_sub_cancel] at this
      · exact (hun σ hσ _ (h2.le.trans h4) h1).symm
    exact hψs.contDiffWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hσ₀)
  set u : ℝ → ℝ := fun σ => ⟪c (P (y σ)) - S.Γ σ, S.nu σ⟫ with hu
  have hnu : ContDiff ℝ ∞ S.nu := NormalChart.Geom.contDiff_nu S
  have hus : ContDiffOn ℝ ∞ u I :=
    ((A.z_smooth.comp_contDiffOn hys).sub S.smooth.contDiffOn).inner ℝ hnu.contDiffOn
  have hule : ∀ σ ∈ I, |u σ| ≤ 3 * δ σ := fun σ hσ => by
    have h1 := abs_real_inner_le_norm (c (P (y σ)) - S.Γ σ) (S.nu σ)
    rw [S.norm_nu, mul_one] at h1
    have h2 := A.z_lip (y σ) (r σ)
    have h3 : v * |y σ - r σ| ≤ 2 * δ σ := by
      have := mul_le_mul_of_nonneg_left (hy σ hσ).le hv.le
      rwa [mul_div_cancel₀ _ hv.ne'] at this
    have h4 := norm_add_le (c (P (y σ)) - c (P (r σ))) (c (P (r σ)) - S.Γ σ)
    rw [sub_add_sub_cancel] at h4
    linarith [H.dist σ hσ]
  have hku : ∀ σ ∈ I, 0 < 1 - S.k σ * u σ := fun σ hσ => by
    have h1 : |S.k σ * u σ| ≤ |S.k σ| * (3 * δ σ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hule σ hσ) (abs_nonneg _)
    have := (abs_le.1 (h1.trans (H.k_le σ hσ).le)).2
    have := lt_of_le_of_lt ((le_abs_self _).trans h1) (H.k_le σ hσ)
    linarith
  have hUD : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hders : ∀ σ ∈ I, HasDerivWithinAt y ((1 - S.k σ * u σ) / (v * cos (φ 0 (y σ) - thS S σ))) I σ ∧
      HasDerivWithinAt u ((1 - S.k σ * u σ) * Real.tan (φ 0 (y σ) - thS S σ)) I σ := by
    intro σ hσ
    have hc0 : cos (φ 0 (y σ) - thS S σ) ≠ 0 := (lt_trans (by norm_num) (hcos σ hσ _ (hy σ hσ).le)).ne'
    set y' := derivWithin y I σ with hy'
    have hyd : HasDerivWithinAt y y' I σ := (hys.differentiableOn (by simp) σ hσ).hasDerivWithinAt
    have hz : HasDerivWithinAt (fun s => c (P (y s)) - S.Γ s)
        (y' • ((v : ℂ) * Complex.exp ((φ 0 (y σ) : ℂ) * Complex.I)) - S.T σ) I σ :=
      ((A.tan (y σ)).scomp_hasDerivWithinAt σ hyd).sub (NormalChart.Geom.hasDerivAt_Γ S σ).hasDerivWithinAt
    have h1 := hz.inner ℝ (NormalChart.Geom.hasDerivAt_T S σ).hasDerivWithinAt
    have h2 := hz.inner ℝ (NormalChart.Geom.hasDerivAt_nu S σ).hasDerivWithinAt
    have h0 : HasDerivWithinAt (fun s => ⟪c (P (y s)) - S.Γ s, S.T s⟫) 0 I σ :=
      (hasDerivWithinAt_const σ I (0 : ℝ)).congr_of_mem (fun s hs => hy0 s hs) hσ
    have e1 := (hUD σ hσ).eq_deriv _ h1 h0
    have hF0 : ⟪c (P (y σ)) - S.Γ σ, S.T σ⟫ = 0 := hy0 σ hσ
    have a1 : ⟪c (P (y σ)) - S.Γ σ, (S.k σ : ℂ) * S.nu σ⟫ = S.k σ * u σ := by
      rw [← Complex.real_smul, real_inner_smul_right]
    have a2 : ⟪c (P (y σ)) - S.Γ σ, -(S.k σ : ℂ) * S.T σ⟫ = 0 := by
      rw [show -(S.k σ : ℂ) * S.T σ = (-S.k σ) • S.T σ by rw [Complex.real_smul]; push_cast; ring, real_inner_smul_right, hF0, mul_zero]
    have a3 : ⟪S.T σ, S.nu σ⟫ = 0 := by rw [real_inner_comm]; exact S.inner_nu_T σ
    rw [a1, inner_sub_left, real_inner_smul_left, inner_T, S.inner_T_T] at e1
    have hyv : y' = (1 - S.k σ * u σ) / (v * cos (φ 0 (y σ) - thS S σ)) := by
      rw [eq_div_iff (mul_ne_zero hv.ne' hc0)]; linarith
    refine ⟨hyv ▸ hyd, h2.congr_deriv ?_⟩
    rw [a2, inner_sub_left, real_inner_smul_left, inner_nu, a3, hyv, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have hypos : ∀ σ ∈ I, 0 < (1 - S.k σ * u σ) / (v * cos (φ 0 (y σ) - thS S σ)) := fun σ hσ =>
    div_pos (hku σ hσ) (mul_pos hv (lt_trans (by norm_num) (hcos σ hσ _ (hy σ hσ).le)))
  have hymono : StrictMonoOn y I := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hys.continuousOn fun σ hσ => ?_
    have hσ' := interior_subset hσ
    rw [((hders σ hσ').1.hasDerivAt (mem_interior_iff_mem_nhds.1 hσ)).deriv]
    exact hypos σ hσ'
  refine ⟨u, y, ⟨?_, ?_, ?_, ?_, ?_⟩, hys, hus, hymono, hy, hy0, hun, fun _ => rfl, hule, fun σ hσ => (hders σ hσ).1, fun σ hσ => (hders σ hσ).2⟩
  · exact hus.of_le (by exact_mod_cast le_top)
  · exact (A.Ps.comp_contDiffOn hys).of_le (by exact_mod_cast le_top)
  · exact A.P_inj.injOn.comp hymono.injOn fun _ _ => mem_univ _
  · intro σ hσ
    have h1 : HasDerivAt P (deriv P (y σ)) (y σ) := (A.Ps.differentiable (by simp) _).hasDerivAt
    change derivWithin (P ∘ y) I σ ≠ 0
    rw [(h1.comp_hasDerivWithinAt σ (hders σ hσ).1).derivWithin (hUD σ hσ)]
    exact mul_ne_zero (A.Pne _) (hypos σ hσ).ne'
  · intro σ hσ
    exact Lift.eq_Psi_of_inner_T (hy0 σ hσ)

/-! ### The symmetric form: cells on `[0, X]` only -/

/-- The arc is symmetric about the real axis and starts at the tip with the tangent `-i` of the shrinker. -/
structure SymArc (c : ℝ → ℂ) (P : ℝ → ℝ) (φ0 : ℝ → ℝ) : Prop where
  c_sym : ∀ x, c (P (-x)) = conj (c (P x))
  φ_odd : ∀ x, φ0 (-x) = -π - φ0 x

theorem thS_neg (S : Shrinker) (σ : ℝ) : thS S (-σ) = -π - thS S σ := by unfold thS; rw [S.turning_neg]; ring

/-- Data of Lemma T on the half line `[0, X]` for a symmetric arc. -/
structure HalfTube (S : Shrinker) (c : ℝ → ℂ) (v : ℝ) (P : ℝ → ℝ) (φ0 : ℝ → ℝ) (X : ℝ) (r δ η : ℝ → ℝ) : Prop where
  r_cont : Continuous r
  r_odd : ∀ σ, r (-σ) = -r σ
  δ_pos : ∀ σ ∈ Icc 0 X, 0 < δ σ
  dist : ∀ σ ∈ Icc 0 X, ‖c (P (r σ)) - S.Γ σ‖ ≤ δ σ
  ang : ∀ σ ∈ Icc 0 X, ∀ x, |x - r σ| ≤ 2 * δ σ / v → |φ0 x - thS S σ| ≤ η σ
  η_le : ∀ σ ∈ Icc 0 X, η σ ≤ 9 / 10
  k_le : ∀ σ ∈ Icc 0 X, |S.k σ| * (3 * δ σ) < 1

theorem HalfTube.tube {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ0 : ℝ → ℝ} {X : ℝ} {r δ η : ℝ → ℝ}
    (H : HalfTube S c v P φ0 X r δ η) (hs : SymArc c P φ0) : Tube S c v P φ0 X r (fun σ => δ |σ|) (fun σ => η |σ|) := by
  have hab : ∀ σ ∈ Icc (-X) X, |σ| ∈ Icc 0 X := fun σ hσ => ⟨abs_nonneg _, abs_le.2 hσ⟩
  refine ⟨H.r_cont, fun σ hσ => H.δ_pos _ (hab σ hσ), fun σ hσ => ?_, fun σ hσ x hx => ?_, fun σ hσ => H.η_le _ (hab σ hσ), fun σ hσ => ?_⟩
  · have h := H.dist _ (hab σ hσ)
    rcases abs_cases σ with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [h1] at h ⊢; exact h
    · simp only [h1] at h ⊢
      rw [H.r_odd, hs.c_sym, S.sym, ← map_sub, Complex.norm_conj] at h
      exact h
  · have h := H.ang _ (hab σ hσ)
    rcases abs_cases σ with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [h1] at h hx ⊢; exact h x hx
    · simp only [h1] at h hx ⊢
      have := h (-x) (by rw [H.r_odd, neg_sub_neg, abs_sub_comm]; exact hx)
      rw [hs.φ_odd, thS_neg] at this
      rw [show φ0 x - thS S σ = -(-π - φ0 x - (-π - thS S σ)) by ring, abs_neg]; exact this
  · have h := H.k_le _ (hab σ hσ)
    rcases abs_cases σ with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [h1] at h ⊢; exact h
    · simp only [h1] at h ⊢; rwa [S.k_neg] at h

/-- **T4, existence.** For a symmetric arc the tip chart exists, the tip corresponds to `σ = 0`, and
`|k u| ≤ 3|k|δ`, `|u′| ≤ (1 + 3|k|δ) tan η`. -/
theorem lemmaT_sym {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) (hs : SymArc c P (φ 0)) {X : ℝ}
    (hX : 0 < X) {r δ η : ℝ → ℝ} (H : HalfTube S c v P (φ 0) X r δ η) :
    ∃ u y : ℝ → ℝ, TubeOut S c v P (φ 0) X r (fun σ => δ |σ|) u y ∧ y 0 = 0 ∧
      (∀ σ ∈ Icc (-X) X, |S.k σ * u σ| ≤ |S.k σ| * (3 * δ |σ|)) ∧
      (∀ σ ∈ Icc (-X) X, |derivWithin u (Icc (-X) X) σ| ≤ (1 + |S.k σ| * (3 * δ |σ|)) * Real.tan (η |σ|)) := by
  have HT := H.tube hs
  obtain ⟨u, y, O⟩ := lemmaT A hX HT
  have h0 : (0 : ℝ) ∈ Icc (-X) X := ⟨by linarith, hX.le⟩
  have hr0 : r 0 = 0 := by have := H.r_odd 0; rw [neg_zero] at this; linarith
  have hku : ∀ σ ∈ Icc (-X) X, |S.k σ * u σ| ≤ |S.k σ| * (3 * δ |σ|) := fun σ hσ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (O.u_le σ hσ) (abs_nonneg _)
  refine ⟨u, y, O, ?_, hku, fun σ hσ => ?_⟩
  · refine (O.uniq 0 h0 0 ?_ ?_).symm
    · rw [hr0, sub_self, abs_zero]; have hd : 0 < δ 0 := by simpa using HT.δ_pos 0 h0
      exact div_nonneg (mul_nonneg two_pos.le hd.le) A.v_pos.le
    · have h1 : (c (P 0)).im = 0 := by
        have := congrArg Complex.im (hs.c_sym 0)
        rw [neg_zero, Complex.conj_im] at this; linarith
      have h2 : (S.Γ 0).im = 0 := by
        have := congrArg Complex.im (S.sym 0)
        rw [neg_zero, Complex.conj_im] at this; linarith
      simp only [footF, S.T_zero, Complex.inner]
      simp [h1, h2]
  · rw [(O.u_der σ hσ).derivWithin (uniqueDiffOn_Icc (by linarith) σ hσ), abs_mul]
    have hη := HT.ang σ hσ _ (O.mem σ hσ).le
    have hη1 := HT.η_le σ hσ
    have hπ := Real.two_le_pi
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (add_nonneg one_pos.le (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (HT.δ_pos σ hσ).le)))
    · exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hku σ hσ])
    · have hm : ∀ d e : ℝ, 0 ≤ d → d ≤ e → e ≤ 9 / 10 → Real.tan d ≤ Real.tan e := fun d e hd hde he =>
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hde
      rcases abs_cases (φ 0 (y σ) - thS S σ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h2 (by linarith))]
        exact hm _ _ h2 (by linarith) hη1
      · rw [← abs_neg, ← Real.tan_neg, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith))]
        exact hm _ _ (by linarith) (by linarith) hη1

/-- info: 'CWFlow.Hairclip.P2T.lemmaT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaT
/-- info: 'CWFlow.Hairclip.P2T.lemmaT_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaT_sym

end CWFlow.Hairclip.P2T
