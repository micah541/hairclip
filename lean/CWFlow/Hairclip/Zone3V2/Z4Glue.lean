import CWFlow.Hairclip.Zone3V2.Z4Reg
import CWFlow.Hairclip.Zone3V2.Z4Win
import CWFlow.Hairclip.Zone3V2.Z4Arc
import CWFlow.Hairclip.Zone3V2.AxisAngle

/-!
# Z4 (v2c), step 7: glue lemmas (slice smoothness, coordinates, the window data of the ray graph)

Unit Z4P.
* `slice_contDiff`: the slice `x ↦ h(τ_c, x)` of a graph function is `C³` on the base (Lemma O1 `graphGauge`;
  for a one-point time interval via `arcExtend` and `graphFn_zero`).
* `cyl_ray_coords`: a point given in cylinder coordinates and in ray coordinates; the affine relation
  `y = A₀ + λ(c x − s G)`, `h = B₀ + λ(s x + c G)`, `c + is = conj(rayDir)·e`.
* `ray_window`: the window facts of the ray graph `g = h(τ, ·)` at a point of a U-fine window.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Curve CWFlow.Hairclip Step3 H6 Step3.LemmaU
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)

/-- **The cylinder slice is `C³`.** -/
theorem slice_contDiff {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb τc : ℝ} {um up : ℝ → ℝ}
    (hγ : IsCDF I γ) (hI : Icc ta tb ⊆ I) (hab : ta ≤ tb) (hJ : GraphArc γ C ta tb um up)
    (hτ : τc ∈ Icc 0 ((tb - ta) / C.L ^ 4)) :
    ContDiffOn ℝ 3 (fun x => graphFn γ C ta um up (τc, x)) (Icc (-C.X) C.X) := by
  have key : ∀ {tb' : ℝ} {um' up' : ℝ → ℝ}, ta < tb' → Icc ta tb' ⊆ I → GraphArc γ C ta tb' um' up' →
      ∀ τ ∈ Icc 0 ((tb' - ta) / C.L ^ 4),
        ContDiffOn ℝ 3 (fun x => graphFn γ C ta um' up' (τ, x)) (Icc (-C.X) C.X) := by
    intro tb' um' up' hlt hI' hJ' τ hτ'
    have hS := (Gauge.graphGauge I γ C ta tb' um' up' hγ hI' hlt hJ').smooth
    exact (hS.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hτ', hx⟩).of_le (WithTop.coe_le_coe.2 le_top)
  rcases hab.lt_or_eq with hlt | heq
  · exact key hlt hI hJ τc hτ
  · subst heq
    have hτ0 : τc = 0 := by
      rw [sub_self, zero_div] at hτ; exact le_antisymm hτ.2 hτ.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hγ.isOpen ta (hI ⟨le_rfl, le_rfl⟩)
    have hI' : Icc ta (ta + ε / 2) ⊆ I := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    obtain ⟨s', hs', um', up', hJ', heq'⟩ :=
      Gauge.arcExtend I γ C ta ta (ta + ε / 2) um up hγ hI' le_rfl (by linarith) hJ
    have h0 := key hs'.1 (subset_trans (Icc_subset_Icc le_rfl hs'.2) hI') hJ' 0
      ⟨le_rfl, div_nonneg (by linarith [hs'.1]) (pow_pos C.L_pos 4).le⟩
    obtain ⟨e1, e2⟩ := heq' ta ⟨le_rfl, le_rfl⟩
    refine h0.congr fun x _ => ?_
    simp only [hτ0]
    rw [H6.graphFn_zero (um := um) (up := up) rfl rfl, H6.graphFn_zero (um := um') (up := up') e1 e2]

/-- `ξ_C` of a point in cylinder coordinates. -/
theorem xi_cylPt (C : Cyl) (x y : ℝ) : C.xi (cylPt C x y) = C.L * x := by
  have he : C.e * conj C.e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, C.norm_e]; norm_num
  unfold Cyl.xi cylPt
  have e : (C.z0 + C.e * ((C.L : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) - C.z0) * conj C.e =
      (C.e * conj C.e) * ((C.L : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) := by ring
  rw [e, he, one_mul]
  simp

/-- **Cylinder coordinates vs ray coordinates.** -/
theorem cyl_ray_coords {z0 e D ξ : ℂ} {L lam x G y hv : ℝ} (hD : ‖D‖ = 1) (hl : lam ≠ 0)
    (h : z0 + e * ((L : ℂ) * ((x : ℂ) + (G : ℂ) * Complex.I)) =
      (lam : ℂ) * (D * ((y : ℂ) + (hv : ℂ) * Complex.I)) + ξ) :
    y = (conj D * (z0 - ξ)).re / lam + L / lam * ((conj D * e).re * x - (conj D * e).im * G) ∧
    hv = (conj D * (z0 - ξ)).im / lam + L / lam * ((conj D * e).im * x + (conj D * e).re * G) := by
  have hDD : conj D * D = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD]; norm_num
  set w := conj D * e with hw
  set q := conj D * (z0 - ξ) with hq
  have key : (lam : ℂ) * ((y : ℂ) + (hv : ℂ) * Complex.I) =
      q + (L : ℂ) * w * ((x : ℂ) + (G : ℂ) * Complex.I) := by
    have h2 := congrArg (fun z => conj D * (z - ξ)) h
    have e1 : conj D * ((lam : ℂ) * (D * ((y : ℂ) + (hv : ℂ) * Complex.I)) + ξ - ξ) =
        (lam : ℂ) * (conj D * D) * ((y : ℂ) + (hv : ℂ) * Complex.I) := by ring
    rw [e1, hDD, mul_one] at h2
    rw [← h2, hq, hw]; ring
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- `U₁(λy) = K e^{p ln y}` with `K = c_U α₁ (λ/λ₁)^p`. -/
theorem U1At_exp {α₁ lam1 lam y : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hy : 0 < y) :
    U1At α₁ lam1 lam y = cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * Real.log y) := by
  unfold U1At U1
  rw [show lam * y / lam1 = lam / lam1 * y by ring, Real.mul_rpow (by positivity) hy.le,
    Real.rpow_def_of_pos hy, mul_comm (Real.log y)]
  ring

/-- `ln y` lies in the extended window of `ρ`. -/
theorem log_in_win {ρ lam y : ℝ} (hρ : 0 < ρ) (hl : 0 < lam) (h1 : ρ / lam * (145 / 150) ≤ y)
    (h2 : y ≤ ρ / lam * (3 / 2)) :
    Real.log y ∈ Icc (Real.log (ρ / lam) - Real.log (150 / 145)) (Real.log (ρ / lam) + ell1) := by
  have hρl : 0 < ρ / lam := div_pos hρ hl
  have hy : 0 < y := lt_of_lt_of_le (by positivity) h1
  constructor
  · rw [← Real.log_div hρl.ne' (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_div_eq_mul_div, mul_div_assoc] at *; nlinarith
  · rw [ell1, ← Real.log_mul hρl.ne' (by norm_num)]
    exact Real.log_le_log hy h2

/-- **The window facts of the ray graph** at a point `y` of the extended window of a U-fine centre `ρ`. -/
theorem ray_window {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ ρ Rb Ub D1 y : ℝ}
    (hreg : MemReg S γ θ₀ B τ) (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hll : B.lam τ ≤ B.lam1)
    (hα : |B.alpha B.τ₁| ≤ alpha1)
    (hρlo : 150 * B.lam1 ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * B.lam1)
    (hsm : ∀ s ∈ Icc (Real.log (ρ / B.lam τ) - Real.log (150 / 145)) (Real.log (ρ / B.lam τ) + ell1),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ j < 3, IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2)
      volume (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)))
    (hE : ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bf j)
    (hy1 : ρ / B.lam τ * (145 / 150) ≤ y) (hy2 : y ≤ ρ / B.lam τ * (3 / 2))
    (hy14 : yG0 < y) (hyY : y < B.Ymax τ)
    (hyR : B.lam τ * y / B.lam1 ≤ Rb) (hUb : Uprof alpha1 Rb ≤ Ub) (hD1 : pExp * Ub + S1s ≤ D1) :
    ContDiffAt ℝ 3 (fun y => B.h (τ, y)) y ∧ |deriv (fun y => B.h (τ, y)) y| ≤ Ub + S0s ∧
      |y * iteratedDeriv 2 (fun y => B.h (τ, y)) y| ≤ D1 ∧
      |y ^ 2 * iteratedDeriv 3 (fun y => B.h (τ, y)) y| ≤
        |sDer 2 (B.v τ) (Real.log y)| + |sDer 1 (B.v τ) (Real.log y)| + (pExp ^ 2 - pExp) * Ub := by
  have hρ : 0 < ρ := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num [yG0]) hy14.le
  have hs := log_in_win hρ hl hy1 hy2
  have hv := hsm _ hs
  obtain ⟨hS0, hS1⟩ := win_sob_ext h1 hl hll hρlo hρχ hsm hint hE _ hs
  rw [sDer_zero, Real.exp_log hy0] at hS0
  set K := cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp with hK
  have hray := hreg.2.1.ray
  have hfv : ∀ z ∈ Ioo yG0 (B.Ymax τ), derivWithin (fun y => B.h (τ, y)) (Icc yG0 (B.Ymax τ)) z =
      B.v τ z + K * Real.exp (pExp * Real.log z) := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num [yG0]) hz.1.le
    have e : B.v τ z = B.f τ z - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) z := rfl
    rw [e, U1At_exp h1 hl hz0]
    show B.f τ z = _
    ring
  obtain ⟨hC3, e1, e2, e3⟩ := ray_jets (by norm_num [yG0]) hray.h_contDiffOn hfv ⟨hy14, hyY⟩ hv
  -- the profile
  set U := K * Real.exp (pExp * Real.log y) with hU
  have hUeq : U = Uprof (B.alpha B.τ₁) (B.lam τ * y / B.lam1) := by
    rw [hU, hK, ← U1At_exp h1 hl hy0]; rfl
  have hUabs : |U| ≤ Ub := by
    rw [hUeq]
    exact (abs_Uprof_le hα (by positivity) hyR).trans hUb
  have hS0' := S0X_le
  have hS1' := S1X_le
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have hpp : (0 : ℝ) ≤ pExp ^ 2 - pExp := by norm_num [pExp]
  refine ⟨hC3, ?_, ?_, ?_⟩
  · rw [e1]
    calc |B.v τ y + U| ≤ |B.v τ y| + |U| := abs_add_le _ _
      _ ≤ Ub + S0s := by linarith
  · rw [e2]
    calc |sDer 1 (B.v τ) (Real.log y) + pExp * U| ≤ |sDer 1 (B.v τ) (Real.log y)| + |pExp * U| :=
          abs_add_le _ _
      _ = |sDer 1 (B.v τ) (Real.log y)| + pExp * |U| := by rw [abs_mul, abs_of_nonneg hp]
      _ ≤ S1s + pExp * Ub := add_le_add (hS1.trans hS1') (mul_le_mul_of_nonneg_left hUabs hp)
      _ ≤ D1 := by linarith
  · rw [e3]
    have := abs_sub (sDer 2 (B.v τ) (Real.log y)) (sDer 1 (B.v τ) (Real.log y))
    calc |sDer 2 (B.v τ) (Real.log y) - sDer 1 (B.v τ) (Real.log y) + (pExp ^ 2 - pExp) * U|
        ≤ |sDer 2 (B.v τ) (Real.log y) - sDer 1 (B.v τ) (Real.log y)| + |(pExp ^ 2 - pExp) * U| :=
          abs_add_le _ _
      _ ≤ |sDer 2 (B.v τ) (Real.log y)| + |sDer 1 (B.v τ) (Real.log y)| + (pExp ^ 2 - pExp) * Ub := by
          rw [abs_mul, abs_of_nonneg hpp]
          have := mul_le_mul_of_nonneg_left hUabs hpp
          linarith

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.ray_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_window
/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.slice_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slice_contDiff
/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.cyl_ray_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cyl_ray_coords

end CWFlow.Hairclip.Zone3V2.Z4
