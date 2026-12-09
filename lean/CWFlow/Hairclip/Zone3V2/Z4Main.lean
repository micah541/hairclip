import CWFlow.Hairclip.Zone3V2.Z4Core
import CWFlow.Hairclip.Zone3V2.Z4Glue

/-!
# Z4 (v2c): `ufineStrip2c_statement` holds

Unit Z4P. For a cone member (centre `ϑ₁(y_c)`, `y_c ∈ [300, 380]`), a graph arc `J` through the centre and a
cylinder time `τ_c`:
* `time_pick`: the physical time `t₁ + L⁴τ_c` is `t(τ)` for some `τ ∈ [τ₁, τ']`;
* `geom_slice`: by arc identification (`arc_in_chart`) every point of the base is a ray-chart point at `τ`, so the
  slice `G` and the ray graph `g = h(τ, ·)` are related by the rotation `c + is = conj(rayDir)·e` and the scale
  `λ_c = L/λ(τ) = 50κ`, `κ = λ₁/λ(τ)`; strip points have present ray coordinate in `[145.99999, 252.00001]κ`;
  `|s| ≤ AX_cone |c|` from the `t₁` axis angle;
* `window_slice`: the U-fine windows `ρ = 150λ₁` and `ρ = (253/1.5)λ₁`, extended down to `145/150` of the centre,
  give the window facts of `g` (regularity from `StripReg`, Sobolev from U-fine) and the `s`-energies;
* `strip_core` concludes.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Curve CWFlow.Hairclip Step3 H6 Step3.LemmaU Glue
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem rayY_ofReal_mul (S : Shrinker) (r : ℝ) (z : ℂ) : S.rayY ((r : ℂ) * z) = r * S.rayY z := by
  unfold Shrinker.rayY; rw [mul_left_comm, Complex.re_ofReal_mul]

/-- **The time map.** -/
theorem time_pick (hP : PathData S γ θ₀ B τ') {C : Cyl} {τc : ℝ}
    (hτc : τc ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)) :
    ∃ τ ∈ Icc B.τ₁ τ', (B.P τ).t = B.t1 + C.L ^ 4 * τc := by
  have hTc : ContinuousOn (fun τ => (B.P τ).t) (Icc B.τ₁ τ') := fun τ hτ =>
    (hP.frame τ hτ).t_deriv.continuousAt.continuousWithinAt
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have h1 : B.t1 + C.L ^ 4 * τc ∈ Icc (B.P B.τ₁).t (B.P τ').t := by
    constructor
    · show B.t1 ≤ _; nlinarith [hτc.1]
    · have := hτc.2
      rw [le_div_iff₀ hL4] at this
      show _ ≤ (B.P τ').t
      have e : (B.P B.τ₁).t = B.t1 := rfl
      nlinarith
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hP.le hTc h1
  exact ⟨τ, hτ, e⟩

/-- **The geometry of one slice.** -/
theorem geom_slice (hγ : IsCDF I γ) (hI : Icc B.t1 ((B.P τ').t) ⊆ I) (hP : PathData S γ θ₀ B τ')
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ' yG0 B.Ymax))
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hB4 : MemB4 γ B τ') (hax : AxisAngles (B.f B.τ₁))
    {yc : ℝ} (hyc : yc ∈ Icc (300 : ℝ) 380) {C : Cyl}
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    {um up : ℝ → ℝ} (hJ : GraphArc γ C B.t1 (B.P τ').t um up) (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1))
    {τc τ : ℝ} (hτc : τc ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)) (hτ : τ ∈ Icc B.τ₁ τ')
    (hτt : (B.P τ).t = B.t1 + C.L ^ 4 * τc) :
    let w := conj S.rayDir * C.e
    let A0 := (conj S.rayDir * (C.z0 - ((B.P τ).xi : ℂ))).re / B.lam τ
    let B0 := (conj S.rayDir * (C.z0 - ((B.P τ).xi : ℂ))).im / B.lam τ
    let lamr := C.L / B.lam τ
    let G := fun x => graphFn γ C B.t1 um up (τc, x)
    (∀ x ∈ Icc (-C.X) C.X, B.h (τ, A0 + lamr * (w.re * x - w.im * G x)) =
      B0 + lamr * (w.im * x + w.re * G x)) ∧
    InjOn (fun x => A0 + lamr * (w.re * x - w.im * G x)) (Icc (-C.X) C.X) ∧
    (∀ x ∈ stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τc,
      x ∈ Icc (-C.X) C.X ∧ A0 + lamr * (w.re * x - w.im * G x) ∈
        Icc ((146 - 1 / 100000) * (B.lam1 / B.lam τ)) ((252 + 1 / 100000) * (B.lam1 / B.lam τ))) ∧
    w.re ^ 2 + w.im ^ 2 = 1 ∧ |w.im| ≤ AXcone * |w.re| := by
  intro w A0 B0 lamr G
  have hl1 : 0 < B.lam1 := lam1_pos hP
  have hlτ : 0 < B.lam τ := hP.lam_pos τ hτ
  obtain ⟨htm, hlle, hdrift, -⟩ := frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have hD := S.norm_rayDir
  -- every base point is a ray-chart point at `τ`
  have hpt : ∀ x ∈ Icc (-C.X) C.X, ∃ y ∈ Icc yG0 (B.Ymax τ),
      cylPt C x (G x) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) := by
    intro x hx
    obtain ⟨u, hu, hxi, hGx, -⟩ := Gauge.graphFn_spec hJ hτc hx
    rw [← hτt] at hu hxi hGx
    obtain ⟨y, hy, hyu⟩ := arc_in_chart hγ hI hP hϑc h5 hB4 hax hyc hC hJ hθ τ hτ u hu
    refine ⟨y, hy, ?_⟩
    have hray := (hP.reg τ hτ).2.1.ray.graph y hy
    have hz : γ ((B.P τ).t, u) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) := by
      rw [← hyu, gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
      exact congrArg (fun z => ((B.P τ).lam : ℂ) * z + ((B.P τ).xi : ℂ)) hray
    rw [← hz]
    have he : C.e * conj C.e = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, C.norm_e]; norm_num
    have hL : (C.L : ℂ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
    have hG' : G x * C.L = C.eta (γ ((B.P τ).t, u)) := by
      show graphFn γ C B.t1 um up (τc, x) * C.L = _
      rw [hGx, div_mul_cancel₀ _ C.L_pos.ne']
    have hdec : γ ((B.P τ).t, u) = C.z0 + C.e * (((C.xi (γ ((B.P τ).t, u)) : ℝ) : ℂ) +
        ((C.eta (γ ((B.P τ).t, u)) : ℝ) : ℂ) * Complex.I) := by
      have : (((C.xi (γ ((B.P τ).t, u)) : ℝ) : ℂ) + ((C.eta (γ ((B.P τ).t, u)) : ℝ) : ℂ) * Complex.I) =
          (γ ((B.P τ).t, u) - C.z0) * conj C.e := by
        unfold Cyl.xi Cyl.eta; exact Complex.re_add_im _
      rw [this, mul_comm (γ ((B.P τ).t, u) - C.z0), ← mul_assoc, he, one_mul]; ring
    rw [hdec, hxi, ← hG']
    unfold cylPt
    push_cast; ring
  -- the affine relation
  have hrel : ∀ x ∈ Icc (-C.X) C.X,
      A0 + lamr * (w.re * x - w.im * G x) ∈ Icc yG0 (B.Ymax τ) ∧
      B.h (τ, A0 + lamr * (w.re * x - w.im * G x)) = B0 + lamr * (w.im * x + w.re * G x) ∧
      cylPt C x (G x) = (B.lam τ : ℂ) * S.rayPt (A0 + lamr * (w.re * x - w.im * G x))
        (B.h (τ, A0 + lamr * (w.re * x - w.im * G x))) + ((B.P τ).xi : ℂ) := by
    intro x hx
    obtain ⟨y, hy, hz⟩ := hpt x hx
    have hz' := hz
    unfold cylPt Shrinker.rayPt at hz'
    obtain ⟨e1, e2⟩ := cyl_ray_coords hD hlτ.ne' hz'
    have hy' : y = A0 + lamr * (w.re * x - w.im * G x) := by
      rw [e1]
    rw [← hy']
    refine ⟨hy, ?_, hz⟩
    rw [e2]
  refine ⟨fun x hx => (hrel x hx).2.1, ?_, ?_, ?_⟩
  · intro x1 hx1 x2 hx2 h12
    have h1 := (hrel x1 hx1).2.2
    have h2 := (hrel x2 hx2).2.2
    simp only at h12
    rw [h12] at h1
    have := congrArg C.xi (h1.trans h2.symm)
    rw [xi_cylPt, xi_cylPt] at this
    exact mul_left_cancel₀ C.L_pos.ne' this
  · intro x hx
    obtain ⟨hxb, hstrip⟩ := hx
    refine ⟨hxb, ?_⟩
    have hz := (hrel x hxb).2.2
    obtain ⟨h146, h252⟩ := hstrip
    set Xf := A0 + lamr * (w.re * x - w.im * G x)
    have e : S.rayY ((cylPt C x (graphFn γ C B.t1 um up (τc, x)) - ((B.P B.τ₁).xi : ℂ)) / (B.lam1 : ℂ)) =
        (B.lam τ * Xf + S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ)) / B.lam1 := by
      have hzz : cylPt C x (graphFn γ C B.t1 um up (τc, x)) = cylPt C x (G x) := rfl
      rw [hzz, hz]
      have e2 : ((B.lam τ : ℂ) * S.rayPt Xf (B.h (τ, Xf)) + ((B.P τ).xi : ℂ) - ((B.P B.τ₁).xi : ℂ)) /
          (B.lam1 : ℂ) = ((1 / B.lam1 : ℝ) : ℂ) * ((B.lam τ : ℂ) * S.rayPt Xf (B.h (τ, Xf)) +
            ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ)) := by
        push_cast; ring
      rw [e2, rayY_ofReal_mul, rayY_add, rayY_smul_rayPt]; ring
    rw [e] at h146 h252
    have hdr : |S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi : ℝ)) : ℂ)| ≤ 1 / 100000 * B.lam1 := by
      refine (abs_rayY_le S _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hdrift τ hτ
    have hd := abs_le.1 hdr
    rw [le_div_iff₀ hl1] at h146
    rw [div_lt_iff₀ hl1] at h252
    unfold Rlo at h146
    constructor
    · rw [mul_div_assoc', div_le_iff₀ hlτ]; nlinarith
    · rw [mul_div_assoc', le_div_iff₀ hlτ]; nlinarith
  · -- rotation and axis angle
    have hwn : ‖w‖ = 1 := by
      simp only [w]; rw [norm_mul, Complex.norm_conj, hD, C.norm_e, one_mul]
    have hcs : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [hwn, Complex.normSq_apply] at h; nlinarith
    refine ⟨hcs, ?_⟩
    have htt : B.t1 ≤ (B.P τ').t := (htm τ' ⟨hP.le, le_rfl⟩).1
    have hyc' : yc ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hyc.1], by linarith [hyc.2]⟩
    obtain ⟨s0, hs0, hq0, hqe⟩ := axis_τ₁ hγ (hI ⟨le_rfl, htt⟩) hP hyc' hC
    have hf1 : |B.f B.τ₁ yc| ≤ AXcone := hax.2.1 yc hyc
    have hwq : w = (s0 : ℂ) * (C.e * conj ((s0 : ℂ) * S.rayDir)) := by
      simp only [w]
      rw [map_mul, Complex.conj_ofReal]
      have : (s0 : ℂ) * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
      linear_combination (-(conj S.rayDir * C.e)) * this
    set q := C.e * conj ((s0 : ℂ) * S.rayDir)
    have hre : w.re = s0 * q.re := by rw [hwq]; simp
    have him : w.im = s0 * q.im := by rw [hwq]; simp
    have hs1 : |s0| = 1 := by rcases hs0 with rfl | rfl <;> norm_num
    rw [hre, him, abs_mul, abs_mul, hs1, one_mul, one_mul, hqe, abs_mul, abs_of_pos hq0]
    exact mul_le_mul_of_nonneg_right hf1 hq0.le

/-- **The window data of one slice** (`κ = λ₁/λ(τ)`). -/
theorem window_slice (hP : PathData S γ θ₀ B τ') (hα : |B.alpha B.τ₁| ≤ alpha1) (hreg : StripReg B τ')
    (hU : UFine B Bf τ') {τ κ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (hκ : B.lam1 = κ * B.lam τ) :
    (∀ y ∈ Icc (145 * κ) (253 / (3 / 2) * κ), ContDiffAt ℝ 3 (fun y => B.h (τ, y)) y ∧
      |deriv (fun y => B.h (τ, y)) y| ≤ U225 + S0s ∧ |y * iteratedDeriv 2 (fun y => B.h (τ, y)) y| ≤ D1w1 ∧
      |y ^ 2 * iteratedDeriv 3 (fun y => B.h (τ, y)) y| ≤
        |sDer 2 (B.v τ) (Real.log y)| + |sDer 1 (B.v τ) (Real.log y)| + (pExp ^ 2 - pExp) * U225) ∧
    (∀ y ∈ Icc (253 / (3 / 2) * κ) (253 * κ), ContDiffAt ℝ 3 (fun y => B.h (τ, y)) y ∧
      |deriv (fun y => B.h (τ, y)) y| ≤ U253 + S0s ∧ |y * iteratedDeriv 2 (fun y => B.h (τ, y)) y| ≤ D1w2 ∧
      |y ^ 2 * iteratedDeriv 3 (fun y => B.h (τ, y)) y| ≤
        |sDer 2 (B.v τ) (Real.log y)| + |sDer 1 (B.v τ) (Real.log y)| + (pExp ^ 2 - pExp) * U253) ∧
    (∀ k, k ≤ 3 → ContinuousOn (sDer k (B.v τ)) (Icc (Real.log (145 * κ)) (Real.log (253 * κ)))) ∧
    (∀ j < 3, ∀ c d, 145 * κ ≤ c → c ≤ d → d ≤ 225 * κ →
      ∫ s in Real.log c..Real.log d, sDer j (B.v τ) s ^ 2 ≤ Bf j / wminExt) ∧
    (∀ j < 3, ∀ c d, 253 / (3 / 2) * κ * (145 / 150) ≤ c → c ≤ d → d ≤ 253 * κ →
      ∫ s in Real.log c..Real.log d, sDer j (B.v τ) s ^ 2 ≤ Bf j / wminExt) := by
  have hl1 : 0 < B.lam1 := lam1_pos hP
  have hlτ : 0 < B.lam τ := hP.lam_pos τ hτ
  obtain ⟨-, hlle, -, -⟩ := frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have hll := hlle τ hτ
  have hκ0 : 0 < κ := by
    by_contra h; push Not at h; nlinarith
  have hκ1 : 1 ≤ κ := by nlinarith
  have hMR := hP.reg τ hτ
  set ρ1 := 150 * B.lam1 with hρ1
  set ρ2 := 253 / (3 / 2) * B.lam1 with hρ2
  have hm1 : ρ1 ∈ ({150 * B.lam1, 253 / (3 / 2) * B.lam1} : Set ℝ) := Set.mem_insert _ _
  have hm2 : ρ2 ∈ ({150 * B.lam1, 253 / (3 / 2) * B.lam1} : Set ℝ) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hE1 : ∀ j < 3, energyU B.lam1 (B.lam τ) ρ1 (B.v τ) j ≤ Bf j :=
    hU τ hτ ρ1 ⟨le_rfl, by nlinarith⟩
  have hE2 : ∀ j < 3, energyU B.lam1 (B.lam τ) ρ2 (B.v τ) j ≤ Bf j :=
    hU τ hτ ρ2 ⟨by nlinarith, by nlinarith⟩
  have hρ1l : ρ1 / B.lam τ = 150 * κ := by rw [hρ1, hκ]; field_simp
  have hρ2l : ρ2 / B.lam τ = 253 / (3 / 2) * κ := by rw [hρ2, hκ]; field_simp
  have hYm : B.Ymax τ = 700 * κ := by show 700 * B.lam1 / B.lam τ = _; rw [hκ]; field_simp
  have hχ1 : 3 / 2 * ρ1 ≤ rChi * B.lam1 := by rw [hρ1]; unfold rChi; nlinarith
  have hχ2 : 3 / 2 * ρ2 ≤ rChi * B.lam1 := by rw [hρ2]; unfold rChi; nlinarith
  have hsm1 := hreg.smooth τ hτ ρ1 hm1
  have hsm2 := hreg.smooth τ hτ ρ2 hm2
  have hin1 := hreg.integrable τ hτ ρ1 hm1
  have hin2 := hreg.integrable τ hτ ρ2 hm2
  have hyR : ∀ y, B.lam τ * y / B.lam1 = y / κ := fun y => by rw [hκ]; field_simp
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun k hk => ?_, fun j hj c d hc hcd hd => ?_,
    fun j hj c d hc hcd hd => ?_⟩
  · refine ray_window hMR hl1 hlτ hll hα le_rfl hχ1 hsm1 hin1 hE1 ?_ ?_ ?_ ?_ ?_ U225_le D1_le.1
    · rw [hρ1l]; linarith [hy.1]
    · rw [hρ1l]; linarith [hy.2]
    · unfold yG0; nlinarith [hy.1]
    · rw [hYm]; linarith [hy.2]
    · rw [hyR, div_le_iff₀ hκ0]; linarith [hy.2]
  · refine ray_window hMR hl1 hlτ hll hα (by nlinarith) hχ2 hsm2 hin2 hE2 ?_ ?_ ?_ ?_ ?_ U253_le D1_le.2
    · rw [hρ2l]; linarith [hy.1]
    · rw [hρ2l]; linarith [hy.2]
    · unfold yG0; nlinarith [hy.1]
    · rw [hYm]; linarith [hy.2]
    · rw [hyR, div_le_iff₀ hκ0]; linarith [hy.2]
  · intro s hs
    have he : Real.exp s ∈ Icc (145 * κ) (253 * κ) := by
      constructor
      · rw [← Real.exp_log (by positivity : (0:ℝ) < 145 * κ)]; exact Real.exp_le_exp.mpr hs.1
      · rw [← Real.exp_log (by positivity : (0:ℝ) < 253 * κ)]; exact Real.exp_le_exp.mpr hs.2
    have hv : ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s := by
      rcases le_total (Real.exp s) (225 * κ) with h | h
      · have := log_in_win (by positivity) hlτ (y := Real.exp s) (ρ := ρ1)
          (by rw [hρ1l]; linarith [he.1]) (by rw [hρ1l]; linarith)
        rw [Real.log_exp] at this
        exact hsm1 s this
      · have := log_in_win (by positivity) hlτ (y := Real.exp s) (ρ := ρ2)
          (by rw [hρ2l]; linarith) (by rw [hρ2l]; linarith [he.2])
        rw [Real.log_exp] at this
        exact hsm2 s this
    exact (sDer_continuousAt hk hv).continuousWithinAt
  · have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
    have hwin := win_energy_ext (j := j) hl1 hlτ hll le_rfl hχ1 (hin1 j hj) (Real.log_le_log hc0 hcd)
      (Icc_subset_Icc (log_in_win (by positivity) hlτ (by rw [hρ1l]; linarith) (by rw [hρ1l]; linarith)).1
        (log_in_win (by positivity) hlτ (by rw [hρ1l]; linarith) (by rw [hρ1l]; linarith)).2)
      (fun s hs => ?_)
    · exact hwin.trans (div_le_div_of_nonneg_right (hE1 j hj) wminExt_pos.le)
    · have hs' : Real.log c ≤ s ∧ s ≤ Real.log d := hs
      have he : Real.exp s ∈ Icc c d := ⟨by rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr hs'.1,
        by rw [← Real.exp_log (hc0.trans_le hcd)]; exact Real.exp_le_exp.mpr hs'.2⟩
      have := log_in_win (by positivity) hlτ (y := Real.exp s) (ρ := ρ1)
        (by rw [hρ1l]; linarith [he.1]) (by rw [hρ1l]; linarith [he.2])
      rw [Real.log_exp] at this
      exact (sDer_continuousAt (by omega) (hsm1 s this)).continuousWithinAt
  · have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
    have hwin := win_energy_ext (j := j) hl1 hlτ hll (by nlinarith) hχ2 (hin2 j hj) (Real.log_le_log hc0 hcd)
      (Icc_subset_Icc (log_in_win (by positivity) hlτ (by rw [hρ2l]; linarith) (by rw [hρ2l]; linarith)).1
        (log_in_win (by positivity) hlτ (by rw [hρ2l]; linarith) (by rw [hρ2l]; linarith)).2)
      (fun s hs => ?_)
    · exact hwin.trans (div_le_div_of_nonneg_right (hE2 j hj) wminExt_pos.le)
    · have hs' : Real.log c ≤ s ∧ s ≤ Real.log d := hs
      have he : Real.exp s ∈ Icc c d := ⟨by rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr hs'.1,
        by rw [← Real.exp_log (hc0.trans_le hcd)]; exact Real.exp_le_exp.mpr hs'.2⟩
      have := log_in_win (by positivity) hlτ (y := Real.exp s) (ρ := ρ2)
        (by rw [hρ2l]; linarith [he.1]) (by rw [hρ2l]; linarith [he.2])
      rw [Real.log_exp] at this
      exact (sDer_continuousAt (by omega) (hsm2 s this)).continuousWithinAt

/-- **One slice.** -/
theorem slice_main (hγ : IsCDF I γ) (hI : Icc B.t1 ((B.P τ').t) ⊆ I) (hP : PathData S γ θ₀ B τ')
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ' yG0 B.Ymax))
    (hα : |B.alpha B.τ₁| ≤ alpha1) (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hB4 : MemB4 γ B τ')
    (hax : AxisAngles (B.f B.τ₁)) (hreg : StripReg B τ') (hU : UFine B Bf τ')
    {yc : ℝ} (hyc : yc ∈ Icc (300 : ℝ) 380) {C : Cyl}
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    {um up : ℝ → ℝ} (hJ : GraphArc γ C B.t1 (B.P τ').t um up) (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1))
    {τc : ℝ} (hτc : τc ∈ Icc 0 (((B.P τ').t - B.t1) / C.L ^ 4)) :
    (∀ x ∈ stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τc,
        |LemmaO.dx C.X (graphFn γ C B.t1 um up) 1 τc x| ≤ sSLit ∧
          |LemmaO.dx C.X (graphFn γ C B.t1 um up) 2 τc x| ≤ kSLit) ∧
      ∫ x in (-C.X)..C.X, (stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τc).indicator
        (fun x => LemmaO.dx C.X (graphFn γ C B.t1 um up) 3 τc x ^ 2) x ≤ nSLit ^ 2 := by
  obtain ⟨τ, hτ, hτt⟩ := time_pick hP hτc
  obtain ⟨htm, hlle, -, -⟩ := frame_bounds hP.le hP.frame hP.lam_pos hP.f2
  have hl1 : 0 < B.lam1 := lam1_pos hP
  have hlτ : 0 < B.lam τ := hP.lam_pos τ hτ
  set κ := B.lam1 / B.lam τ with hκdef
  have hκ : B.lam1 = κ * B.lam τ := by rw [hκdef]; field_simp
  have hκ1 : 1 ≤ κ := by rw [hκdef, le_div_iff₀ hlτ]; linarith [hlle τ hτ]
  have hκ0 : 0 < κ := by linarith
  have htt : B.t1 ≤ (B.P τ').t := (htm τ' ⟨hP.le, le_rfl⟩).1
  obtain ⟨hgX, hinj, hStr, hcs, hsA⟩ := geom_slice hγ hI hP hϑc h5 hB4 hax hyc hC hJ hθ hτc hτ hτt
  obtain ⟨hW1, hW2, hzc, hEa, hEb⟩ := window_slice hP hα hreg hU hτ hκ
  have hXc : 0 < C.X := C.X_pos
  have hL : C.L = 50 * B.lam1 := by rw [hC.2.2.1]; norm_num [coneFam]
  have hlamr : C.L / B.lam τ = 50 * κ := by rw [hL, hκdef]; ring
  have hG := slice_contDiff hγ hI htt hJ hτc
  have hYa : (146 - 1 / 100000) * (B.lam1 / B.lam τ) = (146 - 1 / 100000) * κ := rfl
  have hc := strip_core (G := fun x => graphFn γ C B.t1 um up (τc, x)) (g := fun y => B.h (τ, y))
    (z1 := sDer 1 (B.v τ)) (z2 := sDer 2 (B.v τ)) (Xc := C.X)
    (A0 := (conj S.rayDir * (C.z0 - ((B.P τ).xi : ℂ))).re / B.lam τ)
    (B0 := (conj S.rayDir * (C.z0 - ((B.P τ).xi : ℂ))).im / B.lam τ)
    (c := (conj S.rayDir * C.e).re) (s := (conj S.rayDir * C.e).im) (lamr := C.L / B.lam τ) (κ := κ)
    (Ya := (146 - 1 / 100000) * κ) (Yb := (252 + 1 / 100000) * κ)
    (Str := stripPart (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) C (graphFn γ C B.t1 um up) τc)
    hXc hκ1 hlamr hG hgX hinj hcs hsA (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hStr
    hW1 hW2 ((hzc 1 (by norm_num))) ((hzc 2 (by norm_num)))
    (hEa 1 (by norm_num) _ _ (by nlinarith) (by nlinarith) (by nlinarith))
    (hEa 2 (by norm_num) _ _ (by nlinarith) (by nlinarith) (by nlinarith))
    (hEb 1 (by norm_num) _ _ (by nlinarith) (by nlinarith) (by nlinarith))
    (hEb 2 (by norm_num) _ _ (by nlinarith) (by nlinarith) (by nlinarith))
  exact hc

/-- **Z4 (v2c): `ufineStrip2c_statement` holds.** -/
theorem ufineStrip2c_holds : ufineStrip2c_statement := by
  intro S I γ θ₀ B τ' hγ hI hP hϑc hα h5 hB4 hax hreg hU θc hθc C hC um up hJ hθ τc hτc
  obtain ⟨yc, hyc, rfl⟩ := hθc
  have hyc' : yc ∈ Icc (300 : ℝ) 380 := by simpa [coneR0, coneR1] using hyc
  exact slice_main hγ hI hP hϑc hα h5 hB4 hax hreg hU hyc' hC hJ hθ hτc

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.ufineStrip2c_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ufineStrip2c_holds

end CWFlow.Hairclip.Zone3V2.Z4
