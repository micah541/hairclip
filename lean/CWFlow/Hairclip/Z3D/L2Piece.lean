import CWFlow.Hairclip.Z3D.Arith
import CWFlow.Hairclip.Z3D.Member
import CWFlow.Hairclip.Z3D.T1Slope
import CWFlow.Hairclip.Z3D.Point
import CWFlow.Hairclip.Zone3V2.FrameChange
import CWFlow.Hairclip.Zone3V2.ConePiece
import CWFlow.Hairclip.Zone3V2.Z4L2
import CWFlow.Hairclip.LemmaU.Spec

/-!
# D5A Wave 2, U6: Single-member `L²` frame-change norm transfer

Implements `U6`:
* `piece_uniform_cov`: upgrades pointwise `MemberCovAt` on `[p, q]` to a single uniform member
  cylinder `(C, um, up, ac, bc)` covering the whole sub-interval `[p, q]`.
* `slice_smooth_le`: `ContDiffOn ℝ ∞` for `x ↦ graphFn γ K ta um up (τ, x)` on `Icc (-K.X) K.X`
  for both `ta < tb` and `ta = tb` (via `Gauge.arcExtend`).
* `piece_l2_k0`, `piece_l2_k1`: `L²` bounds on `[ln p, ln q]` for `sDer 0 (B.v τ)` and `sDer 1 (B.v τ)`.
* `piece_g3_l2`, `piece_l2_k2`, `piece_l2_k2_const`: `Zone3V2.FC.frame_change_core` + `Cone.member_n` +
  `Zone3V2.Z4.l2_mink` `L²` transfer for `sDer 2 (B.v τ)` on a single covered sub-interval `[p, q]`.
-/

open Set Real Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI)

/-! ### Uniform single-member coverage on `[p, q]` and slice smoothness -/

/-- Upgrade pointwise `MemberCovAt` on `[p, q]` (with `p ≤ q`) to a single uniform member cylinder covering `[p, q]`. -/
theorem piece_uniform_cov {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData} {σ τ p q yc d0 : ℝ}
    {F : OFamily} {dev : Dev}
    (hγ : IsCDF I γ) (hτ : τ ∈ Icc B.τ₁ σ) (hwinτ : Icc B.t1 (B.P τ).t ⊆ I)
    (httτ : B.t1 ≤ (B.P τ).t) (hpq : p ≤ q)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ F yc d0 dev (B.ϑ (τ, y))) :
    ∃ (C : Cyl) (um up : ℝ → ℝ) (ac bc : ℝ),
      IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (F.Lrel * B.lam1) F.X C ∧
      ArcAt γ C B.t1 (B.ϑ₁ yc) ac bc ∧
      OData F γ C B.t1 ac bc ∧
      GraphArc γ C B.t1 (B.P τ).t um up ∧
      B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) ∧
      HypA C.X (((B.P τ).t - B.t1) / C.L ^ 4) F.K F.K (graphFn γ C B.t1 um up) ∧
      (∀ τ' ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4),
        (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx C.X (graphFn γ C B.t1 um up) 1 τ' x - dx C.X (graphFn γ C B.t1 um up) 1 0 x| ≤ dev.d1 ∧
          |dx C.X (graphFn γ C B.t1 um up) 2 τ' x - dx C.X (graphFn γ C B.t1 um up) 2 0 x| ≤ dev.d2) ∧
        ∫ x in (-1 : ℝ)..1,
          (dx C.X (graphFn γ C B.t1 um up) 3 τ' x - dx C.X (graphFn γ C B.t1 um up) 3 0 x) ^ 2 ≤ dev.d3 ^ 2) ∧
      (∀ y ∈ Icc p q, B.ϑ (τ, y) ∈ Icc (um (B.P τ).t) (up (B.P τ).t) ∧ |C.xi (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ C.L) := by
  have _ := hτ
  obtain ⟨C, um, up, ac, bc, hmc⟩ := hcov p ⟨le_rfl, hpq⟩
  refine ⟨C, um, up, ac, bc, hmc.hC, hmc.hArc, hmc.hOD, hmc.hJ, hmc.hθ, hmc.hA, hmc.hdev, ?_⟩
  intro y hy
  obtain ⟨C', um', up', ac', bc', hmc'⟩ := hcov y hy
  have hCC' : C' = C := by
    cases C'
    cases C
    obtain ⟨hz0', he', hL', hX'⟩ := hmc'.hC
    obtain ⟨hz0, he, hL, hX⟩ := hmc.hC
    simp only [Cyl.mk.injEq]
    exact ⟨hz0'.trans hz0.symm, he'.trans he.symm, hL'.trans hL.symm, hX'.trans hX.symm⟩
  subst C'
  have hσ1 : B.t1 ∈ Icc B.t1 (B.P τ).t := ⟨le_rfl, httτ⟩
  have hστ : (B.P τ).t ∈ Icc B.t1 (B.P τ).t := ⟨httτ, le_rfl⟩
  have heq0 : um' B.t1 = um B.t1 ∧ up' B.t1 = up B.t1 :=
    arcAt_unique (graphArc_slice hmc'.hJ hσ1) (graphArc_slice hmc.hJ hσ1) hmc'.hθ hmc.hθ
  have hu_eq : um' (B.P τ).t = um (B.P τ).t ∧ up' (B.P τ).t = up (B.P τ).t :=
    Gauge.arcUnique I γ C B.t1 (B.P τ).t um' up' um up hγ hwinτ hmc'.hJ hmc.hJ
      heq0.1 heq0.2 (B.P τ).t hστ
  have hu' : B.ϑ (τ, y) ∈ Icc (um (B.P τ).t) (up (B.P τ).t) := by
    have := hmc'.hu
    rwa [hu_eq.1, hu_eq.2] at this
  exact ⟨hu', hmc'.hx1⟩

/-- Smoothness of the cylinder graph slice `x ↦ graphFn γ K ta um up (τ, x)` on `Icc (-K.X) K.X`
for `ta ≤ tb` (handling `ta = tb` via `Gauge.arcExtend`). -/
theorem slice_smooth_le {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {K : Cyl} {ta tb : ℝ}
    (hsub : Icc ta tb ⊆ I) (hle : ta ≤ tb) {um up : ℝ → ℝ} (hJ : GraphArc γ K ta tb um up)
    {τ : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / K.L ^ 4)) :
    ContDiffOn ℝ ∞ (fun y => graphFn γ K ta um up (τ, y)) (Icc (-K.X) K.X) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hτ0 : τ = 0 := by
      have h1 := hτ.1
      have h2 := hτ.2
      rw [sub_self, zero_div] at h2
      exact le_antisymm h2 h1
    subst hτ0
    have htaI : ta ∈ I := hsub ⟨le_rfl, le_rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hγ.isOpen ta htaI
    have hsub' : Icc ta (ta + δ / 2) ⊆ I := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
    have hlt' : ta < ta + δ / 2 := by linarith
    obtain ⟨s', hs', um', up', hJ', hagree⟩ :=
      Gauge.arcExtend I γ K ta ta (ta + δ / 2) um up hγ hsub' le_rfl hlt' hJ
    have hlt'' : ta < s' := hs'.1
    have hsub'' : Icc ta s' ⊆ I := (Icc_subset_Icc_right hs'.2).trans hsub'
    have hτ0' : (0 : ℝ) ∈ Icc 0 ((s' - ta) / K.L ^ 4) :=
      ⟨le_rfl, div_nonneg (sub_nonneg.2 hlt''.le) (pow_pos K.L_pos 4).le⟩
    have heq : ∀ y ∈ Icc (-K.X) K.X, graphFn γ K ta um up (0, y) = graphFn γ K ta um' up' (0, y) := by
      intro y hy
      obtain ⟨u1, hu1, hxi1, heta1, _⟩ := Gauge.graphFn_spec hJ hτ hy
      obtain ⟨u2, hu2, hxi2, heta2, huniq2⟩ := Gauge.graphFn_spec hJ' hτ0' hy
      simp only [mul_zero, add_zero] at hu1 hxi1 heta1 hu2 hxi2 heta2 huniq2
      have h12 : u1 ∈ Icc (um' ta) (up' ta) := by
        rwa [(hagree ta ⟨le_rfl, le_rfl⟩).1, (hagree ta ⟨le_rfl, le_rfl⟩).2]
      have hu_eq : u1 = u2 := huniq2 u1 h12 hxi1
      rw [heta1, heta2, hu_eq]
    have hcd' := Cone.slice_smooth hγ hsub'' hlt'' hJ' hτ0'
    exact hcd'.congr heq
  · exact Cone.slice_smooth hγ hsub hlt hJ hτ

/-! ### Ray-chart smoothness and `sDer` identities on `[p, q]` -/

theorem f_contDiffOn_of_smooth {B : BSData} {σ τ : ℝ} (hsm : LemmaU.smooth_input B σ)
    (hτ : τ ∈ Icc B.τ₁ σ) (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ) :
    ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)) := by
  have hY : yG0 ≤ B.Ymax τ ∨ B.Ymax τ < yG0 := le_or_gt _ _
  have hmaps : MapsTo (fun y : ℝ => (τ, Real.log y)) (Icc yG0 (B.Ymax τ))
      {q : ℝ × ℝ | q.1 ∈ Icc B.τ₁ σ ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))} := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by unfold yG0 at hy; linarith [hy.1]
    exact ⟨hτ, Real.log_le_log (by norm_num) hy.1, Real.log_le_log hy0 hy.2⟩
  have hlog : ContDiffOn ℝ ∞ (fun y : ℝ => (τ, Real.log y)) (Icc yG0 (B.Ymax τ)) :=
    contDiffOn_const.prodMk (Real.contDiffOn_log.mono fun y hy => ne_of_gt (by unfold yG0 at hy; linarith [hy.1]))
  have hcomp := hsm.comp hlog hmaps
  have _ := hl1; have _ := hlτ; have _ := hY
  refine hcomp.congr fun y hy => ?_
  have hy0 : (0 : ℝ) < y := by unfold yG0 at hy; linarith [hy.1]
  simp only [Function.comp_def, Real.exp_log hy0]

theorem h_contDiffOn_of_smooth {S : Shrinker} {B : BSData} {c : ℝ → ℂ} {τ : ℝ}
    (hY : yG0 < B.Ymax τ) (hrayτ : IsRayChart S c yG0 (B.Ymax τ) (fun y => B.h (τ, y)) (fun y => B.ϑ (τ, y)))
    (hf : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ))) :
    ContDiffOn ℝ ∞ (fun y => B.h (τ, y)) (Icc yG0 (B.Ymax τ)) := by
  have hU : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hY
  refine (contDiffOn_infty_iff_fderivWithin hU).2 ⟨hrayτ.h_contDiffOn.differentiableOn one_ne_zero, ?_⟩
  have hcd_clm : ContDiffOn ℝ ∞ (fun y => B.f τ y • ContinuousLinearMap.id ℝ ℝ) (Icc yG0 (B.Ymax τ)) :=
    hf.smul contDiffOn_const
  refine hcd_clm.congr fun y _ => ?_
  ext
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  rfl

private theorem intervalIntegral_congr_Ioo {a b : ℝ} {F G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, F s = G s) :
    ∫ s in a..b, F s = ∫ s in a..b, G s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

theorem sDer_U1At_eq (k : ℕ) {α₁ lam1 lam s : ℝ} (hl1 : 0 < lam1) (hl : 0 < lam) :
    sDer k (U1At α₁ lam1 lam) s = pExp ^ k * U1At α₁ lam1 lam (Real.exp s) := by
  have hfun : (fun s' : ℝ => U1At α₁ lam1 lam (Real.exp s')) =
      fun s' : ℝ => cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * s') := by
    funext s'
    have hes : 0 < Real.exp s' := Real.exp_pos s'
    have hll : 0 < lam / lam1 := div_pos hl hl1
    unfold U1At U1
    rw [show lam * Real.exp s' / lam1 = (lam / lam1) * Real.exp s' by ring,
      Real.mul_rpow hll.le hes.le, Real.rpow_def_of_pos hes, Real.log_exp]
    ring
  have hind : ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m (fun s' => cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * s')) x =
        pExp ^ m * (cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * x)) := by
    intro m
    induction m with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv m
          (fun s' => cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * s')) =
          fun y => pExp ^ m * (cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * y)) from funext ih]
      have hd : HasDerivAt
          (fun y => pExp ^ m * (cU * α₁ * (lam / lam1) ^ pExp * Real.exp (pExp * y)))
          (pExp ^ m * (cU * α₁ * (lam / lam1) ^ pExp * (Real.exp (pExp * x) * pExp))) x :=
        ((((hasDerivAt_id' x).const_mul pExp).exp.const_mul _).const_mul _).congr_deriv (by ring)
      rw [hd.deriv]; ring
  unfold sDer
  rw [hfun, hind k s, congrFun hfun s]

theorem sDer_U1At_abs_le (k : ℕ) {α₁ lam1 lam b s : ℝ} (hα : |α₁| ≤ alpha1) (hl1 : 0 < lam1) (hl : 0 < lam)
    (hb : lam * Real.exp s / lam1 ≤ b) :
    |sDer k (U1At α₁ lam1 lam) s| ≤ pExp ^ k * Uprof alpha1 b := by
  rw [sDer_U1At_eq k hl1 hl, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num [pExp]) _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num [pExp]) _)
  have hes : 0 < lam * Real.exp s / lam1 := by positivity
  have hcU : 0 ≤ cU := by norm_num [cU]
  unfold U1At U1 Uprof
  rw [abs_mul, abs_mul, abs_of_nonneg hcU, abs_of_nonneg (Real.rpow_nonneg hes.le _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hα hcU)
    (Real.rpow_le_rpow hes.le hb (by norm_num [pExp])) (Real.rpow_nonneg hes.le _)
    (mul_nonneg hcU (by norm_num [alpha1]))

theorem sDer_f_identities {B : BSData} {τ p q s : ℝ} (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hf : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)))
    (hG : ContDiffOn ℝ 3 (fun y => B.h (τ, y)) (Icc p q))
    (hs : s ∈ Ioo (Real.log p) (Real.log q)) :
    sDer 0 (B.f τ) s = B.f τ (Real.exp s) ∧
    sDer 1 (B.f τ) s = B.fD τ (Real.exp s) ∧
    sDer 2 (B.f τ) s = B.fD τ (Real.exp s) +
      Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hyI : Real.exp s ∈ Ioo p q :=
    ⟨by rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.2 hs.1,
     by rw [← Real.exp_log hq0]; exact Real.exp_lt_exp.2 hs.2⟩
  have hsub : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  have hy_nhds_pq : Icc p q ∈ 𝓝 (Real.exp s) := Icc_mem_nhds hyI.1 hyI.2
  have hy_nhds_big : Icc yG0 (B.Ymax τ) ∈ 𝓝 (Real.exp s) := Icc_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq)
  have hf_at : ContDiffAt ℝ ∞ (B.f τ) (Real.exp s) := hf.contDiffAt hy_nhds_big
  have hfd_at : DifferentiableAt ℝ (B.f τ) (Real.exp s) := hf_at.differentiableAt (by simp)
  have hG_at : ContDiffAt ℝ 3 (fun y => B.h (τ, y)) (Real.exp s) := hG.contDiffAt hy_nhds_pq
  have hfev : B.f τ =ᶠ[𝓝 (Real.exp s)] deriv (fun y => B.h (τ, y)) := by
    filter_upwards [Ioo_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq)] with y hy
    show derivWithin (fun z => B.h (τ, z)) (Icc yG0 (B.Ymax τ)) y = deriv (fun z => B.h (τ, z)) y
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hs0 : sDer 0 (B.f τ) s = B.f τ (Real.exp s) := sDer_zero _ _
  have hs1_fun : ∀ x ∈ Ioo (Real.log p) (Real.log q),
      sDer 1 (B.f τ) x = Real.exp x * deriv (B.f τ) (Real.exp x) := by
    intro x hx
    have hxI : Real.exp x ∈ Ioo p q :=
      ⟨by rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.2 hx.1,
       by rw [← Real.exp_log hq0]; exact Real.exp_lt_exp.2 hx.2⟩
    have hx_diff : DifferentiableAt ℝ (B.f τ) (Real.exp x) :=
      (hf.contDiffAt (Icc_mem_nhds (hp.trans_lt hxI.1) (hxI.2.trans_le hq))).differentiableAt (by simp)
    exact sDer_one hx_diff
  have hs1 : sDer 1 (B.f τ) s = B.fD τ (Real.exp s) := by
    rw [hs1_fun s hs]
    show Real.exp s * deriv (B.f τ) (Real.exp s) = Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s)
    rw [derivWithin_of_mem_nhds hy_nhds_big]
  have hf_deriv_cd : ContDiffOn ℝ ∞ (deriv (B.f τ)) (Ioo yG0 (B.Ymax τ)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (hf.mono Ioo_subset_Icc_self)).2
  have hf_diff2 : DifferentiableAt ℝ (deriv (B.f τ)) (Real.exp s) :=
    (hf_deriv_cd.contDiffAt (Ioo_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq))).differentiableAt (by simp)
  have hs1_ev : (fun x => sDer 1 (B.f τ) x) =ᶠ[𝓝 s] fun x => Real.exp x * deriv (B.f τ) (Real.exp x) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact hs1_fun x hx
  have hd_prod : HasDerivAt (fun x => Real.exp x * deriv (B.f τ) (Real.exp x))
      (Real.exp s * deriv (B.f τ) (Real.exp s) +
        Real.exp s * (deriv (deriv (B.f τ)) (Real.exp s) * Real.exp s)) s :=
    (Real.hasDerivAt_exp s).mul (hf_diff2.hasDerivAt.comp s (Real.hasDerivAt_exp s))
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hs2 : sDer 2 (B.f τ) s = B.fD τ (Real.exp s) +
      Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
    have e2 : sDer 2 (B.f τ) s = deriv (fun x => sDer 1 (B.f τ) x) s := by
      unfold sDer; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e2, hs1_ev.deriv_eq, hd_prod.deriv]
    have h_ev2 : deriv (B.f τ) =ᶠ[𝓝 (Real.exp s)] deriv (deriv (fun y => B.h (τ, y))) :=
      hfev.deriv
    have hdd_eq : deriv (deriv (B.f τ)) (Real.exp s) =
        iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
      rw [h_ev2.deriv_eq, iteratedDerivWithin_eq_iteratedDeriv hU_pq hG_at (Ioo_subset_Icc_self hyI),
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hfd_eq : Real.exp s * deriv (B.f τ) (Real.exp s) = B.fD τ (Real.exp s) := by
      rw [← hs1, hs1_fun s hs]
    rw [hdd_eq, ← hfd_eq]
    ring
  exact ⟨hs0, hs1, hs2⟩

theorem sDer_v_eq_sub (k : ℕ) {B : BSData} {τ p q s : ℝ} (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hf : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ))) (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ)
    (hs : s ∈ Ioo (Real.log p) (Real.log q)) :
    sDer k (B.v τ) s = sDer k (B.f τ) s - sDer k (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) s := by
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hyG0_pos : (0 : ℝ) < yG0 := by unfold yG0; norm_num
  have hY_pos : (0 : ℝ) < B.Ymax τ := hyG0_pos.trans_le (hp.trans (hpq.le.trans hq))
  have hsub : Ioo (Real.log p) (Real.log q) ⊆ Ioo (Real.log yG0) (Real.log (B.Ymax τ)) := by
    intro x hx
    exact ⟨lt_of_le_of_lt (Real.log_le_log hyG0_pos hp) hx.1,
      lt_of_lt_of_le hx.2 (Real.log_le_log hq0 hq)⟩
  have hf_exp : ContDiffAt ℝ ∞ (fun x => B.f τ (Real.exp x)) s := by
    have hmem : Icc yG0 (B.Ymax τ) ∈ 𝓝 (Real.exp s) := by
      have hs' := hsub hs
      exact Icc_mem_nhds
        (by simpa [Real.exp_log hyG0_pos] using Real.exp_lt_exp.2 hs'.1)
        (by simpa [Real.exp_log hY_pos] using Real.exp_lt_exp.2 hs'.2)
    have hexp_at : ContDiffAt ℝ ∞ Real.exp s := Real.contDiff_exp.contDiffAt
    exact (hf.contDiffAt hmem).comp s hexp_at
  have hu_exp : ContDiffAt ℝ ∞ (fun x => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp x)) s := by
    have hpos : ∀ x, 0 < B.lam τ * Real.exp x / B.lam1 := fun x => div_pos (mul_pos hlτ (Real.exp_pos x)) hl1
    have hexp_at : ContDiffAt ℝ ∞ Real.exp s := Real.contDiff_exp.contDiffAt
    unfold U1At U1
    refine ContDiffAt.mul contDiffAt_const ?_
    exact (((contDiffAt_const.mul hexp_at).div contDiffAt_const hl1.ne').rpow contDiffAt_const
      (hpos s).ne')
  have heq : (fun x => B.v τ (Real.exp x)) =
      (fun x => B.f τ (Real.exp x)) - (fun x => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp x)) := by
    funext x; rfl
  unfold sDer
  rw [heq]
  exact iteratedDeriv_sub (hf_exp.of_le (WithTop.coe_le_coe.2 le_top))
    (hu_exp.of_le (WithTop.coe_le_coe.2 le_top))

/-! ### `k = 0` and `k = 1` `L²` piece bounds -/

/-- `k = 0` piece bound: `∫_{ln p}^{ln q} (v(e^s))² ds ≤ B₀² ln(q/p)`. -/
theorem piece_l2_k0 {B : BSData} {σ τ p q B0 : ℝ}
    (hsm : LemmaU.smooth_input B σ) (hτ : τ ∈ Icc B.τ₁ σ) (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ)
    (hpq : p ≤ q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ) (hB0 : 0 ≤ B0)
    (hv : ∀ y ∈ Icc p q, |B.v τ y| ≤ B0) :
    ∫ s in Real.log p..Real.log q, sDer 0 (B.v τ) s ^ 2 ≤ B0 ^ 2 * Real.log (q / p) := by
  have _ := hB0
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq
  have hf := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hvc : ContinuousOn (fun s => sDer 0 (B.v τ) s ^ 2) (Icc (Real.log p) (Real.log q)) := by
    refine ContinuousOn.pow ?_ 2
    have e : sDer 0 (B.v τ) =
        fun s => B.f τ (Real.exp s) - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s) := by
      funext s; simp only [sDer_zero]; rfl
    rw [e]
    have hmaps : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc yG0 (B.Ymax τ)) := fun s hs =>
      ⟨hp.trans (by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1),
       le_trans (by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2) hq⟩
    have hu : ContinuousOn (fun s => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s))
        (Icc (Real.log p) (Real.log q)) := by
      unfold U1At U1
      exact continuousOn_const.mul
        (((Real.continuous_exp.continuousOn.const_mul _).div_const _).rpow continuousOn_const fun s _ =>
          Or.inl (div_pos (mul_pos hlτ (Real.exp_pos s)) hl1).ne')
    exact (hf.continuousOn.comp Real.continuous_exp.continuousOn hmaps).sub hu
  have hpt : ∀ s ∈ Icc (Real.log p) (Real.log q), sDer 0 (B.v τ) s ^ 2 ≤ B0 ^ 2 := by
    intro s hs
    have hy : Real.exp s ∈ Icc p q :=
      ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
       by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
    rw [sDer_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv (Real.exp s) hy) 2
  refine (intervalIntegral.integral_mono_on hlog (hvc.intervalIntegrable_of_Icc hlog)
    intervalIntegrable_const hpt).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, ← Real.log_div hq0.ne' hp0.ne', mul_comm]

/-- `k = 1` piece bound: `∫_{ln p}^{ln q} (sDer 1 v)² ds ≤ (D₁ + p U(α₁, b))² ln(q/p)`. -/
theorem piece_l2_k1 {B : BSData} {σ τ p q b D1 : ℝ}
    (hsm : LemmaU.smooth_input B σ) (hτ : τ ∈ Icc B.τ₁ σ) (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ)
    (hα1 : |B.alpha B.τ₁| ≤ alpha1) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hb : B.lam τ * q / B.lam1 ≤ b) (hD1 : 0 ≤ D1) (hfD : ∀ y ∈ Icc p q, |B.fD τ y| ≤ D1) :
    ∫ s in Real.log p..Real.log q, sDer 1 (B.v τ) s ^ 2 ≤
      (D1 + pExp * Uprof alpha1 b) ^ 2 * Real.log (q / p) := by
  have _ := hD1
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hf := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hU_big : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hYτ
  let F1 : ℝ → ℝ := fun s => Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) -
      pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)
  have hmaps_big : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc yG0 (B.Ymax τ)) := fun s hs =>
    ⟨hp.trans (by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1),
     le_trans (by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2) hq⟩
  have hF1c : ContinuousOn F1 (Icc (Real.log p) (Real.log q)) := by
    refine ContinuousOn.sub ?_ ?_
    · refine Real.continuous_exp.continuousOn.mul ?_
      exact (hf.continuousOn_derivWithin hU_big (WithTop.coe_le_coe.2 le_top)).comp
        Real.continuous_exp.continuousOn hmaps_big
    · refine continuousOn_const.mul ?_
      unfold U1At U1
      exact continuousOn_const.mul
        (((Real.continuous_exp.continuousOn.const_mul _).div_const _).rpow continuousOn_const fun s _ =>
          Or.inl (div_pos (mul_pos hlτ (Real.exp_pos s)) hl1).ne')
  have heq : ∀ s ∈ Ioo (Real.log p) (Real.log q), sDer 1 (B.v τ) s ^ 2 = F1 s ^ 2 := by
    intro s hs
    rw [sDer_v_eq_sub 1 hpq hp hq hf hl1 hlτ hs]
    have hs_big : Real.exp s ∈ Ioo yG0 (B.Ymax τ) := by
      have hyI : Real.exp s ∈ Ioo p q :=
        ⟨by rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.2 hs.1,
         by rw [← Real.exp_log hq0]; exact Real.exp_lt_exp.2 hs.2⟩
      exact ⟨hp.trans_lt hyI.1, hyI.2.trans_le hq⟩
    have hf_at : ContDiffAt ℝ ∞ (B.f τ) (Real.exp s) :=
      hf.contDiffAt (Icc_mem_nhds hs_big.1 hs_big.2)
    have hs1 : sDer 1 (B.f τ) s = Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) := by
      rw [sDer_one (hf_at.differentiableAt (by simp)), derivWithin_of_mem_nhds (Icc_mem_nhds hs_big.1 hs_big.2)]
    rw [hs1, sDer_U1At_eq 1 hl1 hlτ, pow_one]
  rw [intervalIntegral_congr_Ioo hlog heq]
  have hpt : ∀ s ∈ Icc (Real.log p) (Real.log q), F1 s ^ 2 ≤ (D1 + pExp * Uprof alpha1 b) ^ 2 := by
    intro s hs
    have hy : Real.exp s ∈ Icc p q :=
      ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
       by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
    have hb' : B.lam τ * Real.exp s / B.lam1 ≤ b :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans hb
    have hU := sDer_U1At_abs_le 1 hα1 hl1 hlτ hb'
    rw [sDer_U1At_eq 1 hl1 hlτ, pow_one] at hU
    have hfD' : |Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s)| ≤ D1 := by
      have e : Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) = B.fD τ (Real.exp s) := rfl
      rw [e]; exact hfD _ hy
    have hF1_abs : |F1 s| ≤ D1 + pExp * Uprof alpha1 b :=
      (abs_sub _ _).trans (add_le_add hfD' hU)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hF1_abs 2
  refine (intervalIntegral.integral_mono_on hlog ((hF1c.pow 2).intervalIntegrable_of_Icc hlog)
    intervalIntegrable_const hpt).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, ← Real.log_div hq0.ne' hp0.ne', mul_comm]

/-! ### Reflection helpers for `s_dir = ±1` and frame-change `L²` third-derivative bound -/

private lemma c_eff_contDiffAt {g : ℝ → ℝ} {X s_dir : ℝ} (hs : s_dir = 1 ∨ s_dir = -1)
    (hg : ContDiffOn ℝ ∞ g (Icc (-X) X)) {y : ℝ} (hy : y ∈ Ioo (-X) X) :
    ContDiffAt ℝ 3 (fun x => s_dir * g (s_dir * x)) y := by
  have hmem : Icc (-X) X ∈ 𝓝 (s_dir * y) := by
    rcases hs with rfl | rfl
    · simpa using Icc_mem_nhds hy.1 hy.2
    · exact Icc_mem_nhds (by linarith [hy.2]) (by linarith [hy.1])
  have hgAt : ContDiffAt ℝ 3 g (s_dir * y) := (hg.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  exact contDiffAt_const.mul (hgAt.comp y (contDiffAt_const.mul contDiffAt_id))

private lemma piece_gm_bounds {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData} {C : Cyl}
    {um up : ℝ → ℝ} {ac bc : ℝ} {τ yc : ℝ} {F : OFamily} {dev : Dev}
    (hγ : IsCDF I γ) (hwinτ : Icc B.t1 (B.P τ).t ⊆ I) (httτ : B.t1 ≤ (B.P τ).t)
    (hX1 : 1 ≤ C.X) (hX2 : 2 ≤ C.X)
    (hArc : ArcAt γ C B.t1 (B.ϑ₁ yc) ac bc) (hOD : OData F γ C B.t1 ac bc)
    (hJ : GraphArc γ C B.t1 (B.P τ).t um up) (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1))
    (hdev : ∀ τ' ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4),
      (∀ x ∈ Icc (-1 : ℝ) 1,
        |dx C.X (graphFn γ C B.t1 um up) 1 τ' x - dx C.X (graphFn γ C B.t1 um up) 1 0 x| ≤ dev.d1 ∧
        |dx C.X (graphFn γ C B.t1 um up) 2 τ' x - dx C.X (graphFn γ C B.t1 um up) 2 0 x| ≤ dev.d2) ∧
      ∫ x in (-1 : ℝ)..1,
        (dx C.X (graphFn γ C B.t1 um up) 3 τ' x - dx C.X (graphFn γ C B.t1 um up) 3 0 x) ^ 2 ≤ dev.d3 ^ 2)
    (hFn3 : 0 ≤ F.n3) (hd3 : 0 ≤ dev.d3) :
    let gm : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, x)
    ContDiffOn ℝ ∞ gm (Icc (-C.X) C.X) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, |deriv gm x| ≤ F.s0 + dev.d1) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 gm x| ≤ F.m2 + dev.d2) ∧
    ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ (F.n3 + dev.d3) ^ 2 := by
  have hCLp : 0 < C.L := C.L_pos
  set τM : ℝ := ((B.P τ).t - B.t1) / C.L ^ 4
  have hτM : τM ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
  have hτ0 : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨le_rfl, div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le⟩
  set gm : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (τM, x)
  set gm0 : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (0, x)
  have hgmS : ContDiffOn ℝ ∞ gm (Icc (-C.X) C.X) := slice_smooth_le hγ hwinτ httτ hJ hτM
  have hgm0S : ContDiffOn ℝ ∞ gm0 (Icc (-C.X) C.X) := slice_smooth_le hγ hwinτ httτ hJ hτ0
  have hU_C : UniqueDiffOn ℝ (Icc (-C.X) C.X) := uniqueDiffOn_Icc (by linarith [C.X_pos])
  have hgmD_Ioo : ∀ k : ℕ, ∀ x ∈ Ioo (-C.X) C.X,
      dx C.X (graphFn γ C B.t1 um up) k τM x = iteratedDeriv k gm x := fun k x hx =>
    iteratedDerivWithin_eq_iteratedDeriv hU_C
      ((hgmS.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (WithTop.coe_le_coe.2 le_top)) (Ioo_subset_Icc_self hx)
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJ ⟨le_rfl, httτ⟩) hArc.1 hθ hArc.2
  have hdev_τM := hdev τM hτM
  refine ⟨hgmS, ?_, ?_, ?_⟩
  · intro x hx
    have hxO : x ∈ Ioo (-C.X) C.X := ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩
    have hxX : x ∈ Icc (-C.X) C.X := Ioo_subset_Icc_self hxO
    rw [← iteratedDeriv_one, ← hgmD_Ioo 1 x hxO]
    have h0 : |dx C.X (graphFn γ C B.t1 um up) 1 0 x| ≤ F.s0 := by
      rw [dx_zero hma hpb 1 x]; exact hOD.slope x hxX
    calc |dx C.X (graphFn γ C B.t1 um up) 1 τM x|
        = |dx C.X (graphFn γ C B.t1 um up) 1 0 x +
            (dx C.X (graphFn γ C B.t1 um up) 1 τM x - dx C.X (graphFn γ C B.t1 um up) 1 0 x)| :=
          congrArg abs (by ring)
      _ ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 x| +
            |dx C.X (graphFn γ C B.t1 um up) 1 τM x - dx C.X (graphFn γ C B.t1 um up) 1 0 x| := abs_add_le _ _
      _ ≤ F.s0 + dev.d1 := add_le_add h0 (hdev_τM.1 x hx).1
  · intro x hx
    have hxO : x ∈ Ioo (-C.X) C.X := ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩
    have hxX : x ∈ Icc (-C.X) C.X := Ioo_subset_Icc_self hxO
    rw [← hgmD_Ioo 2 x hxO]
    have h0 : |dx C.X (graphFn γ C B.t1 um up) 2 0 x| ≤ F.m2 := by
      rw [dx_zero hma hpb 2 x]; exact hOD.curv x hxX
    calc |dx C.X (graphFn γ C B.t1 um up) 2 τM x|
        = |dx C.X (graphFn γ C B.t1 um up) 2 0 x +
            (dx C.X (graphFn γ C B.t1 um up) 2 τM x - dx C.X (graphFn γ C B.t1 um up) 2 0 x)| :=
          congrArg abs (by ring)
      _ ≤ |dx C.X (graphFn γ C B.t1 um up) 2 0 x| +
            |dx C.X (graphFn γ C B.t1 um up) 2 τM x - dx C.X (graphFn γ C B.t1 um up) 2 0 x| := abs_add_le _ _
      _ ≤ F.m2 + dev.d2 := add_le_add h0 (hdev_τM.1 x hx).2
  · have h0c : ContinuousOn (fun y => dx C.X (graphFn γ C B.t1 um up) 3 0 y) (Icc (-C.X) C.X) :=
      hgm0S.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hU_C
    have hτc : ContinuousOn (fun y => dx C.X (graphFn γ C B.t1 um up) 3 τM y) (Icc (-C.X) C.X) :=
      hgmS.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hU_C
    have hl2_0 : ∫ y in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 0 y ^ 2 ≤ F.n3 ^ 2 := by
      have e : (∫ y in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 0 y ^ 2) =
          ∫ y in (-C.X)..C.X, dx C.X (h0Fn γ C B.t1 ac bc) 3 0 y ^ 2 := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [dx_zero hma hpb 3 y]; rfl
      rw [e]; exact hOD.l2
    have hmn := member_n hX1 h0c hτc hl2_0 hFn3 hdev_τM.2 hd3
    have heq : ∀ y ∈ Ioo (-1 : ℝ) 1, iteratedDeriv 3 gm y ^ 2 = dx C.X (graphFn γ C B.t1 um up) 3 τM y ^ 2 := by
      intro y hy
      rw [hgmD_Ioo 3 y ⟨by linarith [hy.1, hX2], by linarith [hy.2, hX2]⟩]
    exact (intervalIntegral_congr_Ioo (by norm_num) heq).trans_le hmn

private lemma piece_geff_bounds {gm : ℝ → ℝ} {X s_dir s_lim m_lim n_lim : ℝ}
    (hX2 : 2 ≤ X) (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (hgmS : ContDiffOn ℝ ∞ gm (Icc (-X) X))
    (hgm_slope : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv gm x| ≤ s_lim)
    (hgm_curv : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 gm x| ≤ m_lim)
    (hgm_l2 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ n_lim ^ 2) :
    let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
    (∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 3 g_eff x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, |deriv g_eff x| ≤ s_lim) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 g_eff x| ≤ m_lim) ∧
    ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 g_eff x ^ 2 ≤ n_lim ^ 2 := by
  refine ⟨fun x hx => c_eff_contDiffAt hs_dir hgmS ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩, ?_⟩
  rcases hs_dir with rfl | rfl
  · have e : (fun x : ℝ => (1 : ℝ) * gm ((1 : ℝ) * x)) = gm := by funext x; ring
    rw [e]
    exact ⟨hgm_slope, hgm_curv, hgm_l2⟩
  · have e : (fun x : ℝ => (-1 : ℝ) * gm ((-1 : ℝ) * x)) = fun x => -gm (-x) := by funext x; ring
    rw [e]
    have hgmO : ContDiffOn ℝ ∞ gm (Ioo (-X) X) := hgmS.mono Ioo_subset_Icc_self
    have hgm1O : ContDiffOn ℝ ∞ (deriv gm) (Ioo (-X) X) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgmO).2
    have hgm2O : ContDiffOn ℝ ∞ (deriv (deriv gm)) (Ioo (-X) X) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgm1O).2
    have hd0 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ gm (-y) := fun y hy =>
      (hgmO.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have hd1 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ (deriv gm) (-y) := fun y hy =>
      (hgm1O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have hd2 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ (deriv (deriv gm)) (-y) := fun y hy =>
      (hgm2O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have he1 : ∀ y ∈ Ioo (-X) X, deriv (fun z => -gm (-z)) y = deriv gm (-y) := fun y hy =>
      ((((hd0 y hy).hasDerivAt.comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring)).deriv
    have he2 : ∀ x ∈ Ioo (-X) X, iteratedDeriv 2 (fun z => -gm (-z)) x = -iteratedDeriv 2 gm (-x) := by
      intro x hx
      have hev : deriv (fun z => -gm (-z)) =ᶠ[𝓝 x] fun y => deriv gm (-y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact he1 y hy
      have hd : HasDerivAt (fun y => deriv gm (-y)) (-deriv (deriv gm) (-x)) x :=
        ((hd1 x hx).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv, iteratedDeriv_succ, iteratedDeriv_one]
    have he3 : ∀ x ∈ Ioo (-X) X, iteratedDeriv 3 (fun z => -gm (-z)) x = iteratedDeriv 3 gm (-x) := by
      intro x hx
      have hev : iteratedDeriv 2 (fun z => -gm (-z)) =ᶠ[𝓝 x] fun y => -deriv (deriv gm) (-y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [he2 y hy, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : HasDerivAt (fun y => -deriv (deriv gm) (-y)) (deriv (deriv (deriv gm)) (-x)) x :=
        (((hd2 x hx).hasDerivAt.comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [he1 x ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩]
      exact hgm_slope (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro x hx
      rw [he2 x ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩, abs_neg]
      exact hgm_curv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · have h3eq : ∀ x ∈ Ioo (-1 : ℝ) 1,
          iteratedDeriv 3 (fun z => -gm (-z)) x ^ 2 = iteratedDeriv 3 gm (-x) ^ 2 := fun x hx => by
        rw [he3 x ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩]
      rw [intervalIntegral_congr_Ioo (by norm_num) h3eq,
        intervalIntegral.integral_comp_neg (f := fun t => iteratedDeriv 3 gm t ^ 2)]
      norm_num
      exact hgm_l2

private lemma piece_ray_frame_eq {S : Shrinker} {γ : ℝ × ℝ → ℂ} {B : BSData} {C : Cyl} {gm : ℝ → ℝ}
    {τ p q s_dir Fb : ℝ} {e_eff w : ℂ}
    (hCLp : 0 < C.L) (hlτ : 0 < B.lam τ) (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (he_eff : e_eff = (s_dir : ℂ) * C.e) (hw : w = S.rayDir * conj e_eff)
    (_hpq : p < q) (hG_cd : ContDiffOn ℝ 3 (fun y => B.h (τ, y)) (Icc p q))
    (hG_deriv : ∀ y ∈ Icc p q, derivWithin (fun y => B.h (τ, y)) (Icc p q) y = B.f τ y)
    (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hcosβ : Real.cos (π / 6) ≤ w.re) (hsinβ : |w.im| ≤ Real.sin (π / 6))
    (hgam : ∀ y ∈ Icc p q, γ ((B.P τ).t, B.ϑ (τ, y)) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ))
    (heta : ∀ y ∈ Icc p q, C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) = C.L * gm (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L))
    (hxi1 : ∀ y ∈ Icc p q, |C.xi (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ C.L) :
    let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
    let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
    let G : ℝ → ℝ := fun y => B.h (τ, y)
    let A0 : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.re |> (· / C.L)
    let B0_c : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.im |> (· / C.L)
    let lam_fc : ℝ := B.lam τ / C.L
    MapsTo X_eff (Icc p q) (Icc (-1) 1) ∧
    (∀ y ∈ Icc p q, X_eff y = A0 + lam_fc * (w.re * y - w.im * G y)) ∧
    (∀ y ∈ Icc p q, g_eff (X_eff y) = B0_c + lam_fc * (w.im * y + w.re * G y)) ∧
    ContinuousOn X_eff (Icc p q) ∧
    StrictMonoOn X_eff (Icc p q) := by
  let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
  let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
  let G : ℝ → ℝ := fun y => B.h (τ, y)
  let A0 : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.re |> (· / C.L)
  let B0_c : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.im |> (· / C.L)
  let lam_fc : ℝ := B.lam τ / C.L
  have hlam_fc : 0 < lam_fc := div_pos hlτ hCLp
  have habs_s : |s_dir| = 1 := by rcases hs_dir with rfl | rfl <;> simp
  have hs2 : s_dir * s_dir = 1 := by rcases hs_dir with rfl | rfl <;> norm_num
  have hX_map : MapsTo X_eff (Icc p q) (Icc (-1) 1) := by
    intro y hy
    have hx : |X_eff y| ≤ 1 := by
      simp only [X_eff, abs_mul, habs_s, one_mul, abs_div, abs_of_pos hCLp, div_le_one hCLp]
      exact hxi1 y hy
    exact abs_le.1 hx
  have hX_id : ∀ y ∈ Icc p q, X_eff y = A0 + lam_fc * (w.re * y - w.im * G y) := by
    intro y hy
    set z := γ ((B.P τ).t, B.ϑ (τ, y))
    have hrot : (z - C.z0) * conj e_eff =
        (((B.P τ).xi : ℂ) - C.z0) * conj e_eff +
          (B.lam τ : ℂ) * (w * ((y : ℂ) + (G y : ℂ) * Complex.I)) := by
      rw [show z = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) from hgam y hy]
      unfold Shrinker.rayPt
      simp only [hw, G]
      ring
    have hre_lhs : ((z - C.z0) * conj e_eff).re = C.L * X_eff y := by
      have e : (z - C.z0) * conj e_eff = (s_dir : ℂ) * ((z - C.z0) * conj C.e) := by
        simp only [he_eff, map_mul, Complex.conj_ofReal]; ring
      rw [e, Complex.re_ofReal_mul]
      show s_dir * C.xi z = C.L * (s_dir * (C.xi z / C.L))
      field_simp [hCLp.ne']
    have hre : C.L * X_eff y = ((((B.P τ).xi : ℂ) - C.z0) * conj e_eff).re +
        B.lam τ * (w.re * y - w.im * G y) := by
      rw [← hre_lhs, hrot, Complex.add_re]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    simp only [A0, lam_fc]
    field_simp [hCLp.ne'] at hre ⊢
    linarith [hre]
  have hgX_id : ∀ y ∈ Icc p q, g_eff (X_eff y) = B0_c + lam_fc * (w.im * y + w.re * G y) := by
    intro y hy
    set z := γ ((B.P τ).t, B.ϑ (τ, y))
    have hg_lhs : g_eff (X_eff y) = s_dir * gm (C.xi z / C.L) := by
      simp only [g_eff, X_eff, z]
      rw [show s_dir * (s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)) =
          (s_dir * s_dir) * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L) by ring, hs2, one_mul]
    have him_lhs : ((z - C.z0) * conj e_eff).im = C.L * g_eff (X_eff y) := by
      have e : (z - C.z0) * conj e_eff = (s_dir : ℂ) * ((z - C.z0) * conj C.e) := by
        simp only [he_eff, map_mul, Complex.conj_ofReal]; ring
      rw [e, Complex.im_ofReal_mul]
      show s_dir * C.eta z = C.L * g_eff (X_eff y)
      rw [heta y hy, hg_lhs]; ring
    have hrot : (z - C.z0) * conj e_eff =
        (((B.P τ).xi : ℂ) - C.z0) * conj e_eff +
          (B.lam τ : ℂ) * (w * ((y : ℂ) + (G y : ℂ) * Complex.I)) := by
      rw [show z = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) from hgam y hy]
      unfold Shrinker.rayPt; simp only [hw, G]; ring
    have him : C.L * g_eff (X_eff y) = ((((B.P τ).xi : ℂ) - C.z0) * conj e_eff).im +
        B.lam τ * (w.im * y + w.re * G y) := by
      rw [← him_lhs, hrot, Complex.add_im]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    simp only [B0_c, lam_fc]
    field_simp [hCLp.ne'] at him ⊢
    linarith [him]
  have hXc : ContinuousOn X_eff (Icc p q) :=
    (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hG_cd.continuousOn)))).congr
      (fun y hy => hX_id y hy)
  have hXmono : StrictMonoOn X_eff (Icc p q) := by
    intro y1 hy1 y2 hy2 h12
    rw [hX_id y1 hy1, hX_id y2 hy2]
    have hGd : DifferentiableOn ℝ G (Icc p q) := hG_cd.differentiableOn (by norm_num)
    have hG_lip : |G y2 - G y1| ≤ Fb * (y2 - y1) := by
      have hm := (convex_Icc p q).norm_image_sub_le_of_norm_derivWithin_le hGd
        (fun z hz => by rw [Real.norm_eq_abs, hG_deriv z hz]; exact hf z hz) hy1 hy2
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 h12)] at hm
    have hsin' : |w.im| ≤ 1 / 2 := by rwa [Real.sin_pi_div_six] at hsinβ
    have hw_diff : |w.im * (G y2 - G y1)| ≤ (1 / 2) * (Fb * (y2 - y1)) := by
      rw [abs_mul]; exact mul_le_mul hsin' hG_lip (abs_nonneg _) (by norm_num)
    have hw_re_gt : (1 / 2) * Fb < w.re := by
      have hcos' : √3 / 2 ≤ w.re := by rwa [Real.cos_pi_div_six] at hcosβ
      have hsq3 : (0.8 : ℝ) < √3 / 2 := by
        have : (1.6 : ℝ) ^ 2 < 3 := by norm_num
        nlinarith [Real.lt_sqrt_of_sq_lt this]
      linarith [hFb25]
    have he : A0 + lam_fc * (w.re * y2 - w.im * G y2) - (A0 + lam_fc * (w.re * y1 - w.im * G y1)) =
        lam_fc * (w.re * (y2 - y1) - w.im * (G y2 - G y1)) := by ring
    have hpos_in : 0 < w.re * (y2 - y1) - w.im * (G y2 - G y1) := by
      have h1 := (abs_le.1 hw_diff).2
      have h2 : (1 / 2) * Fb * (y2 - y1) < w.re * (y2 - y1) :=
        mul_lt_mul_of_pos_right hw_re_gt (sub_pos.2 h12)
      linarith
    have hlt := mul_pos hlam_fc hpos_in
    linarith [he]
  exact ⟨hX_map, hX_id, hgX_id, hXc, hXmono⟩

private lemma piece_exp_l2_rescale (G : ℝ → ℝ) {lam1 lamτ FLrel lam_fc p q a b Fb s_lim m_lim n_lim : ℝ}
    (hl1 : 0 < lam1) (hlτ : 0 < lamτ) (hFLrel : 0 < FLrel)
    (hlam_fc : 0 < lam_fc) (hlam_fc_eq : lam_fc = lamτ / (FLrel * lam1))
    (hpq : p < q) (hp0 : 0 < p) (hrlo : a ≤ lamτ * p / lam1) (hrhi : lamτ * q / lam1 ≤ b)
    (hFb0 : 0 ≤ Fb) (hsm0 : 0 ≤ s_lim) (hm0 : 0 ≤ m_lim) (hn0 : 0 ≤ n_lim)
    (hG_cd : ContDiffOn ℝ 3 G (Icc p q))
    (hL2_G : √(∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) ≤
      sq1 Fb ^ 2 * (√(√(sq1 s_lim)) * (lam_fc * √lam_fc) * n_lim +
        3 * (Fb + s_lim) * (lam_fc * m_lim) ^ 2 * √(q - p))) :
    √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) ^ 2) ≤
      p32 (b / FLrel) * sq1 Fb ^ 2 *
        (√(√(sq1 s_lim)) * n_lim + 3 * (Fb + s_lim) * m_lim ^ 2 * √((b - a) / FLrel)) := by
  have _ := hm0
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hG3c : ContinuousOn (iteratedDerivWithin 3 G (Icc p q)) (Icc p q) :=
    hG_cd.continuousOn_iteratedDerivWithin le_rfl hU_pq
  have hmaps_exp : MapsTo Real.exp (uIcc (Real.log p) (Real.log q)) (Icc p q) := by
    intro s hs
    rw [uIcc_of_le hlog] at hs
    exact ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
           by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
  have hcv := intervalIntegral.integral_comp_mul_deriv'' (f := Real.exp) (f' := Real.exp)
    (g := fun y => y ^ 3 * iteratedDerivWithin 3 G (Icc p q) y ^ 2)
    Real.continuous_exp.continuousOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.continuous_exp.continuousOn ((continuousOn_id.pow 3).mul (hG3c.pow 2) |>.mono
      (mapsTo_iff_image_subset.1 hmaps_exp))
  rw [Real.exp_log hp0, Real.exp_log hq0] at hcv
  have hlog_eq : (∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) ^ 2) =
      ∫ y in p..q, y ^ 3 * iteratedDerivWithin 3 G (Icc p q) y ^ 2 := by
    rw [← hcv]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Function.comp_def]; ring
  have hpow_le : ∫ y in p..q, y ^ 3 * iteratedDerivWithin 3 G (Icc p q) y ^ 2 ≤
      q ^ 3 * ∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpq.le
      (((continuousOn_id.pow 3).mul (hG3c.pow 2)).intervalIntegrable_of_Icc hpq.le)
      ((continuousOn_const.mul (hG3c.pow 2)).intervalIntegrable_of_Icc hpq.le) fun y hy => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp0.le.trans hy.1) hy.2 3) (sq_nonneg _)
  have hsqrt_le : √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) ^ 2) ≤
      (q * √q) * √(∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) := by
    rw [hlog_eq]
    have hq3 : √(q ^ 3) = q * √q := by
      rw [show q ^ 3 = q ^ 2 * q by ring, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0.le]
    calc √(∫ y in p..q, y ^ 3 * iteratedDerivWithin 3 G (Icc p q) y ^ 2)
        ≤ √(q ^ 3 * ∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) := Real.sqrt_le_sqrt hpow_le
      _ = √(q ^ 3) * √(∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) :=
          Real.sqrt_mul (pow_nonneg hq0.le 3) _
      _ = (q * √q) * √(∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) := by rw [hq3]
  have hb0 : 0 ≤ b := (div_nonneg (mul_nonneg hlτ.le hq0.le) hl1.le).trans hrhi
  have hqlam_le : q * lam_fc ≤ b / FLrel := by
    have e : q * lam_fc = (lamτ * q / lam1) / FLrel := by
      rw [hlam_fc_eq]; field_simp [hl1.ne', hFLrel.ne']
    rw [e]
    exact div_le_div_of_nonneg_right hrhi hFLrel.le
  have hp32_mul : (q * √q) * (lam_fc * √lam_fc) ≤ p32 (b / FLrel) := by
    have e : (q * √q) * (lam_fc * √lam_fc) = p32 (q * lam_fc) := by
      unfold p32; rw [Real.sqrt_mul hq0.le]; ring
    rw [e]
    exact p32_mono (mul_nonneg hq0.le hlam_fc.le) hqlam_le
  have hcurv_mul : (q * √q) * (lam_fc * m_lim) ^ 2 * √(q - p) ≤
      p32 (b / FLrel) * m_lim ^ 2 * √((b - a) / FLrel) := by
    have hlam_diff : lam_fc * (q - p) ≤ (b - a) / FLrel := by
      have e : lam_fc * (q - p) = (lamτ * q / lam1 - lamτ * p / lam1) / FLrel := by
        rw [hlam_fc_eq]; field_simp [hl1.ne', hFLrel.ne']
      rw [e]
      exact div_le_div_of_nonneg_right (sub_le_sub hrhi hrlo) hFLrel.le
    have e : (q * √q) * (lam_fc * m_lim) ^ 2 * √(q - p) =
        p32 (q * lam_fc) * m_lim ^ 2 * √(lam_fc * (q - p)) := by
      unfold p32
      rw [Real.sqrt_mul hq0.le, Real.sqrt_mul hlam_fc.le]
      calc (q * √q) * (lam_fc * m_lim) ^ 2 * √(q - p)
          = q * √q * lam_fc * (√lam_fc * √lam_fc) * m_lim ^ 2 * √(q - p) := by
              rw [Real.mul_self_sqrt hlam_fc.le]; ring
        _ = _ := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (p32_mono (mul_nonneg hq0.le hlam_fc.le) hqlam_le) (sq_nonneg _))
      (Real.sqrt_le_sqrt hlam_diff) (Real.sqrt_nonneg _)
      (mul_nonneg (p32_nonneg (div_nonneg hb0 hFLrel.le)) (sq_nonneg _))
  calc √(∫ s in Real.log p..Real.log q,
          (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) ^ 2)
      ≤ (q * √q) * √(∫ y in p..q, iteratedDerivWithin 3 G (Icc p q) y ^ 2) := hsqrt_le
    _ ≤ (q * √q) * (sq1 Fb ^ 2 * (√(√(sq1 s_lim)) * (lam_fc * √lam_fc) * n_lim +
          3 * (Fb + s_lim) * (lam_fc * m_lim) ^ 2 * √(q - p))) := by
        gcongr
    _ = sq1 Fb ^ 2 * (√(√(sq1 s_lim)) * ((q * √q) * (lam_fc * √lam_fc)) * n_lim +
          3 * (Fb + s_lim) * ((q * √q) * (lam_fc * m_lim) ^ 2 * √(q - p))) := by ring
    _ ≤ sq1 Fb ^ 2 * (√(√(sq1 s_lim)) * p32 (b / FLrel) * n_lim +
          3 * (Fb + s_lim) * (p32 (b / FLrel) * m_lim ^ 2 * √((b - a) / FLrel))) := by
        gcongr
    _ = p32 (b / FLrel) * sq1 Fb ^ 2 *
          (√(√(sq1 s_lim)) * n_lim + 3 * (Fb + s_lim) * m_lim ^ 2 * √((b - a) / FLrel)) := by ring

/-- **Frame-change `L²` third-derivative bound (`U6`)** on a single covered sub-interval `[p, q]`:
`√(∫_{ln p}^{ln q} (e^{2s} G‴(e^s))² ds) ≤ p32(b/Lrel) (1+Fb²)² ((1+(s₀+d₁)²)^{1/4}(n₃+d₃) + 3(Fb+s₀+d₁)(m₂+d₂)² √((b-a)/Lrel))`. -/
theorem piece_g3_l2 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    {τ p q a b yc d0 Fb : ℝ} {F : OFamily} {dev : Dev}
    (hτ : τ ∈ Icc B.τ₁ σ) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hrlo : a ≤ B.lam τ * p / B.lam1) (hrhi : B.lam τ * q / B.lam1 ≤ b)
    (hFLrel : 0 < F.Lrel) (hFX : 2 ≤ F.X) (hFs0 : 0 ≤ F.s0) (hsm_lim : F.s0 + dev.d1 ≤ 1 / 4)
    (hFm2 : 0 ≤ F.m2) (hd1 : 0 ≤ dev.d1) (hd2 : 0 ≤ dev.d2) (hFn3 : 0 ≤ F.n3) (hd3 : 0 ≤ dev.d3)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ F yc d0 dev (B.ϑ (τ, y))) :
    √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) ^ 2) ≤
      p32 (b / F.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (F.s0 + dev.d1))) * (F.n3 + dev.d3) +
          3 * (Fb + (F.s0 + dev.d1)) * (F.m2 + dev.d2) ^ 2 * √((b - a) / F.Lrel)) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  obtain ⟨C, um, up, ac, bc, hC, hArc, hOD, hJ, hθ, hA, hdev, hcov_pq⟩ :=
    piece_uniform_cov hγ hτ hwinτ httτ hpq.le hcov
  have hCL : C.L = F.Lrel * B.lam1 := hC.2.2.1
  have hCX : C.X = F.X := hC.2.2.2
  have hCLp : 0 < C.L := C.L_pos
  have hX1 : 1 ≤ C.X := by rw [hCX]; linarith
  have hX2 : 2 ≤ C.X := by rw [hCX]; linarith
  obtain ⟨s_dir, hs_dir, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨hq0_re, hq_im⟩ := hax_fn yc hyc hC
  let e_eff : ℂ := (s_dir : ℂ) * C.e
  have he_eff_norm : ‖e_eff‖ = 1 := by
    have habs : |s_dir| = 1 := by rcases hs_dir with rfl | rfl <;> simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs, one_mul, C.norm_e]
  have he_eff_conj : e_eff * conj e_eff = 1 := mul_conj_unit he_eff_norm
  let w : ℂ := S.rayDir * conj e_eff
  have hwn : ‖w‖ = 1 := by rw [norm_mul, Complex.norm_conj, S.norm_rayDir, he_eff_norm, mul_one]
  have hcs : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hwn, Complex.normSq_apply] at this; linarith
  have hw_conj : w = conj (C.e * conj ((s_dir : ℂ) * S.rayDir)) := by
    simp only [w, e_eff, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
  have hw_re : 0 < w.re := by rw [hw_conj, Complex.conj_re]; exact hq0_re
  have hw_im : |w.im| ≤ AX700 * w.re := by
    rw [hw_conj, Complex.conj_im, abs_neg, Complex.conj_re]
    exact hq_im.trans (mul_le_mul_of_nonneg_right hAX hq0_re.le)
  have hcosβ : Real.cos (π / 6) ≤ w.re := by
    rw [Real.cos_pi_div_six]
    have him2 : w.im ^ 2 ≤ AX700 ^ 2 * w.re ^ 2 := by
      calc w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
        _ ≤ (AX700 * w.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_im 2
        _ = AX700 ^ 2 * w.re ^ 2 := by ring
    have hre2 : 3 / 4 ≤ w.re ^ 2 := by nlinarith [show AX700 = 0.1743 by rfl]
    have : (√(3 : ℝ) / 2) ^ 2 ≤ w.re ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num; exact hre2
    nlinarith [Real.sqrt_nonneg 3]
  have hsinβ : |w.im| ≤ Real.sin (π / 6) := by
    rw [Real.sin_pi_div_six]
    have hre1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
    calc |w.im| ≤ AX700 * w.re := hw_im
      _ ≤ 0.1743 * 1 := mul_le_mul_of_nonneg_left hre1 (by norm_num [AX700])
      _ ≤ 1 / 2 := by norm_num [AX700]
  obtain ⟨hgmS, hgm_slope, hgm_curv, hgm_l2⟩ :=
    piece_gm_bounds hγ hwinτ httτ hX1 hX2 hArc hOD hJ hθ hdev hFn3 hd3
  set gm : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, x)
  obtain ⟨hgeff_1, hgeff_der, hgeff_curv, hgeff_l2⟩ :=
    piece_geff_bounds hX2 hs_dir hgmS hgm_slope hgm_curv hgm_l2
  let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
  let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
  let G : ℝ → ℝ := fun y => B.h (τ, y)
  have hsub_pq : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  have hf_cd : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)) := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hG_cd_big : ContDiffOn ℝ ∞ G (Icc yG0 (B.Ymax τ)) := h_contDiffOn_of_smooth hYτ hrayτ hf_cd
  have hG_cd : ContDiffOn ℝ 3 G (Icc p q) := (hG_cd_big.mono hsub_pq).of_le (WithTop.coe_le_coe.2 le_top)
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hG_deriv : ∀ y ∈ Icc p q, derivWithin G (Icc p q) y = B.f τ y := by
    intro y hy
    have hd : DifferentiableWithinAt ℝ G (Icc yG0 (B.Ymax τ)) y :=
      (hG_cd_big.differentiableOn (by simp)) y (hsub_pq hy)
    exact ((hd.hasDerivWithinAt.mono hsub_pq).derivWithin (hU_pq y hy)).trans rfl
  have hgam : ∀ y ∈ Icc p q,
      γ ((B.P τ).t, B.ϑ (τ, y)) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) := by
    intro y hy
    rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
    exact congrArg (fun q => ((B.P τ).lam : ℂ) * q + ((B.P τ).xi : ℂ)) (hrayτ.graph y (hsub_pq hy))
  have heta : ∀ y ∈ Icc p q,
      C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) = C.L * gm (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L) := by
    intro y hy
    exact eta_at hJ ⟨httτ, le_rfl⟩ (hcov_pq y hy).1 (y := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
      (by field_simp [hCLp.ne'])
  obtain ⟨hX_map, hX_id, hgX_id, hXc, hXmono⟩ :=
    piece_ray_frame_eq hCLp hlτ hs_dir rfl rfl hpq hG_cd hG_deriv hFb25 hf hcosβ hsinβ
      hgam heta (fun y hy => (hcov_pq y hy).2)
  have hgeff_at : ∀ x ∈ Icc p q, ContDiffAt ℝ 3 g_eff (X_eff x) :=
    fun x hx => hgeff_1 (X_eff x) (hX_map hx)
  have hlam_fc : 0 < B.lam τ / C.L := div_pos hlτ hCLp
  have hsm0 : 0 ≤ F.s0 + dev.d1 := add_nonneg hFs0 hd1
  have hm0 : 0 ≤ F.m2 + dev.d2 := add_nonneg hFm2 hd2
  have hn0 : 0 ≤ F.n3 + dev.d3 := add_nonneg hFn3 hd3
  have hltβ : Real.arctan (F.s0 + dev.d1) + π / 6 < π / 2 := by
    have : Real.arctan (F.s0 + dev.d1) ≤ π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith)
    linarith [Real.pi_pos]
  obtain ⟨-, hcurv_id, hfc_l2⟩ :=
    FC.frame_change_core hpq hG_cd hgeff_at hXc hXmono hX_map hX_id hgX_id hcs hlam_fc
      (by positivity : (0 : ℝ) ≤ π / 6) hsm0 hn0 hltβ hcosβ hsinβ
      (fun x hx => hgeff_der (X_eff x) (hX_map hx))
  have hkc_bound : ∀ x ∈ Icc p q,
      |iteratedDerivWithin 2 G (Icc p q) x| / (1 + derivWithin G (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤
        (B.lam τ / C.L) * (F.m2 + dev.d2) := by
    intro x hx
    rw [← abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _), ← abs_div]
    rw [hcurv_id x hx, abs_mul, abs_of_pos hlam_fc]
    refine mul_le_mul_of_nonneg_left ?_ hlam_fc.le
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _)]
    exact (div_le_self (abs_nonneg _) (one_le_rpow32 (deriv g_eff (X_eff x)))).trans
      (hgeff_curv (X_eff x) (hX_map hx))
  have hL2_G := hfc_l2 (fun x hx => by rw [hG_deriv x hx]; exact hf x hx) hkc_bound hgeff_1 hgeff_l2
  have hlam_fc_eq : B.lam τ / C.L = B.lam τ / (F.Lrel * B.lam1) := by rw [hCL]
  exact piece_exp_l2_rescale G hl1 hlτ hFLrel hlam_fc hlam_fc_eq hpq hp0 hrlo hrhi
    hFb0 hsm0 hm0 hn0 hG_cd hL2_G

/-! ### Combined `k = 2` `L²` bound on `[ln p, ln q]` -/

/-- **Combined `k = 2` `L²` piece bound (`U6`)** via `Zone3V2.Z4.l2_mink`:
given `B2_sq ≥ ∫_{ln p}^{ln q} (|B.fD τ (e^s)| + p² |U₁(e^s)|)² ds`, combines `piece_g3_l2` and `√B2_sq`. -/
theorem piece_l2_k2 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    {τ p q a b yc d0 Fb B2_sq : ℝ} {F : OFamily} {dev : Dev}
    (hτ : τ ∈ Icc B.τ₁ σ) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hrlo : a ≤ B.lam τ * p / B.lam1) (hrhi : B.lam τ * q / B.lam1 ≤ b)
    (hFLrel : 0 < F.Lrel) (hFX : 2 ≤ F.X) (hFs0 : 0 ≤ F.s0) (hsm_lim : F.s0 + dev.d1 ≤ 1 / 4)
    (hFm2 : 0 ≤ F.m2) (hd1 : 0 ≤ dev.d1) (hd2 : 0 ≤ dev.d2) (hFn3 : 0 ≤ F.n3) (hd3 : 0 ≤ dev.d3)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ F yc d0 dev (B.ϑ (τ, y)))
    (hB20 : 0 ≤ B2_sq)
    (hB2 : ∫ s in Real.log p..Real.log q,
      (|B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) ^ 2 ≤ B2_sq) :
    ∫ s in Real.log p..Real.log q, sDer 2 (B.v τ) s ^ 2 ≤
      (p32 (b / F.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (F.s0 + dev.d1))) * (F.n3 + dev.d3) +
          3 * (Fb + (F.s0 + dev.d1)) * (F.m2 + dev.d2) ^ 2 * √((b - a) / F.Lrel)) + √B2_sq) ^ 2 := by
  have _ := hB20
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hf_cd := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hG_cd_big := h_contDiffOn_of_smooth hYτ hrayτ hf_cd
  have hsub_pq : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  have hG_cd : ContDiffOn ℝ 3 (fun y => B.h (τ, y)) (Icc p q) :=
    (hG_cd_big.mono hsub_pq).of_le (WithTop.coe_le_coe.2 le_top)
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hU_big : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hYτ
  have hmaps_pq : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc p q) := fun s hs =>
    ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
     by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
  have hmaps_big : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc yG0 (B.Ymax τ)) :=
    hmaps_pq.mono subset_rfl hsub_pq
  let A_fn : ℝ → ℝ := fun s =>
    |Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)|
  let B_fn : ℝ → ℝ := fun s =>
    |B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|
  let F2 : ℝ → ℝ := fun s =>
    B.fD τ (Real.exp s) +
      Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) -
      pExp ^ 2 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)
  have hfD_cont : ContinuousOn (fun s => B.fD τ (Real.exp s)) (Icc (Real.log p) (Real.log q)) := by
    have e : (fun s => B.fD τ (Real.exp s)) =
        fun s => Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) := rfl
    rw [e]
    exact Real.continuous_exp.continuousOn.mul
      ((hf_cd.continuousOn_derivWithin hU_big (WithTop.coe_le_coe.2 le_top)).comp
        Real.continuous_exp.continuousOn hmaps_big)
  have hU_cont : ContinuousOn (fun s => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s))
      (Icc (Real.log p) (Real.log q)) := by
    unfold U1At U1
    exact continuousOn_const.mul
      (((Real.continuous_exp.continuousOn.const_mul _).div_const _).rpow continuousOn_const fun s _ =>
        Or.inl (div_pos (mul_pos hlτ (Real.exp_pos s)) hl1).ne')
  have hG3_cont : ContinuousOn (fun s => Real.exp s ^ 2 *
        iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) (Icc (Real.log p) (Real.log q)) :=
    (Real.continuous_exp.continuousOn.pow 2).mul
      ((hG_cd.continuousOn_iteratedDerivWithin le_rfl hU_pq).comp Real.continuous_exp.continuousOn hmaps_pq)
  have hAc : ContinuousOn A_fn (Icc (Real.log p) (Real.log q)) := hG3_cont.abs
  have hBc : ContinuousOn B_fn (Icc (Real.log p) (Real.log q)) :=
    hfD_cont.abs.add (continuousOn_const.mul hU_cont.abs)
  have hFc : ContinuousOn F2 (Icc (Real.log p) (Real.log q)) :=
    (hfD_cont.add hG3_cont).sub (continuousOn_const.mul hU_cont)
  have hpt : ∀ s ∈ Icc (Real.log p) (Real.log q), |F2 s| ≤ A_fn s + B_fn s := by
    intro s _
    calc |F2 s|
        = |(Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) +
            (B.fD τ (Real.exp s) - pExp ^ 2 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s))| :=
          congrArg abs (by simp only [F2]; ring)
      _ ≤ |Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)| +
            |B.fD τ (Real.exp s) - pExp ^ 2 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)| := abs_add_le _ _
      _ ≤ A_fn s + (|B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) := by
          gcongr
          calc |B.fD τ (Real.exp s) - pExp ^ 2 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|
              ≤ |B.fD τ (Real.exp s)| + |pExp ^ 2 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)| :=
                abs_sub _ _
            _ = _ := by rw [abs_mul, abs_of_nonneg (sq_nonneg pExp)]
  have hmink := Zone3V2.Z4.l2_mink hlog hFc hAc hBc hpt (fun _ _ => abs_nonneg _)
    (fun s _ => add_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  have hA_eq : (∫ s in Real.log p..Real.log q, A_fn s ^ 2) =
      ∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [A_fn, sq_abs]
  have hA_le := piece_g3_l2 hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hτ hpq hp hq hrlo hrhi
    hFLrel hFX hFs0 hsm_lim hFm2 hd1 hd2 hFn3 hd3 hyc hAX hFb0 hFb25 hf hcov
  have hB_le : √(∫ s in Real.log p..Real.log q, B_fn s ^ 2) ≤ √B2_sq := Real.sqrt_le_sqrt hB2
  have hF2_eq : ∀ s ∈ Ioo (Real.log p) (Real.log q), sDer 2 (B.v τ) s ^ 2 = F2 s ^ 2 := by
    intro s hs
    rw [sDer_v_eq_sub 2 hpq hp hq hf_cd hl1 hlτ hs,
      (sDer_f_identities hpq hp hq hf_cd hG_cd hs).2.2, sDer_U1At_eq 2 hl1 hlτ]
  have hF_nn : 0 ≤ p32 (b / F.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (F.s0 + dev.d1))) * (F.n3 + dev.d3) +
          3 * (Fb + (F.s0 + dev.d1)) * (F.m2 + dev.d2) ^ 2 * √((b - a) / F.Lrel)) := by
    have hb_l : 0 ≤ b / F.Lrel := div_nonneg (by
      calc (0 : ℝ) ≤ B.lam τ * q / B.lam1 := by positivity
        _ ≤ b := hrhi) hFLrel.le
    have := p32_nonneg hb_l
    have := sq1_nonneg Fb
    positivity
  have htot : √(∫ s in Real.log p..Real.log q, F2 s ^ 2) ≤
      p32 (b / F.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (F.s0 + dev.d1))) * (F.n3 + dev.d3) +
          3 * (Fb + (F.s0 + dev.d1)) * (F.m2 + dev.d2) ^ 2 * √((b - a) / F.Lrel)) + √B2_sq := by
    calc √(∫ s in Real.log p..Real.log q, F2 s ^ 2)
        ≤ √(∫ s in Real.log p..Real.log q, A_fn s ^ 2) + √(∫ s in Real.log p..Real.log q, B_fn s ^ 2) := hmink
      _ ≤ _ := add_le_add (by rwa [hA_eq]) hB_le
  rw [intervalIntegral_congr_Ioo hlog hF2_eq]
  have hI0 : 0 ≤ ∫ s in Real.log p..Real.log q, F2 s ^ 2 :=
    intervalIntegral.integral_nonneg hlog fun _ _ => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
  rwa [Real.sq_sqrt hI0] at this

/-- Convenience specialization of `piece_l2_k2` using a constant bound `|B.fD τ y| ≤ D1` on `[p, q]`. -/
theorem piece_l2_k2_const {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    (hα1 : |B.alpha B.τ₁| ≤ alpha1)
    {τ p q a b yc d0 Fb D1 : ℝ} {F : OFamily} {dev : Dev}
    (hτ : τ ∈ Icc B.τ₁ σ) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hrlo : a ≤ B.lam τ * p / B.lam1) (hrhi : B.lam τ * q / B.lam1 ≤ b)
    (hFLrel : 0 < F.Lrel) (hFX : 2 ≤ F.X) (hFs0 : 0 ≤ F.s0) (hsm_lim : F.s0 + dev.d1 ≤ 1 / 4)
    (hFm2 : 0 ≤ F.m2) (hd1 : 0 ≤ dev.d1) (hd2 : 0 ≤ dev.d2) (hFn3 : 0 ≤ F.n3) (hd3 : 0 ≤ dev.d3)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hD1 : 0 ≤ D1) (hfD : ∀ y ∈ Icc p q, |B.fD τ y| ≤ D1)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ F yc d0 dev (B.ϑ (τ, y))) :
    ∫ s in Real.log p..Real.log q, sDer 2 (B.v τ) s ^ 2 ≤
      (p32 (b / F.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (F.s0 + dev.d1))) * (F.n3 + dev.d3) +
          3 * (Fb + (F.s0 + dev.d1)) * (F.m2 + dev.d2) ^ 2 * √((b - a) / F.Lrel)) +
        (D1 + pExp ^ 2 * Uprof alpha1 b) * √(Real.log (q / p))) ^ 2 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hb0 : 0 ≤ b := le_trans (div_nonneg (mul_nonneg hlτ.le hq0.le) hl1.le) hrhi
  have hU_nn : 0 ≤ Uprof alpha1 b := by
    unfold Uprof cU alpha1; exact mul_nonneg (by positivity) (Real.rpow_nonneg hb0 _)
  have hfac_nn : 0 ≤ D1 + pExp ^ 2 * Uprof alpha1 b := by positivity
  have hlog_nn : 0 ≤ Real.log (q / p) := Real.log_nonneg ((one_le_div hp0).2 hpq.le)
  let B2_sq := (D1 + pExp ^ 2 * Uprof alpha1 b) ^ 2 * Real.log (q / p)
  have hB20 : 0 ≤ B2_sq := mul_nonneg (sq_nonneg _) hlog_nn
  have hf_cd := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hU_big := uniqueDiffOn_Icc hYτ
  have hmaps_big : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc yG0 (B.Ymax τ)) := fun s hs =>
    ⟨hp.trans (by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1),
     le_trans (by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2) hq⟩
  have hcont : ContinuousOn (fun s =>
      (|B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) ^ 2)
      (Icc (Real.log p) (Real.log q)) := by
    refine ContinuousOn.pow (ContinuousOn.add ?_ (continuousOn_const.mul ?_)) 2
    · refine ContinuousOn.abs ?_
      have e : (fun s => B.fD τ (Real.exp s)) =
          fun s => Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) := rfl
      rw [e]
      exact Real.continuous_exp.continuousOn.mul
        ((hf_cd.continuousOn_derivWithin hU_big (WithTop.coe_le_coe.2 le_top)).comp
          Real.continuous_exp.continuousOn hmaps_big)
    · unfold U1At U1
      exact (continuousOn_const.mul (((Real.continuous_exp.continuousOn.const_mul _).div_const _).rpow
        continuousOn_const fun s _ => Or.inl (div_pos (mul_pos hlτ (Real.exp_pos s)) hl1).ne')).abs
  have hB2 : ∫ s in Real.log p..Real.log q,
      (|B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) ^ 2 ≤ B2_sq := by
    have hpt : ∀ s ∈ Icc (Real.log p) (Real.log q),
        (|B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) ^ 2 ≤
          (D1 + pExp ^ 2 * Uprof alpha1 b) ^ 2 := by
      intro s hs
      have hy : Real.exp s ∈ Icc p q :=
        ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
         by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
      have hU := sDer_U1At_abs_le 0 hα1 hl1 hlτ
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans hrhi)
      simp only [sDer_U1At_eq 0 hl1 hlτ, pow_zero, one_mul] at hU
      have h1 : |B.fD τ (Real.exp s)| + pExp ^ 2 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)| ≤
          D1 + pExp ^ 2 * Uprof alpha1 b :=
        add_le_add (hfD _ hy) (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
      exact pow_le_pow_left₀ (by positivity) h1 2
    refine (intervalIntegral.integral_mono_on hlog (hcont.intervalIntegrable_of_Icc hlog)
      intervalIntegrable_const hpt).trans_eq ?_
    dsimp only [B2_sq]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← Real.log_div hq0.ne' hp0.ne', mul_comm]
  have hmain := piece_l2_k2 hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hτ hpq hp hq hrlo hrhi
    hFLrel hFX hFs0 hsm_lim hFm2 hd1 hd2 hFn3 hd3 hyc hAX hFb0 hFb25 hf hcov hB20 hB2
  have hsq : √B2_sq = (D1 + pExp ^ 2 * Uprof alpha1 b) * √(Real.log (q / p)) := by
    simp only [B2_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn]
  rwa [hsq] at hmain

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_uniform_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_uniform_cov

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_l2_k0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_l2_k0

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_l2_k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_l2_k1

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_g3_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_g3_l2

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_l2_k2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_l2_k2

/-- info: 'CWFlow.Hairclip.Glue.Z3D.piece_l2_k2_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_l2_k2_const

end CWFlow.Hairclip.Glue.Z3D


