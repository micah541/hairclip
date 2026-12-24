import CWFlow.Hairclip.ThetaL.Adjoint

/-!
# THETA7: the second adjoint `⟨f, D_ρ v⟩_ρ = ⟨v, s⟩_ρ`, `s = (ρf″)″/ρ`, for `f = f₁, f₂`

`ρ D_ρ v = (ρv″)″`, so `f (ρv″)″ − (ρf″)″ v` is the derivative of `f(ρv″)′ − f′ρv″ + ρf″v′ − (ρf″)′v`, which
vanishes at the tip by parity and at the end of `supp χ` with `v`. `sAdj f₁ = s1`, `sAdj f₂ = s2` of
`INDEP_CHECK/scripts/f3.py` (`Dr`).
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.ModM CWFlow.Hairclip.ModM.BDf

/-- `s = (ρf″)″/ρ`, the adjoint of `D_ρ` in `L²(ρ)`. -/
def sAdj (f : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDeriv 2 (fun y => rho y * iteratedDeriv 2 f y) x / rho x

/-- `f″` is even near `0` if `f` is. -/
theorem even_iter2 {f : ℝ → ℝ} (he : ∀ x ∈ Ioo (-1 : ℝ) 1, f (-x) = f x) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, iteratedDeriv 2 f (-x) = iteratedDeriv 2 f x := by
  intro x hx
  have h : (fun y => f (-y)) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he y hy
  have h2 := h.iteratedDeriv_eq 2
  rw [iteratedDeriv_comp_neg] at h2
  simpa using h2

/-- The level 2 piece of a level 4 function. -/
theorem bd_iter2 {O : Set ℝ} {a b : ℝ} {E : Finset ℝ} {f : ℝ → ℝ} (h : BD O a b E 4 f) :
    BD O a b E 2 (iteratedDeriv 2 f) := by
  rw [iteratedDeriv_eq_iterate]; exact bd_iter 2 2 h

theorem second_adjoint {S : Shrinker} {v f : ℝ → ℝ} (hv : SpecClass S v) (hb0 : 0 ≤ S.xChi1) {E : Finset ℝ}
    (hf : BD univ 0 S.xChi1 E 4 f) (he : ∀ x ∈ Ioo (-1 : ℝ) 1, f (-x) = f x) :
    ipRho S f (Drho v) = ipRho S v (sAdj f) := by
  classical
  obtain ⟨Bv, hBv, M4, hM4⟩ := hv.c4
  have hJ := specClass_jet4 hv hBv hM4 hb0
  have hv1 : deriv v 0 = 0 := by
    rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hv.even 1 (by norm_num)
  have hv3 : iteratedDeriv 3 v 0 = 0 := iteratedDeriv_odd_zero hv.even 3 (by norm_num)
  have hbO : S.xChi1 ∈ Ioo (-1 : ℝ) (S.xChi1 + 1) := ⟨by linarith, by linarith⟩
  have hz := fun (j : ℕ) (hj : j ≤ 3) =>
    iteratedDeriv_zero_of_zero_right (j := j) isOpen_Ioo hv.c3 hbO hv.supp hj
  have hv0b : v S.xChi1 = 0 := hv.supp _ le_rfl
  have hv1b : deriv v S.xChi1 = 0 := by rw [← iteratedDeriv_one]; exact hz 1 (by norm_num)
  have hv2b := hz 2 (by norm_num)
  have hv3b := hz 3 le_rfl
  have hf1 : iteratedDeriv 1 f 0 = 0 := iteratedDeriv_odd_zero he 1 (by norm_num)
  set w : ℝ → ℝ := fun y => rho y * iteratedDeriv 2 f y with hw
  have hwB : BD univ 0 S.xChi1 E 2 w :=
    bd_mul isOpen_univ (subset_univ _) 2
      (bd_of_contDiffOn isOpen_univ (subset_univ _) 2 (contDiff_infty.1 contDiff_rhoX 2).contDiffOn) (bd_iter2 hf)
  have hw1 : iteratedDeriv 1 w 0 = 0 := iteratedDeriv_odd_zero
    (fun x hx => by simp only [hw]; rw [rho_even, even_iter2 he x hx]) 1 (by norm_num)
  have f0c : Continuous f := by simpa using continuousOn_univ.1 (bd_contOn_iter hf (j := 0) (by norm_num))
  have f1c := continuousOn_univ.1 (bd_contOn_iter hf (j := 1) (by norm_num))
  have w0c : Continuous w := by simpa using continuousOn_univ.1 (bd_contOn_iter hwB (j := 0) (by norm_num))
  have w1c := continuousOn_univ.1 (bd_contOn_iter hwB (j := 1) (by norm_num))
  have f0d : ∀ x, HasDerivAt f (iteratedDeriv 1 f x) x := fun x => by
    simpa using bd_hasDerivAt (j := 0) hf (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have f1d : ∀ x, HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x := fun x =>
    bd_hasDerivAt (j := 1) hf (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have w0d : ∀ x, HasDerivAt w (iteratedDeriv 1 w x) x := fun x => by
    simpa using bd_hasDerivAt (j := 0) hwB (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have w1d : ∀ x, x ∉ E → HasDerivAt (iteratedDeriv 1 w) (iteratedDeriv 2 w x) x := fun x hx =>
    bd_hasDerivAt (j := 1) hwB (by norm_num) (mem_univ x) (Or.inr hx)
  obtain ⟨Mw, hMw⟩ := bd_top hwB
  have iw : IntervalIntegrable (iteratedDeriv 2 w) volume 0 S.xChi1 :=
    intervalIntegrable_of_bdd_off hb0 (measurable_iteratedDeriv_succ w 1) E hMw
  have j0 := hJ.c0; have j1 := hJ.c1; have j2 := hJ.c2; have j3 := hJ.c3
  have cr := continuous_rhoE; have ch := continuous_dphiE
  have ch2 : Continuous dphi2 := by
    unfold dphi2; exact K6.contDiff_dphi.continuous_deriv (by norm_num)
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 S.xChi1) → IntervalIntegrable f volume 0 S.xChi1 :=
    fun h => h.intervalIntegrable_of_Icc hb0
  have hL : IntervalIntegrable (fun x => f x * (rho x * Drho v x)) volume 0 S.xChi1 := by
    have h4 : IntervalIntegrable (fun x => iteratedDeriv 4 v x * (f x * rho x)) volume 0 S.xChi1 :=
      hJ.i4.mul_continuousOn (by rw [uIcc_of_le hb0]; fun_prop)
    have hr : ContinuousOn (fun x => f x * (rho x * (-(2 * dphi x * iteratedDeriv 3 v x)
        + (dphi x ^ 2 - dphi2 x) * iteratedDeriv 2 v x))) (Icc 0 S.xChi1) := by fun_prop
    refine (h4.add (ii hr)).congr fun x _ => ?_
    simp only [Drho]; ring
  have hR : IntervalIntegrable (fun x => v x * iteratedDeriv 2 w x) volume 0 S.xChi1 := by
    have h4 : IntervalIntegrable (fun x => iteratedDeriv 2 w x * v x) volume 0 S.xChi1 :=
      iw.mul_continuousOn (by rw [uIcc_of_le hb0]; fun_prop)
    exact h4.congr fun x _ => by ring
  have hd0 : dphi 0 = 0 := by simp [dphi]
  have hflux := integral_eq_of_flux (f := fun x => f x * (rho x * Drho v x)) (g := fun x => v x * iteratedDeriv 2 w x)
    (R := fun x => f x * (rho x * iteratedDeriv 3 v x - dphi x * rho x * iteratedDeriv 2 v x)
      - iteratedDeriv 1 f x * (rho x * iteratedDeriv 2 v x) + w x * deriv v x - iteratedDeriv 1 w x * v x)
    hb0 (Bv ∪ E) (by fun_prop) (by simp only [hv1, hv3, hf1, hw1, hd0]; ring)
    (by simp only [hv0b, hv1b, hv2b, hv3b]; ring)
    (fun x hx hxB => by
      simp only [Finset.mem_union, not_or] at hxB
      have dr := hasDerivAt_rho x
      have dh : HasDerivAt dphi (dphi2 x) x := (hasDerivAt_dphi x).differentiableAt.hasDerivAt
      have v0 := hJ.d0 x hx; have v1 := hJ.d1 x hx; have v2 := hJ.d2 x hx; have v3 := hJ.d3 x hx hxB.1
      have h := ((((f0d x).mul ((dr.mul v3).sub ((dh.mul dr).mul v2))).sub ((f1d x).mul (dr.mul v2))).add
        ((w0d x).mul v1)).sub ((w1d x hxB.2).mul v0)
      refine h.congr_deriv ?_
      simp only [Drho, Pi.mul_apply, Pi.sub_apply]
      rw [show w x = rho x * iteratedDeriv 2 f x from rfl]
      ring)
    hL hR
  have e1 : ipRho S f (Drho v) = ∫ x in (0 : ℝ)..S.xChi1, f x * (rho x * Drho v x) := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce; ring
  have e2 : ipRho S v (sAdj f) = ∫ x in (0 : ℝ)..S.xChi1, v x * iteratedDeriv 2 w x := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hr := (rho_pos x).ne'
    simp only [sAdj, ← hw]
    field_simp
  rw [e1, e2, hflux]

/-- `χψ` is a level 4 function, for `ψ` of class `C⁴`. -/
theorem bd_chi_mul (S : Shrinker) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) :
    BD univ 0 S.xChi1 ({S.xChi0, S.xChi1} : Finset ℝ) 4 (fun x => S.chi x * ψ x) :=
  bd_mul isOpen_univ (subset_univ _) 4 (bd_chi' S)
    (bd_of_contDiffOn isOpen_univ (subset_univ _) 4 (by exact_mod_cast hψ.contDiffOn))

theorem second_adjoint_chi {S : Shrinker} (hhi : S.sigmaTip ≤ -2.249) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (he : ∀ x, ψ (-x) = ψ x) {v : ℝ → ℝ} (hv : SpecClass S v) :
    ipRho S (fun x => S.chi x * ψ x) (Drho v) = ipRho S v (sAdj fun x => S.chi x * ψ x) := by
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have h31 : (1 : ℝ) ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  refine second_adjoint hv hb0 (bd_chi_mul S hψ) fun x hx => ?_
  rw [he, S.chi_of_le (by linarith [hx.1]), S.chi_of_le (by linarith [hx.2])]

theorem second_adjoint_f1 {S : Shrinker} (hhi : S.sigmaTip ≤ -2.249) {v : ℝ → ℝ} (hv : SpecClass S v) :
    ipRho S (f1 S) (Drho v) = ipRho S v (sAdj (f1 S)) :=
  second_adjoint_chi hhi (contDiff_infty.1 (contDiff_pX S) 4) (p_even S) hv

theorem second_adjoint_f2 {S : Shrinker} (hhi : S.sigmaTip ≤ -2.249) {v : ℝ → ℝ} (hv : SpecClass S v) :
    ipRho S (f2 S) (Drho v) = ipRho S v (sAdj (f2 S)) :=
  second_adjoint_chi hhi (contDiff_infty.1 (contDiff_psi2X S) 4) (psi2_even S) hv

/-- info: 'CWFlow.Hairclip.ThetaL.second_adjoint_f1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second_adjoint_f1
/-- info: 'CWFlow.Hairclip.ThetaL.second_adjoint_f2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second_adjoint_f2

end CWFlow.Hairclip.ThetaL
