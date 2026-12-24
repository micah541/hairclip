import CWFlow.Hairclip.E02S.Gard2
import CWFlow.Hairclip.ModM.NlPairPsiReg
import CWFlow.Hairclip.ModM.NlPairBD

/-!
# THETA: the adjoint identity `⟨Lv, f⟩_ρ = ⟨v, L*f⟩_ρ` for `f = f₁, f₂` (ledger R7, common first step)

With `g = ρ f` even at the tip (`g′(0) = g‴(0) = 0`), `C³` and `C⁴` with bounded fourth derivative off a finite set,
`⟨Lv, f⟩_ρ = ⟨v, (Lᵀg)/ρ⟩_ρ` for every `v` of the test class, where, by the profile equations,
`Lᵀg = −g⁗ − (k²g)″ + ((5km + q/4)g)′ + c₀g = −g⁗ − k²g″ + (km + q/4)g′ + g/2`.
The flux is `−(g v‴ − g′v″ + g″v′ − g‴v) − (k²g v′ − (k²g)′v) − (5km + q/4) g v`.
The formula for `Lᵀ` is the one of `INDEP_CHECK/scripts/f3.py` (`Lad`), i.e. `rAdj f₁ = r1`, `rAdj f₂ = r2` there.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.ModM CWFlow.Hairclip.ModM.BDf

/-- `Lᵀg = −g⁗ − k²g″ + (km + q/4)g′ + g/2`. -/
def LstA (S : Shrinker) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 4 g x - S.k x ^ 2 * iteratedDeriv 2 g x + (S.k x * S.m x + S.q x / 4) * iteratedDeriv 1 g x
    + g x / 2

/-- `L*f = Lᵀ(ρf)/ρ`, the adjoint in `L²(ρ)`. -/
def rAdj (S : Shrinker) (f : ℝ → ℝ) (x : ℝ) : ℝ := LstA S (fun y => rho y * f y) x / rho x

/-- **Adjoint identity** for a general `f`. -/
theorem adjoint_identity {S : Shrinker} {v f : ℝ → ℝ} (hv : SpecClass S v) (hb0 : 0 ≤ S.xChi1) {E : Finset ℝ}
    (hg : BD univ 0 S.xChi1 E 4 (fun y => rho y * f y)) (hg1 : iteratedDeriv 1 (fun y => rho y * f y) 0 = 0)
    (hg3 : iteratedDeriv 3 (fun y => rho y * f y) 0 = 0) :
    ipRho S (LAt S v) f = ipRho S v (rAdj S f) := by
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
  set g : ℝ → ℝ := fun y => rho y * f y with hgdef
  have gc : ∀ j < 4, Continuous (iteratedDeriv j g) := fun j hj =>
    continuousOn_univ.1 (bd_contOn_iter hg hj)
  have g0c : Continuous g := by simpa using gc 0 (by norm_num)
  have g1c := gc 1 (by norm_num); have g2c := gc 2 (by norm_num); have g3c := gc 3 (by norm_num)
  have g0d : ∀ x, HasDerivAt g (iteratedDeriv 1 g x) x := fun x => by
    simpa using bd_hasDerivAt (j := 0) hg (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have g1d : ∀ x, HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g x) x := fun x =>
    bd_hasDerivAt (j := 1) hg (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have g2d : ∀ x, HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := fun x =>
    bd_hasDerivAt (j := 2) hg (by norm_num) (mem_univ x) (Or.inl (by norm_num))
  have g3d : ∀ x, x ∉ E → HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x := fun x hx =>
    bd_hasDerivAt (j := 3) hg (by norm_num) (mem_univ x) (Or.inr hx)
  obtain ⟨Mg, hMg⟩ := bd_top hg
  have ig4 : IntervalIntegrable (iteratedDeriv 4 g) volume 0 S.xChi1 :=
    intervalIntegrable_of_bdd_off hb0 (measurable_iteratedDeriv_succ g 3) E hMg
  have j0 := hJ.c0; have j1 := hJ.c1; have j2 := hJ.c2; have j3 := hJ.c3
  have ck := K6.continuous_k S; have cm := K6.continuous_m S; have cp := K6.continuous_p S
  have cq := K6.continuous_q S
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 S.xChi1) → IntervalIntegrable f volume 0 S.xChi1 :=
    fun h => h.intervalIntegrable_of_Icc hb0
  have hL : IntervalIntegrable (fun x => LAt S v x * g x) volume 0 S.xChi1 := by
    have h4 : IntervalIntegrable (fun x => iteratedDeriv 4 v x * (-g x)) volume 0 S.xChi1 :=
      hJ.i4.mul_continuousOn (by rw [uIcc_of_le hb0]; fun_prop)
    have hr : ContinuousOn (fun x => (-S.k x ^ 2 * iteratedDeriv 2 v x
        - (5 * S.k x * S.m x + S.q x / 4) * deriv v x
        + (1 / 4 - 3 * S.m x ^ 2 - S.k x * S.p x) * v x) * g x) (Icc 0 S.xChi1) := by fun_prop
    refine (h4.add (ii hr)).congr fun x _ => ?_
    simp only [LAt, Lop, l1, GraphOp.c0]; ring
  have hR : IntervalIntegrable (fun x => v x * LstA S g x) volume 0 S.xChi1 := by
    have h4 : IntervalIntegrable (fun x => iteratedDeriv 4 g x * (-v x)) volume 0 S.xChi1 :=
      ig4.mul_continuousOn (by rw [uIcc_of_le hb0]; fun_prop)
    have hr : ContinuousOn (fun x => v x * (-S.k x ^ 2 * iteratedDeriv 2 g x
        + (S.k x * S.m x + S.q x / 4) * iteratedDeriv 1 g x + g x / 2)) (Icc 0 S.xChi1) := by fun_prop
    refine (h4.add (ii hr)).congr fun x _ => ?_
    simp only [LstA]; ring
  have hflux := integral_eq_of_flux (f := fun x => LAt S v x * g x) (g := fun x => v x * LstA S g x)
    (R := fun x => -(g x * iteratedDeriv 3 v x - iteratedDeriv 1 g x * iteratedDeriv 2 v x
        + iteratedDeriv 2 g x * deriv v x - iteratedDeriv 3 g x * v x)
      - (S.k x ^ 2 * g x * deriv v x - (2 * S.k x * S.m x * g x + S.k x ^ 2 * iteratedDeriv 1 g x) * v x)
      - (5 * S.k x * S.m x + S.q x / 4) * g x * v x)
    hb0 (Bv ∪ E) (by fun_prop) (by simp only [hv1, hv3, hg1, hg3, m_zero, q_zero]; ring)
    (by simp only [hv0b, hv1b, hv2b, hv3b]; ring)
    (fun x hx hxB => by
      simp only [Finset.mem_union, not_or] at hxB
      have dk := GraphOp.Fr.hasDerivAt_k S x
      have dm := GraphOp.Fr.hasDerivAt_m S x
      have dq := GraphOp.Fr.hasDerivAt_q S x
      have v0 := hJ.d0 x hx; have v1 := hJ.d1 x hx; have v2 := hJ.d2 x hx; have v3 := hJ.d3 x hx hxB.1
      have h := (((((g0d x).mul v3).sub ((g1d x).mul v2)).add ((g2d x).mul v1)).sub ((g3d x hxB.2).mul v0)).neg
        |>.sub ((((dk.pow 2).mul (g0d x)).mul v1).sub
          ((((((dk.const_mul 2).mul dm).mul (g0d x))).add ((dk.pow 2).mul (g1d x))).mul v0))
        |>.sub (((((dk.const_mul 5).mul dm).add (dq.div_const 4)).mul (g0d x)).mul v0)
      refine h.congr_deriv ?_
      simp only [LAt, Lop, l1, GraphOp.c0, LstA, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
      push_cast
      ring)
    hL hR
  have e1 : ipRho S (LAt S v) f = ∫ x in (0 : ℝ)..S.xChi1, LAt S v x * g x := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hgdef]; ring
  have e2 : ipRho S v (rAdj S f) = ∫ x in (0 : ℝ)..S.xChi1, v x * LstA S g x := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hr := (rho_pos x).ne'
    simp only [rAdj, ← hgdef]
    field_simp
  rw [e1, e2, hflux]

/-! ### `f₁ = χp`, `f₂ = χψ₂` -/

theorem p_even (S : Shrinker) (x : ℝ) : S.p (-x) = S.p x := by
  simp only [Shrinker.p, S.sym x, S.nu_neg, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem psi2_even (S : Shrinker) (x : ℝ) : psi2 S (-x) = psi2 S x := by
  simp only [psi2, S.nu_neg, Complex.inner, map_one, one_mul, mul_one, Complex.conj_re]

theorem rho_even (x : ℝ) : rho (-x) = rho x := by simp only [rho, phi, neg_sq]

theorem bd_chi' (S : Shrinker) : BD univ 0 S.xChi1 ({S.xChi0, S.xChi1} : Finset ℝ) 4 S.chi := by
  obtain ⟨M, hM⟩ := EI.chi_jet_bound S 4
  refine bd_of_reg isOpen_univ (subset_univ _) 3 (EI.contDiff_chi S).contDiffOn (fun x hx => ?_)
    ⟨M, fun x _ hE => ?_⟩
  · have h := hx.2
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact (EI.contDiffAt_chi S h.1 h.2 4).contDiffWithinAt
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE
    exact hM x hE.1 hE.2

/-- The adjoint identity for `f = χψ` with `ψ` smooth and even. -/
theorem adjoint_chi {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (he : ∀ x, ψ (-x) = ψ x) {v : ℝ → ℝ} (hv : SpecClass S v) :
    ipRho S (LAt S v) (fun x => S.chi x * ψ x) = ipRho S v (rAdj S fun x => S.chi x * ψ x) := by
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have h31 : (1 : ℝ) ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hg : BD univ 0 S.xChi1 ({S.xChi0, S.xChi1} : Finset ℝ) 4 (fun y => rho y * (S.chi y * ψ y)) :=
    bd_mul isOpen_univ (subset_univ _) 4
      (bd_of_contDiffOn isOpen_univ (subset_univ _) 4 (contDiff_infty.1 contDiff_rhoX 4).contDiffOn)
      (bd_mul isOpen_univ (subset_univ _) 4 (bd_chi' S)
        (bd_of_contDiffOn isOpen_univ (subset_univ _) 4 (by exact_mod_cast hψ.contDiffOn)))
  have hev : ∀ x ∈ Ioo (-1 : ℝ) 1, rho (-x) * (S.chi (-x) * ψ (-x)) = rho x * (S.chi x * ψ x) := by
    intro x hx
    rw [rho_even, he, S.chi_of_le (by linarith [hx.1]), S.chi_of_le (by linarith [hx.2])]
  exact adjoint_identity hv hb0 hg (iteratedDeriv_odd_zero hev 1 (by norm_num))
    (iteratedDeriv_odd_zero hev 3 (by norm_num))

/-- **`⟨Lv, f₁⟩_ρ = ⟨v, L*f₁⟩_ρ`.** -/
theorem adjoint_f1 {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {v : ℝ → ℝ}
    (hv : SpecClass S v) : ipRho S (LAt S v) (f1 S) = ipRho S v (rAdj S (f1 S)) :=
  adjoint_chi hlo hhi (contDiff_infty.1 (contDiff_pX S) 4) (p_even S) hv

/-- **`⟨Lv, f₂⟩_ρ = ⟨v, L*f₂⟩_ρ`.** -/
theorem adjoint_f2 {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {v : ℝ → ℝ}
    (hv : SpecClass S v) : ipRho S (LAt S v) (f2 S) = ipRho S v (rAdj S (f2 S)) :=
  adjoint_chi hlo hhi (contDiff_infty.1 (contDiff_psi2X S) 4) (psi2_even S) hv

/-- info: 'CWFlow.Hairclip.ThetaL.adjoint_f1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adjoint_f1
/-- info: 'CWFlow.Hairclip.ThetaL.adjoint_f2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adjoint_f2

end CWFlow.Hairclip.ThetaL
