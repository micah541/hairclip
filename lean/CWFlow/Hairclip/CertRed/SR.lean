import CWFlow.Hairclip.ModM.FFDerive
import CWFlow.Hairclip.ModM.NlPairPsiReg
import CWFlow.Hairclip.EI.SupsInterp

/-!
# CERTRED: the R-2 form `NumMod.SR0-2` of the strip commutator, by one integration by parts

`⟨[L,χ]w, f⟩_ρ = −∫₀^{x_χ₁} ρ f (c₃ w‴ + c₂ w″ + c₁ w′ + c₀ w)` with `c₃ = 4χ′`, `c₂ = 6χ″`.  Integrating the `w‴` term by parts
(`g = 4ρ f χ′`, `g(0) = g(x_χ₁) = 0`) gives
`⟨[L,χ]w, f⟩_ρ = −∫ ρ (2fχ″ − 4f′χ′ + 4φ′fχ′) w″ − ∫ ρ f c₁ w′ − ∫ ρ f c₀ w`,
which is bounded by `κ_{j,0} S₀ + κ_{j,1} S₁ + κ′_{j,2} S₂` using `NumModFF.kap`, `NumModFF.kapR`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.CertRed

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.ModM CWFlow.Hairclip.E02S CWFlow.Hairclip.EIS
  CWFlow.Hairclip.EI CWFlow.Hairclip.GraphOp

variable {S : Shrinker} {D : SlowData}

theorem coefC3_eq (x : ℝ) : coefC S 3 x = 4 * iteratedDeriv 1 S.chi x := by
  simp [coefC, comAt, comCoef3]

theorem coefC2_eq (x : ℝ) : coefC S 2 x = 6 * iteratedDeriv 2 S.chi x := by
  simp [coefC, comAt, comCoef2]

theorem fJ_contDiffOn (hf3 : ContDiffOn ℝ 1 D.f3 (Ioo (-1) 61)) (j : Fin 3) :
    ContDiffOn ℝ 1 (fJ S D j) (Ioo (-1) 61) := by
  have hc : ContDiff ℝ 1 S.chi := (contDiff_chi S).of_le (by norm_num)
  have hp : ContDiff ℝ 1 S.p := by simpa using contDiff_infty.1 (contDiff_pX S) 1
  have hq : ContDiff ℝ 1 (psi2 S) := by simpa using contDiff_infty.1 (contDiff_psi2X S) 1
  fin_cases j
  · exact (hc.mul hp).contDiffOn
  · exact (hc.mul hq).contDiffOn
  · exact hf3

/-- **The R-2 bound for a general `C¹` test function** `f` with the two certified integral bounds. -/
theorem SR_gen (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {f : ℝ → ℝ}
    (hfc : ContDiffOn ℝ 1 f (Ioo (-1) 61)) {K0 K1 KR : ℝ}
    (hK0 : ∫ x in (0 : ℝ)..S.xChi1, rho x * |f x| * |coefC S 0 x| ≤ K0)
    (hK1 : ∫ x in (0 : ℝ)..S.xChi1, rho x * |f x| * |coefC S 1 x| ≤ K1)
    (hKR : ∫ x in S.xChi0..S.xChi1, rho x * |r2Coef S f x| ≤ KR)
    (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) :
    |ipRho S (pComm S w) f| ≤ K0 * S0 + K1 * S1 + KR * S2 := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have hX0pos : 0 < S.xChi0 := by unfold Shrinker.xChi0; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, xChi1_le hlo]⟩
  have s0 : 0 ≤ S0 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩).1
  have s1 : 0 ≤ S1 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩).2.1
  have s2 : 0 ≤ S2 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩).2.2.1
  -- continuity
  have cfo : ContinuousOn f (Icc 0 S.xChi1) := hfc.continuousOn.mono sub
  have cdf : ContinuousOn (deriv f) (Icc 0 S.xChi1) :=
    (hfc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono sub
  have cr := continuous_rhoE.continuousOn (s := Icc 0 S.xChi1)
  have cdp := continuous_dphiE.continuousOn (s := Icc 0 S.xChi1)
  have cc1 := ((contDiff_chi S).continuous_iteratedDeriv 1 (by norm_num)).continuousOn (s := Icc 0 S.xChi1)
  have cc2 := ((contDiff_chi S).continuous_iteratedDeriv 2 (by norm_num)).continuousOn (s := Icc 0 S.xChi1)
  have cw : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k w) (Icc 0 S.xChi1) := fun k hk =>
    (continuousOn_iteratedDeriv_of isOpen_Ioo h4 (j := k) (by exact_mod_cast hk.trans (by norm_num))).mono sub
  -- g and g'
  set g : ℝ → ℝ := fun x => rho x * f x * (4 * iteratedDeriv 1 S.chi x) with hg
  set g' : ℝ → ℝ := fun x => (-(dphi x * rho x) * f x + rho x * deriv f x) * (4 * iteratedDeriv 1 S.chi x)
    + rho x * f x * (4 * iteratedDeriv 2 S.chi x) with hg'
  have hgd : ∀ x ∈ uIcc (0 : ℝ) S.xChi1, HasDerivAt g (g' x) x := by
    intro x hx
    rw [uIcc_of_le hX1] at hx
    have hxo : x ∈ Ioo (-1 : ℝ) 61 := sub hx
    have hfx : HasDerivAt f (deriv f x) x :=
      ((hfc.contDiffAt (isOpen_Ioo.mem_nhds hxo)).differentiableAt (by norm_num)).hasDerivAt
    have hc : ContDiffAt ℝ 3 S.chi x := (contDiff_chi S).contDiffAt
    have h1' : HasDerivAt (iteratedDeriv 1 S.chi) (iteratedDeriv 2 S.chi x) x :=
      hasDerivAt_iteratedDeriv_of_contDiffAt hc (by norm_num)
    exact ((hasDerivAt_rho x).mul hfx).mul (h1'.const_mul 4)
  have hvd : ∀ x ∈ uIcc (0 : ℝ) S.xChi1, HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w x) x := by
    intro x hx
    rw [uIcc_of_le hX1] at hx
    have hw4 : ContDiffAt ℝ 4 w x := h4.contDiffAt (isOpen_Ioo.mem_nhds (sub hx))
    exact hasDerivAt_iteratedDeriv_of_contDiffAt hw4 (by norm_num)
  have cg : ContinuousOn g (Icc 0 S.xChi1) := (cr.mul cfo).mul (continuousOn_const.mul cc1)
  have cg' : ContinuousOn g' (Icc 0 S.xChi1) :=
    ((((cdp.mul cr).neg.mul cfo).add (cr.mul cdf)).mul (continuousOn_const.mul cc1)).add
      ((cr.mul cfo).mul (continuousOn_const.mul cc2))
  have ig' : IntervalIntegrable g' volume 0 S.xChi1 := cg'.intervalIntegrable_of_Icc hX1
  have iw3 : IntervalIntegrable (iteratedDeriv 3 w) volume 0 S.xChi1 :=
    (cw 3 le_rfl).intervalIntegrable_of_Icc hX1
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul hgd hvd ig' iw3
  have gb : g S.xChi1 = 0 := by
    simp only [hg, chi_jet_zero_right S (k := 1) (by norm_num), mul_zero]
  have g0 : g 0 = 0 := by
    simp only [hg, iteratedDeriv_chi_left hX0pos (k := 1) le_rfl, mul_zero]
  rw [gb, g0] at e
  simp only [zero_mul, sub_self, zero_sub] at e
  -- the representation of the commutator pairing
  set R : ℝ → ℝ := fun x => -(coefC S 3 x * iteratedDeriv 3 w x + coefC S 2 x * iteratedDeriv 2 w x
      + coefC S 1 x * iteratedDeriv 1 w x + coefC S 0 x * iteratedDeriv 0 w x) with hR
  have hae : ipRho S (pComm S w) f = ∫ x in (0 : ℝ)..S.xChi1, rho x * R x * f x := by
    unfold ipRho
    refine intervalIntegral.integral_congr_ae ?_
    have hc : ({S.xChi0, S.xChi1} : Set ℝ).Countable := (Set.toFinite _).countable
    filter_upwards [hc.ae_notMem volume] with x hxn hx
    rw [uIoc_of_le hX1] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
    rw [pComm_eq4 h4 (sub (Ioc_subset_Icc_self hx)) hxn.1 hxn.2]
    rfl
  -- integrability
  have gr : GA S.xChi1 rho := ga_rho
  have gf : GA S.xChi1 f := GA.of_cont cfo
  have gw : ∀ k ≤ 3, GA S.xChi1 (iteratedDeriv k w) := fun k hk => GA.of_cont (cw k hk)
  have gZ : GA S.xChi1 (fun x => coefC S 2 x * iteratedDeriv 2 w x + coefC S 1 x * iteratedDeriv 1 w x
      + coefC S 0 x * iteratedDeriv 0 w x) :=
    (((ga_coefC 2).mul (gw 2 (by norm_num))).add ((ga_coefC 1).mul (gw 1 (by norm_num)))).add
      ((ga_coefC 0).mul (gw 0 (by norm_num)))
  have iZ : IntervalIntegrable (fun x => rho x * f x * (coefC S 2 x * iteratedDeriv 2 w x
      + coefC S 1 x * iteratedDeriv 1 w x + coefC S 0 x * iteratedDeriv 0 w x)) volume 0 S.xChi1 :=
    ((gr.mul gf).mul gZ).ii hX1
  have igw : IntervalIntegrable (fun x => g x * iteratedDeriv 3 w x) volume 0 S.xChi1 :=
    (cg.mul (cw 3 le_rfl)).intervalIntegrable_of_Icc hX1
  have ig2 : IntervalIntegrable (fun x => g' x * iteratedDeriv 2 w x) volume 0 S.xChi1 :=
    (cg'.mul (cw 2 (by norm_num))).intervalIntegrable_of_Icc hX1
  -- the integrand after the integration by parts
  set T : ℝ → ℝ := fun x => g' x * iteratedDeriv 2 w x - rho x * f x * (coefC S 2 x * iteratedDeriv 2 w x
      + coefC S 1 x * iteratedDeriv 1 w x + coefC S 0 x * iteratedDeriv 0 w x) with hT
  have hpt1 : ∀ x, rho x * R x * f x = -(g x * iteratedDeriv 3 w x) - rho x * f x * (coefC S 2 x * iteratedDeriv 2 w x
      + coefC S 1 x * iteratedDeriv 1 w x + coefC S 0 x * iteratedDeriv 0 w x) := by
    intro x; simp only [hR, hg, coefC3_eq]; ring
  have hI : ∫ x in (0 : ℝ)..S.xChi1, rho x * R x * f x = ∫ x in (0 : ℝ)..S.xChi1, T x := by
    simp only [hpt1, hT]
    have ign : IntervalIntegrable (fun x => -(g x * iteratedDeriv 3 w x)) volume 0 S.xChi1 := igw.neg
    rw [intervalIntegral.integral_sub ign iZ, intervalIntegral.integral_sub ig2 iZ,
      intervalIntegral.integral_neg, e]
    ring
  rw [hae, hI]
  -- pointwise form of `T`
  have hpt2 : ∀ x, T x = -(rho x * r2Coef S f x * iteratedDeriv 2 w x) - rho x * f x * coefC S 1 x * iteratedDeriv 1 w x
      - rho x * f x * coefC S 0 x * iteratedDeriv 0 w x := by
    intro x
    simp only [hT, hg', r2Coef, coefC2_eq, iteratedDeriv_one]
    ring
  have gc : ∀ i : Fin 4, GA S.xChi1 fun x => rho x * |f x| * |coefC S i x| := fun i =>
    (gr.mul (ga_abs gf)).mul (ga_abs (ga_coefC i))
  have cr2 : ContinuousOn (fun x => rho x * |r2Coef S f x|) (Icc 0 S.xChi1) := by
    refine cr.mul (ContinuousOn.abs ?_)
    unfold r2Coef
    rw [← iteratedDeriv_one (f := S.chi)]
    fun_prop
  have r2zero : ∀ x ≤ S.xChi0, r2Coef S f x = 0 := by
    intro x hx
    have a1 : iteratedDeriv 1 S.chi x = 0 := by
      rcases lt_or_eq_of_le hx with h | h
      · exact iteratedDeriv_chi_left h le_rfl
      · subst h; exact chi_jet_zero_left (S := S) le_rfl (by norm_num)
    have a2 : iteratedDeriv 2 S.chi x = 0 := by
      rcases lt_or_eq_of_le hx with h | h
      · exact iteratedDeriv_chi_left h (by norm_num)
      · subst h; exact chi_jet_zero_left (S := S) (by norm_num) (by norm_num)
    unfold r2Coef
    rw [← iteratedDeriv_one (f := S.chi), a1, a2]; ring
  -- pointwise bound
  have hbd : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |T x| ≤ S2 * (rho x * |r2Coef S f x|) + S1 * (rho x * |f x| * |coefC S 1 x|)
      + S0 * (rho x * |f x| * |coefC S 0 x|) := by
    intro x hx
    have hr := rho_pos' x
    have t2 : |rho x * r2Coef S f x * iteratedDeriv 2 w x| ≤ S2 * (rho x * |r2Coef S f x|) := by
      rcases lt_or_ge x S.xChi0 with hl | hl
      · rw [r2zero x hl.le]; simp
      · rw [abs_mul, abs_mul, abs_of_pos hr]
        have := (hs x ⟨hl, hx.2⟩).2.2.1
        calc rho x * |r2Coef S f x| * |iteratedDeriv 2 w x| ≤ rho x * |r2Coef S f x| * S2 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have t1 : |rho x * f x * coefC S 1 x * iteratedDeriv 1 w x| ≤ S1 * (rho x * |f x| * |coefC S 1 x|) := by
      rcases lt_or_ge x S.xChi0 with hl | hl
      · rw [coef_left hl 1]; simp
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr]
        have := (hs x ⟨hl, hx.2⟩).2.1
        rw [iteratedDeriv_one]
        calc rho x * |f x| * |coefC S 1 x| * |deriv w x| ≤ rho x * |f x| * |coefC S 1 x| * S1 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have t0 : |rho x * f x * coefC S 0 x * iteratedDeriv 0 w x| ≤ S0 * (rho x * |f x| * |coefC S 0 x|) := by
      rcases lt_or_ge x S.xChi0 with hl | hl
      · rw [coef_left hl 0]; simp
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr]
        have := (hs x ⟨hl, hx.2⟩).1
        rw [iteratedDeriv_zero]
        calc rho x * |f x| * |coefC S 0 x| * |w x| ≤ rho x * |f x| * |coefC S 0 x| * S0 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    rw [hpt2 x]
    calc _ ≤ |-(rho x * r2Coef S f x * iteratedDeriv 2 w x) - rho x * f x * coefC S 1 x * iteratedDeriv 1 w x|
          + |rho x * f x * coefC S 0 x * iteratedDeriv 0 w x| := abs_sub _ _
      _ ≤ (|-(rho x * r2Coef S f x * iteratedDeriv 2 w x)| + |rho x * f x * coefC S 1 x * iteratedDeriv 1 w x|)
          + |rho x * f x * coefC S 0 x * iteratedDeriv 0 w x| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by rw [abs_neg]; linarith
  -- integrate
  have iT : IntervalIntegrable T volume 0 S.xChi1 := by
    exact ig2.sub iZ
  have hr2 : ∫ x in (0 : ℝ)..S.xChi1, rho x * |r2Coef S f x| = ∫ x in S.xChi0..S.xChi1, rho x * |r2Coef S f x| := by
    have hs0 : IntervalIntegrable (fun x => rho x * |r2Coef S f x|) volume 0 S.xChi0 :=
      (cr2.mono (Icc_subset_Icc le_rfl hX01)).intervalIntegrable_of_Icc hX0
    have hs1 : IntervalIntegrable (fun x => rho x * |r2Coef S f x|) volume S.xChi0 S.xChi1 :=
      (cr2.mono (Icc_subset_Icc hX0 le_rfl)).intervalIntegrable_of_Icc hX01
    rw [← intervalIntegral.integral_add_adjacent_intervals hs0 hs1]
    have : ∫ x in (0 : ℝ)..S.xChi0, rho x * |r2Coef S f x| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by
        rw [uIcc_of_le hX0] at hx
        simp [r2zero x hx.2]]
      simp
    rw [this, zero_add]
  have ii2 : IntervalIntegrable (fun x => rho x * |r2Coef S f x|) volume 0 S.xChi1 :=
    cr2.intervalIntegrable_of_Icc hX1
  have ii1 := (gc 1).ii hX1
  have ii0 := (gc 0).ii hX1
  have hint := intervalIntegral.integral_mono_on hX1 iT.norm
    ((((ii2.const_mul S2).add (ii1.const_mul S1)).add (ii0.const_mul S0))) hbd
  rw [intervalIntegral.integral_add ((ii2.const_mul S2).add (ii1.const_mul S1)) (ii0.const_mul S0),
    intervalIntegral.integral_add (ii2.const_mul S2) (ii1.const_mul S1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hr2] at hint
  have habs : |∫ x in (0 : ℝ)..S.xChi1, T x| ≤ ∫ x in (0 : ℝ)..S.xChi1, |T x| :=
    intervalIntegral.abs_integral_le_integral_abs hX1
  have k1 := mul_le_mul_of_nonneg_left hK1 s1
  have k0 := mul_le_mul_of_nonneg_left hK0 s0
  have kR := mul_le_mul_of_nonneg_left hKR s2
  have hnorm : ∫ x in (0 : ℝ)..S.xChi1, ‖T x‖ = ∫ x in (0 : ℝ)..S.xChi1, |T x| := by
    simp only [Real.norm_eq_abs]
  rw [hnorm] at hint
  linarith [mul_comm K0 S0, mul_comm K1 S1, mul_comm KR S2]

/-- **`NumMod.SR` for one `j`, derived from `NumModFF`** (`kap`, `kapR`). -/
theorem SR_of_FF {C : ModC} (F : NumModFF S D C) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hf3 : ContDiffOn ℝ 1 D.f3 (Ioo (-1) 61)) (j : Fin 3) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ)
    (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) :
    |ipRho S (pComm S w) (fJ S D j)| ≤ kapV C j 0 * S0 + kapV C j 1 * S1 + kapRV C j * S2 :=
  SR_gen hlo hhi (fJ_contDiffOn hf3 j) (F.kap j 0) (F.kap j 1) (F.kapR j) w S0 S1 S2 S3 h4 hs

/-- info: 'CWFlow.Hairclip.CertRed.SR_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SR_of_FF

end CWFlow.Hairclip.CertRed
