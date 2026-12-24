import CWFlow.Hairclip.ThetaL.Core
import CWFlow.Hairclip.CertRed.Structs
import CWFlow.Hairclip.F3Def.Plug
import CWFlow.Hairclip.SDDef.Lamt
import CWFlow.Hairclip.SDDef.Plug

/-!
# THETA: `theta_of_cert`, the field `NumSpectralR.theta` from the finite certificate `ThetaCert`

Integration by parts (one flux identity): with `F = ρ (v v‴ − (v′ − φ′v) v″)`,
`F′ = ρ v v⁗ − (ρv)″v″`, `F(0) = 0` (`v′(0) = v‴(0) = 0`, `φ′(0) = 0`), `F(X) = 0` (`v = 0` on `[X, ∞)`, `v ∈ C³`), hence
`⟨Lv, v⟩_ρ + (1 − 1/K)‖v″‖²_ρ + ω‖v‖²_ρ = −∫₀^X ℓ ≤ 0`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6

/-- The integration by parts. -/
theorem form_eq (S : Shrinker) {v : ℝ → ℝ} (hv : SpecClass S v) (hb0 : 0 ≤ S.xChi1) (K ω : ℝ) :
    ipRho S (LAt S v) v + (1 - K⁻¹) * normRhoSq S (iteratedDeriv 2 v) + ω * normRhoSq S v
      = -∫ t in (0 : ℝ)..S.xChi1, ellF S K ω v (deriv v) (iteratedDeriv 2 v) t := by
  obtain ⟨Bv, hBv, M4, hM4⟩ := hv.c4
  have hJ := specClass_jet4 hv hBv hM4 hb0
  have hv1 : deriv v 0 = 0 := by
    rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hv.even 1 (by norm_num)
  have hv3 : iteratedDeriv 3 v 0 = 0 := iteratedDeriv_odd_zero hv.even 3 (by norm_num)
  have hbO : S.xChi1 ∈ Ioo (-1 : ℝ) (S.xChi1 + 1) := ⟨by linarith, by linarith⟩
  have hv0b : v S.xChi1 = 0 := hv.supp _ le_rfl
  have hv2b : iteratedDeriv 2 v S.xChi1 = 0 :=
    iteratedDeriv_zero_of_zero_right isOpen_Ioo hv.c3 hbO hv.supp (by norm_num)
  have j0 := hJ.c0; have j1 := hJ.c1; have j2 := hJ.c2; have j3 := hJ.c3
  have cr := continuous_rhoE
  have e1 := continuous_dphiE
  have e2 := continuous_dphi2
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 S.xChi1) → IntervalIntegrable f volume 0 S.xChi1 :=
    fun h => h.intervalIntegrable_of_Icc hb0
  -- `ρ (Lv) v` is integrable
  have hL : IntervalIntegrable (fun x => rho x * LAt S v x * v x) volume 0 S.xChi1 := by
    have h4 : IntervalIntegrable (fun x => iteratedDeriv 4 v x * (-(rho x * v x))) volume 0 S.xChi1 :=
      hJ.i4.mul_continuousOn (by rw [uIcc_of_le hb0]; fun_prop)
    have hr : ContinuousOn (fun x => rho x * (-S.k x ^ 2 * iteratedDeriv 2 v x
        - (5 * S.k x * S.m x + S.q x / 4) * deriv v x
        + (1 / 4 - 3 * S.m x ^ 2 - S.k x * S.p x) * v x) * v x) (Icc 0 S.xChi1) := by fun_prop
    refine (h4.add (ii hr)).congr fun x _ => ?_
    simp only [LAt, Lop, l1, GraphOp.c0]; ring
  have h2 : IntervalIntegrable (fun x => rho x * iteratedDeriv 2 v x ^ 2) volume 0 S.xChi1 := ii (by fun_prop)
  have h0 : IntervalIntegrable (fun x => rho x * v x ^ 2) volume 0 S.xChi1 := ii (by fun_prop)
  have hℓ := ii (ellF_continuousOn (S := S) K ω j0 j1 j2)
  have hflux := integral_eq_of_flux
    (f := fun x => (rho x * LAt S v x * v x + (1 - K⁻¹) * (rho x * iteratedDeriv 2 v x ^ 2)) + ω * (rho x * v x ^ 2))
    (g := fun x => -ellF S K ω v (deriv v) (iteratedDeriv 2 v) x)
    (R := fun x => -(rho x * (v x * iteratedDeriv 3 v x - (deriv v x - dphi x * v x) * iteratedDeriv 2 v x)))
    hb0 Bv (by fun_prop) (by simp [hv1, hv3]) (by simp [hv0b, hv2b])
    (fun x hx hxB => by
      have r0 := EI.hasDerivAt_rho x
      have p1 : HasDerivAt dphi (dphi2 x) x := (E02S.hasDerivAt_dphi x).congr_deriv (dphi2_eq x).symm
      have h := (r0.mul (((hJ.d0 x hx).mul (hJ.d3 x hx hxB)).sub
        (((hJ.d1 x hx).sub (p1.mul (hJ.d0 x hx))).mul (hJ.d2 x hx)))).neg
      refine h.congr_deriv ?_
      simp only [ellF_eq, LAt, Lop, Pi.mul_apply, Pi.sub_apply]
      ring)
    ((hL.add (h2.const_mul _)).add (h0.const_mul _)) hℓ.neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hL.add (h2.const_mul _)) (h0.const_mul _),
    intervalIntegral.integral_add hL (h2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hflux
  exact hflux

theorem continuous_f1 (S : Shrinker) : Continuous (f1 S) :=
  (EI.contDiff_chi S).continuous.mul (K6.continuous_p S)

theorem continuous_f2 (S : Shrinker) : Continuous (f2 S) := by
  have hT : Continuous S.T := S.contDiff_T.continuous
  have hn : Continuous (psi2 S) := by
    unfold psi2 Shrinker.nu
    fun_prop
  exact (EI.contDiff_chi S).continuous.mul hn

/-- **Coercivity from a cell certificate**, for a general table. -/
theorem theta_of_certT {S : Shrinker} {D : SlowData} {K ω : ℝ} {T : RTab} {M : ℕ} (hK : 0 < K) (hM : 1 ≤ M)
    (hY : 0 ≤ T.Y 0 0) (hf3 : Continuous D.f3) (hC : ThetaCertT S D K ω T M) (v : ℝ → ℝ) (hv : SpecClass S v)
    (hp : Perp123 S D v) :
    ipRho S (LAt S v) v + (1 - 1 / K) * normRhoSq S (iteratedDeriv 2 v) ≤ -(ω * normRhoSq S v) := by
  have hb0 := hC.range.1
  obtain ⟨Bv, hBv, M4, hM4⟩ := hv.c4
  have hJ := specClass_jet4 hv hBv hM4 hb0
  have hv1 : deriv v 0 = 0 := by
    rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hv.even 1 (by norm_num)
  have hbO : S.xChi1 ∈ Ioo (-1 : ℝ) (S.xChi1 + 1) := ⟨by linarith, by linarith⟩
  have hv1b : deriv v S.xChi1 = 0 := by
    rw [← iteratedDeriv_one]
    exact iteratedDeriv_zero_of_zero_right isOpen_Ioo hv.c3 hbO hv.supp (by norm_num)
  have h := ell_integral_nonneg hK hC hM hY (continuous_f1 S) (continuous_f2 S) hf3 hJ.c0 hJ.c1 hJ.c2 hJ.d0 hJ.d1
    hv1 (hv.supp _ le_rfl) hv1b hp
  have e := form_eq S hv hb0 K ω
  rw [one_div]
  linarith

/-- **`theta_of_cert`**: the field `theta` of `NumSpectralR S D e02C` (token for token) from the finite certificate. -/
theorem theta_of_cert {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) (hC : ThetaCert S D) :
    ∀ v, SpecClass S v → Perp123 S D v →
      ipRho S (LAt S v) v + (1 - 1 / e02C.thFM) * normRhoSq S (iteratedDeriv 2 v)
        ≤ -(e02C.thOmega * normRhoSq S v) :=
  theta_of_certT (by norm_num [e02C]) (by norm_num) thTab_start hf3 hC

/-- `NumSpectralR` without the field `theta`. -/
structure NumSpectralT (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  proj123 : ∀ v, SpecClass S v → Perp123 S D v → |ipRho S (g0 S D) v| ≤ C.N3P * nrm S v
  g0norm : nrm S (g0 S D) ≤ C.N3E2
  u3res : ∃ u3 : ℝ → ℝ,
    (∀ v, SpecClass S v → ipRho S (LAt S v) D.f3 = ipRho S v u3 + D.lamt * ipRho S v D.f3) ∧
      nrm S u3 ≤ C.EPS1 ∧ |ipRho S u3 (g0 S D)| ≤ C.XU3
  nf12 : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * f1 S x + y2 * f2 S x) ≤ C.NF12 * Real.sqrt (y1 ^ 2 + y2 ^ 2)
  q2lead : ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 →
    ∀ y1 y2 : ℝ,
      y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S) →
      y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S) →
        -(y1 * ipRho S (f1 S) (Drho v)) - y2 * ipRho S (f2 S) (Drho v) ≤ C.MODE2 * normRhoSq S v

/-- `NumSpectralR` from the finite certificate and the remaining fields. -/
theorem numSpectralR_of_cert {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) (hC : ThetaCert S D)
    (h : NumSpectralT S D e02C) : NumSpectralR S D e02C :=
  ⟨theta_of_cert hf3 hC, h.proj123, h.g0norm, h.u3res, h.nf12, h.q2lead⟩

/-- For the concrete slow data of `hairclip_blowupPi2` the continuity of `f₃` is a theorem: no further hypothesis. -/
theorem theta_of_cert_slow {S : Shrinker} {f3 : ℝ → ℝ} (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC : ThetaCert S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData) :
    ∀ v, SpecClass S v → Perp123 S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData v →
      ipRho S (LAt S v) v + (1 - 1 / e02C.thFM) * normRhoSq S (iteratedDeriv 2 v)
        ≤ -(e02C.thOmega * normRhoSq S v) :=
  theta_of_cert (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).f3_cont hC

/-- info: 'CWFlow.Hairclip.ThetaL.theta_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta_of_cert
/-- info: 'CWFlow.Hairclip.ThetaL.numSpectralR_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numSpectralR_of_cert
/-- info: 'CWFlow.Hairclip.ThetaL.theta_of_cert_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta_of_cert_slow

end CWFlow.Hairclip.ThetaL
