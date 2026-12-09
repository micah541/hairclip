import CWFlow.Hairclip.Flux3.K0Base

/-!
# W1C F5: flux lemma v2 (a), one time — `k0_of_pt : k0_of_pt_statement`

`flux2_lemma_v44.tex` Lemma `F:lem:flux` (a), in the certificate's form (`flux2_forms.py` (b), `flux2_coef.py` #6,
`flux2_assemble.py:62–67`):

1. **Identity** (pointwise, every `x`): `W v orRest = Q + W g (ζ²E w) + (κ g g″)′-integrand`, where
   `Q = W(pc20 g″g + pc21 g″g′ + pc10 g′g + pc00 g²)` at `J = 1 − c`, `J′ = −c′`, `C_eff = 7km + q/4 − (aQ_u + bC_u)`,
   `E = c₀′ + aE_A′ + bE_B′`, `κ = 4Wζζ′J` (`Qf_identity`). This is the single integration by parts of the moved
   monomial `4Wζζ′J g g‴` with the `(2,1)` pair kept (`∫κgg‴ = −∫κ′gg″ − ∫κg′g″`).
2. **The boundary term vanishes**: `κ g g″` is `0` at `57` (`ζ′(57) = 0`) and at `60` (`ζ(60) = 0`) (`int_Dt`).
3. **Pairs**: `|pc_ab| ≤ Γ_ab` (one-sided for `(0,0)`) from `FluxShellNum` on the ranges `|J − 1| ≤ c`, `|J′| ≤ c₁`,
   `|aQ_u + bC_u| ≤ mTb`; weighted Cauchy–Schwarz; `N_l ≤ N̄_l`; AM–GM with `3/4, 3/4, 1/2` (`int_Q_le`).
4. **`w` term**: `|ζ²E| ≤ c₀p + 2ā·EA1`, `‖w‖_W ≤ ½ω_W` (`int_Wt_le`).
5. **`N_low` term**: `(Wζv)′ = W(ζ²g′ + ϰ₂-fn·g)`, `|N_low| ≤ (d₀₁₀ + d₁₁₀s₁)|g″| + (d₁₀₀ + d₂₀₀s₁ + d₃₀₀s₁²)|g′|
   + A₁|g| + A₀|w|` (`EI.abs_Nlow_le`), Cauchy–Schwarz and Minkowski (`int_nl_le`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Flux2 CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6.NumK6

namespace K0

section defs

variable (S : Shrinker) (D : SlowData) (α a b : ℝ) (w : ℝ → ℝ)

/-- `J = j = 1 − c`. -/
def Jf (x : ℝ) : ℝ := 1 - cAt S D α w x
/-- `J′ = −c′`. -/
def Jpf (x : ℝ) : ℝ := -deriv (cAt S D α w) x
/-- `C_eff = 7km + q/4 − (aQ_u + bC_u)`. -/
def Cef (x : ℝ) : ℝ := ccH S x - (a * Qu S D α w x + b * Cu S D α w x)
/-- `E = c₀′ + aE_A′ + bE_B′`. -/
def Ef (x : ℝ) : ℝ := c0x' S x + (a * deriv (EAx S D α w) x + b * deriv (EBx S D α w) x)
/-- `κ = 4Wζζ′J`. -/
def kapf (x : ℝ) : ℝ := 4 * wW x * zeta x * zj 1 x * Jf S D α w x
/-- `κ′` (with `W′ = −ψ′W`). -/
def kapDf (x : ℝ) : ℝ :=
  4 * ((-(dpsi x * wW x)) * zeta x * zj 1 x + wW x * zj 1 x * zj 1 x + wW x * zeta x * zj 2 x) * Jf S D α w x
    + 4 * wW x * zeta x * zj 1 x * Jpf S D α w x
/-- The four reduced level-0 pairs. -/
def Q20 (x : ℝ) : ℝ := wW x * pc20 x (Jf S D α w x) (Jpf S D α w x) * gj w 2 x * gj w 0 x
def Q21 (x : ℝ) : ℝ := wW x * pc21 x (Jf S D α w x) * gj w 2 x * gj w 1 x
def Q10 (x : ℝ) : ℝ := wW x * pc10 S x (Jf S D α w x) (Jpf S D α w x) * gj w 1 x * gj w 0 x
def Q00 (x : ℝ) : ℝ :=
  wW x * pc00 S x (Jf S D α w x) (Jpf S D α w x) (Cef S D α a b w x) * gj w 0 x * gj w 0 x
/-- The `w` term. -/
def Wtf (x : ℝ) : ℝ := wW x * gj w 0 x * (zeta x ^ 2 * Ef S D α a b w x * w x)
/-- The total derivative `(κ g g″)′`. -/
def Dtf (x : ℝ) : ℝ :=
  kapDf S D α w x * gj w 0 x * gj w 2 x + kapf S D α w x * (gj w 1 x * gj w 2 x + gj w 0 x * gj w 3 x)

end defs

/-- **The pointwise identity** (every `x`; `flux2_forms.py` (a1), (b), checked there by sympy). -/
theorem Qf_identity (S : Shrinker) (D : SlowData) (α a b : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    wW x * vOf w x * orRest S D α a b w x
      = Q20 S D α w x + Q21 S D α w x + Q10 S D α w x + Q00 S D α a b w x + Wtf S D α a b w x
        + Dtf S D α w x := by
  have hv : vOf w x = zeta x * gj w 0 x := by simp [vOf, gj]
  rw [hv]
  unfold orRest commG commL1 K3 K4 Q20 Q21 Q10 Q00 Wtf Dtf kapf kapDf Jf Jpf Cef Ef pc20 pc21 pc10 pc00
  ring

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {FC : Flux2Consts} {α a b : ℝ} {w : ℝ → ℝ}

theorem hasDerivAt_gj (hr : EIReg D B w) {x : ℝ} (hx : x ∈ EI.O61) {j : ℕ} (hj : j < 3) :
    HasDerivAt (gj w j) (gj w (j + 1) x) x :=
  EI.hasDerivAt_wj hr hx (j := j + 1) (by omega)

theorem cont_gj (hr : EIReg D B w) {j : ℕ} (hj : j ≤ 3) : ContinuousOn (gj w j) IOR :=
  (EI.continuousOn_wj hr (j := j + 1) (by omega)).mono (fun x hx => IOR_sub_O61 hx)

theorem cont_zj {j : ℕ} (hj : j ≤ 3) : ContinuousOn (zj j) IOR := (EI.continuous_zj hj).continuousOn

theorem cont_zeta : ContinuousOn zeta IOR := EI.contDiff_zetaL0.continuous.continuousOn

theorem cont_W : ContinuousOn wW IOR := K6.continuous_wW.continuousOn

theorem cont_dpsi : ContinuousOn dpsi IOR := K6.continuous_dpsi.continuousOn

theorem cont_w (hr : EIReg D B w) : ContinuousOn w IOR := by
  simpa using (EI.continuousOn_wj hr (j := 0) (by norm_num)).mono (fun x hx => IOR_sub_O61 hx)

/-- `J`, `J′` are continuous on `OR`. -/
theorem cont_J (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (Jf S D α w) IOR ∧ ContinuousOn (Jpf S D α w) IOR := by
  obtain ⟨c1, c2⟩ := cont_cAt_OR hS hP
  refine ⟨continuousOn_const.sub c1, ?_⟩
  refine (c2.neg).congr fun x hx => ?_
  simp only [Jpf, deriv_cAt_OR hS hP hx, Pi.neg_apply]

theorem cont_Ce (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (Cef S D α a b w) IOR := by
  have hal : ∀ x ∈ IOR, 1 - S.k x * uOf D α w x ≠ 0 := fun x hx => alw_ne hS hP hx
  have cw := cont_w hP.reg
  have := EIMod.continuous_k S; have := EIMod.continuous_m S; have := EIMod.continuous_q S
  have := EIMod.continuous_cosTh S; have := EIMod.continuous_u0 D α
  unfold Cef Qu Cu uOf ccH
  fun_prop (disch := (intro x hx; exact hal x hx))

theorem cont_E (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (Ef S D α a b w) IOR := by
  obtain ⟨cA, cB⟩ := cont_EAB_OR hS hP
  have cc := (EI.continuous_c0x' S).continuousOn (s := IOR)
  have h : ContinuousOn (fun x => c0x' S x + (a * EIMod.EA1x S D α w x + b * EIMod.EB1x S D α w x)) IOR := by
    fun_prop
  refine h.congr fun x hx => ?_
  obtain ⟨e1, e2⟩ := deriv_EAx_OR hS hP hx
  simp only [Ef, e1, e2]

/-! ### Step 2: the boundary term -/

theorem zeta_OR1 : zeta xOR1 = 0 := by
  unfold zeta; simp

theorem zj1_OR0 : zj 1 xOR0 = 0 :=
  EI.zj_Z1 le_rfl (by norm_num) ⟨by norm_num [xIR1, xOR0], le_rfl⟩

theorem hasDerivAt_F (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    HasDerivAt (fun y => kapf S D α w y * gj w 0 y * gj w 2 y) (Dtf S D α w x) x := by
  have hr := hP.reg
  have hO := IOR_sub_O61 hx
  have hW := K6.hasDerivAt_wW x
  have hz := EI.hasDerivAt_zetaL0 x
  have hz1 := EI.hasDerivAt_zj (j := 1) (by norm_num) x
  have hJ : HasDerivAt (Jf S D α w) (Jpf S D α w x) x := by
    have h := (hasDerivAt_cAt_OR hS hP hx).const_sub 1
    unfold Jpf; rw [deriv_cAt_OR hS hP hx]; exact h
  have hk : HasDerivAt (kapf S D α w) (kapDf S D α w x) x := by
    have h := (((hW.const_mul 4).mul hz).mul hz1).mul hJ
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_deriv ?_
    · simp only [kapf, Pi.mul_apply]
    · simp only [kapDf, Pi.mul_apply]; ring
  have h0 := hasDerivAt_gj hr hO (j := 0) (by norm_num)
  have h2 := hasDerivAt_gj hr hO (j := 2) (by norm_num)
  refine ((hk.mul h0).mul h2).congr_deriv ?_
  simp only [Dtf, Pi.mul_apply]; ring

theorem int_Dt (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ∫ x in xOR0..xOR1, Dtf S D α w x = 0 := by
  have hr := hP.reg
  obtain ⟨cJ, cJp⟩ := cont_J hS hP
  have cD : ContinuousOn (Dtf S D α w) IOR := by
    have := cont_gj hr (j := 0) (by norm_num); have := cont_gj hr (j := 1) (by norm_num)
    have := cont_gj hr (j := 2) (by norm_num); have := cont_gj hr (j := 3) le_rfl
    have := cont_zj (j := 1) (by norm_num); have := cont_zj (j := 2) (by norm_num)
    have := cont_zeta; have := cont_W; have := cont_dpsi
    unfold Dtf kapDf kapf; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (f := fun y => kapf S D α w y * gj w 0 y * gj w 2 y)
    (fun x hx => hasDerivAt_F hS hP (by rwa [uIcc_of_le hOR] at hx)) (cD.intervalIntegrable_of_Icc hOR)]
  simp only [kapf, zeta_OR1, zj1_OR0]; ring

/-! ### Step 3: the pairs -/

theorem J_range (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |Jf S D α w x - 1| ≤ FSL.t_c ∧ |Jpf S D α w x| ≤ c1F := by
  refine ⟨?_, ?_⟩
  · have : Jf S D α w x - 1 = -cAt S D α w x := by simp [Jf]
    rw [this, abs_neg]; exact cAt_bound hS hP hx
  · simp only [Jpf, abs_neg, deriv_cAt_OR hS hP hx]; exact cS'_bound hS hP hx

theorem iiWsq {f : ℝ → ℝ} (hf : ContinuousOn f IOR) :
    IntervalIntegrable (fun x => wW x * f x ^ 2) volume xOR0 xOR1 :=
  ii_W_sq_of_continuousOn hOR cont_W hf

/-- One pair: `∫ Wκfg ≤ K‖f‖‖g‖`. -/
theorem pair_le {κ f g : ℝ → ℝ} {K : ℝ} (hκ : ∀ x ∈ IOR, |κ x| ≤ K) (hf : ContinuousOn f IOR)
    (hg : ContinuousOn g IOR) (hκi : IntervalIntegrable (fun x => wW x * κ x * f x * g x) volume xOR0 xOR1) :
    ∫ x in xOR0..xOR1, wW x * κ x * f x * g x
      ≤ K * (wl2 wW xOR0 xOR1 f * wl2 wW xOR0 xOR1 g) :=
  integral_W_coef_mul_le_of_ii hOR wW_nonneg_OR hκ (iiWsq hf) (iiWsq hg)
    (ii_W_abs_mul hOR wW_nonneg_OR (((cont_W.mul hf).mul hg).intervalIntegrable_of_Icc hOR)) hκi

theorem NOR_eq (w : ℝ → ℝ) (l : ℕ) : U1P.NOR w l = wl2 wW xOR0 xOR1 (gj w l) := rfl

theorem lits_nonneg : 0 ≤ FSL.G00 ∧ 0 ≤ FSL.G10 ∧ 0 ≤ FSL.G20 ∧ 0 ≤ FSL.G21 ∧ 0 ≤ FSL.kap2 ∧
    0 ≤ FSL.t_d010 ∧ 0 ≤ FSL.t_d100 ∧ 0 ≤ FSL.t_d200 ∧ 0 ≤ FSL.t_d110 ∧ 0 ≤ FSL.t_d300 ∧
    0 ≤ FSL.t_A0 ∧ 0 ≤ FSL.t_A1 ∧ 0 ≤ FSL.c0p ∧ 0 ≤ FSL.t_EA1 ∧ 0 ≤ s1F := by
  unfold FSL.G00 FSL.G10 FSL.G20 FSL.G21 FSL.kap2 FSL.t_d010 FSL.t_d100 FSL.t_d200 FSL.t_d110 FSL.t_d300
    FSL.t_A0 FSL.t_A1 FSL.c0p FSL.t_EA1 s1F
  norm_num

theorem int_Q_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K0Arith FC) :
    ∫ x in xOR0..xOR1, (Q20 S D α w x + Q21 S D α w x + Q10 S D α w x + Q00 S D α a b w x)
      ≤ kap0F 0 * FC.N0bar ^ 2 + kap0F 1 * FC.N1bar ^ 2 + kap0F 2 * FC.N2bar ^ 2 := by
  have hr := hP.reg
  obtain ⟨cJ, cJp⟩ := cont_J hS hP
  have cCe := cont_Ce hS hP
  have g0 := cont_gj hr (j := 0) (by norm_num); have g1 := cont_gj hr (j := 1) (by norm_num)
  have g2 := cont_gj hr (j := 2) (by norm_num)
  have z1 := cont_zj (j := 1) (by norm_num); have z2 := cont_zj (j := 2) (by norm_num)
  have z3 := cont_zj (j := 3) le_rfl
  have cz := cont_zeta; have cW := cont_W; have cp := cont_dpsi
  have ck := (EIMod.continuous_k S).continuousOn (s := IOR)
  -- continuity / integrability of the four pairs
  have c20 : ContinuousOn (fun x => pc20 x (Jf S D α w x) (Jpf S D α w x)) IOR := by unfold pc20; fun_prop
  have c21 : ContinuousOn (fun x => pc21 x (Jf S D α w x)) IOR := by unfold pc21; fun_prop
  have c10 : ContinuousOn (fun x => pc10 S x (Jf S D α w x) (Jpf S D α w x)) IOR := by unfold pc10; fun_prop
  have i20 : IntervalIntegrable (Q20 S D α w) volume xOR0 xOR1 := by
    unfold Q20; exact ContinuousOn.intervalIntegrable_of_Icc hOR (by fun_prop)
  have i21 : IntervalIntegrable (Q21 S D α w) volume xOR0 xOR1 := by
    unfold Q21; exact ContinuousOn.intervalIntegrable_of_Icc hOR (by fun_prop)
  have i10 : IntervalIntegrable (Q10 S D α w) volume xOR0 xOR1 := by
    unfold Q10; exact ContinuousOn.intervalIntegrable_of_Icc hOR (by fun_prop)
  have i00 : IntervalIntegrable (Q00 S D α a b w) volume xOR0 xOR1 := by
    have e : Q00 S D α a b w = fun x =>
        wW x * (zeta x * zj 3 x * Jpf S D α w x + S.k x ^ 2 * zeta x * zj 2 x + zeta x * zj 1 x * Cef S D α a b w x)
          * gj w 0 x * gj w 0 x + (wW x * zeta x * Jf S D α w x * gj w 0 x * gj w 0 x) * zj 4 x := by
      funext x; unfold Q00 pc00; ring
    rw [e]; exact EIJoin.ii_lin hOR (by fun_prop) (by fun_prop) (EIJoin.zj4_ii hr hOR)
  -- the pair bounds
  have hN0 := hP.nbar.1; have hN1 := hP.nbar.2.1; have hN2 := hP.nbar.2.2
  rw [NOR_eq] at hN0 hN1 hN2
  set N0 := wl2 wW xOR0 xOR1 (gj w 0); set N1 := wl2 wW xOR0 xOR1 (gj w 1)
  set N2 := wl2 wW xOR0 xOR1 (gj w 2)
  have n0 : 0 ≤ N0 := wl2_nonneg _ _ _ _; have n1 : 0 ≤ N1 := wl2_nonneg _ _ _ _
  have n2 : 0 ≤ N2 := wl2_nonneg _ _ _ _
  obtain ⟨G00n, G10n, G20n, G21n, -⟩ := lits_nonneg
  have b20 : ∫ x in xOR0..xOR1, Q20 S D α w x ≤ FSL.G20 * (N2 * N0) := by
    refine pair_le (κ := fun x => pc20 x (Jf S D α w x) (Jpf S D α w x)) (fun x hx => ?_) g2 g0 i20
    obtain ⟨h1, h2⟩ := J_range hS hP hx
    exact hS.G20 x hx _ _ h1 h2
  have b21 : ∫ x in xOR0..xOR1, Q21 S D α w x ≤ FSL.G21 * (N2 * N1) := by
    refine pair_le (κ := fun x => pc21 x (Jf S D α w x)) (fun x hx => ?_) g2 g1 i21
    exact hS.G21 x hx _ (J_range hS hP hx).1
  have b10 : ∫ x in xOR0..xOR1, Q10 S D α w x ≤ FSL.G10 * (N1 * N0) := by
    refine pair_le (κ := fun x => pc10 S x (Jf S D α w x) (Jpf S D α w x)) (fun x hx => ?_) g1 g0 i10
    obtain ⟨h1, h2⟩ := J_range hS hP hx
    exact hS.G10 x hx _ _ h1 h2
  have b00 : ∫ x in xOR0..xOR1, Q00 S D α a b w x ≤ FSL.G00 * N0 ^ 2 := by
    have hpt : ∀ x ∈ IOR, Q00 S D α a b w x ≤ FSL.G00 * (wW x * gj w 0 x ^ 2) := by
      intro x hx
      obtain ⟨h1, h2⟩ := J_range hS hP hx
      have hm := mT_bound hS hP hx
      have hG := hS.G00 x hx _ _ h1 h2 _ hm
      have hc : Cef S D α a b w x = ccH S x - (a * Qu S D α w x + b * Cu S D α w x) := rfl
      unfold Q00; rw [hc]
      have hW0 : 0 ≤ wW x * gj w 0 x ^ 2 := mul_nonneg (wW_pos x).le (sq_nonneg _)
      calc wW x * pc00 S x (Jf S D α w x) (Jpf S D α w x) (ccH S x - (a * Qu S D α w x + b * Cu S D α w x))
            * gj w 0 x * gj w 0 x
          = pc00 S x (Jf S D α w x) (Jpf S D α w x) (ccH S x - (a * Qu S D α w x + b * Cu S D α w x))
            * (wW x * gj w 0 x ^ 2) := by ring
        _ ≤ FSL.G00 * (wW x * gj w 0 x ^ 2) := mul_le_mul_of_nonneg_right hG hW0
    have hmono := intervalIntegral.integral_mono_on hOR i00 ((iiWsq g0).const_mul FSL.G00) hpt
    rw [intervalIntegral.integral_const_mul, ← wl2_sq hOR wW_nonneg_OR] at hmono
    exact hmono
  rw [intervalIntegral.integral_add ((i20.add i21).add i10) i00, intervalIntegral.integral_add (i20.add i21) i10,
    intervalIntegral.integral_add i20 i21]
  -- numbers: N ≤ N̄ and AM–GM
  obtain ⟨hN0n, hN1n, hN2n, -⟩ := hA
  have m20 : N2 * N0 ≤ FC.N2bar * FC.N0bar := mul_le_mul hN2 hN0 n0 hN2n
  have m21 : N2 * N1 ≤ FC.N2bar * FC.N1bar := mul_le_mul hN2 hN1 n1 hN2n
  have m10 : N1 * N0 ≤ FC.N1bar * FC.N0bar := mul_le_mul hN1 hN0 n0 hN1n
  have m00 : N0 ^ 2 ≤ FC.N0bar ^ 2 := pow_le_pow_left₀ n0 hN0 2
  have y20 := mul_le_young FC.N2bar FC.N0bar (ε := 3 / 4) (by norm_num)
  have y21 := mul_le_young FC.N2bar FC.N1bar (ε := 1 / 2) (by norm_num)
  have y10 := mul_le_young FC.N1bar FC.N0bar (ε := 3 / 4) (by norm_num)
  have e : kap0F 0 * FC.N0bar ^ 2 + kap0F 1 * FC.N1bar ^ 2 + kap0F 2 * FC.N2bar ^ 2
      = FSL.G20 * (3 / 4 / 2 * FC.N2bar ^ 2 + 1 / (2 * (3 / 4)) * FC.N0bar ^ 2)
        + FSL.G21 * (1 / 2 / 2 * FC.N2bar ^ 2 + 1 / (2 * (1 / 2)) * FC.N1bar ^ 2)
        + FSL.G10 * (3 / 4 / 2 * FC.N1bar ^ 2 + 1 / (2 * (3 / 4)) * FC.N0bar ^ 2)
        + FSL.G00 * FC.N0bar ^ 2 := by
    simp only [kap0F]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (m20.trans y20) G20n
  have := mul_le_mul_of_nonneg_left (m21.trans y21) G21n
  have := mul_le_mul_of_nonneg_left (m10.trans y10) G10n
  have := mul_le_mul_of_nonneg_left m00 G00n
  linarith

/-! ### Step 4: the `w` term -/

theorem wl2_w_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    wl2 wW xOR0 xOR1 w ≤ 1 / 2 * FSL.omW := by
  obtain ⟨hom, hom0, -⟩ := fsl_facts
  have cw := cont_w hP.reg
  refine wl2_le_of_sq_le (by linarith) ?_
  have hpt : ∀ x ∈ IOR, wW x * w x ^ 2 ≤ 1 / 4 * wW x := by
    intro x hx
    have hw := hP.box.Bd.2 x ⟨le_trans (by norm_num [xOR0]) hx.1, hx.2⟩
    have : w x ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hw 2; rw [sq_abs] at this; linarith
    have hW := (wW_pos x).le
    nlinarith
  have hmono := intervalIntegral.integral_mono_on hOR (iiWsq cw)
    ((cont_W.intervalIntegrable_of_Icc hOR).const_mul (1 / 4)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have h2 := hS.omW2
  nlinarith [hmono]

theorem int_Wt_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K0Arith FC) :
    ∫ x in xOR0..xOR1, Wtf S D α a b w x
      ≤ FC.N0bar * (1 / 2) * FSL.omW * (FSL.c0p + 2 * 1e-6 * FSL.t_EA1) := by
  have hr := hP.reg
  have g0 := cont_gj hr (j := 0) (by norm_num)
  have cE := cont_E hS hP
  have cw := cont_w hr
  have cz := cont_zeta
  have cF : ContinuousOn (fun x => zeta x ^ 2 * Ef S D α a b w x * w x) IOR := by fun_prop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc0, hEA, -⟩ := lits_nonneg
  set K := FSL.c0p + 2 * 1e-6 * FSL.t_EA1 with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hpt : ∀ x ∈ IOR, |zeta x ^ 2 * Ef S D α a b w x * w x| ≤ K * |w x| := by
    intro x hx
    have hz : |zeta x ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := EIMod.abs_zeta_le x
      nlinarith [abs_nonneg (zeta x), sq_abs (zeta x)]
    have hE : |Ef S D α a b w x| ≤ K := by
      unfold Ef
      have h1 : |c0x' S x| ≤ FSL.c0p := by rw [EI.c0x'_eq]; exact hS.c0p x hx
      exact (abs_add_le _ _).trans (add_le_add h1 (EAB_bound hS hP hx))
    rw [abs_mul, abs_mul]
    calc |zeta x ^ 2| * |Ef S D α a b w x| * |w x| ≤ 1 * K * |w x| := by gcongr
      _ = K * |w x| := by ring
  have hwl := wl2_le_mul_of_abs_le hOR wW_nonneg_OR hK0 hpt (iiWsq cF) (iiWsq cw)
  have hcs := abs_integral_W_mul_le hOR wW_nonneg_OR (iiWsq g0) (iiWsq cF)
    (((cont_W.mul g0).mul cF).intervalIntegrable_of_Icc hOR)
  have e : ∫ x in xOR0..xOR1, Wtf S D α a b w x
      = ∫ x in xOR0..xOR1, wW x * gj w 0 x * (zeta x ^ 2 * Ef S D α a b w x * w x) := rfl
  rw [e]
  have hN0 := hP.nbar.1; rw [NOR_eq] at hN0
  have hw := wl2_w_le hS hP
  have n0 : 0 ≤ wl2 wW xOR0 xOR1 (gj w 0) := wl2_nonneg _ _ _ _
  have nF : 0 ≤ wl2 wW xOR0 xOR1 (fun x => zeta x ^ 2 * Ef S D α a b w x * w x) := wl2_nonneg _ _ _ _
  have hN0b : 0 ≤ FC.N0bar := hA.1
  calc _ ≤ |∫ x in xOR0..xOR1, wW x * gj w 0 x * (zeta x ^ 2 * Ef S D α a b w x * w x)| := le_abs_self _
    _ ≤ wl2 wW xOR0 xOR1 (gj w 0) * wl2 wW xOR0 xOR1 (fun x => zeta x ^ 2 * Ef S D α a b w x * w x) := hcs
    _ ≤ FC.N0bar * (K * (1 / 2 * FSL.omW)) :=
        mul_le_mul hN0 (hwl.trans (mul_le_mul_of_nonneg_left hw hK0)) nF hN0b
    _ = FC.N0bar * (1 / 2) * FSL.omW * K := by ring

/-! ### Step 5: the `N_low` term -/

/-- `(Wζv)′ = W(ζ²g′ + ϰ₂-fn·g)` on `OR`. -/
theorem deriv_Wzv_OR (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    deriv (fun y => wW y * zeta y * vOf w y) x = wW x * (zeta x ^ 2 * gj w 1 x + kap2 x * gj w 0 x) := by
  rw [EI.deriv_Wzv hP.reg (IOR_sub_O61 hx)]
  simp only [cutoffDer, EI.vd1, vOf, kap2, gj, zj]
  simp only [Nat.reduceAdd, zero_add, iteratedDeriv_one]
  ring

/-- `|N_low| ≤ R` pointwise on `OR` (`EI.abs_Nlow_le`). -/
def Rf (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (FSL.t_d010 + FSL.t_d110 * s1F) * |gj w 2 x| + (FSL.t_d100 + FSL.t_d200 * s1F + FSL.t_d300 * s1F ^ 2) * |gj w 1 x|
    + FSL.t_A1 * |gj w 0 x| + FSL.t_A0 * |w x|

theorem abs_Nlow_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |NlowAt S D α w x| ≤ Rf w x := by
  rw [EI.NlowAt_eq_u0d]
  have hb := hP.box
  have hxF := IOR_sub_IR1 hx
  have hu0 : u0d D α x 0 = u0 D α x := by simp [u0d]
  have h := EI.abs_Nlow_le (k := S.k x) (m := S.m x) (p := S.p x) (q := S.q x) (u0 := u0d D α x 0)
    (a1 := u0d D α x 1) (a2 := u0d D α x 2) (a3 := u0d D α x 3) (a4 := u0d D α x 4) (w0 := w x)
    (w1 := deriv w x) (w2 := iteratedDeriv 2 w x) (w3 := iteratedDeriv 3 w x)
    (s := s1F) (D010 := FSL.t_d010) (D100 := FSL.t_d100) (D200 := FSL.t_d200)
    (D110 := FSL.t_d110) (D300 := FSL.t_d300) (A0b := FSL.t_A0) (A1b := FSL.t_A1)
    (hS.t_d010 x hx α _ _ (bF hP hx)) (hS.t_d100 x hx α _ _ (bF hP hx)) (hS.t_d200 x hx α _ _ (bF hP hx))
    (hS.t_d110 x hx α _ _ (bF hP hx)) (hS.t_d300 x hx α _ _ (bF hP hx))
    (hP.be x hx).2
    (fun t ht => by rw [hu0]; exact al_ne_OR hS hP hx ht)
    (fun t ht => hS.t_A0 x hx α t (deriv w x) (EI.boxF_of_EIBox hb hxF ht le_rfl))
    (fun t ht => by
      have := hS.t_A1 x hx α 0 t (EI.boxF_of_EIBox hb hxF (by simp) ht)
      simpa [atB] using this)
  have e2 : iteratedDeriv 2 w x = gj w 1 x := rfl
  have e3 : iteratedDeriv 3 w x = gj w 2 x := rfl
  have e1 : deriv w x = gj w 0 x := by simp [gj]
  unfold Rf
  rw [← e2, ← e3, ← e1]
  linarith

theorem int_nl_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K0Arith FC) :
    -(∫ x in xOR0..xOR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)
      ≤ (FC.N1bar + FSL.kap2 * FC.N0bar) *
        ((FSL.t_d010 + FSL.t_d110 * s1F) * FC.N2bar
          + (FSL.t_d100 + FSL.t_d200 * s1F + FSL.t_d300 * s1F ^ 2) * FC.N1bar
          + FSL.t_A1 * FC.N0bar + FSL.t_A0 * (1 / 2) * FSL.omW) := by
  have hr := hP.reg
  have g0 := cont_gj hr (j := 0) (by norm_num); have g1 := cont_gj hr (j := 1) (by norm_num)
  have g2 := cont_gj hr (j := 2) (by norm_num)
  have cw := cont_w hr
  have cz := cont_zeta; have cz1 := cont_zj (j := 1) (by norm_num); have cp := cont_dpsi
  have cN := (nlow_reg_OR hS hP).1
  set h : ℝ → ℝ := fun x => zeta x ^ 2 * gj w 1 x + kap2 x * gj w 0 x with hh
  have ch : ContinuousOn h IOR := by simp only [hh, kap2]; fun_prop
  have e : ∫ x in xOR0..xOR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x
      = ∫ x in xOR0..xOR1, wW x * h x * NlowAt S D α w x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hOR] at hx
    simp only [hh, deriv_Wzv_OR hP hx]
  rw [e]
  have hcs := abs_integral_W_mul_le hOR wW_nonneg_OR (iiWsq ch) (iiWsq cN)
    (((cont_W.mul ch).mul cN).intervalIntegrable_of_Icc hOR)
  obtain ⟨-, -, -, -, hk2, hd010, hd100, hd200, hd110, hd300, hA0, hA1, -, -, hs1⟩ := lits_nonneg
  obtain ⟨hN0n, hN1n, hN2n, -⟩ := hA
  have hN0 := hP.nbar.1; have hN1 := hP.nbar.2.1; have hN2 := hP.nbar.2.2
  rw [NOR_eq] at hN0 hN1 hN2
  -- ‖h‖ ≤ N₁ + ϰ₂ N₀
  have ch1 : ContinuousOn (fun x => zeta x ^ 2 * gj w 1 x) IOR := by fun_prop
  have ch0 : ContinuousOn (fun x => kap2 x * gj w 0 x) IOR := by unfold kap2; fun_prop
  have hhn : wl2 wW xOR0 xOR1 h ≤ FC.N1bar + FSL.kap2 * FC.N0bar := by
    have m := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W ch1 ch0
    have a1 : wl2 wW xOR0 xOR1 (fun x => zeta x ^ 2 * gj w 1 x) ≤ 1 * wl2 wW xOR0 xOR1 (gj w 1) := by
      refine wl2_le_mul_of_abs_le hOR wW_nonneg_OR zero_le_one (fun x _ => ?_) (iiWsq ch1) (iiWsq g1)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), one_mul]
      have := EIMod.abs_zeta_le x
      have hz2 : zeta x ^ 2 ≤ 1 := by nlinarith [abs_nonneg (zeta x), sq_abs (zeta x)]
      exact mul_le_of_le_one_left (abs_nonneg _) hz2
    have a0 : wl2 wW xOR0 xOR1 (fun x => kap2 x * gj w 0 x) ≤ FSL.kap2 * wl2 wW xOR0 xOR1 (gj w 0) := by
      refine wl2_le_mul_of_abs_le hOR wW_nonneg_OR hk2 (fun x hx => ?_) (iiWsq ch0) (iiWsq g0)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS.kap2 x hx) (abs_nonneg _)
    calc wl2 wW xOR0 xOR1 h ≤ _ := m
      _ ≤ 1 * wl2 wW xOR0 xOR1 (gj w 1) + FSL.kap2 * wl2 wW xOR0 xOR1 (gj w 0) := add_le_add a1 a0
      _ ≤ FC.N1bar + FSL.kap2 * FC.N0bar := by nlinarith
  -- ‖N_low‖ ≤ …
  set c2 := FSL.t_d010 + FSL.t_d110 * s1F
  set c1 := FSL.t_d100 + FSL.t_d200 * s1F + FSL.t_d300 * s1F ^ 2
  have hc2 : 0 ≤ c2 := add_nonneg hd010 (mul_nonneg hd110 hs1)
  have hc1 : 0 ≤ c1 := add_nonneg (add_nonneg hd100 (mul_nonneg hd200 hs1)) (mul_nonneg hd300 (pow_nonneg hs1 2))
  have cR2 : ContinuousOn (fun x => c2 * |gj w 2 x|) IOR := by fun_prop
  have cR1 : ContinuousOn (fun x => c1 * |gj w 1 x|) IOR := by fun_prop
  have cR0 : ContinuousOn (fun x => FSL.t_A1 * |gj w 0 x|) IOR := by fun_prop
  have cRw : ContinuousOn (fun x => FSL.t_A0 * |w x|) IOR := by fun_prop
  have cR : ContinuousOn (Rf w) IOR := by unfold Rf; fun_prop
  have hNR : wl2 wW xOR0 xOR1 (NlowAt S D α w) ≤ wl2 wW xOR0 xOR1 (Rf w) := by
    refine wl2_le_of_abs_le hOR wW_nonneg_OR (fun x hx => ?_) (iiWsq cN) (iiWsq cR)
    have h0 : 0 ≤ Rf w x := by
      have := mul_nonneg hc2 (abs_nonneg (gj w 2 x)); have := mul_nonneg hc1 (abs_nonneg (gj w 1 x))
      have := mul_nonneg hA1 (abs_nonneg (gj w 0 x)); have := mul_nonneg hA0 (abs_nonneg (w x))
      unfold Rf; linarith
    rw [abs_of_nonneg h0]; exact abs_Nlow_OR hS hP hx
  have hR : wl2 wW xOR0 xOR1 (Rf w)
      ≤ c2 * FC.N2bar + c1 * FC.N1bar + FSL.t_A1 * FC.N0bar + FSL.t_A0 * (1 / 2 * FSL.omW) := by
    have m1 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd (cadd cR2 cR1) cR0) cRw
    have m2 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd cR2 cR1) cR0
    have m3 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W cR2 cR1
    rw [EI.wl2_cabs hc2] at m3; rw [EI.wl2_cabs hc1] at m3
    rw [EI.wl2_cabs hA1] at m2; rw [EI.wl2_cabs hA0] at m1
    have hw := wl2_w_le hS hP
    have e : Rf w = fun x => c2 * |gj w 2 x| + c1 * |gj w 1 x| + FSL.t_A1 * |gj w 0 x| + FSL.t_A0 * |w x| := rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left hN2 hc2
    have := mul_le_mul_of_nonneg_left hN1 hc1
    have := mul_le_mul_of_nonneg_left hN0 hA1
    have := mul_le_mul_of_nonneg_left hw hA0
    linarith
  have hhn0 : 0 ≤ wl2 wW xOR0 xOR1 h := wl2_nonneg _ _ _ _
  have hNn0 : 0 ≤ wl2 wW xOR0 xOR1 (NlowAt S D α w) := wl2_nonneg _ _ _ _
  have hfac : 0 ≤ FC.N1bar + FSL.kap2 * FC.N0bar := add_nonneg hN1n (mul_nonneg hk2 hN0n)
  calc -(∫ x in xOR0..xOR1, wW x * h x * NlowAt S D α w x)
        ≤ |∫ x in xOR0..xOR1, wW x * h x * NlowAt S D α w x| := neg_le_abs _
    _ ≤ wl2 wW xOR0 xOR1 h * wl2 wW xOR0 xOR1 (NlowAt S D α w) := hcs
    _ ≤ (FC.N1bar + FSL.kap2 * FC.N0bar) *
          (c2 * FC.N2bar + c1 * FC.N1bar + FSL.t_A1 * FC.N0bar + FSL.t_A0 * (1 / 2 * FSL.omW)) :=
        mul_le_mul hhn (hNR.trans hR) hNn0 hfac
    _ = _ := by ring

/-! ### Assembly -/

theorem k0_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K0Arith FC) :
    K0OR S D α a b w ≤ FC.K0bar := by
  have hr := hP.reg
  -- integrability of the pieces of the identity
  obtain ⟨cJ, cJp⟩ := cont_J hS hP
  have g0 := cont_gj hr (j := 0) (by norm_num); have g1 := cont_gj hr (j := 1) (by norm_num)
  have g2 := cont_gj hr (j := 2) (by norm_num); have g3 := cont_gj hr (j := 3) le_rfl
  have z1 := cont_zj (j := 1) (by norm_num); have z2 := cont_zj (j := 2) (by norm_num)
  have z3 := cont_zj (j := 3) le_rfl
  have cz := cont_zeta; have cW := cont_W; have cp := cont_dpsi
  have ck := (EIMod.continuous_k S).continuousOn (s := IOR)
  have cCe := cont_Ce hS hP; have cE := cont_E hS hP; have cw := cont_w hr
  have iQ : IntervalIntegrable (fun x => Q20 S D α w x + Q21 S D α w x + Q10 S D α w x + Q00 S D α a b w x)
      volume xOR0 xOR1 := by
    have e : (fun x => Q20 S D α w x + Q21 S D α w x + Q10 S D α w x + Q00 S D α a b w x) = fun x =>
        (Q20 S D α w x + Q21 S D α w x + Q10 S D α w x
          + wW x * (zeta x * zj 3 x * Jpf S D α w x + S.k x ^ 2 * zeta x * zj 2 x
            + zeta x * zj 1 x * Cef S D α a b w x) * gj w 0 x * gj w 0 x)
          + (wW x * zeta x * Jf S D α w x * gj w 0 x * gj w 0 x) * zj 4 x := by
      funext x; unfold Q00 pc00; ring
    rw [e]
    refine EIJoin.ii_lin hOR ?_ (by fun_prop) (EIJoin.zj4_ii hr hOR)
    unfold Q20 Q21 Q10 pc20 pc21 pc10; fun_prop
  have iW : IntervalIntegrable (Wtf S D α a b w) volume xOR0 xOR1 := by
    unfold Wtf; exact ContinuousOn.intervalIntegrable_of_Icc hOR (by fun_prop)
  have iD : IntervalIntegrable (Dtf S D α w) volume xOR0 xOR1 := by
    unfold Dtf kapDf kapf; exact ContinuousOn.intervalIntegrable_of_Icc hOR (by fun_prop)
  have h1 : ∫ x in xOR0..xOR1, wW x * vOf w x * orRest S D α a b w x
      = (∫ x in xOR0..xOR1, (Q20 S D α w x + Q21 S D α w x + Q10 S D α w x + Q00 S D α a b w x))
        + (∫ x in xOR0..xOR1, Wtf S D α a b w x) + ∫ x in xOR0..xOR1, Dtf S D α w x := by
    rw [← intervalIntegral.integral_add iQ iW, ← intervalIntegral.integral_add (iQ.add iW) iD]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Qf_identity]
  have bQ := int_Q_le hS hP hA
  have bW := int_Wt_le hS hP hA
  have bN := int_nl_le hS hP hA
  have bD := int_Dt hS hP
  have hK := hA.2.2.2
  unfold K0OR
  rw [h1, bD]
  unfold K0form at hK
  linarith

end state

end K0

/-- **Flux lemma v2 (a), one time** (DESIGN1 F5). -/
theorem k0_of_pt : k0_of_pt_statement := fun _ _ _ _ _ _ _ _ hS hP hA => K0.k0_le hS hP hA

/-- info: 'CWFlow.Hairclip.Flux3.k0_of_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k0_of_pt

end CWFlow.Hairclip.Flux3
