import CWFlow.Hairclip.HJW.Window
import CWFlow.Hairclip.Traj.TrajCanon
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.EI.SupsTier3
import CWFlow.Hairclip.SAD1.HypT

/-!
# HJW (5/5): the producer of `SAHypT.hjw` and `SAHypT.hjw_int` (H-J-W, Lemma A:lem:HJ)

`SAD1/HypT.lean:49–52`:
* `hjw_int : ∀ m ∈ {0,1,2,4}, IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ τ′`;
* `hjw : ∀ m ∈ {0,1,2,4}, ∀ τa T, Window B.τ₁ τ′ τa T → ∫_{τa}^{τa+T} VSq (B.w D τ) m ≤ J_m(1 + κ_J) + s_m T`.

* `NEGV_state`: for the verifier state of `w`, `NEGV = n₀V₀² + n₂V₂² + n₄V₄²` with `V_m² = VSq w m`.
* **`hjw_of_trajHyp`** (generic): from `Cells.TrajHyp` of the table `A15` for `trajOf S D B φ` on `[τ₁, σ]`, the
  B1(a,b) members `MemNoGap` (barriers `Cells.bsConsts A15.table τ₁ K`) on `[τ₁, σ]`, `hjw_int`, the `m = 1` instance
  of `SAHypT.interp`, and `HJWCert`: the `hjw` field at `τ′ = σ`. Route: `negv_window`; `V_m` (`m = 0, 2, 4`) by
  positivity of the other terms; `V₁` by `interp` and `√(V₀²V₂²) ≤ (λV₀² + V₂²/λ)/2`, `λ = 202448/363003`;
  numbers `hjw_num024`, `hjw_num1`.
* `hjw_degenerate`, `hjw_int_degenerate`: `τ′ = τ₁` (windows of length `0`; `SAHypT` at `σ = τ₁`).
* `VSq1_wSl_continuousOn`, `VSq_B_continuousOn`, `hjw_int_of_chart`: `hjw_int` from a U-1 chart (`U1ConclX`) identified
  with `B` (continuity in `τ`; `m = 1` new, by the continuous-integrand lemma `U1P.contOn_param` and `v′ = ζw″ + ζ′w′`).
* **`hjw_bsCanon`**: at `bsCanon`, `σ ∈ [τ₁, τ_mod)`, from `TrajObligationJB` (`Traj.trajObligationJB_bsCanon`), the
  window members (`MemOthers ∧ Jet810 ∧ Be0`, `MemNoGap`), `interp` at `m = 1`, and `HJWCert`: both fields.

The `m = 1` instance of `SAHypT.interp` on the window is a hypothesis here; its producer for `bsCanon` is
`Glue.A3.interp_bsCanon` (`Glue/A3Base.lean`, `m = 1` and `m = 3`; review R_A F-5).
`Be0` on the window is not a consequence of `BS(σ)` (B1c gives only `0.0153 + 1.1·10⁻⁵`); it is produced by a nested
first touch in `Glue/A4Wire.lean` (`saHypT_bsCanon_wired`; review R_A F-1).
No sorry/axiom.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.HJW

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Cells Traj

/-- `NEGV` of the verifier state of `w` in terms of `VSq`. -/
theorem NEGV_state (S : Shrinker) (w : ℝ → ℝ) :
    NEGV (normsOfVState (stateOf (normsOf S w))) = n0H * VSq w 0 + n2H * VSq w 2 + n4H * VSq w 4 := by
  rw [NEGV_eq]
  simp only [normsOfVState, stateOf, normsOf]
  rw [Real.sq_sqrt (VSq_nonneg w 0), Real.sq_sqrt (VSq_nonneg w 2), Real.sq_sqrt (VSq_nonneg w 4)]

theorem n0H_pos : 0 < n0H := by norm_num [n0H, muQ, eiC]
theorem n2H_pos : 0 < n2H := by norm_num [n2H, muQ, epsIQ, eiC]
theorem n4H_pos : 0 < n4H := by norm_num [n4H, muQ, epsIQ]

/-! ### The generic producer -/

/-- **`SAHypT.hjw` from the trajectory hypotheses** (table `A15`, verifier RHS `Cells.totS`) on `[τ₁, σ]`, the B1(a,b)
members on `[τ₁, σ]`, `hjw_int`, `interp` at `m = 1`, and `HJWCert`. -/
theorem hjw_of_trajHyp (hC : HJWCert) {S : Shrinker} {D : SlowData} {B : BSData} {K : BSConsts}
    {σ s Cp Sp : ℝ} {φ : ℝ → ℝ}
    (hT : TrajHyp A15.table totS B.τ₁ σ s Cp Sp (trajOf S D B φ))
    (hNG : ∀ τ ∈ Icc B.τ₁ σ, MemNoGap S D B (bsConsts A15.table B.τ₁ K) τ)
    (hint : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ σ)
    (hip : ∀ τ ∈ Icc B.τ₁ σ,
      VSq (B.w D τ) 1 ≤ √(VSq (B.w D τ) 0 * VSq (B.w D τ) 2) + SA.c1W * VSq (B.w D τ) 0) :
    ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ σ τa T →
      ∫ τ in τa..τa + T, VSq (B.w D τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T := by
  intro m hm τa T hW
  obtain ⟨h1, hT0, h3⟩ := hW
  have h2 : τa ≤ τa + T := by linarith
  set V : ℕ → ℝ → ℝ := fun j τ => VSq (B.w D τ) j with hVdef
  have hI : ∀ j ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (V j) volume τa (τa + T) := fun j hj =>
    (hint j hj).mono_set (by
      rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]; exact Icc_subset_Icc h1 h3)
  have hI0 := hI 0 (by simp); have hI1 := hI 1 (by simp); have hI2 := hI 2 (by simp); have hI4 := hI 4 (by simp)
  have hB : ∀ τ ∈ Icc B.τ₁ σ, |(trajOf S D B φ).al τ| ≤ A15.table.abar B.τ₁ τ ∧
      (trajOf S D B φ).Λ τ ≤ A15.table.Lbar B.τ₁ τ + A15.table.twoC := fun τ hτ => hNG τ hτ
  have e : (fun τ => NEGV (normsOfVState ((trajOf S D B φ).x τ))) =
      fun τ => n0H * V 0 τ + n2H * V 2 τ + n4H * V 4 τ := funext fun τ => NEGV_state S _
  have hV : IntervalIntegrable (fun τ => NEGV (normsOfVState ((trajOf S D B φ).x τ))) volume B.τ₁ σ := by
    rw [e]
    exact (((hint 0 (by simp)).const_mul _).add ((hint 2 (by simp)).const_mul _)).add
      ((hint 4 (by simp)).const_mul _)
  have hw := negv_window hC hT hB hV h1 h2 h3
  rw [e, intervalIntegral.integral_add ((hI0.const_mul _).add (hI2.const_mul _)) (hI4.const_mul _),
    intervalIntegral.integral_add (hI0.const_mul _) (hI2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hw
  rw [show τa + T - τa = T by ring] at hw
  set I0 := ∫ τ in τa..τa + T, V 0 τ
  set I2 := ∫ τ in τa..τa + T, V 2 τ
  set I4 := ∫ τ in τa..τa + T, V 4 τ
  have hnn : ∀ j, 0 ≤ ∫ τ in τa..τa + T, V j τ := fun j =>
    intervalIntegral.integral_nonneg h2 fun τ _ => VSq_nonneg _ _
  have p0 := hnn 0; have p2 := hnn 2; have p4 := hnn 4
  have hθ : (0 : ℝ) < thetaH := by norm_num [thetaH]
  have q0 := n0H_pos; have q2 := n2H_pos; have q4 := n4H_pos
  set X := XcH + XsH * T with hXdef
  have b0 : thetaH * n0H * I0 ≤ X := by nlinarith [mul_nonneg hθ.le (mul_nonneg q2.le p2), mul_nonneg hθ.le (mul_nonneg q4.le p4)]
  have b2 : thetaH * n2H * I2 ≤ X := by nlinarith [mul_nonneg hθ.le (mul_nonneg q0.le p0), mul_nonneg hθ.le (mul_nonneg q4.le p4)]
  have b4 : thetaH * n4H * I4 ≤ X := by nlinarith [mul_nonneg hθ.le (mul_nonneg q0.le p0), mul_nonneg hθ.le (mul_nonneg q2.le p2)]
  obtain ⟨⟨c0, d0⟩, ⟨c2, d2⟩, ⟨c4, d4⟩⟩ := hjw_num024
  obtain ⟨c1, d1⟩ := hjw_num1
  have hκ : (0 : ℝ) ≤ 1 + SA.kappaJ := by norm_num [SA.kappaJ]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · -- m = 0
    show I0 ≤ SA.J0 * (1 + SA.kappaJ) + SA.s0 * T
    have : thetaH * n0H * I0 ≤ thetaH * n0H * (SA.J0 * (1 + SA.kappaJ) + SA.s0 * T) := by
      have := mul_le_mul_of_nonneg_right d0 hT0; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  · -- m = 1
    show ∫ τ in τa..τa + T, V 1 τ ≤ SA.J1 * (1 + SA.kappaJ) + SA.s1 * T
    have hl : (0 : ℝ) < lamV := by norm_num [lamV]
    have hpt : ∀ τ ∈ Icc τa (τa + T), V 1 τ ≤ (SA.c1W + lamV / 2) * V 0 τ + 1 / (2 * lamV) * V 2 τ := by
      intro τ hτ
      have hτ' : τ ∈ Icc B.τ₁ σ := ⟨h1.trans hτ.1, hτ.2.trans h3⟩
      have hs := sqrt_mul_le_amgm (VSq_nonneg (B.w D τ) 0) (VSq_nonneg (B.w D τ) 2) hl
      have := hip τ hτ'
      have e2 : (lamV * VSq (B.w D τ) 0 + VSq (B.w D τ) 2 / lamV) / 2
          = lamV / 2 * VSq (B.w D τ) 0 + 1 / (2 * lamV) * VSq (B.w D τ) 2 := by field_simp
      show VSq (B.w D τ) 1 ≤ _
      linarith
    have hmono := intervalIntegral.integral_mono_on h2 hI1 ((hI0.const_mul _).add (hI2.const_mul _)) hpt
    rw [intervalIntegral.integral_add (hI0.const_mul _) (hI2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hc1W : (0 : ℝ) ≤ SA.c1W + lamV / 2 := by norm_num [SA.c1W, lamV]
    have i0 : I0 ≤ X / (thetaH * n0H) := by rw [le_div_iff₀ (by positivity)]; linarith
    have i2 : I2 ≤ X / (thetaH * n2H) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hQ : (SA.c1W + lamV / 2) * (X / (thetaH * n0H)) + 1 / (2 * lamV) * (X / (thetaH * n2H))
        = (SA.c1W * (XcH / (thetaH * n0H)) + (lamV * (XcH / (thetaH * n0H)) + XcH / (thetaH * n2H) / lamV) / 2)
          + (SA.c1W * (XsH / (thetaH * n0H)) + (lamV * (XsH / (thetaH * n0H)) + XsH / (thetaH * n2H) / lamV) / 2)
            * T := by
      rw [hXdef]; field_simp; ring
    have k1 := mul_le_mul_of_nonneg_left i0 hc1W
    have k2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ 1 / (2 * lamV))
    have k3 := mul_le_mul_of_nonneg_right d1 hT0
    show _ ≤ SA.J1 * (1 + SA.kappaJ) + SA.s1 * T
    linarith
  · -- m = 2
    show I2 ≤ SA.J2 * (1 + SA.kappaJ) + SA.s2 * T
    have : thetaH * n2H * I2 ≤ thetaH * n2H * (SA.J2 * (1 + SA.kappaJ) + SA.s2 * T) := by
      have := mul_le_mul_of_nonneg_right d2 hT0; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  · -- m = 4
    show I4 ≤ SA.J4 * (1 + SA.kappaJ) + SA.s4 * T
    have : thetaH * n4H * I4 ≤ thetaH * n4H * (SA.J4 * (1 + SA.kappaJ) + SA.s4 * T) := by
      have := mul_le_mul_of_nonneg_right d4 hT0; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

/-! ### `τ′ = τ₁` -/

/-- **`hjw` at `τ′ = τ₁`**: every window has length `0`. -/
theorem hjw_degenerate {D : SlowData} {B : BSData} :
    ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ B.τ₁ τa T →
      ∫ τ in τa..τa + T, VSq (B.w D τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T := by
  intro m hm τa T ⟨h1, hT0, h3⟩
  have hT : T = 0 := by linarith
  subst hT
  rw [add_zero, intervalIntegral.integral_same, mul_zero, add_zero]
  have hκ : (0 : ℝ) ≤ 1 + SA.kappaJ := by norm_num [SA.kappaJ]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    exact mul_nonneg (by norm_num [SA.Jm, SA.J0, SA.J1, SA.J2, SA.J4]) hκ

/-- **`hjw_int` at `τ′ = τ₁`**. -/
theorem hjw_int_degenerate {D : SlowData} {B : BSData} :
    ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ B.τ₁ :=
  fun _ _ => IntervalIntegrable.refl

/-! ### `hjw_int` from a U-1 chart -/

section chart

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

/-- **`V₁² = ‖v′‖²_W` of the slice is continuous in `τ`** (`v′ = ζw″ + ζ′w′`, jointly continuous integrand). -/
theorem VSq1_wSl_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) :
    ContinuousOn (fun τ => VSq (U1P.wSl D.toSlowData α uC τ) 1) (Icc τ₁ σ) := by
  by_cases hle : τ₁ ≤ σ
  swap
  · rw [Icc_eq_empty hle]; exact continuousOn_empty _
  have hab : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]
  have hsx : Icc xIR0 xOR1 ⊆ Icc (-XS) XS := Icc_subset_Icc (by norm_num [xIR0, XS]) (by norm_num [xOR1, XS])
  have hsub : Icc τ₁ σ ×ˢ Icc xIR0 xOR1 ⊆ U1.rect τ₁ σ := prod_mono le_rfl hsx
  have hz := EI.contDiff_zeta
  have hz0 : Continuous zeta := hz.continuous
  have hz1 : Continuous (iteratedDeriv 1 zeta) := hz.continuous_iteratedDeriv 1 (by norm_num)
  set F : ℝ × ℝ → ℝ := fun q => wW q.2 * (zeta q.2 * U1.dxk 2 (wFun D.toSlowData α uC) q
      + iteratedDeriv 1 zeta q.2 * U1.dxk 1 (wFun D.toSlowData α uC) q) ^ 2 with hFdef
  have hF : ContinuousOn F (Icc τ₁ σ ×ˢ Icc xIR0 xOR1) := by
    refine ((K6.continuous_wW.comp continuous_snd).continuousOn).mul (ContinuousOn.pow ?_ 2)
    exact (((hz0.comp continuous_snd).continuousOn).mul ((hU.w_cont 2 (by norm_num)).1.mono hsub)).add
      (((hz1.comp continuous_snd).continuousOn).mul ((hU.w_cont 1 (by norm_num)).1.mono hsub))
  refine (U1P.contOn_param hle hab hF).congr fun τ hτ => ?_
  have hEq : EqOn (fun x => F (τ, x)) (fun x => wW x * iteratedDeriv 1 (vOf (U1P.wSl D.toSlowData α uC τ)) x ^ 2)
      (uIoo xIR0 xOR1) := by
    intro x hx
    rw [uIoo_of_le hab] at hx
    have hx61 : x ∈ Ioo (-1 : ℝ) 61 := ⟨by norm_num [xIR0] at hx; linarith [hx.1], by
      norm_num [xOR1] at hx; linarith [hx.2]⟩
    simp only [hFdef]
    show _ = wW x * iteratedDeriv 1 (vOf fun y => wFun D.toSlowData α uC (τ, y)) x ^ 2
    rw [EI.v1_formula (eiReg_of_U1ConclX hU hτ) hx61]
    rfl
  show VSq (U1P.wSl D.toSlowData α uC τ) 1 = _
  unfold VSq
  exact (intervalIntegral.integral_congr_uIoo hEq).symm

/-- **`V_m²`, `m ∈ {0, 1, 2, 4}`, of `B` are continuous on the window** (`B` identified with the chart). -/
theorem VSq_B_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) (htip : SigmaTipBox S)
    {B : BSData} (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) :
    ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ContinuousOn (fun τ => VSq (B.w D.toSlowData τ) m) (Icc τ₁ σ) := by
  have he : ∀ τ ∈ Icc τ₁ σ, normsOf S (B.w D.toSlowData τ) = normsOf S (U1P.wSl D.toSlowData α uC τ) :=
    fun τ hτ => (normsOf_congr_XS htip.1 htip.2 (wSl_eqOn hu hα hτ)).symm
  have hsq : ∀ (w : ℝ → ℝ) (j : ℕ), VSq w j = Real.sqrt (VSq w j) ^ 2 := fun w j =>
    (Real.sq_sqrt (VSq_nonneg w j)).symm
  obtain ⟨-, -, -, h0, h2, h4⟩ := Traj.normsOf_B_continuousOn hU htip hu hα
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (h0.pow 2).congr fun τ _ => hsq _ 0
  · refine ((VSq1_wSl_continuousOn hU).sqrt.pow 2).congr fun τ hτ => ?_
    have := congrArg EINorms.V1 (he τ hτ)
    simp only [normsOf] at this
    rw [hsq (B.w D.toSlowData τ) 1, this]
    rfl
  · exact (h2.pow 2).congr fun τ _ => hsq _ 2
  · exact (h4.pow 2).congr fun τ _ => hsq _ 4

/-- **`hjw_int` from a U-1 chart** identified with `B` on `[τ₁, σ]`. -/
theorem hjw_int_of_chart (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) (htip : SigmaTipBox S)
    {B : BSData} (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ)
    (hle : τ₁ ≤ σ) :
    ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (fun τ => VSq (B.w D.toSlowData τ) m) volume τ₁ σ :=
  fun m hm => (VSq_B_continuousOn hU htip hu hα m hm).intervalIntegrable_of_Icc hle

end chart

/-! ### At `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`SAHypT.hjw_int` and `SAHypT.hjw` for `bsCanon`** on `[τ₁, σ]`, `τ₁ ≤ σ < τ_mod`: from the trajectory
obligation `TrajObligationJB` (`Traj.trajObligationJB_bsCanon`), the window members `MemOthers ∧ Jet810 ∧ Be0` and
`MemNoGap` (B1(a,b)), the `m = 1` instance of `SAHypT.interp`, and `HJWCert`. Inside `improve` the window premise
`Be0` comes from the nested first touch `Glue.A4.saHypT_bsCanon_wired` (`Glue/A4Wire.lean`). -/
theorem hjw_bsCanon (hC : HJWCert) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {K₀ : BSConsts}
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) A15.table totS)
    {σ : ℝ} (h1σ : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hwin : ∀ τ ∈ Icc τ₁ σ,
      MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (bsConsts A15.table τ₁ K₀) τ ∧
        Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) ∧
        Be0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    (hNG : ∀ τ ∈ Icc τ₁ σ, MemNoGap S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (bsConsts A15.table τ₁ K₀) τ)
    (hip : ∀ τ ∈ Icc τ₁ σ,
      VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) 1 ≤
        √(VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) 0 *
          VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) 2) +
        SA.c1W * VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) 0) :
    (∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable
        (fun τ => VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) m) volume
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ) ∧
    (∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ,
      SA.Window (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ τa T →
        ∫ τ in τa..τa + T, VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) m
          ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  rcases h1σ.eq_or_lt with heq | hlt
  · subst heq
    exact ⟨hjw_int_degenerate, hjw_degenerate⟩
  have hGS : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip B τ := fun τ hτ => (hwin τ hτ).1.1.1
  obtain ⟨W, uC, hU, hu, hα, -⟩ := pathChart_bsCanon hγ hsym htip hτm hsol hlt hσ hGS
  have hint := hjw_int_of_chart hU htip hu hα hlt.le
  obtain ⟨φ, s, Cp, Sp, hT⟩ := hJB σ h1σ hσ hwin
  exact ⟨hint, hjw_of_trajHyp hC hT hNG hint hip⟩

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.HJW.hjw_of_trajHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_of_trajHyp
/-- info: 'CWFlow.Hairclip.HJW.hjw_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_degenerate
/-- info: 'CWFlow.Hairclip.HJW.VSq1_wSl_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VSq1_wSl_continuousOn
/-- info: 'CWFlow.Hairclip.HJW.hjw_int_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_int_of_chart
/-- info: 'CWFlow.Hairclip.HJW.hjw_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_bsCanon

/-- The producer has exactly the type of the `hjw` field of `SAHypT` at `τ′ = σ` (record update type-checks). -/
example (hC : HJWCert) {S : Shrinker} {D : SlowData} {B : BSData} {K : BSConsts} {σ s Cp Sp : ℝ} {φ : ℝ → ℝ}
    {N2 : Fin 3 → ℝ} (h : SA.D1.SAHypT S D B σ N2)
    (hT : TrajHyp A15.table totS B.τ₁ σ s Cp Sp (trajOf S D B φ))
    (hNG : ∀ τ ∈ Icc B.τ₁ σ, MemNoGap S D B (bsConsts A15.table B.τ₁ K) τ) :
    SA.D1.SAHypT S D B σ N2 :=
  { h with hjw := hjw_of_trajHyp hC hT hNG h.hjw_int fun τ hτ => h.interp τ hτ 1 (by simp) }

end CWFlow.Hairclip.HJW
