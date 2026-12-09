import CWFlow.Hairclip.Traj.RepSlice
import CWFlow.Hairclip.Glue.ContTip
import CWFlow.Hairclip.EI.JoinSplit
import CWFlow.Hairclip.Cells.TotS

/-!
# Traj (vi-a): continuity along the window (`TrajHyp.Λ_cont`, `al_cont`, `G_int`)

`TAKEOVER/DESIGN1/DESIGN1.md` §3.2 (vi-a), `TrajCont`. On a window `[τ₁, σ]` with a U-1 chart (`U1ConclX`), any
`BSData` identified with it (`hu`, `hα`):

* `normsOf_wSl_continuousOn`: the six components of `stateOf (normsOf S (wSl … τ))` are continuous on `[τ₁, σ]`
  (componentwise, `VState` has no topology). `A, B, V₀, V₂`: the derivative fields `A_deriv`, `B_deriv`, `V0_deriv`,
  `V2_deriv` of U-1 (b). `D₄`: split at `x_χ₀` (`χ ≡ 1` left, `χ` = the polynomial `smooth7Poly` right),
  Leibniz, joint continuity `w_cont`, `U1P.contOn_param`. `V₄`: dominated convergence
  (`intervalIntegral.continuousWithinAt_of_dominated_interval`) with the bound `v4_bdd`, the pointwise Leibniz
  formula `EIJoin.v4_formula` off `B`, and `w_cont`, `w_d5_cont`.
* `normsOf_B_continuousOn`: the same for `B.w D τ` (`normsOf_congr_XS`).
* `totS_continuous`: `Cells.totS` is continuous in `(|α|, x)` (all its pieces are built from `+ * max √` and division
  by constants).
* `G_int_wSl`, `Lam_al_cont`: the fields `G_int`, `Λ_cont`, `al_cont` of `Cells.TrajHyp` for `trajOf … B`.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### `totS` is continuous -/

/-- **`Cells.totS` is continuous** in `(|α|, A, B, D₄, V₀, V₂, V₄)`. -/
theorem totS_continuous : Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    Cells.totS q.1 ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩ := by
  simp only [Cells.totS, Cells.totSOf, Cells.totS_H, Cells.totS_L, Cells.totS_NEG, Cells.normsOfVState, supsV,
    ssetSup, sset, Kreg, sZ, sOR, sg1, sG, S1z, S2z, DV, cbar, EIS.C1, RQ, C0W, EIS.Fn, FnW, FnWd, EIS.Qs, ABs, BTs,
    ABx, BTx, ABc, BTc, AB, np3, EAt, I0, L0, SigmaZ, R5, I2, L2, sset0, sset1, sset2, sI1V, sI2V, supv2V, S0sV,
    sFar, cubReg0, cubReg1, cubReg2, cubReg3, cubReg4, cubReg5, cubReg6, cubE0, h8E0, alinE0, modE0, stripE0,
    qbE0, W1X, R0add, R0p, neg0, forcE0, Dq, supw2f, wstrip, ND, wprt, u0pr, E2add, R2p, FE2, forcE2, neg2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

/-! ### The norms of the slice are continuous -/

section slice

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

/-- The cutoff polynomial: `χ = P` on `[x_χ₀, x_χ₁]`. -/
def chiPoly (S : Shrinker) (y : ℝ) : ℝ := smooth7Poly ((32 - (y + S.sigmaTip)) / 3)

theorem contDiff_chiPoly (S : Shrinker) : ContDiff ℝ ∞ (chiPoly S) := by
  unfold chiPoly smooth7Poly
  fun_prop

theorem chi_eq_chiPoly (S : Shrinker) {y : ℝ} (hy : y ∈ Icc S.xChi0 S.xChi1) : S.chi y = chiPoly S y := by
  have e : S.chi y = smooth7 ((32 - (y + S.sigmaTip)) / 3) := rfl
  rw [e, smooth7_of_mem]
  · rfl
  · have h0 := hy.1; have h1 := hy.2
    unfold Shrinker.xChi0 at h0; unfold Shrinker.xChi1 at h1
    constructor
    · linarith
    · linarith

/-- **`D₄² = ‖w̃⁗‖²_ρ` of the slice is continuous in `τ`.** -/
theorem shapeRhoSq4_wSl_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (htip : SigmaTipBox S) :
    ContinuousOn (fun τ => shapeRhoSq S (U1P.wSl D.toSlowData α uC τ) 4) (Icc τ₁ σ) := by
  by_cases hle : τ₁ ≤ σ
  swap
  · rw [Icc_eq_empty hle]; exact continuousOn_empty _
  obtain ⟨hc10, hc1X⟩ := xChi1_bounds htip
  have hc0 : 0 ≤ S.xChi0 := by have := htip.2; unfold Shrinker.xChi0; linarith
  have hc01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hsx : Icc 0 S.xChi1 ⊆ Icc (-XS) XS := Icc_subset_Icc (by norm_num [XS]) hc1X.le
  have hsub1 : Icc τ₁ σ ×ˢ Icc 0 S.xChi0 ⊆ U1.rect τ₁ σ :=
    prod_mono le_rfl ((Icc_subset_Icc le_rfl hc01).trans hsx)
  have hsub2 : Icc τ₁ σ ×ˢ Icc S.xChi0 S.xChi1 ⊆ U1.rect τ₁ σ :=
    prod_mono le_rfl ((Icc_subset_Icc hc0 le_rfl).trans hsx)
  have cr : Continuous rho := EIMod.continuous_rho
  have hP := contDiff_chiPoly S
  set F1 : ℝ × ℝ → ℝ := fun q => rho q.2 * U1.dxk 4 (wFun D.toSlowData α uC) q ^ 2 with hF1def
  set F2 : ℝ × ℝ → ℝ := fun q => rho q.2 * (∑ i ∈ Finset.range (4 + 1),
      ((Nat.choose 4 i : ℕ) : ℝ) * iteratedDeriv i (chiPoly S) q.2 * U1.dxk (4 - i) (wFun D.toSlowData α uC) q) ^ 2
    with hF2def
  have hF1 : ContinuousOn F1 (Icc τ₁ σ ×ˢ Icc 0 S.xChi0) :=
    ((cr.comp continuous_snd).continuousOn).mul (((hU.w_cont 4 le_rfl).1.mono hsub1).pow 2)
  have hF2 : ContinuousOn F2 (Icc τ₁ σ ×ˢ Icc S.xChi0 S.xChi1) := by
    refine ((cr.comp continuous_snd).continuousOn).mul (ContinuousOn.pow ?_ 2)
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hi4 : 4 - i ≤ 4 := Nat.sub_le 4 i
    exact ((continuous_const.mul ((hP.continuous_iteratedDeriv i (Lift.natCast_le_infty i)).comp
      continuous_snd)).continuousOn).mul ((hU.w_cont (4 - i) hi4).1.mono hsub2)
  refine ((U1P.contOn_param hle hc0 hF1).add (U1P.contOn_param hle hc01 hF2)).congr fun τ hτ => ?_
  -- the slice
  set w := U1P.wSl D.toSlowData α uC τ with hw
  have hslice : ∀ {F : ℝ × ℝ → ℝ} {c d : ℝ}, ContinuousOn F (Icc τ₁ σ ×ˢ Icc c d) →
      ContinuousOn (fun x => F (τ, x)) (Icc c d) := fun hF =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hτ, hx⟩
  have hEq1 : EqOn (fun x => F1 (τ, x)) (fun x => rho x * iteratedDeriv 4 (wTilde S w) x ^ 2)
      (uIoo 0 S.xChi0) := by
    intro x hx
    rw [uIoo_of_le hc0] at hx
    simp only [hF1def, EI.iteratedDeriv_wTilde_of_ltL0 (S := S) (w := w) hx.2 4]
    rfl
  have hEq2 : EqOn (fun x => F2 (τ, x)) (fun x => rho x * iteratedDeriv 4 (wTilde S w) x ^ 2)
      (uIoo S.xChi0 S.xChi1) := by
    intro x hx
    rw [uIoo_of_le hc01] at hx
    have hev : wTilde S w =ᶠ[𝓝 x] fun y => chiPoly S y * w y :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => by
        simp only [wTilde, chi_eq_chiPoly S (Ioo_subset_Icc_self hy)]
    have hxs : x ∈ Icc (-XS) XS := hsx ⟨hc0.trans hx.1.le, hx.2.le⟩
    have hwc : ContDiffAt ℝ 4 w x := wFun_slice_contDiffAt hU.toU1Concl hτ hxs le_rfl
    simp only [hF2def]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_mul (hP.contDiffAt.of_le (Lift.natCast_le_infty 4)) hwc]
    rfl
  have hI1 : IntervalIntegrable (fun x => rho x * iteratedDeriv 4 (wTilde S w) x ^ 2) volume 0 S.xChi0 :=
    ((hslice hF1).intervalIntegrable_of_Icc hc0).congr_uIoo hEq1
  have hI2 : IntervalIntegrable (fun x => rho x * iteratedDeriv 4 (wTilde S w) x ^ 2) volume S.xChi0 S.xChi1 :=
    ((hslice hF2).intervalIntegrable_of_Icc hc01).congr_uIoo hEq2
  show shapeRhoSq S w 4 = _
  unfold shapeRhoSq normRhoSq
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
    ← intervalIntegral.integral_congr_uIoo hEq1, ← intervalIntegral.integral_congr_uIoo hEq2]
  rfl

/-- **`V₄² = ‖v⁗‖²_W` of the slice is continuous in `τ`** (dominated convergence). -/
theorem VSq4_wSl_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) :
    ContinuousOn (fun τ => VSq (U1P.wSl D.toSlowData α uC τ) 4) (Icc τ₁ σ) := by
  obtain ⟨M, hM⟩ := hU.v4_bdd
  have hab : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]
  have hcB : ((BU1 S : Finset ℝ) : Set ℝ).Countable := (BU1 S).countable_toSet
  have hW := K6.continuous_wW
  intro τ₀ hτ₀
  unfold VSq
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun x => wW x * M ^ 2) ?_ ?_
    ((hW.mul continuous_const : Continuous fun x => wW x * M ^ 2).intervalIntegrable _ _) ?_
  · -- measurability
    refine Filter.Eventually.of_forall fun τ => ?_
    exact (hW.measurable.mul ((EI.measurable_iteratedDeriv_succ _ 3).pow_const 2)).aestronglyMeasurable
  · -- the bound
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [hcB.ae_notMem volume] with x hxB hx
    rw [uIoc_of_le hab] at hx
    have hb := hM τ hτ x (Ioc_subset_Icc_self hx) hxB
    have hb' : iteratedDeriv 4 (vOf (U1P.wSl D.toSlowData α uC τ)) x ^ 2 ≤ M ^ 2 := by
      have h0 : 0 ≤ M := (abs_nonneg _).trans hb
      have := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs] at this
    have hw0 : 0 ≤ wW x := (wW_pos x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hb' hw0
  · -- pointwise continuity off `B`
    filter_upwards [hcB.ae_notMem volume] with x hxB hx
    rw [uIoc_of_le hab] at hx
    have hx61 : x ∈ Ioo (-1 : ℝ) 61 := ⟨by norm_num [xIR0] at hx; linarith [hx.1], by
      norm_num [xOR1] at hx; linarith [hx.2]⟩
    have hxs : x ∈ Icc (-XS) XS := ⟨by norm_num [xIR0, XS] at hx ⊢; linarith [hx.1], by
      norm_num [xOR1, XS] at hx ⊢; linarith [hx.2]⟩
    have hmap : MapsTo (fun τ : ℝ => (τ, x)) (Icc τ₁ σ) (U1.rect τ₁ σ) := fun τ hτ => ⟨hτ, hxs⟩
    have hmap5 : MapsTo (fun τ : ℝ => (τ, x)) (Icc τ₁ σ) (U1.rect τ₁ σ ∩ {p | p.2 ∉ BU1 S}) :=
      fun τ hτ => ⟨⟨hτ, hxs⟩, hxB⟩
    have hl : ContinuousOn (fun τ : ℝ => (τ, x)) (Icc τ₁ σ) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hk : ∀ k ≤ 4, ContinuousOn (fun τ => U1.dxk k (wFun D.toSlowData α uC) (τ, x)) (Icc τ₁ σ) :=
      fun k hk => (hU.w_cont k hk).1.comp hl hmap
    have h5 : ContinuousOn (fun τ => U1.dxk 5 (wFun D.toSlowData α uC) (τ, x)) (Icc τ₁ σ) :=
      hU.w_d5_cont.comp hl hmap5
    have hg : ContinuousOn (fun τ => wW x * (zeta x * U1.dxk 5 (wFun D.toSlowData α uC) (τ, x)
        + 4 * (iteratedDeriv 1 zeta x * U1.dxk 4 (wFun D.toSlowData α uC) (τ, x))
        + 6 * (iteratedDeriv 2 zeta x * U1.dxk 3 (wFun D.toSlowData α uC) (τ, x))
        + 4 * (iteratedDeriv 3 zeta x * U1.dxk 2 (wFun D.toSlowData α uC) (τ, x))
        + iteratedDeriv 4 zeta x * U1.dxk 1 (wFun D.toSlowData α uC) (τ, x)) ^ 2) (Icc τ₁ σ) := by
      refine continuousOn_const.mul (ContinuousOn.pow ?_ 2)
      exact ((((continuousOn_const.mul h5).add (continuousOn_const.mul (continuousOn_const.mul
        (hk 4 le_rfl)))).add (continuousOn_const.mul (continuousOn_const.mul (hk 3 (by norm_num))))).add
        (continuousOn_const.mul (continuousOn_const.mul (hk 2 (by norm_num))))).add
        (continuousOn_const.mul (hk 1 (by norm_num)))
    have hfeq : ∀ τ ∈ Icc τ₁ σ, wW x * iteratedDeriv 4 (vOf (U1P.wSl D.toSlowData α uC τ)) x ^ 2 =
        wW x * (zeta x * U1.dxk 5 (wFun D.toSlowData α uC) (τ, x)
          + 4 * (iteratedDeriv 1 zeta x * U1.dxk 4 (wFun D.toSlowData α uC) (τ, x))
          + 6 * (iteratedDeriv 2 zeta x * U1.dxk 3 (wFun D.toSlowData α uC) (τ, x))
          + 4 * (iteratedDeriv 3 zeta x * U1.dxk 2 (wFun D.toSlowData α uC) (τ, x))
          + iteratedDeriv 4 zeta x * U1.dxk 1 (wFun D.toSlowData α uC) (τ, x)) ^ 2 := by
      intro τ hτ
      show wW x * iteratedDeriv 4 (vOf fun y => wFun D.toSlowData α uC (τ, y)) x ^ 2 = _
      rw [EIJoin.v4_formula (eiReg_of_U1ConclX hU hτ) hx61 hxB]
      rfl
    exact (hg τ₀ hτ₀).congr (fun τ hτ => hfeq τ hτ) (hfeq τ₀ hτ₀)

/-- **The six state components of the slice are continuous on the window** (componentwise; `VState` has no
topology). -/
theorem normsOf_wSl_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (htip : SigmaTipBox S) :
    ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).A) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).B) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).D4) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).V0) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).V2) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (U1P.wSl D.toSlowData α uC τ))).V4) (Icc τ₁ σ) := by
  have hA : ContinuousOn (fun τ => shapeRhoSq S (U1P.wSl D.toSlowData α uC τ) 0) (Icc τ₁ σ) :=
    fun τ hτ => (hU.A_deriv τ hτ).continuousWithinAt
  have hB : ContinuousOn (fun τ => shapeRhoSq S (U1P.wSl D.toSlowData α uC τ) 2) (Icc τ₁ σ) :=
    fun τ hτ => (hU.B_deriv τ hτ).continuousWithinAt
  have hV0 : ContinuousOn (fun τ => VSq (U1P.wSl D.toSlowData α uC τ) 0) (Icc τ₁ σ) :=
    fun τ hτ => (hU.V0_deriv τ hτ).continuousWithinAt
  have hV2 : ContinuousOn (fun τ => VSq (U1P.wSl D.toSlowData α uC τ) 2) (Icc τ₁ σ) :=
    fun τ hτ => (hU.V2_deriv τ hτ).continuousWithinAt
  exact ⟨hA.sqrt, hB.sqrt, (shapeRhoSq4_wSl_continuousOn hU htip).sqrt, hV0.sqrt, hV2.sqrt,
    (VSq4_wSl_continuousOn hU).sqrt⟩

end slice

/-! ### The trajectory fields for identified `BSData` -/

section traj

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ} {B : BSData}

/-- **The state of `B` is continuous on the window** (componentwise). -/
theorem normsOf_B_continuousOn (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) (htip : SigmaTipBox S)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) :
    ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).A) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).B) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).D4) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).V0) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).V2) (Icc τ₁ σ) ∧
      ContinuousOn (fun τ => (Cells.stateOf (normsOf S (B.w D.toSlowData τ))).V4) (Icc τ₁ σ) := by
  have he : ∀ τ ∈ Icc τ₁ σ, normsOf S (B.w D.toSlowData τ) = normsOf S (U1P.wSl D.toSlowData α uC τ) :=
    fun τ hτ => (normsOf_congr_XS htip.1 htip.2 (wSl_eqOn hu hα hτ)).symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := normsOf_wSl_continuousOn hU htip
  exact ⟨h1.congr fun τ hτ => by rw [he τ hτ], h2.congr fun τ hτ => by rw [he τ hτ],
    h3.congr fun τ hτ => by rw [he τ hτ], h4.congr fun τ hτ => by rw [he τ hτ],
    h5.congr fun τ hτ => by rw [he τ hτ], h6.congr fun τ hτ => by rw [he τ hτ]⟩

/-- **`TrajHyp.G_int`** for `trajOf … B`. -/
theorem G_int_wSl (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) (htip : SigmaTipBox S)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) (hle : τ₁ ≤ σ) :
    IntervalIntegrable (fun τ => Cells.totS |B.alpha τ| (Cells.stateOf (normsOf S (B.w D.toSlowData τ))))
      volume τ₁ σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := normsOf_B_continuousOn hU htip hu hα
  have ha : ContinuousOn (fun τ => |B.alpha τ|) (Icc τ₁ σ) :=
    (hU.path_smooth.2.2.2.continuousOn.congr hα).abs
  have hc := totS_continuous.comp_continuousOn (ha.prodMk (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk
    (h5.prodMk h6))))))
  exact hc.intervalIntegrable_of_Icc hle

/-- **`TrajHyp.Λ_cont`, `TrajHyp.al_cont`** for `trajOf … B`. -/
theorem Lam_al_cont (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) (htip : SigmaTipBox S)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) :
    ContinuousOn (fun τ => LamOf S D.toSlowData (B.alpha τ) (B.uAt τ)) (Icc τ₁ σ) ∧
      ContinuousOn B.alpha (Icc τ₁ σ) := by
  refine ⟨fun τ hτ => ?_, hU.path_smooth.2.2.2.continuousOn.congr hα⟩
  exact ((hU.Lam_deriv τ hτ).continuousWithinAt).congr (fun s hs => lamOf_eq_Lam_wSl htip hu hα hs)
    (lamOf_eq_Lam_wSl htip hu hα hτ)

end traj

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.totS_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms totS_continuous

/-- info: 'CWFlow.Hairclip.Traj.shapeRhoSq4_wSl_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shapeRhoSq4_wSl_continuousOn

/-- info: 'CWFlow.Hairclip.Traj.VSq4_wSl_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VSq4_wSl_continuousOn

/-- info: 'CWFlow.Hairclip.Traj.normsOf_wSl_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normsOf_wSl_continuousOn

/-- info: 'CWFlow.Hairclip.Traj.normsOf_B_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normsOf_B_continuousOn

/-- info: 'CWFlow.Hairclip.Traj.G_int_wSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G_int_wSl

/-- info: 'CWFlow.Hairclip.Traj.Lam_al_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lam_al_cont

end CWFlow.Hairclip.Traj
