import CWFlow.Hairclip.TipRay.ChartId

/-!
# TipRay A6, unit U4 (part 3): `ChartIdC`, `Dβ₂₂`, level 2 on the ramp/core (`R_A5/DESIGN_A5.md` §3.2)

* `chartIdC_of_charts` : C:lem:id(d),(e) in the consumer's form `Conv.ChartIdC` (`k ≤ 3`), with `Y′ = dY > 0`;
  one statement for ramp and core (`x = σ + cs ∈ (15, 60)`).
* `chartW_dbeta22` : `D β₂₂ = Dβ₂₂(cv σ)`.
* `tip_ray_second_ramp` : level 2 for the smooth representative on `x ∈ (15, 60)`; smoothness of the slope at the
  matched point is a conclusion.

Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue CE

theorem Bk2_lo {k : ℕ} (hk : k ≤ 1) (σ : ℝ) (v : BA → ℝ) : Bk2 k σ v = 0 := by
  unfold Bk2; rw [EB2_eq_zero hk]; interval_cases k <;> simp [st2]
theorem Bk3_lo {k : ℕ} (hk : k ≤ 2) (σ : ℝ) (v : BA → ℝ) : Bk3 k σ v = 0 := by
  unfold Bk3; rw [EB3_eq_zero hk]; interval_cases k <;> simp [st3]
theorem Bk4_lo {k : ℕ} (hk : k ≤ 3) (σ : ℝ) (v : BA → ℝ) : Bk4 k σ v = 0 := by
  unfold Bk4; rw [EB4_eq_zero hk]; interval_cases k <;> simp [st4]

theorem contDiff_wOf (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (α : ℝ) :
    ContDiff ℝ 4 (wOf D α ub) := by
  have hn : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) ub := fun n => hub.of_le (by exact_mod_cast le_top)
  have h4 := hn 4
  rw [Nat.cast_ofNat] at h4
  show ContDiff ℝ 4 (fun x => ub x - α * D.psi3 x - α ^ 2 * D.h2 x)
  exact (h4.sub (contDiff_const.mul D.psi3_contDiff)).sub
    (contDiff_const.mul D.h2_contDiff)

theorem hasDerivAt_wj (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ) {j : ℕ} (hj : j < 3)
    (s : ℝ) : HasDerivAt (wj D cs α ub (j + 1)) (wj D cs α ub (j + 1 + 1) s) s := by
  have hf := contDiff_wOf D hub α
  have h := (hf.differentiable_iteratedDeriv (j + 1) (by exact_mod_cast (show j + 1 < 4 by omega))) (s + cs)
  have h2 : HasDerivAt (iteratedDeriv (j + 1) (wOf D α ub)) (iteratedDeriv (j + 1 + 1) (wOf D α ub) (s + cs))
      (s + cs) := by
    have := h.hasDerivAt; rwa [← iteratedDeriv_succ] at this
  exact h2.comp_add_const s cs

/-- `Dᵏ w′` from the remainder jets (`k ≤ 3`). -/
theorem sDer_wprime (D : SlowData) {u ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (α cs : ℝ) {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) {k : ℕ} (hk : k ≤ 3) :
    sDer k (fun σ' => deriv (wOf D α u) (σ' + cs)) (Real.log σ) =
      ChartSys.Dat k σ (fun m => wj D cs α ub (m + 1) σ) := by
  have hEq : EqOn (wOf D α u) (wOf D α ub) (Icc (-XS) XS) := fun y hy => by simp only [wOf, heq hy]
  refine sDer_of_jets (J := fun m s => wj D cs α ub (m + 1) s) ((isOpen_Odom cs).inter isOpen_Ioi)
    (fun s hs => hs.2) (by omega) (fun s hs => ?_) (fun j hj s _ => hasDerivAt_wj D hub cs α (by omega) s) ⟨hx, hσ⟩
  have hxo : s + cs ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hs.1.1], hs.1.2⟩
  simp only [wj, zero_add, iteratedDeriv_one]
  exact ModM.deriv_congr_XS hEq hxo

/-- **C:lem:id(d),(e) in the consumer's form**, with the derivative of `Y`. One statement for ramp and core. -/
theorem chartIdC_of_charts (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (D : SlowData)
    {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θ₀ Ymax α cs : ℝ} {u θ h ϑ ub : ℝ → ℝ}
    (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : 700 ≤ Ymax)
    (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) :
    HasDerivAt (chartW S D cs α ub).Y ((chartW S D cs α ub).dY σ) σ ∧ 0 < (chartW S D cs α ub).dY σ ∧
    SA.D1.Conv.ChartIdC cs (fun y => slopeOf Ymax h y - Uprof α y) (wOf D α u) (SA.D1.TR.dProfC D α cs)
      (chartW S D cs α ub) σ := by
  have hg := gsub_of_charts S hub heq hk hd
  refine ⟨chartW_hasDerivAt S D hub σ, yp_pos S hR (Odom_Icc hx) (hg.k _ hx) (hg.d _ hx), fun h14 => ?_⟩
  have M : ∀ k ≤ 4, _ := fun k hk4 => chart_master S hN hR D hc hch hY hub heq hk hd hσ hx h14 (k := k) hk4
  have hσ0 : σ ≠ 0 := hσ.ne'
  have W2 := sDer_wprime D hub heq α cs hσ hx (k := 2) (by norm_num)
  have W3 := sDer_wprime D hub heq α cs hσ hx (k := 3) (by norm_num)
  have u3 := wj_add D hub cs α (i := 3) (by norm_num) σ
  have u4 := wj_add D hub cs α (i := 4) (by norm_num) σ
  set v := cv S D cs α ub σ with hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [M 0 (by norm_num)]
    show _ = _ + chiAddV D 0 α cs σ (wj D cs α ub 2 σ) v
    simp only [chiAddV, Bk2_lo (k := 0) (by norm_num), Bk3_lo (k := 0) (by norm_num),
      Bk4_lo (k := 0) (by norm_num), EQ_eq_zero (k := 0) (by norm_num)]
    ring
  · rw [M 1 (by norm_num)]
    show _ = _ + chiAddV D 1 α cs σ (wj D cs α ub 2 σ) v
    simp only [chiAddV, Bk2_lo (k := 1) (by norm_num), Bk3_lo (k := 1) (by norm_num),
      Bk4_lo (k := 1) (by norm_num), EQ_eq_zero (k := 1) (by norm_num)]
    ring
  · rw [M 2 (by norm_num), W2]
    show _ = _ + chiAddV D 2 α cs σ (wj D cs α ub 2 σ) v + beta22V σ v * _
    simp only [chiAddV, beta22V, Bk3_lo (k := 2) (by norm_num), Bk4_lo (k := 2) (by norm_num),
      EQ_eq_zero (k := 2) (by norm_num), ChartSys.Dat, Pj]
    rw [← u3]
    field_simp
    ring
  · rw [M 3 (by norm_num), W2, W3]
    show _ = _ + chiAddV D 3 α cs σ (wj D cs α ub 2 σ) v + beta32V σ v * _ + beta33V σ v * _
    simp only [chiAddV, beta32V, beta33V, Bk4_lo (k := 3) (by norm_num), EQ_eq_zero (k := 3) (by norm_num),
      ChartSys.Dat, Pj]
    rw [← u3, ← u4]
    field_simp
    ring

/-- **`Dβ₂₂` along the curve.** -/
theorem chartW_dbeta22 (S : Shrinker) (hR : ArmRampS S) (D : SlowData) {cs α : ℝ} {ub : ℝ → ℝ}
    (hub : ContDiff ℝ ∞ ub) (hk : ∀ x ∈ Ioo (15 : ℝ) XS, |S.k x * ub x| ≤ 1 / 2)
    (hd : ∀ x ∈ Ioo (15 : ℝ) XS, |deriv ub x| ≤ 1) {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) :
    sDer 1 (chartW S D cs α ub).β22 (Real.log σ) = dbeta22V σ (cv S D cs α ub σ) := by
  have hg : GSub S ub := ⟨hk, hd⟩
  set O : Set ℝ := Odom cs ∩ Ioi 0 with hOdef
  have hne := Odom_ne_sub S hR hg cs (O := O) inter_subset_left
  set C := chartSysOf S cs hub hne with hC
  have eβ : (chartW S D cs α ub).β22 = fun s => (EB2 2 (C.env s) - s ^ 2) / s ^ 2 := by
    funext s
    show beta22V s (cv S D cs α ub s) = _
    simp only [beta22V, Bk2, st2, (cv_lowEq S D hub cs α hne s).EB2 (k := 2) (by norm_num), one_mul]
    rfl
  set J1 : ℝ → ℝ := fun s => ((dEB22 (C.env s) - 2 * s) * s ^ 2 - (EB2 2 (C.env s) - s ^ 2) * (2 * s)) /
    (s ^ 2) ^ 2 with hJ1
  have hJ : ∀ s ∈ O, HasDerivAt (chartW S D cs α ub).β22 (J1 s) s := by
    intro s hs
    rw [eβ]
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h0 : s ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hs.2)
    exact ((C.hasDerivAt_EB22 hs).sub hsq).div hsq h0
  have h := sDer_of_jets (g := (chartW S D cs α ub).β22)
    (J := fun m => match m with | 0 => (chartW S D cs α ub).β22 | _ => J1)
    ((isOpen_Odom cs).inter isOpen_Ioi) (fun s hs => hs.2) (k := 1) (by norm_num) (fun _ _ => rfl)
    (fun j hj s hs => by
      obtain rfl : j = 0 := by omega
      exact hJ s hs) ⟨hx, hσ⟩
  rw [h]
  have hL := cv_lowEq S D hub cs α hne σ
  simp only [ChartSys.Dat, hJ1, dbeta22V, Bk2, st2, hL.EB2 (k := 2) (by norm_num), hL.dEB22, one_mul]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- **Level 2 on the ramp/core for the smooth representative**; no differentiability premise on the slope. -/
theorem tip_ray_second_ramp (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S)
    {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θ₀ Ymax : ℝ} {u θ h ϑ ub : ℝ → ℝ}
    (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : 700 ≤ Ymax)
    (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (15 : ℝ) XS) (h14 : 14 < S.rayY (S.Psi x (ub x))) :
    ContDiffAt ℝ ∞ (slopeOf Ymax h) (S.rayY (S.Psi x (ub x))) ∧
    deriv (deriv ub) x * (S.rayY (S.T x) + slopeOf Ymax h (S.rayY (S.Psi x (ub x))) * S.rayH (S.T x)) =
      deriv (slopeOf Ymax h) (S.rayY (S.Psi x (ub x))) *
          (GraphOp.alG (S.k x) (ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x)) ^ 2 +
        slopeOf Ymax h (S.rayY (S.Psi x (ub x))) *
          (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayY (S.T x) -
            GraphOp.alG (S.k x) (ub x) * S.k x * S.rayH (S.T x) - deriv ub x * S.k x * S.rayY (S.T x)) -
        (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayH (S.T x) +
          GraphOp.alG (S.k x) (ub x) * S.k x * S.rayY (S.T x) - deriv ub x * S.k x * S.rayH (S.T x)) := by
  have hg := gsub_of_charts S hub heq hk hd
  set Yf : ℝ → ℝ := fun z => S.rayY (S.Psi z (ub z)) with hYf
  set Pf : ℝ → ℝ := fun z => (1 - S.k z * ub z) * S.rayY (S.T z) - deriv ub z * S.rayH (S.T z) with hPf
  set Nf : ℝ → ℝ := fun z => (1 - S.k z * ub z) * S.rayH (S.T z) + deriv ub z * S.rayY (S.T z) with hNf
  set f := slopeOf Ymax h with hfdef
  have hYsm : ContDiff ℝ ∞ Yf := contDiff_tipY S hub
  set U : Set ℝ := Ioo (15 : ℝ) XS ∩ {z | 14 < Yf z} with hUdef
  have hUo : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hYsm.continuous)
  have hxU : x ∈ U := ⟨hx, h14⟩
  have hPpos : ∀ z ∈ U, 0 < Pf z := fun z hz =>
    yp_pos S hR ⟨hz.1.1.le, by have := hz.1.2; unfold XS at this; linarith⟩ (hg.k _ hz.1) (hg.d _ hz.1)
  -- level 1 on `U`
  have hL1 : ∀ z ∈ U, f (Yf z) * Pf z = Nf z := by
    intro z hz
    have hzI : z ∈ Icc (15 : ℝ) 60 := ⟨hz.1.1.le, by have := hz.1.2; unfold XS at this; linarith⟩
    have hzX : z ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hzI.1], by unfold XS; linarith [hzI.2]⟩
    have hzo : z ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hzI.1], hz.1.2⟩
    have h14z : 14 < S.rayY (S.Psi z (u z)) := by rw [← heq hzX]; exact hz.2
    have key := (tip_ray_first_ramp S hN hR hc hch hY hk hd z hzI h14z).2
    rw [← heq hzX, derivWithin_eq_deriv_ub hub heq hzo] at key
    simp only [GraphOp.alG] at key
    exact key
  -- smoothness of `f` at `Y x` through the local inverse of `Y`
  have hYd : HasDerivAt Yf (Pf x) x := hasDerivAt_tipY S hub x
  have hYs : HasStrictDerivAt Yf (Pf x) x := by
    have := (hYsm.contDiffAt (x := x)).hasStrictDerivAt (by simp)
    rwa [hYd.deriv] at this
  have hP0 : Pf x ≠ 0 := (hPpos x hxU).ne'
  set e := (hYs.hasStrictFDerivAt_equiv hP0).toOpenPartialHomeomorph Yf with he
  have hecoe : (e : ℝ → ℝ) = Yf := rfl
  have hxs : x ∈ e.source := (hYs.hasStrictFDerivAt_equiv hP0).mem_toOpenPartialHomeomorph_source
  have hy0t : Yf x ∈ e.target := by have := e.map_source hxs; rwa [hecoe] at this
  have hsymm : e.symm (Yf x) = x := by have := e.left_inv hxs; rwa [hecoe] at this
  set V : Set ℝ := e.target ∩ e.symm ⁻¹' U with hVdef
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm hUo
  have hy0V : Yf x ∈ V := ⟨hy0t, by show e.symm (Yf x) ∈ U; rw [hsymm]; exact hxU⟩
  have hfV : ∀ y ∈ V, f y = Nf (e.symm y) / Pf (e.symm y) := by
    intro y hy
    have hr : Yf (e.symm y) = y := by have := e.right_inv hy.1; rwa [hecoe] at this
    rw [eq_div_iff (hPpos _ hy.2).ne', ← hL1 _ hy.2, hr]
  have hFx : ContDiffAt ℝ ∞ (fun z => Nf z / Pf z) x :=
    ((contDiff_tipN S hub).contDiffAt).div ((contDiff_tipYp S hub).contDiffAt) hP0
  have hsymmc : ContDiffAt ℝ ∞ e.symm (Yf x) := by
    refine e.contDiffAt_symm_deriv hP0 hy0t ?_ ?_
    · rw [hsymm, hecoe]; exact hYd
    · rw [hsymm, hecoe]; exact hYsm.contDiffAt
  have hfs : ContDiffAt ℝ ∞ f (Yf x) := by
    have hcomp : ContDiffAt ℝ ∞ (fun y => Nf (e.symm y) / Pf (e.symm y)) (Yf x) := by
      have := hFx
      rw [← hsymm] at this
      exact this.comp (Yf x) hsymmc
    exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hy0V) hfV)
  refine ⟨hfs, ?_⟩
  -- differentiate `f(Y)·Y′ − N = 0` near `x`
  have hdiffU : Differentiable ℝ ub := hub.differentiable (by simp)
  have hdiffU' : Differentiable ℝ (deriv ub) := (contDiff_deriv_of_smooth hub).differentiable (by simp)
  have hfY : HasDerivAt (fun z => f (Yf z)) (deriv f (Yf x) * Pf x) x :=
    (hfs.differentiableAt (by simp)).hasDerivAt.comp x hYd
  have hkd : HasDerivAt S.k (deriv S.k x) x := ((GraphOp.Fr.contDiff_k S).differentiable (by simp) x).hasDerivAt
  have hal : HasDerivAt (fun y => 1 - S.k y * ub y) (-(deriv S.k x * ub x + S.k x * deriv ub x)) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (hkd.mul (hdiffU x).hasDerivAt)
    exact this.congr_deriv (by ring)
  have hrY : HasDerivAt (fun y => S.rayY (S.T y)) (-(S.k x * S.rayH (S.T x))) x := by
    have := trc_hasDerivAt_rayY S (GraphOp.Fr.hasDerivAt_T S x)
    rwa [(trc_rayY_knu S x).1] at this
  have hrH : HasDerivAt (fun y => S.rayH (S.T y)) (S.k x * S.rayY (S.T x)) x := by
    have := trc_hasDerivAt_rayH S (GraphOp.Fr.hasDerivAt_T S x)
    rwa [(trc_rayY_knu S x).2] at this
  have hu2 : HasDerivAt (deriv ub) (deriv (deriv ub) x) x := (hdiffU' x).hasDerivAt
  have hΦ := (hfY.mul ((hal.mul hrY).sub (hu2.mul hrH))).sub ((hal.mul hrH).add (hu2.mul hrY))
  have hev : (fun z => f (Yf z)) * (fun y => (1 - S.k y * ub y) * S.rayY (S.T y) - deriv ub y * S.rayH (S.T y)) -
      ((fun y => (1 - S.k y * ub y) * S.rayH (S.T y)) + fun y => deriv ub y * S.rayY (S.T y)) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hUo.mem_nhds hxU] with z hz
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    have := hL1 z hz
    simp only [hPf, hNf] at this
    linarith
  have hD := hΦ.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply] at hD
  simp only [GraphOp.alG]
  linear_combination (-1 : ℝ) * hD

/-- info: 'CWFlow.Hairclip.TipRay.chartIdC_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartIdC_of_charts

/-- info: 'CWFlow.Hairclip.TipRay.chartW_dbeta22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartW_dbeta22

/-- info: 'CWFlow.Hairclip.TipRay.tip_ray_second_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ray_second_ramp

end CWFlow.Hairclip.TipRay
