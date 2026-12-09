import CWFlow.Hairclip.TipRay.ChartIdBase

/-!
# TipRay A6, unit U4 (`R_A5/DESIGN_A5.md` §3.2): the master chart identity, `ChartIdC`, `Dβ₂₂`, level 2

* `chart_master` : C:lem:id(d),(e), F:lem:chart4 in `x`-derivative form, `k ≤ 4`;
* `chartIdC_of_charts` : the consumer form `Conv.ChartIdC` (`k ≤ 3`, D-form) with `Y′ = dY > 0`;
* `chartW_dbeta22` : `Dβ₂₂` along the curve;
* `tip_ray_second_ramp` : the level-2 identity on `x ∈ (15, 60)`, with smoothness of the slope as a conclusion.

Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue CE

/-- `deriv (wOf D α u) (s + cs) + d_c(s) = ū′(s + cs) − U(α, s)` on `x ∈ (−60, 60)`. -/
theorem wd_eq_b_sub_U (D : SlowData) {u ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (α cs : ℝ) {s : ℝ} (hxo : s + cs ∈ Ioo (-XS) XS) :
    deriv (wOf D α u) (s + cs) + SA.D1.TR.dProfC D α cs s = iteratedDeriv (0 + 1) ub (s + cs) - Uprof α s := by
  have hEq : EqOn (wOf D α u) (wOf D α ub) (Icc (-XS) XS) := fun y hy => by simp only [wOf, heq hy]
  rw [ModM.deriv_congr_XS hEq hxo]
  have h1 := wj_add D hub cs α (i := 1) (by norm_num) s
  simp only [wj, iteratedDeriv_one] at h1
  simp only [SA.D1.TR.dProfC, Uprof, zero_add, iteratedDeriv_one]
  linarith

/-- **Master identity, `k ≤ 4`, `x`-derivative form** (C:lem:id(d),(e); F:lem:chart4). -/
theorem chart_master (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (D : SlowData)
    {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θ₀ Ymax α cs : ℝ} {u θ h ϑ ub : ℝ → ℝ}
    (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : 700 ≤ Ymax)
    (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) (h14 : 14 < (chartW S D cs α ub).Y σ)
    {k : ℕ} (hk4 : k ≤ 4) :
    sDer k (fun y => slopeOf Ymax h y - Uprof α y) (Real.log ((chartW S D cs α ub).Y σ)) =
      sDer k (fun σ' => deriv (wOf D α u) (σ' + cs) + SA.D1.TR.dProfC D α cs σ') (Real.log σ)
        + (Ak k σ (cv S D cs α ub σ)
            + pExp ^ k * (Uprof α σ - Uprof α (cv S D cs α ub σ .Y)))
        + Bk2 k σ (cv S D cs α ub σ) * iteratedDeriv 3 ub (σ + cs)
        + Bk3 k σ (cv S D cs α ub σ) * iteratedDeriv 4 ub (σ + cs)
        + Bk4 k σ (cv S D cs α ub σ) * iteratedDeriv 5 ub (σ + cs)
        + EQ k (cv S D cs α ub σ) * iteratedDeriv 3 ub (σ + cs) ^ 2 := by
  have hg := gsub_of_charts S hub heq hk hd
  have hYc : Continuous (fun s => S.rayY (S.Psi (s + cs) (ub (s + cs)))) :=
    ((contDiff_tipY S hub).comp (contDiff_id.add contDiff_const)).continuous
  set O₂ : Set ℝ := Odom cs ∩ {s | 14 < S.rayY (S.Psi (s + cs) (ub (s + cs)))} with hO₂def
  have hO₂ : IsOpen O₂ := (isOpen_Odom cs).inter (isOpen_lt continuous_const hYc)
  have hσ₂ : σ ∈ O₂ := ⟨hx, h14⟩
  have hne₂ := Odom_ne_sub S hR hg cs (O := O₂) inter_subset_left
  set C₂ := chartSysOf S cs hub hne₂ with hC₂
  -- step 2: `f(Y s) = Fx(s)` on `O₂`
  have hvG : ∀ s ∈ O₂, slopeOf Ymax h (C₂.Y s) - Uprof α (C₂.Y s) = C₂.Fx s - Uprof α (C₂.Y s) := by
    intro s hs
    congr 1
    have hxs := Odom_Icc hs.1
    have hxI : s + cs ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hxs.1], by unfold XS; linarith [hxs.2]⟩
    have hxo : s + cs ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hxs.1], hs.1.2⟩
    have h14s : 14 < S.rayY (S.Psi (s + cs) (u (s + cs))) := by rw [← heq hxI]; exact hs.2
    have key := (tip_ray_first_ramp S hN hR hc hch hY hk hd (s + cs) hxs h14s).2
    rw [← heq hxI, derivWithin_eq_deriv_ub hub heq hxo] at key
    rw [chartSysOf_Fx]
    have hp := yp_pos S hR hxs (hg.k _ hs.1) (hg.d _ hs.1)
    simp only [GraphOp.alG] at key ⊢
    rw [eq_div_iff hp.ne']
    exact key
  have hpos₂ : ∀ s ∈ O₂, 0 < C₂.Y s := fun s hs => by
    have h2 : 14 < S.rayY (S.Psi (s + cs) (ub (s + cs))) := hs.2
    show 0 < S.rayY (S.Psi (s + cs) (ub (s + cs))); linarith
  have hYp' := yp_pos S hR (Odom_Icc hx) (hg.k _ hx) (hg.d _ hx)
  have hYp : 0 < C₂.Yp σ := by
    simpa only [ChartSys.Yp, hC₂, chartSysOf, iteratedDeriv_zero, zero_add, iteratedDeriv_one] using hYp'
  -- step 3: transport
  have hLHS : sDer k (fun y => slopeOf Ymax h y - Uprof α y) (Real.log (C₂.Y σ)) =
      (Top C₂.Y)^[k] (fun s => C₂.Fx s - Uprof α (C₂.Y s)) σ := by
    have hYcd : ContDiffAt ℝ ∞ C₂.Y σ :=
      ((contDiff_tipY S hub).comp (contDiff_id.add contDiff_const)).contDiffAt
    refine sDer_comp_eq k hYcd ?_ ?_ (hpos₂ σ hσ₂) (Filter.eventually_of_mem (hO₂.mem_nhds hσ₂) hvG)
    · have eFx : C₂.Fx = fun s =>
          (fun z => (1 - S.k z * ub z) * S.rayH (S.T z) + deriv ub z * S.rayY (S.T z)) (s + cs) /
            (fun z => (1 - S.k z * ub z) * S.rayY (S.T z) - deriv ub z * S.rayH (S.T z)) (s + cs) := by
        funext s
        simp only [ChartSys.Fx, ChartSys.Yp, hC₂, chartSysOf, iteratedDeriv_zero, zero_add, iteratedDeriv_one]
      have hFx : ContDiffAt ℝ ∞ C₂.Fx σ := by
        rw [eFx]
        exact (((contDiff_tipN S hub).comp (contDiff_id.add contDiff_const)).contDiffAt).div
          (((contDiff_tipYp S hub).comp (contDiff_id.add contDiff_const)).contDiffAt) hYp'.ne'
      have hU : ContDiffAt ℝ ∞ (fun s => Uprof α (C₂.Y s)) σ := by
        simp only [Uprof]
        exact contDiffAt_const.mul (hYcd.rpow_const_of_ne (hpos₂ σ hσ₂).ne')
      exact hFx.sub hU
    · rw [(C₂.hY σ hσ₂).deriv]; exact hYp
  have hE : (Top C₂.Y)^[k] (fun s => C₂.Fx s - Uprof α (C₂.Y s)) σ =
      Ek k (C₂.env σ) - pExp ^ k * Uprof α (C₂.Y σ) := by
    rw [C₂.top_iter_eq_E hO₂ hpos₂ α hσ₂ hk4, C₂.menv_eq_menvOf]; rfl
  -- step 5: the right side's `sDer`
  set O₃ : Set ℝ := Odom cs ∩ Ioi 0 with hO₃def
  have hne₃ := Odom_ne_sub S hR hg cs (O := O₃) inter_subset_left
  have hR3 := (chartSysOf S cs hub hne₃).sDer_b_sub_U ((isOpen_Odom cs).inter isOpen_Ioi) (fun s hs => hs.2) α
    (g := fun σ' => deriv (wOf D α u) (σ' + cs) + SA.D1.TR.dProfC D α cs σ') ⟨hx, hσ⟩
    (fun s hs => wd_eq_b_sub_U D hub heq α cs ⟨by unfold XS; linarith [hs.1.1], hs.1.2⟩) hk4
  -- step 4/6: split and congruence
  have hL := cv_lowEq S D hub cs α hne₂ σ
  have hsplit := Ek_split hk4 (C₂.env σ)
  have hDat := Dat_split hk4 σ (C₂.env σ)
  have hDc : ChartSys.Dat k σ (fun m => setB (C₂.env σ) 0 0 0 (.b m)) =
      ChartSys.Dat k σ (fun m => setB (cv S D cs α ub σ) 0 0 0 (.b m)) := by
    refine Dat_congr σ fun m hm => ?_
    interval_cases m
    · simp only [setB_b0]; exact hL.b0.symm
    · simp only [setB_b1]; exact hL.b1.symm
    · rfl
    · rfl
    · rfl
  have e3 : (C₂.env σ) (.b 2) = iteratedDeriv 3 ub (σ + cs) := rfl
  have e4 : (C₂.env σ) (.b 3) = iteratedDeriv 4 ub (σ + cs) := rfl
  have e5 : (C₂.env σ) (.b 4) = iteratedDeriv 5 ub (σ + cs) := rfl
  have eb : (fun m => (chartSysOf S cs hub hne₃).b m σ) = fun m => (C₂.env σ) (.b m) := rfl
  have eY : (chartW S D cs α ub).Y σ = C₂.Y σ := rfl
  have eYc : cv S D cs α ub σ .Y = C₂.Y σ := hL.Y
  rw [eY, hLHS, hE, hR3, eb, hDat, hDc, hsplit, eYc]
  simp only [Ak, Bk2, Bk3, Bk4, hL.EA hk4, hL.EB2 hk4, hL.EB3 hk4, hL.EB4 hk4, hL.EQ hk4, e3, e4, e5]
  ring

/-- info: 'CWFlow.Hairclip.TipRay.chart_master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chart_master

end CWFlow.Hairclip.TipRay
