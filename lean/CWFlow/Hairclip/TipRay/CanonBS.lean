import CWFlow.Hairclip.TipRay.CanonBox
import CWFlow.Hairclip.Traj.RepSlice
import CWFlow.Hairclip.Flux3.Window

/-!
# TipRay wave 3A (`TAKEOVER/R_W2A/REVIEW_W2A.md` §4.3, C-1): the charts along a window chart

Three layers:

1. **one time, generic `BSData`, smooth representative `ū`** of `B.uAt τ` with `wOf D α ū ∈ EIReg` and
   `Λ(wOf D α ū) ≤ peak²`: `rampChartC_of_Lam`, `coreChartT_of_members`, `shellData_of_P0`;
2. **window, generic `BSData` identified with a U-1 chart** (`U1ConclX`, `B.u = uC` on the rectangle,
   `B.alpha = α`; the outputs of `Traj.pathChart_bsCanon`), `ū = uC(τ, ·)`: `rampChartC_window`,
   `coreChartT_window`, `shellChart_window`;
3. **`bsCanon`**: `rampChartC_bsCanon`, `coreChartT_bsCanon` (the U-1 chart is taken inside by
   `Traj.pathChart_bsCanon`; member GS comes from `MemReg`), `shellChart_bsCanon` (the chart is a hypothesis
   because the conclusion names it; the time membership `t ∈ I` is taken from the solution clause).

`ShellData` = `shellChart_of_box`'s conclusion plus C-1 (`HasDerivAt Y`, `0 < Y′` at the shell points). The shell
box is called with `FluxPtHyp0` (its `be` field is `Be0`, `Traj/BeBoxInduction.lean`); `|α| ≤ 2.5·10⁻⁴` is
`FluxPtHyp0.box.Ba`. Deviations from the review's design (all in the direction of fewer premises): no `hub`
(smoothness of the slice comes from `U1ConclX`), no `SigmaTipBox` (from `TipEncl`, review C-3), no `hGS` (from
`MemReg`), no separate `|α|` premise in the shell wrapper.

No sorry/admit/axiom/native_decide; no new fixed-number fact. Records `writeup/lean_wp/TAKEOVER/W3A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue EIS U1 U1P

/-! ### 1. One time -/

/-- `Λ` of the representative from `Λ` of the data. -/
theorem lam_rep_le {S : Shrinker} (hTE : SA.D1.TR.TipEncl S) {D : SlowData} {B : BSData} {τ : ℝ} {ub : ℝ → ℝ}
    (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS)) (hL : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    Lam S (wOf D (B.alpha τ) ub) ≤ SA.peak ^ 2 := by
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have he : EqOn (wOf D (B.alpha τ) ub) (wOf D (B.alpha τ) (B.uAt τ)) (Icc (-XS) XS) := fun y hy => by
    simp only [wOf, heq hy]
  rw [Lam_congr_XS h1 h2 he]; exact hL

/-- **Ramp chart from `Λ ≤ peak²`** at one time (G1 + `rampChartC_of_box`). -/
theorem rampChartC_of_Lam (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    (hW : NumEIW S eiC) {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {τ : ℝ} (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ alpha1) {Bk : Finset ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub)
    (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS)) (hr : EIReg D Bk (wOf D (B.alpha τ) ub))
    (hL : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    SA.D1.TR.RampChartC (-S.sigmaTip) D B τ := by
  have hL' := lam_rep_le hTE heq hL
  refine rampChartC_of_box S hN hR hTE hCN hγ ht hReg hYm hα hub heq fun σ hσ => ?_
  refine rampBox_wj hW hTE hr hL' (rampX_mem hTE ⟨?_, ?_⟩)
  · linarith [hσ.1]
  · linarith [hσ.2]

/-- **Core chart from the members** at one time (G2 + `coreChartT_of_box`): B1(c) (`w60`, `d1`) and B2′ `s1`. -/
theorem coreChartT_of_members (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S)
    (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC) {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ}
    {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ} (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I)
    (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ) (hα : |B.alpha τ| ≤ alpha1) {Bk : Finset ℝ}
    {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hr : EIReg D Bk (wOf D (B.alpha τ) ub)) (hL : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2)
    (hc : MemB1c S D B τ) (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D τ) x| ≤ 0.6) :
    SA.D1.CoreChartT S D B τ :=
  coreChartT_of_box S hN hR hTE hCN hγ ht hReg hYm hα hub heq
    (coreBox_wj (u := B.uAt τ) hW hTE heq hr (lam_rep_le hTE heq hL) hc.w60 hc.d1 hs1)

/-- **The shell data at one time**: `shellChart_of_box`'s conclusion plus C-1 (`HasDerivAt Y (Y′ σ) σ`, `0 < Y′ σ`)
at every shell point `σ = x + σ_tip`, `x ∈ [57, 60)`. -/
def ShellData (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (ub : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ico (57 : ℝ) 60,
    HasDerivAt (chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y
      ((chartW S D (-S.sigmaTip) (B.alpha τ) ub).dY (x + S.sigmaTip)) (x + S.sigmaTip) ∧
    0 < (chartW S D (-S.sigmaTip) (B.alpha τ) ub).dY (x + S.sigmaTip) ∧
    (∀ k ≤ 4,
      sDer k (B.vA τ) (Real.log ((chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip))) =
        sDer k (fun σ' => deriv (B.w D τ) (σ' + -S.sigmaTip) + SA.D1.TR.dProfC D (B.alpha τ) (-S.sigmaTip) σ')
            (Real.log (x + S.sigmaTip))
          + (Ak k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip))
              + pExp ^ k * (Uprof (B.alpha τ) (x + S.sigmaTip)
                - Uprof (B.alpha τ) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y)))
          + Bk2 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x
          + Bk3 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 4 ub x
          + Bk4 k (x + S.sigmaTip) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 5 ub x
          + EQ k (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x ^ 2) ∧
    ShellBounds (x + S.sigmaTip) (B.alpha τ) (cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip))

/-- **The shell data at one time from `FluxPtHyp0`** (G3 + `shellChart_of_box` + C-1). -/
theorem shellData_of_P0 (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ) {Bk : Finset ℝ}
    {a b : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hP0 : Flux3.FluxPtHyp0 S D Bk (B.alpha τ) a b (wOf D (B.alpha τ) ub)) :
    ShellData S D B τ ub := by
  have hbox := shellBox_of_be (fun x hx => hP0.box.Bd.2 x ⟨by linarith [hx.1], by unfold xOR1; exact hx.2⟩)
    hP0.be
  have hSh := shellChart_of_box S hN hR hTE hCN hγ ht hReg hYm hP0.box.Ba hub heq hbox
  obtain ⟨hGS, hG⟩ := hReg
  obtain ⟨-, -, hk, hd⟩ := hGS
  have hc : Differentiable ℝ ((B.P τ).curve γ) := (Glue.curve_contDiff hγ ht).differentiable (by simp)
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  intro x hx
  have hxx : x + S.sigmaTip + -S.sigmaTip = x := by ring
  have hσ0 : 0 < x + S.sigmaTip := by linarith [hx.1]
  have hxI : x + S.sigmaTip + -S.sigmaTip ∈ Ioo (15 : ℝ) XS := by
    rw [hxx]; exact ⟨by linarith [hx.1], by unfold XS; exact hx.2⟩
  obtain ⟨hD, hpos, -⟩ := chartIdC_of_charts S hN hR D hc hG.1 hYm hub heq hk hd (α := B.alpha τ) hσ0 hxI
  exact ⟨hD, hpos, hSh x hx⟩

/-! ### 2. Window, generic `BSData` identified with a U-1 chart -/

section window

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

/-- The slice `uC(τ, ·)` is `C^∞` (`W_full`). -/
theorem slice_contDiff (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    ContDiff ℝ ∞ (fun x => uC (τ, x)) :=
  contDiff_iff_contDiffAt.2 fun x => contDiffAt_slice hU.W_open hU.u_smooth (hU.W_full ⟨hτ, mem_univ x⟩)

/-- The slice represents `B.uAt τ` on `[−60, 60]`. -/
theorem slice_eqOn {B : BSData} (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    EqOn (fun x => uC (τ, x)) (B.uAt τ) (Icc (-XS) XS) := fun x hx => (hu (τ, x) ⟨hτ, hx⟩).symm

/-- The slice is `wOf` of the slice chart. -/
theorem wSl_eq_wOf {B : BSData} {D' : SlowData} (hαe : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) {τ : ℝ}
    (hτ : τ ∈ Icc τ₁ σ) : U1P.wSl D' α uC τ = wOf D' (B.alpha τ) (fun x => uC (τ, x)) := by
  funext y
  simp only [U1P.wSl, U1.wFun, wOf, hαe τ hτ]

/-- `wOf` of the slice is in `EIReg`. -/
theorem slice_eiReg {B : BSData} (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (hαe : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    EIReg D.toSlowData (BU1 S) (wOf D.toSlowData (B.alpha τ) (fun x => uC (τ, x))) := by
  rw [← wSl_eq_wOf hαe hτ]
  exact eiReg_of_U1ConclX hU hτ

/-- **Ramp chart on the window.** -/
theorem rampChartC_window (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    (hW : NumEIW S eiC) (hCN : ChartNum S D.toSlowData) {I : Set ℝ} {γ' : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    (hγ : IsCDF I γ') (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hαe : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ)
    (ht : ∀ τ ∈ Icc τ₁ σ, (B.P τ).t ∈ I) (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ' θ₀ B τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ) (hα : ∀ τ ∈ Icc τ₁ σ, |B.alpha τ| ≤ alpha1)
    (hL : ∀ τ ∈ Icc τ₁ σ, LamOf S D.toSlowData (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    ∀ τ ∈ Icc τ₁ σ, SA.D1.TR.RampChartC (-S.sigmaTip) D.toSlowData B τ := fun τ hτ =>
  rampChartC_of_Lam S hN hR hTE hW hCN hγ (ht τ hτ) (hReg τ hτ) (hYm τ hτ) (hα τ hτ) (slice_contDiff hU hτ)
    (slice_eqOn hu hτ) (slice_eiReg hU hαe hτ) (hL τ hτ)

/-- **Core chart on the window.** -/
theorem coreChartT_window (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    (hW : NumEIW S eiC) (hCN : ChartNum S D.toSlowData) {I : Set ℝ} {γ' : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    (hγ : IsCDF I γ') (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hαe : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ)
    (ht : ∀ τ ∈ Icc τ₁ σ, (B.P τ).t ∈ I) (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ' θ₀ B τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ) (hα : ∀ τ ∈ Icc τ₁ σ, |B.alpha τ| ≤ alpha1)
    (hL : ∀ τ ∈ Icc τ₁ σ, LamOf S D.toSlowData (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2)
    (hc : ∀ τ ∈ Icc τ₁ σ, MemB1c S D.toSlowData B τ)
    (hs1 : ∀ τ ∈ Icc τ₁ σ, ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D.toSlowData τ) x| ≤ 0.6) :
    ∀ τ ∈ Icc τ₁ σ, SA.D1.CoreChartT S D.toSlowData B τ := fun τ hτ =>
  coreChartT_of_members S hN hR hTE hW hCN hγ (ht τ hτ) (hReg τ hτ) (hYm τ hτ) (hα τ hτ) (slice_contDiff hU hτ)
    (slice_eqOn hu hτ) (slice_eiReg hU hαe hτ) (hL τ hτ) (hc τ hτ) (hs1 τ hτ)

/-- **Shell data on the window** (call after `Be0`, which is the `be` field of `FluxPtHyp0`). -/
theorem shellChart_window (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    (hCN : ChartNum S D.toSlowData) {I : Set ℝ} {γ' : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    (hγ : IsCDF I γ') (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) (hαe : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ)
    (ht : ∀ τ ∈ Icc τ₁ σ, (B.P τ).t ∈ I) (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ' θ₀ B τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ)
    (hP0 : ∀ τ ∈ Icc τ₁ σ, Flux3.FluxPtHyp0 S D.toSlowData (BU1 S) (B.alpha τ) (B.a τ) (B.b τ)
      (U1P.wSl D.toSlowData α uC τ)) :
    ∀ τ ∈ Icc τ₁ σ, ShellData S D.toSlowData B τ (fun x => uC (τ, x)) := by
  intro τ hτ
  have hP := hP0 τ hτ
  rw [wSl_eq_wOf hαe hτ] at hP
  exact shellData_of_P0 S hN hR hTE hCN hγ (ht τ hτ) (hReg τ hτ) (hYm τ hτ) (slice_contDiff hU hτ)
    (slice_eqOn hu hτ) hP

end window

/-! ### 3. `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- `t(τ) ∈ I` on a window of the modulation path. -/
theorem t_mem_bsCanon (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) :
    ∀ τ ∈ Icc τ₁ σ, ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t ∈ I := by
  intro τ hτ
  have hs := hsol_window (D := D) hτm hsol hσ
  have hBP : (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ = toFP (P τ) := bsOfMod_P_of_le hτ.1
  rw [hBP]; exact (hs τ hτ).1.1.1

/-- **Ramp chart for `bsCanon`** on a window `[τ₁, σ]`, `τ₁ < σ < τ_mod` (= `SAHypT.chart` at every time). -/
theorem rampChartC_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : ChartNum S D.toSlowData)
    (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ)
    (hα : ∀ τ ∈ Icc τ₁ σ, |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1)
    (hL : ∀ τ ∈ Icc τ₁ σ, LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2) :
    ∀ τ ∈ Icc τ₁ σ,
      SA.D1.TR.RampChartC (-S.sigmaTip) D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ := by
  obtain ⟨W, uC, hU, hu, hαe, -⟩ := Traj.pathChart_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ)
    (θend := θend) hγ hsym (SA.D1.TR.tipEncl_bounds hTE) hτm hsol hlt hσ fun τ hτ => (hReg τ hτ).1
  exact rampChartC_window hN hR hTE hW hCN hγ hU hu hαe (t_mem_bsCanon hτm hsol hσ) hReg hYm hα hL

/-- **Core chart for `bsCanon`** on a window (the premise of `SA_coreChartT_statement` at every time). -/
theorem coreChartT_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : ChartNum S D.toSlowData)
    (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ)
    (hα : ∀ τ ∈ Icc τ₁ σ, |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1)
    (hL : ∀ τ ∈ Icc τ₁ σ, LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2)
    (hc : ∀ τ ∈ Icc τ₁ σ, MemB1c S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ)
    (hs1 : ∀ τ ∈ Icc τ₁ σ, ∀ x ∈ Icc (34.25 : ℝ) 60,
      yOf x * |wD2 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) x| ≤ 0.6) :
    ∀ τ ∈ Icc τ₁ σ, SA.D1.CoreChartT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ := by
  obtain ⟨W, uC, hU, hu, hαe, -⟩ := Traj.pathChart_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ)
    (θend := θend) hγ hsym (SA.D1.TR.tipEncl_bounds hTE) hτm hsol hlt hσ fun τ hτ => (hReg τ hτ).1
  exact coreChartT_window hN hR hTE hW hCN hγ hU hu hαe (t_mem_bsCanon hτm hsol hσ) hReg hYm hα hL hc hs1

/-- **Shell data for `bsCanon`** on a window, at the slices of a U-1 window chart `uC` identified with the data
(the outputs of `Traj.pathChart_bsCanon`, taken as hypotheses because the conclusion names `uC`). Call after `Be0`. -/
theorem shellChart_bsCanon (hγ : IsCDF I γ) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hαe : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hCN : ChartNum S D.toSlowData)
    (hReg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ)
    (hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ)
    (hP0 : ∀ τ ∈ Icc τ₁ σ, Flux3.FluxPtHyp0 S D.toSlowData (BU1 S)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ)
      (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)) :
    ∀ τ ∈ Icc τ₁ σ, ShellData S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ
      (fun x => uC (τ, x)) :=
  shellChart_window hN hR hTE hCN hγ hU hu hαe (t_mem_bsCanon hτm hsol hσ) hReg hYm hP0

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.TipRay.rampChartC_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChartC_of_Lam

/-- info: 'CWFlow.Hairclip.TipRay.coreChartT_of_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartT_of_members

/-- info: 'CWFlow.Hairclip.TipRay.shellData_of_P0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shellData_of_P0

/-- info: 'CWFlow.Hairclip.TipRay.rampChartC_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChartC_window

/-- info: 'CWFlow.Hairclip.TipRay.coreChartT_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartT_window

/-- info: 'CWFlow.Hairclip.TipRay.shellChart_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shellChart_window

/-- info: 'CWFlow.Hairclip.TipRay.rampChartC_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChartC_bsCanon

/-- info: 'CWFlow.Hairclip.TipRay.coreChartT_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartT_bsCanon

/-- info: 'CWFlow.Hairclip.TipRay.shellChart_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shellChart_bsCanon

end CWFlow.Hairclip.TipRay
