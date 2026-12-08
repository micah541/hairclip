import CWFlow.Hairclip.U1P.Join
import CWFlow.Hairclip.ModM.TipCongr

/-!
# Traj T3: the E0/E2 joins `rhsA = 2·pairE0`, `rhsB = 2·pairE2` (and `Λ′` as a sum of pairings)

`SCOPE_TRAJ_OBLIGATION.md` §1, energy chain step 2. U-1 (b) (`U1Concl.Lam_deriv`) gives
`Λ′ = rhsA + ε·rhsB + μ(rhsV0 + ε_I·rhsV2)` along the chart slice `w(τ) = wFun D α uC (τ, ·)`; the `V`-joins are
`U1P.rhsV0_eq_pair0`, `U1P.rhsV2_eq_pair2`. This module adds the two missing joins and assembles `Λ′` in the form
consumed by `Traj.pairings_le_totS_d2a`, i.e. evaluated at a **regular representative** `wb` (`EIReg`, `C⁴` on
`(−1, 61)`) with `wb = w(τ)` on `[−60, 60]` (the slice itself is only known on `[−60, 60]`; `hrep_bsCanon` supplies
such a `wb`).

* `rhsA_eq_pairE0`: `χ·w_τ = χ·wRHS1` on `[0, x_χ₁]` (`U1Concl.w_eq` + uniqueness of one-sided derivatives on
  `[τ₁, τ′]`, needs `τ₁ < τ′`), then congruence `w(τ) ↦ wb` (`ModM.TipCongr`).
* `rhsB_eq_pairE2`: in addition `ipRho` symmetry and `(ρg″)″/ρ = D_ρ g` for `g = χ·wb` off `{x_χ₀, x_χ₁}`
  (`dd_rho_wt2_eq`, `ρ = e^{−φ}`; `w̃` is `C⁴` off the two corners by `EI.reg_wt_cd4`), so the integrands agree a.e.
* `pair0_congr_XS`, `pair2_congr_XS`: the `E_I` pairings only see `w` on `[−60, 60]` (at `x = 60`, `ζ = 0`).
* `lam_deriv_pairings`: `HasDerivWithinAt Λ (2·(pairE0 + ε pairE2 + μ(pair0 + ε_I pair2))(wb)) [τ₁, τ′] τ`.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P GraphOp EIS E02S

/-! ### `(ρg″)″/ρ = D_ρ g` for `g = w̃` -/

/-- **`(ρ w̃″)″ = ρ·D_ρ w̃`** at every point of `(−1, 61)` off the two corners of `χ` (`ρ = e^{−φ}`). -/
theorem dd_rho_wt2_eq (S : Shrinker) {D : SlowData} {Bf : Finset ℝ} {w : ℝ → ℝ} (hR : EIReg D Bf w) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 61) (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) :
    deriv (deriv fun y => rho y * iteratedDeriv 2 (wTilde S w) y) x = rho x * Drho (wTilde S w) x := by
  set wt := wTilde S w with hwt
  have hW2 : ∀ y ∈ Ioo (-1 : ℝ) 61, HasDerivAt (iteratedDeriv 2 wt) (iteratedDeriv 3 wt y) y := fun y hy =>
    EI.hasDerivAt_iteratedDeriv_of_contDiffAt (EI.reg_wt_cd3 S hR hy) (by norm_num)
  have hW3 : HasDerivAt (iteratedDeriv 3 wt) (iteratedDeriv 4 wt x) x :=
    EI.hasDerivAt_iteratedDeriv_of_contDiffAt (EI.reg_wt_cd4 S hR hx h0 h1) (by norm_num)
  have hρ : ∀ y, HasDerivAt rho (-(dphi y * rho y)) y := EI.hasDerivAt_rho
  have hdφd : Differentiable ℝ dphi := K6.contDiff_dphi.differentiable (by norm_num)
  have hdA : deriv (fun y => rho y * iteratedDeriv 2 wt y) =ᶠ[𝓝 x]
      fun y => -(dphi y * rho y) * iteratedDeriv 2 wt y + rho y * iteratedDeriv 3 wt y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => ((hρ y).mul (hW2 y hy)).deriv
  rw [hdA.deriv_eq]
  have h : HasDerivAt (fun y => -(dphi y * rho y) * iteratedDeriv 2 wt y + rho y * iteratedDeriv 3 wt y) _ x :=
    (((hdφd x).hasDerivAt.mul (hρ x)).neg.mul (hW2 x hx)).add ((hρ x).mul hW3)
  rw [h.deriv]
  unfold Drho dphi2
  simp only [Pi.neg_apply, Pi.mul_apply]
  ring

/-! ### The `τ`-derivative of the slice is `wRHS1` -/

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

/-- `∂_τ w(τ, x) = wRHS1(w(τ))(x)` on `[−60, 60]` (`U1Concl.w_eq`; `τ₁ < τ′` for uniqueness). -/
theorem tauD_eq_wRHS1 (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (hlt : τ₁ < τ')
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Icc (-XS) XS) :
    tauD τ₁ τ' (wFun D.toSlowData α uC) (τ, x) =
      EIS.wRHS1 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) (fun y => wFun D.toSlowData α uC (τ, y)) x := by
  have hd := (h.w_eq τ hτ x hx).derivWithin (uniqueDiffOn_Icc hlt τ hτ)
  exact hd.trans (congrFun (wRHS_eq_wRHS1 (S := S) (D := D) (Aa := Aa) (Ab := Ab) (Aβ := Aβ) (t := t)
    (lam := lam) (xi := xi) (α := α) (uC := uC) τ) x)

/-- Along with `wb = w(τ)` on `[−60, 60]`: `∂_τ w(τ, x) = wRHS1(wb)(x)` on `(−60, 60)`. -/
theorem tauD_eq_wRHS1_rep (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (hlt : τ₁ < τ')
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {wb : ℝ → ℝ}
    (hEq : EqOn wb (fun y => wFun D.toSlowData α uC (τ, y)) (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    tauD τ₁ τ' (wFun D.toSlowData α uC) (τ, x) =
      EIS.wRHS1 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) wb x := by
  rw [tauD_eq_wRHS1 h hlt hτ (Ioo_subset_Icc_self hx)]
  exact ModM.wRHS1_congr_of_eventuallyEq (ModM.eventuallyEq_of_eqOn_XS hEq.symm hx) _ _ _ _

/-! ### The joins -/

/-- **`rhsA = 2·pairE0`** at a regular representative `wb` of the slice `w(τ)`. -/
theorem rhsA_eq_pairE0 (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (hlt : τ₁ < τ')
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {wb : ℝ → ℝ}
    (hEq : EqOn wb (fun y => wFun D.toSlowData α uC (τ, y)) (Icc (-XS) XS)) :
    rhsA S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ =
      2 * pairE0 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) wb := by
  unfold rhsA pairE0 ipRho
  congr 1
  refine ModM.integral_xChi1_congr_XS hlo hhi fun x hx => ?_
  try beta_reduce
  rw [tauD_eq_wRHS1_rep h hlt hτ hEq hx]
  have hw : wTilde S (fun y => wFun D.toSlowData α uC (τ, y)) x = wTilde S wb x :=
    (ModM.wTilde_eqOn_XS (S := S) hEq (Ioo_subset_Icc_self hx)).symm
  rw [hw]
  rfl

/-- **`rhsB = 2·pairE2`** at a regular representative `wb` of the slice `w(τ)`. -/
theorem rhsB_eq_pairE2 (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (hlt : τ₁ < τ')
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {Bf : Finset ℝ} {wb : ℝ → ℝ} (hR : EIReg D.toSlowData Bf wb)
    (hEq : EqOn wb (fun y => wFun D.toSlowData α uC (τ, y)) (Icc (-XS) XS)) :
    rhsB S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ =
      2 * pairE2 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) wb := by
  have hX1 : 0 ≤ S.xChi1 := E02S.xChi1_nonneg hhi
  -- `w̃(τ) = w̃(wb)` near every point of `(−60, 60)`
  have hT : ∀ y ∈ Ioo (-XS) XS, wTilde S (fun z => wFun D.toSlowData α uC (τ, z)) =ᶠ[𝓝 y] wTilde S wb :=
    fun y hy => ModM.eventuallyEq_of_eqOn_XS (ModM.wTilde_eqOn_XS (S := S) hEq.symm) hy
  have hF : ∀ x ∈ Ioo (-XS) XS,
      (fun y => rho y * iteratedDeriv 2 (wTilde S fun z => wFun D.toSlowData α uC (τ, z)) y) =ᶠ[𝓝 x]
      fun y => rho y * iteratedDeriv 2 (wTilde S wb) y := fun x hx =>
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => by
      simp only [(hT y hy).iteratedDeriv_eq 2]
  unfold rhsB pairE2 ipRho
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hc : ({S.xChi0, S.xChi1} : Set ℝ).Countable := (Set.toFinite _).countable
  filter_upwards [hc.ae_notMem volume] with x hxn hx
  rw [uIoc_of_le hX1] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
  have hxc : x ∈ Icc (0 : ℝ) S.xChi1 := Ioc_subset_Icc_self hx
  have hxI : x ∈ Ioo (-XS) XS := ModM.Icc_xChi1_sub_Ioo_XS hlo hxc
  have hx61 : x ∈ Ioo (-1 : ℝ) 61 := E02S.Icc_sub61 hlo hxc
  have hdd : deriv (deriv fun y => rho y * iteratedDeriv 2 (wTilde S fun z => wFun D.toSlowData α uC (τ, z)) y) x
      = rho x * Drho (wTilde S wb) x := by
    rw [(hF x hxI).deriv.deriv_eq]
    exact dd_rho_wt2_eq S hR hx61 hxn.1 hxn.2
  have hρ : rho x ≠ 0 := (rho_pos x).ne'
  try beta_reduce
  rw [hdd, tauD_eq_wRHS1_rep h hlt hτ hEq hxI, mul_div_cancel_left₀ _ hρ]
  simp only [wtTau]
  ring

/-! ### The `E_I` pairings only see `w` on `[−60, 60]` -/

section congr

variable {S' : Shrinker} {D' : SlowData} {w₁ w₂ : ℝ → ℝ}

private theorem xI_mem {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) (h60 : x < xOR1) : x ∈ Ioo (-XS) XS :=
  ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
    by have := h60; norm_num [xOR1, XS] at this ⊢; linarith⟩

private theorem wRHS1_ev (h : EqOn w₁ w₂ (Icc (-XS) XS)) (α a b β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    wRHS1 S' D' α a b β w₁ =ᶠ[𝓝 x] wRHS1 S' D' α a b β w₂ :=
  Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy =>
    ModM.wRHS1_congr_of_eventuallyEq (ModM.eventuallyEq_of_eqOn_XS h hy) α a b β

private theorem vOf_ev (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    vOf w₁ =ᶠ[𝓝 x] vOf w₂ :=
  Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => by
    simp only [vOf, ModM.deriv_congr_XS h hy]

/-- `pair0` only sees `w` on `[−60, 60]`. -/
theorem pair0_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) (α a b β : ℝ) :
    EIS.pair0 S' D' α a b β w₁ = EIS.pair0 S' D' α a b β w₂ := by
  unfold EIS.pair0
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  rcases eq_or_lt_of_le hx.2 with h60 | h60
  · have hz : zeta x = 0 := zeta_of_ge (by rw [h60]; norm_num [xOR1])
    simp only [EIS.vtau, hz, zero_mul, mul_zero]
  · have hxI := xI_mem hx h60
    simp only [EIS.vtau, (vOf_ev h hxI).eq_of_nhds, (wRHS1_ev (S' := S') (D' := D') h α a b β hxI).deriv_eq]

/-- `pair2` only sees `w` on `[−60, 60]`. -/
theorem pair2_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) (α a b β : ℝ) :
    EIS.pair2 S' D' α a b β w₁ = EIS.pair2 S' D' α a b β w₂ := by
  unfold EIS.pair2
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  rcases eq_or_lt_of_le hx.2 with h60 | h60
  · have hz : zeta x = 0 := zeta_of_ge (by rw [h60]; norm_num [xOR1])
    simp only [EIS.vtau, hz, zero_mul, mul_zero]
  · have hxI := xI_mem hx h60
    have hv := vOf_ev h hxI
    simp only [EIS.vtau, EIS.D2v, hv.iteratedDeriv_eq 2, hv.iteratedDeriv_eq 3, hv.iteratedDeriv_eq 4,
      (wRHS1_ev (S' := S') (D' := D') h α a b β hxI).deriv_eq]

end congr

/-! ### `Λ′` as a sum of pairings at the representative -/

/-- **`Λ′ = 2·(pairE0 + ε·pairE2 + μ(pair0 + ε_I·pair2))`**, all four pairings evaluated at a regular representative
`wb` of the slice `w(τ)` (the input form of `Traj.pairings_le_totS_d2a`). -/
theorem lam_deriv_pairings (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (hlt : τ₁ < τ')
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {Bf : Finset ℝ} {wb : ℝ → ℝ} (hR : EIReg D.toSlowData Bf wb)
    (hEq : EqOn wb (fun y => wFun D.toSlowData α uC (τ, y)) (Icc (-XS) XS)) :
    HasDerivWithinAt (fun σ => Lam S (fun y => wFun D.toSlowData α uC (σ, y)))
      (2 * (pairE0 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
              (Aβ (K5.framePt4 t lam xi α τ)) wb
          + epsE * pairE2 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
              (-Ab (K5.framePt4 t lam xi α τ)) (Aβ (K5.framePt4 t lam xi α τ)) wb
          + muL * (EIS.pair0 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
              (-Ab (K5.framePt4 t lam xi α τ)) (Aβ (K5.framePt4 t lam xi α τ)) wb
            + epsI * EIS.pair2 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
              (-Ab (K5.framePt4 t lam xi α τ)) (Aβ (K5.framePt4 t lam xi α τ)) wb)))
      (Icc τ₁ τ') τ := by
  have hd := h.Lam_deriv τ hτ
  rw [rhsA_eq_pairE0 h hlt hlo hhi hτ hEq, rhsB_eq_pairE2 h hlt hlo hhi hτ hR hEq,
    rhsV0_eq_pair0 h hτ, rhsV2_eq_pair2 h hτ, ← pair0_congr_XS hEq, ← pair2_congr_XS hEq] at hd
  refine hd.congr_deriv ?_
  ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.dd_rho_wt2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dd_rho_wt2_eq

/-- info: 'CWFlow.Hairclip.Traj.rhsA_eq_pairE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rhsA_eq_pairE0

/-- info: 'CWFlow.Hairclip.Traj.rhsB_eq_pairE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rhsB_eq_pairE2

/-- info: 'CWFlow.Hairclip.Traj.pair0_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair0_congr_XS

/-- info: 'CWFlow.Hairclip.Traj.pair2_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair2_congr_XS

/-- info: 'CWFlow.Hairclip.Traj.lam_deriv_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_deriv_pairings

end CWFlow.Hairclip.Traj
