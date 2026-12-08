import CWFlow.Hairclip.ModM.CoreBoxesClosed
import CWFlow.Hairclip.ModM.E02Block2
import CWFlow.Hairclip.U1P.ModB
import CWFlow.Hairclip.U1P.U1Main
import CWFlow.Hairclip.K5JoinOpen
import CWFlow.Hairclip.GraphOpMain
import CWFlow.Hairclip.Lift.JointChart
import CWFlow.Hairclip.NormalChartLocal
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unit M (M3a): complete `U1.ContSet` for `BmodM` (`bridgeM_holds`, `subM_holds`, `cMod_chain_eq_wtTau`, `contSet_BmodM`)

Completes the modulation-continuation interface on unit M's side (`ModM/ContSetM.lean`):

* `modSystem_eq_wtTau`: at any `P` with `tlx P ∈ OGS S I γ θtip` and any `(a, b, β) : ℝ × ℝ × ℝ`,
  differentiating `cMod_j` along an affine path `Q(σ) = P + σ • frameField(a, b, β)(P)` via
  `U1P.hasFDerivAt_pint` and `GraphOp.wEquation` (with `Lift.local_chart_E` + `K5.chartAt_of_graph`) gives
  `r_j + a m_{0j} + b m_{1j} + β m_{2j} = ⟨wtTau(α, a, -b, β, w(P)), f_j⟩_ρ`.
* `bridgeM_holds : bridgeM_statement`: specializing to `(a, b, β) = AMod(P)` on `OMod` yields
  `ModEq S D P.2.2.2 (AMod P 0) (-(AMod P 1)) (AMod P 2) (wAt P)`.
* `mMod_eq_G_add_E`: subtracting `(0, 0, 0)` from `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` in `modSystem_eq_wtTau`
  gives `mMod P = diag(-1, 1, -1) * (G + E)`.
* `subM_holds : subM_statement`: on `BmodM`, `tlx P ∈ OGS`, and `solve3` + `neumann3` (`ModArith.nu_lt`) imply
  `(mMod P)ᵀ` has trivial kernel, hence `(mMod P).det ≠ 0`, so `BmodM ⊆ OMod`.
* `cMod_chain_eq_wtTau`: along an ODE path `P' = modField(P)` inside `OMod`, `U1P.U1X_holds` (`w_eq`) +
  `U1P.hasFDerivAt_pint` + `modSystem_eq_wtTau` give `HasDerivWithinAt (cMod_j ∘ P) 0 (Icc τ₁ τ') τ`.
* `contSet_BmodM` (for `Icc t₀ Tend ⊆ I`, using `bmodM_closed_zero`) and `contSet_BmodM_Iend` (for `Iend t₀ Tend`,
  using `bmodM_closed_zero_Iend`): complete `U1.ContSet` instances for `BmodM` at `cbarM Bbar` and `2.5e-4`.
-/

open Set Filter Topology Metric MeasureTheory intervalIntegral Matrix
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-! ### Local helpers for `wRHS` / `wtTau` transfer -/

private theorem wRHS_eq_wRHS1_of_eqOn {S : Shrinker} {D : Step3.SlowData} {α a bg β : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {τ : ℝ} {w : ℝ → ℝ}
    (hweq : ∀ y ∈ Ioo (-XS) XS, K5.wPath D α u τ y = w y)
    {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    K5.wRHS S D α a bg β u τ x = wRHS1 S D (α τ) (a τ) (bg τ) (β τ) w x := by
  have hw : K5.wPath D α u τ =ᶠ[𝓝 x] w :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hweq
  have hu : (fun y => u (τ, y)) =ᶠ[𝓝 x] uOf D (α τ) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [uOf, ← hweq y hy, K5.wPath, Step3.wOf_add_u0]
  unfold K5.wRHS wRHS1 GraphOp.LAt GraphOp.NAt GraphOp.MAt
  beta_reduce
  rw [hw.eq_of_nhds, hw.deriv_eq, hw.iteratedDeriv_eq 2, hw.iteratedDeriv_eq 3, hw.iteratedDeriv_eq 4,
    hu.eq_of_nhds, hu.deriv_eq]

private theorem xChi1_nonneg_of_tip {S : Shrinker} (htip : SigmaTipBox S) : (0 : ℝ) ≤ S.xChi1 := by
  have := htip.2; unfold Shrinker.xChi1; linarith

private theorem Icc_xChi1_sub_Ioo {S : Shrinker} (htip : SigmaTipBox S) :
    Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-XS) XS := fun x hx =>
  ⟨by unfold XS; linarith [hx.1], by
    have h1 := htip.1
    have h2 : S.xChi1 = 32 - S.sigmaTip := rfl
    have h3 := hx.2
    unfold XS; linarith⟩

/-! ### Master modulation identity at a `(GS°)` point -/

/-- Along an affine path `Q(σ) = P + σ • frameField(a, b, β)(P)` through `P ∈ OGSP`, equating the chain rule
on `cMod_j` with differentiation under the integral (`U1P.hasFDerivAt_pint`) + `GraphOp.wEquation` gives
`r_j(P) + a m_{0j}(P) + b m_{1j}(P) + β m_{2j}(P) = ⟨wtTau(α, a, -b, β, w(P)), f_j⟩_ρ`. -/
theorem modSystem_eq_wtTau
    (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : P4} (hP : tlx P ∈ OGS S I γ θtip) (a b β : ℝ) (j : Fin 3) :
    rMod S D γ θtip P j + a * mMod S D γ θtip P 0 j + b * mMod S D γ θtip P 1 j + β * mMod S D γ θtip P 2 j
      = ipRho S (wtTau S D P.2.2.2 a (-b) β (wAt S D γ θtip P)) (fMod S D j) := by
  have hOGSP : P ∈ OGSP S I γ θtip := hP
  have hX0 : (0 : ℝ) ≤ S.xChi1 := xChi1_nonneg_of_tip htip
  have hXO : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-XS) XS := Icc_xChi1_sub_Ioo htip
  have hXS : Icc (0 : ℝ) S.xChi1 ⊆ Icc (-XS) XS := hXO.trans Ioo_subset_Icc_self
  -- 1. Affine path `Q` through `P` with velocity `v = frameField(a, b, β)(P)`
  set v : P4 := Lift.frameField D.lamt (fun _ => a) (fun _ => b) (fun _ => β) P with hvdef
  set Q : ℝ → P4 := fun σ =>
    (P.1 + σ * v.1, P.2.1 + σ * v.2.1, P.2.2.1 + σ * v.2.2.1, P.2.2.2 + σ * v.2.2.2) with hQdef
  have hQ0 : Q 0 = P := by simp [hQdef]
  have hQd : HasDerivAt Q v 0 := by
    have h1 : HasDerivAt (fun σ => P.1 + σ * v.1) v.1 0 := by
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add P.1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun σ => P.2.1 + σ * v.2.1) v.2.1 0 := by
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add P.2.1).congr_deriv (by ring)
    have h3 : HasDerivAt (fun σ => P.2.2.1 + σ * v.2.2.1) v.2.2.1 0 := by
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.1).const_add P.2.2.1).congr_deriv (by ring)
    have h4 : HasDerivAt (fun σ => P.2.2.2 + σ * v.2.2.2) v.2.2.2 0 := by
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const v.2.2.2).const_add P.2.2.2).congr_deriv (by ring)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  -- 2. Derivative of `cMod j ∘ Q` at `0` via chain rule (`cMod_smooth`)
  have hcF : HasFDerivAt (cMod S D γ θtip j) (fderiv ℝ (cMod S D γ θtip j) P) P :=
    (((cMod_smooth S D hγ hsym htip hf3 j).contDiffAt
      ((OGSP_open S hγ hsym).mem_nhds hOGSP)).differentiableAt (by simp)).hasFDerivAt
  have hd_chain : HasDerivAt (fun σ => cMod S D γ θtip j (Q σ))
      (fderiv ℝ (cMod S D γ θtip j) P v) 0 := by
    have hcF' : HasFDerivAt (cMod S D γ θtip j) (fderiv ℝ (cMod S D γ θtip j) P) (Q 0) := by
      rw [hQ0]; exact hcF
    exact hcF'.comp_hasDerivAt 0 hQd
  have hv_basis : v = (P.2.1 ^ 4) • eT + (-(1 / 4 - a) * P.2.1) • eL
      + (-(P.2.1 * b)) • eX + (D.lamt * P.2.2.2 + β) • eA := by
    simp only [hvdef, Lift.frameField, eT, eL, eX, eA]
    ext <;> simp
  have hLv : fderiv ℝ (cMod S D γ θtip j) P v
      = rMod S D γ θtip P j + a * mMod S D γ θtip P 0 j + b * mMod S D γ θtip P 1 j
        + β * mMod S D γ θtip P 2 j := by
    rw [hv_basis]
    simp only [map_add, map_smul, smul_eq_mul, mMod, rMod, dcMod, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hLv] at hd_chain
  -- 3. Local jointly smooth tip chart `(Θ, 𝒰)` near `tlx P`, restricted to `OGS`
  obtain ⟨hI, hl, u₀, θ₀, hc₀, hθ₀, hk₀, -⟩ := id hP
  obtain ⟨hDo, hDs⟩ := Lift.frameFam_smooth hγ
  obtain ⟨𝒩, v₀, Θ, 𝒰, h𝒩, hq₀𝒩, hv₀, hIv₀, hΘs, h𝒰s, hWprop, h₀eq, huniq⟩ :=
    Lift.local_chart_E hDo hDs (by norm_num [XS] : (0 : ℝ) < XS) hc₀ hk₀ fun x _ => ⟨hI, hl.ne'⟩
  set 𝒩' : Set (ℝ × ℝ × ℝ) := 𝒩 ∩ OGS S I γ θtip with h𝒩'def
  have h𝒩'o : IsOpen 𝒩' := h𝒩.inter (OGS_open S hγ hsym)
  have hq₀𝒩' : tlx P ∈ 𝒩' := ⟨hq₀𝒩, hP⟩
  have hgsU_eq : ∀ q ∈ 𝒩', ∀ α' : ℝ, ∀ x ∈ Icc (-XS) XS,
      gsU S γ θtip ⟨q.1, q.2.1, q.2.2, α'⟩ x = 𝒰 (q, x) := by
    intro q hq α' x hx
    have hGS : GSoAt S γ θtip ⟨q.1, q.2.1, q.2.2, α'⟩ := hq.2.2.2
    obtain ⟨θ', hc', hθ'0, hk', -⟩ := gsU_spec hGS
    exact (huniq q hq.1 (gsU S γ θtip ⟨q.1, q.2.1, q.2.2, α'⟩) θ' hc' (hθ'0.trans hθ₀.symm) hk' x hx).2
  -- 4. Pull `(Θ, 𝒰)` back along `Q` on `U₀ = q⁻¹(𝒩')`
  set t : ℝ → ℝ := fun σ => (Q σ).1 with htdef
  set lam : ℝ → ℝ := fun σ => (Q σ).2.1 with hlamdef
  set xi : ℝ → ℝ := fun σ => (Q σ).2.2.1 with hxidef
  set α : ℝ → ℝ := fun σ => (Q σ).2.2.2 with hαdef
  set q : ℝ → ℝ × ℝ × ℝ := fun σ => tlx (Q σ) with hqdef
  have hq_cont : ContDiff ℝ ∞ q := by
    have h1 : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_id.mul contDiff_const)
    have h2 : ContDiff ℝ ∞ lam := contDiff_const.add (contDiff_id.mul contDiff_const)
    have h3 : ContDiff ℝ ∞ xi := contDiff_const.add (contDiff_id.mul contDiff_const)
    exact h1.prodMk (h2.prodMk h3)
  set U₀ : Set ℝ := q ⁻¹' 𝒩' with hU₀def
  have hU₀o : IsOpen U₀ := h𝒩'o.preimage hq_cont.continuous
  have h0U₀ : (0 : ℝ) ∈ U₀ := by simp only [hU₀def, mem_preimage, hqdef, hQ0]; exact hq₀𝒩'
  have hU₀v₀ : IsOpen (U₀ ×ˢ v₀) := hU₀o.prod hv₀
  set u : ℝ × ℝ → ℝ := fun p => 𝒰 (q p.1, p.2) with hudef
  set ϑ : ℝ × ℝ → ℝ := fun p => Θ (q p.1, p.2) with hϑdef
  have hm_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((q p.1, p.2) : (ℝ × ℝ × ℝ) × ℝ)) :=
    (hq_cont.comp contDiff_fst).prodMk contDiff_snd
  have hus : ContDiffOn ℝ ∞ u (U₀ ×ˢ v₀) :=
    h𝒰s.comp hm_sm.contDiffOn fun p hp => ⟨hp.1.1, hp.2⟩
  have hϑs : ContDiffOn ℝ ∞ ϑ (U₀ ×ˢ v₀) :=
    hΘs.comp hm_sm.contDiffOn fun p hp => ⟨hp.1.1, hp.2⟩
  have hts : ContDiffOn ℝ ∞ t U₀ := (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  have hlams : ContDiffOn ℝ ∞ lam U₀ := (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  have hxis : ContDiffOn ℝ ∞ xi U₀ := (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  have hlam_ne : ∀ σ ∈ U₀, lam σ ≠ 0 := fun σ hσ => hσ.2.2.1.ne'
  obtain ⟨-, hΓs⟩ := NormalChart.frameCurve_smooth I γ hγ t lam xi U₀ hU₀o hts hlams hxis hlam_ne
  have hU₀_sub : {τ | τ ∈ U₀ ∧ t τ ∈ I} = U₀ := by
    ext τ; exact ⟨fun h => h.1, fun h => ⟨h, h.2.1⟩⟩
  rw [hU₀_sub] at hΓs
  -- 5. Apply `K5.chartAt_of_graph` + `GraphOp.wEquation` at `(0, x)` for every `x ∈ [0, S.xChi1]`
  have hchart : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      GraphOp.NormalGraphChartAt S (frameCurve γ t lam xi) u ϑ 0 x := by
    intro x hx
    have hgr : ∀ p ∈ U₀ ×ˢ v₀, frameCurve γ t lam xi (p.1, ϑ p) = S.Psi p.2 (u p) := by
      intro p hp
      have hw := (hWprop (q p.1, p.2) ⟨hp.1.1, hp.2⟩).2.1
      first
        | exact hw
        | simpa [frameCurve, Lift.frameFam, t, lam, xi, q, ϑ, u, tlx] using hw
    have hne : ∀ p ∈ U₀ ×ˢ v₀, CWFlow.Curve.pθ ϑ p ≠ 0 := by
      intro p hp
      have hdΘ : DifferentiableAt ℝ Θ (q p.1, p.2) :=
        (hΘs.contDiffAt ((h𝒩.prod hv₀).mem_nhds ⟨hp.1.1, hp.2⟩)).differentiableAt (by simp)
      have hdz : HasDerivAt (fun z : ℝ => ((q p.1, z) : (ℝ × ℝ × ℝ) × ℝ))
          ((0, 1) : (ℝ × ℝ × ℝ) × ℝ) p.2 :=
        (hasDerivAt_const p.2 (q p.1)).prodMk (hasDerivAt_id p.2)
      have hpz : CWFlow.Curve.pθ ϑ p = Lift.pz Θ (q p.1, p.2) :=
        (hdΘ.hasFDerivAt.comp_hasDerivAt p.2 hdz).deriv
      rw [hpz]
      exact (hWprop (q p.1, p.2) ⟨hp.1.1, hp.2⟩).2.2
    have hal : GraphOp.alG (S.k x) (u (0, x)) ≠ 0 := by
      have hu0x : u (0, x) = u₀ x := by
        simp only [hudef, hqdef, hQ0]
        exact (h₀eq x (hXS hx)).2
      rw [hu0x]
      have hklt := hk₀ x (hXS hx)
      unfold GraphOp.alG
      linarith [(abs_lt.1 hklt).2]
    exact K5.chartAt_of_graph (hU₀o.prod isOpen_univ) hΓs hU₀v₀ hϑs hus
      (fun p hp => ⟨hp.1, mem_univ _⟩) hgr hne ⟨h0U₀, hIv₀ (hXS hx)⟩ hal
  have hdt : HasDerivAt t (lam 0 ^ 4) 0 := by
    simpa [htdef, hlamdef, hQdef, hvdef, Lift.frameField] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (P.2.1 ^ 4)).const_add P.1)
  have hdlam : HasDerivAt lam (-(1 / 4 - a) * lam 0) 0 := by
    simpa [hlamdef, hQdef, hvdef, Lift.frameField] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (-(1 / 4 - a) * P.2.1)).const_add P.2.1)
  have hdxi : HasDerivAt xi (-(lam 0 * b)) 0 := by
    simpa [hxidef, hlamdef, hQdef, hvdef, Lift.frameField] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (-(P.2.1 * b))).const_add P.2.2.1)
  have hdα : HasDerivAt α (D.lamt * α 0 + β) 0 := by
    simpa [hαdef, hQdef, hvdef, Lift.frameField] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (D.lamt * P.2.2.2 + β)).const_add P.2.2.2)
  have hwEq : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      HasDerivAt (fun σ => wOf D (α σ) (fun y => u (σ, y)) x)
        (GraphOp.LAt S (wOf D (α 0) (fun y => u (0, y))) x + GraphOp.PhiF S D (α 0) x
          + GraphOp.NAt S D (α 0) (wOf D (α 0) (fun y => u (0, y))) x
          + GraphOp.MAt S D (α 0) a (-b) β (fun y => u (0, y)) x) 0 := by
    intro x hx
    have hal : GraphOp.alG (S.k x) (u (0, x)) ≠ 0 := by
      have hu0x : u (0, x) = u₀ x := by simp only [hudef, hqdef, hQ0]; exact (h₀eq x (hXS hx)).2
      rw [hu0x]; unfold GraphOp.alG; linarith [(abs_lt.1 (hk₀ x (hXS hx))).2]
    exact GraphOp.wEquation S D I γ hγ t lam xi (fun _ => a) (fun _ => b) α (fun _ => β) u ϑ 0 x
      (by simp [htdef, hQdef]; exact hI) (by simp [hlamdef, hQdef]; exact hl) hdt hdlam hdxi hdα hal
      (hchart x hx)
  -- 6. Differentiate `cMod j ∘ Q` at `0` via `U1P.hasFDerivAt_pint`
  have hfc := continuous_fMod S D hf3 j
  have hchi : Continuous S.chi := E02S.cont_chi
  set g : ℝ → ℝ := fun x => rho x * S.chi x * fMod S D j x with hgdef
  have hgc : Continuous g := (E02S.continuous_rhoE.mul hchi).mul hfc
  have hpint := (hasFDerivAt_pint hX0 hgc.continuousOn hU₀o hv₀ (hXS.trans hIv₀) hus h0U₀).hasDerivAt
  have hφc : ContinuousOn (fun x => g x • pdE u (0, x)) (Icc 0 S.xChi1) :=
    hgc.continuousOn.smul ((pdE_smooth hU₀v₀ hus).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h0U₀, hIv₀ (hXS hx)⟩)
  have hφi : IntervalIntegrable (fun x => g x • pdE u (0, x)) volume 0 S.xChi1 :=
    hφc.intervalIntegrable_of_Icc hX0
  have hpint_val : pint 0 S.xChi1 g (pdE u) 0 1
      = ∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ u (0, x) (1, 0) := by
    unfold pint
    rw [ContinuousLinearMap.intervalIntegral_apply hφi 1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [pdE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  have hd_u : HasDerivAt (fun σ => ∫ x in (0 : ℝ)..S.xChi1, g x * u (σ, x))
      (∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ u (0, x) (1, 0)) 0 := by
    have hpint' := hpint
    rw [hpint_val] at hpint'
    first | exact hpint' | simpa only [pint, smul_eq_mul] using hpint'
  set c1 : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * S.chi x * D.psi3 x * fMod S D j x
  set c2 : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * S.chi x * D.h2 x * fMod S D j x
  have hd_sub : HasDerivAt (fun σ => (∫ x in (0 : ℝ)..S.xChi1, g x * u (σ, x)) - α σ * c1 - α σ ^ 2 * c2)
      ((∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ u (0, x) (1, 0))
        - (D.lamt * α 0 + β) * c1 - 2 * α 0 * (D.lamt * α 0 + β) * c2) 0 := by
    have h2 := hdα.mul_const c1
    have h3 := (hdα.pow 2).mul_const c2
    refine ((hd_u.sub h2).sub h3).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring
  have hev_cMod : (fun σ => cMod S D γ θtip j (Q σ))
      =ᶠ[𝓝 (0 : ℝ)] fun σ => (∫ x in (0 : ℝ)..S.xChi1, g x * u (σ, x)) - α σ * c1 - α σ ^ 2 * c2 := by
    refine Filter.eventually_of_mem (hU₀o.mem_nhds h0U₀) fun σ hσ => ?_
    have hsl : ContinuousOn (fun x => u (σ, x)) (Icc 0 S.xChi1) :=
      hus.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hσ, hIv₀ (hXS hx)⟩
    have h1 : IntervalIntegrable (fun x => g x * u (σ, x)) volume 0 S.xChi1 :=
      (hgc.continuousOn.mul hsl).intervalIntegrable_of_Icc hX0
    have h2 : IntervalIntegrable (fun x => α σ * (rho x * S.chi x * D.psi3 x * fMod S D j x))
        volume 0 S.xChi1 :=
      ((((E02S.continuous_rhoE.mul hchi).mul D.psi3_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc
        hX0).const_mul _
    have h3 : IntervalIntegrable (fun x => α σ ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D j x))
        volume 0 S.xChi1 :=
      ((((E02S.continuous_rhoE.mul hchi).mul D.h2_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc
        hX0).const_mul _
    have hcong : EqOn (fun x => rho x * (S.chi x * (gsU S γ θtip (toFP (Q σ)) x
        - α σ * D.psi3 x - α σ ^ 2 * D.h2 x)) * fMod S D j x)
        (fun x => g x * u (σ, x) - α σ * (rho x * S.chi x * D.psi3 x * fMod S D j x)
          - α σ ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D j x)) (uIcc 0 S.xChi1) := by
      intro x hx
      rw [uIcc_of_le hX0] at hx
      have hgs_eq : gsU S γ θtip (toFP (Q σ)) x = u (σ, x) := by
        simp only [toFP, hudef, hqdef, tlx]
        exact hgsU_eq (q σ) hσ (Q σ).2.2.2 x (hXS hx)
      simp only [hgdef, hgs_eq]
      ring
    show (∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (gsU S γ θtip (toFP (Q σ)) x
        - α σ * D.psi3 x - α σ ^ 2 * D.h2 x)) * fMod S D j x) = _
    rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hd_pint := hd_sub.congr_of_eventuallyEq hev_cMod
  -- 7. Identify the integral derivative with `ipRho S (wtTau ... (wAt P)) (fMod j)`
  have hu_deriv_pt : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      fderiv ℝ u (0, x) (1, 0) - (D.lamt * α 0 + β) * D.psi3 x - 2 * α 0 * (D.lamt * α 0 + β) * D.h2 x
        = wRHS1 S D P.2.2.2 a (-b) β (wAt S D γ θtip P) x := by
    intro x hx
    have hdu : HasDerivAt (fun σ => u (σ, x)) (fderiv ℝ u (0, x) (1, 0)) 0 :=
      K5.hasDerivAt_t hus hU₀v₀ ⟨h0U₀, hIv₀ (hXS hx)⟩
    have hdw : HasDerivAt (fun σ => wOf D (α σ) (fun y => u (σ, y)) x)
        (fderiv ℝ u (0, x) (1, 0) - (D.lamt * α 0 + β) * D.psi3 x - 2 * α 0 * (D.lamt * α 0 + β) * D.h2 x) 0 := by
      have h2 := hdα.mul_const (D.psi3 x)
      have h3 := (hdα.pow 2).mul_const (D.h2 x)
      refine ((hdu.sub h2).sub h3).congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring
    have heq_deriv := hdw.unique (hwEq x hx)
    have hweq : ∀ y ∈ Ioo (-XS) XS, K5.wPath D α (fun p => u p) 0 y = wAt S D γ θtip P y := by
      intro y hy
      have huy : u (0, y) = gsU S γ θtip (toFP P) y := by
        simp only [hudef, hqdef, hQ0]
        rw [(h₀eq y (Ioo_subset_Icc_self hy)).2]
        have hGSP : GSoAt S γ θtip (toFP P) := hP.2.2
        exact eq_gsU hGSP hc₀ hθ₀ y (Ioo_subset_Icc_self hy)
      simp only [K5.wPath, wAt, wOf, hαdef, hQ0, huy]
    have hRHS_eq := wRHS_eq_wRHS1_of_eqOn (S := S) (a := fun _ => a) (bg := fun _ => -b) (β := fun _ => β)
      hweq (hXO hx)
    simp only [K5.wRHS, K5.wPath, hαdef, hQ0] at hRHS_eq
    simpa [K5.wPath, hαdef, hQ0, hRHS_eq] using heq_deriv
  have hi_u : IntervalIntegrable (fun x => g x * fderiv ℝ u (0, x) (1, 0)) volume 0 S.xChi1 := by
    have hf : ContinuousOn (fun x => fderiv ℝ u (0, x) (1, 0)) (Icc 0 S.xChi1) :=
      (K5.continuousOn_fderiv_apply hus hU₀v₀ (1, 0)).comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨h0U₀, hIv₀ (hXS hx)⟩
    exact (hgc.continuousOn.mul hf).intervalIntegrable_of_Icc hX0
  have hi_psi : IntervalIntegrable (fun x => rho x * S.chi x * D.psi3 x * fMod S D j x) volume 0 S.xChi1 :=
    (((E02S.continuous_rhoE.mul hchi).mul D.psi3_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc hX0
  have hi_h2 : IntervalIntegrable (fun x => rho x * S.chi x * D.h2 x * fMod S D j x) volume 0 S.xChi1 :=
    (((E02S.continuous_rhoE.mul hchi).mul D.h2_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc hX0
  have hint_eq : (∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ u (0, x) (1, 0))
      - (D.lamt * α 0 + β) * c1 - 2 * α 0 * (D.lamt * α 0 + β) * c2
      = ipRho S (wtTau S D P.2.2.2 a (-b) β (wAt S D γ θtip P)) (fMod S D j) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hi_u (hi_psi.const_mul _),
      ← intervalIntegral.integral_sub (hi_u.sub (hi_psi.const_mul _)) (hi_h2.const_mul _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX0] at hx
    have hpt := hu_deriv_pt x hx
    calc g x * fderiv ℝ u (0, x) (1, 0)
          - (D.lamt * α 0 + β) * (rho x * S.chi x * D.psi3 x * fMod S D j x)
          - 2 * α 0 * (D.lamt * α 0 + β) * (rho x * S.chi x * D.h2 x * fMod S D j x)
        = g x * (fderiv ℝ u (0, x) (1, 0) - (D.lamt * α 0 + β) * D.psi3 x
            - 2 * α 0 * (D.lamt * α 0 + β) * D.h2 x) := by simp only [hgdef]; ring
      _ = g x * wRHS1 S D P.2.2.2 a (-b) β (wAt S D γ θtip P) x := by rw [hpt]
      _ = rho x * wtTau S D P.2.2.2 a (-b) β (wAt S D γ θtip P) x * fMod S D j x := by
            simp only [hgdef, wtTau]; ring
  rw [hint_eq] at hd_pint
  exact hd_chain.unique hd_pint

/-- `modSystem_eq_wtTau` for any `w` equal to `wAt P` on `[−60, 60]` (the pairing only reads `[0, x_χ₁]`;
`ModM/TipCongr.lean`, PROGRESS_LOG §44). -/
theorem modSystem_eq_wtTau_of_eqOn
    (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : P4} (hP : tlx P ∈ OGS S I γ θtip) {w : ℝ → ℝ} (hw : EqOn w (wAt S D γ θtip P) (Icc (-XS) XS))
    (a b β : ℝ) (j : Fin 3) :
    rMod S D γ θtip P j + a * mMod S D γ θtip P 0 j + b * mMod S D γ θtip P 1 j + β * mMod S D γ θtip P 2 j
      = ipRho S (wtTau S D P.2.2.2 a (-b) β w) (fMod S D j) := by
  rw [ipRho_wtTau_congr_XS htip.1 htip.2 hw]
  exact modSystem_eq_wtTau S D hγ hsym htip hf3 hP a b β j

/-! ### `bridgeM_holds`: `AMod` satisfies `ModEq` on `OMod` -/

/-- On `OMod`, `⟨wtTau(P.2.2.2, AMod P 0, -(AMod P 1), AMod P 2, wAt P), f_j⟩_ρ = 0` for `j = 0, 1, 2`. -/
theorem ipRho_wtTau_eq_zero
    (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : P4} (hP : P ∈ OMod S D I γ θtip) (j : Fin 3) :
    ipRho S (wtTau S D P.2.2.2 (AMod S D γ θtip P 0) (-(AMod S D γ θtip P 1)) (AMod S D γ θtip P 2)
      (wAt S D γ θtip P)) (fMod S D j) = 0 := by
  have hm := modSystem_eq_wtTau S D hγ hsym htip hf3 hP.1
    (AMod S D γ θtip P 0) (AMod S D γ θtip P 1) (AMod S D γ θtip P 2) j
  have hunit : IsUnit ((mMod S D γ θtip P)ᵀ).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hP.2
  have hx : (mMod S D γ θtip P)ᵀ *ᵥ AMod S D γ θtip P = -rMod S D γ θtip P := by
    simp only [AMod, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hxj := congrFun hx j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Pi.neg_apply] at hxj
  rw [← hm]
  linarith

/-- **`ModM.bridgeM_statement` proved**: `AMod` satisfies `ModEq` on `OMod` (hence on `BmodM`). -/
theorem bridgeM_holds : bridgeM_statement := by
  intro S D I γ θtip _B P hγ hsym htip hf3 hP _hreg
  refine ⟨?_, ?_, ?_⟩
  · simpa [fMod] using ipRho_wtTau_eq_zero S D hγ hsym htip hf3 hP 0
  · simpa [fMod] using ipRho_wtTau_eq_zero S D hγ hsym htip hf3 hP 1
  · simpa [fMod] using ipRho_wtTau_eq_zero S D hγ hsym htip hf3 hP 2

/-! ### `subM_holds`: `BmodM ⊆ OMod` via Neumann contraction -/

private theorem wtTau_sub_zero_ii
    {S : Shrinker} {D : Step3.SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w)
    (hT : NumE0T S D C) (hag : 0 < C.AG_MIN) (h0 : E0Box α w) (hf3 : Continuous D.f3)
    (a bg β : ℝ) (j : Fin 3) :
    IntervalIntegrable (fun x => rho x * wtTau S D α a bg β w x * fMod S D j x) volume 0 S.xChi1 := by
  have hb := E02S.xChi1_nonneg hhi
  have gr : GA S.xChi1 rho := E02S.ga_cont_global (S := S) E02S.continuous_rhoE
  have gchi : GA S.xChi1 S.chi := E02S.ga_cont_global E02S.cont_chi
  have gvj := fun k (hk : k ≤ 4) => E02S.ga_vj hlo hhi hr ht k hk
  have gwj := fun k (hk : k ≤ 4) => E02S.ga_wj hlo hr k hk
  have gLv : GA S.xChi1 (pLin S w) := E02S.ga_LAt hlo gvj
  have gLw : GA S.xChi1 (GraphOp.LAt S w) := E02S.ga_LAt hlo gwj
  have gC : GA S.xChi1 (pComm S w) := gLv.sub (gchi.mul gLw)
  have gM : GA S.xChi1 (pMod S D α a bg β w) := gchi.mul (GA.of_cont (E02S.cont_MAt hlo hr hT hag h0 a bg β))
  have gF : GA S.xChi1 (pForc S D α) := gchi.mul (GA.of_cont (E02S.cont_PhiF hlo hT hag h0))
  have gN : GA S.xChi1 (pNl S D α w) := gchi.mul (GA.of_cont (E02S.cont_NAt hlo hr hT hag h0))
  have gwt : GA S.xChi1 (wtTau S D α a bg β w) := by
    have e : wtTau S D α a bg β w = fun x => pLin S w x - pComm S w x + pMod S D α a bg β w x
        + pForc S D α x + pNl S D α w x := by
      funext x; simp only [wtTau, wRHS1, pLin, pComm, pMod, pForc, pNl]; ring
    rw [e]
    exact (((gLv.sub gC).add gM).add gF).add gN
  have gf : GA S.xChi1 (fMod S D j) := E02S.ga_cont_global (continuous_fMod S D hf3 j)
  exact ((gr.mul gwt).mul gf).ii hb

/-- `mMod P = diag(-1, 1, -1) * (G + E)` on `BmodM` (in fact whenever `tlx P ∈ OGS`, `EIReg`, `E02Tip`, `E0Box`). -/
private theorem mMod_eq_G_add_E
    {S : Shrinker} {D : Step3.SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {B : Finset ℝ} {C : E02C}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    (hT : NumE0T S D C) (hag : 0 < C.AG_MIN)
    {P : P4} (hP : tlx P ∈ OGS S I γ θtip) {w : ℝ → ℝ} (hw : EqOn w (wAt S D γ θtip P) (Icc (-XS) XS))
    (hr : EIReg D B w) (ht : E02Tip w)
    (h0 : E0Box P.2.2.2 w) (G' : ℝ × ℝ × ℝ) (S0 S1 S2 S3 : ℝ) :
    let v := gvOf S D G'
    let m := msOf S D P.2.2.2 0 0 0 w S0 S1 S2 S3
    (mMod S D γ θtip P 0 0 = -(v.m00 + m.e00) ∧ mMod S D γ θtip P 0 1 = -(v.m01 + m.e01) ∧
      mMod S D γ θtip P 0 2 = -(v.c0 + m.e02)) ∧
    (mMod S D γ θtip P 1 0 = v.m01 + m.e10 ∧ mMod S D γ θtip P 1 1 = v.m11 + m.e11 ∧
      mMod S D γ θtip P 1 2 = v.c1 + m.e12) ∧
    (mMod S D γ θtip P 2 0 = -(v.r0 + m.e20) ∧ mMod S D γ θtip P 2 1 = -(v.r1 + m.e21) ∧
      mMod S D γ θtip P 2 2 = -(v.g33 + m.e22)) := by
  set α := P.2.2.2
  have hlo := htip.1
  have hhi := htip.2
  have h000 := fun j => modSystem_eq_wtTau_of_eqOn S D hγ hsym htip hf3 hP hw 0 0 0 j
  have h100 := fun j => modSystem_eq_wtTau_of_eqOn S D hγ hsym htip hf3 hP hw 1 0 0 j
  have h010 := fun j => modSystem_eq_wtTau_of_eqOn S D hγ hsym htip hf3 hP hw 0 1 0 j
  have h001 := fun j => modSystem_eq_wtTau_of_eqOn S D hγ hsym htip hf3 hP hw 0 0 1 j
  simp only [neg_zero] at h000 h100 h001
  have ii := fun a bg β j => wtTau_sub_zero_ii hlo hhi hr ht hT hag h0 hf3 a bg β j
  have gr : GA S.xChi1 rho := E02S.ga_cont_global (S := S) E02S.continuous_rhoE
  have gchi : GA S.xChi1 S.chi := E02S.ga_cont_global E02S.cont_chi
  have gf : ∀ j, GA S.xChi1 (fMod S D j) := fun j => E02S.ga_cont_global (continuous_fMod S D hf3 j)
  have gA : GA S.xChi1 (chiA1 S D α w) := ga_chiA1 hlo hr hT hag h0
  have gB : GA S.xChi1 (chiB1 S D α w) := ga_chiB1 hlo hr hT hag h0
  have hb := E02S.xChi1_nonneg hhi
  have row0 : ∀ j : Fin 3, mMod S D γ θtip P 0 j
      = -(ipRho S (f1 S) (fMod S D j) + (-ipRho S (chiA1 S D α w) (fMod S D j))) := by
    intro j
    have hd : mMod S D γ θtip P 0 j = ipRho S (wtTau S D α 1 0 0 w) (fMod S D j)
        - ipRho S (wtTau S D α 0 0 0 w) (fMod S D j) := by linarith [h100 j, h000 j]
    rw [hd]
    unfold ipRho
    rw [← intervalIntegral.integral_sub (ii 1 0 0 j) (ii 0 0 0 j)]
    have e : (fun x => rho x * wtTau S D α 1 0 0 w x * fMod S D j x
          - rho x * wtTau S D α 0 0 0 w x * fMod S D j x)
        = fun x => -(rho x * f1 S x * fMod S D j x) + rho x * chiA1 S D α w x * fMod S D j x := by
      funext x
      simp only [wtTau, wRHS1, GraphOp.MAt, f1, chiA1]
      ring
    have hI1 : IntervalIntegrable (fun x => -(rho x * f1 S x * fMod S D j x)) volume 0 S.xChi1 :=
      ((gr.mul ga_f1).mul (gf j) |>.ii hb).neg
    have hI2 : IntervalIntegrable (fun x => rho x * chiA1 S D α w x * fMod S D j x) volume 0 S.xChi1 :=
      (gr.mul gA).mul (gf j) |>.ii hb
    rw [e, intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_neg]
    ring
  have row1 : ∀ j : Fin 3, mMod S D γ θtip P 1 j
      = ipRho S (f2 S) (fMod S D j) + (-ipRho S (chiB1 S D α w) (fMod S D j)) := by
    intro j
    have hd : mMod S D γ θtip P 1 j = ipRho S (wtTau S D α 0 (-1) 0 w) (fMod S D j)
        - ipRho S (wtTau S D α 0 0 0 w) (fMod S D j) := by linarith [h010 j, h000 j]
    rw [hd]
    unfold ipRho
    rw [← intervalIntegral.integral_sub (ii 0 (-1) 0 j) (ii 0 0 0 j)]
    have e : (fun x => rho x * wtTau S D α 0 (-1) 0 w x * fMod S D j x
          - rho x * wtTau S D α 0 0 0 w x * fMod S D j x)
        = fun x => rho x * f2 S x * fMod S D j x + -(rho x * chiB1 S D α w x * fMod S D j x) := by
      funext x
      simp only [wtTau, wRHS1, GraphOp.MAt, f2, chiB1]
      ring
    have hI1 : IntervalIntegrable (fun x => rho x * f2 S x * fMod S D j x) volume 0 S.xChi1 :=
      (gr.mul ga_f2).mul (gf j) |>.ii hb
    have hI2 : IntervalIntegrable (fun x => -(rho x * chiB1 S D α w x * fMod S D j x)) volume 0 S.xChi1 :=
      ((gr.mul gB).mul (gf j) |>.ii hb).neg
    rw [e, intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_neg]
  have row2 : ∀ j : Fin 3, mMod S D γ θtip P 2 j
      = -(ipRho S (g0 S D) (fMod S D j) + 2 * α * ipRho S (chiH2 S D) (fMod S D j)) := by
    intro j
    have hd : mMod S D γ θtip P 2 j = ipRho S (wtTau S D α 0 0 1 w) (fMod S D j)
        - ipRho S (wtTau S D α 0 0 0 w) (fMod S D j) := by linarith [h001 j, h000 j]
    rw [hd]
    unfold ipRho
    rw [← intervalIntegral.integral_sub (ii 0 0 1 j) (ii 0 0 0 j)]
    have e : (fun x => rho x * wtTau S D α 0 0 1 w x * fMod S D j x
          - rho x * wtTau S D α 0 0 0 w x * fMod S D j x)
        = fun x => -(rho x * g0 S D x * fMod S D j x
            + (2 * α) * (rho x * chiH2 S D x * fMod S D j x)) := by
      funext x
      simp only [wtTau, wRHS1, GraphOp.MAt, g0, chiH2]
      ring
    rw [e, intervalIntegral.integral_neg,
      intervalIntegral.integral_add ((gr.mul ga_g0).mul (gf j) |>.ii hb)
        (((gr.mul ga_chiH2).mul (gf j) |>.ii hb).const_mul (2 * α)),
      intervalIntegral.integral_const_mul]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa [gvOf, msOf, fMod] using row0 0
  · simpa [gvOf, msOf, fMod] using row0 1
  · simpa [gvOf, msOf, fMod] using row0 2
  · have hc := ipRho_comm S (f2 S) (f1 S)
    have h1 := row1 0
    simp only [fMod, Matrix.cons_val_zero] at h1
    simpa [gvOf, msOf, hc] using h1
  · simpa [gvOf, msOf, fMod] using row1 1
  · simpa [gvOf, msOf, fMod] using row1 2
  · simpa [gvOf, msOf, fMod] using row2 0
  · simpa [gvOf, msOf, fMod] using row2 1
  · simpa [gvOf, msOf, fMod] using row2 2

/-- Pointwise `BmodM` → `OMod` via Neumann contraction `ν < 1` from `ModArith`. The regularity is asked of a
`w̄` equal to `wAt P` on `[−60, 60]` (PROGRESS_LOG §44). -/
theorem subM_point
    {S : Shrinker} {D : Step3.SlowData} {I J : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ} {B : Finset ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (N : ModNum S D B) (hJI : J ⊆ I)
    {P : P4} (hP : P ∈ BmodM S D J γ θtip Λbar)
    (hreg : ∃ wb : ℝ → ℝ, EIReg D B wb ∧ E02Tip wb ∧ EqOn wb (wAt S D γ θtip P) (Icc (-XS) XS)) :
    P ∈ OMod S D I γ θtip := by
  obtain ⟨⟨hGS, hV0, -⟩, hPJ, hl, hcMod, hcb0⟩ := hP
  have hPI : P.1 ∈ I := hJI hPJ
  have hOGS : tlx P ∈ OGS S I γ θtip := ⟨hPI, hl, hGS.gso⟩
  refine ⟨hOGS, ?_⟩
  obtain ⟨w, hr, ht, hw⟩ := hreg
  set α := P.2.2.2
  have hlo := N.tip.1
  have hhi := N.tip.2
  have hcons0 : Constraints S D (wAt S D γ θtip P) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hcMod 0; simpa [cMod, fMod, wAt] using this
    · have := hcMod 1; simpa [cMod, fMod, wAt] using this
    · have := hcMod 2; simpa [cMod, fMod, wAt] using this
  have hcons : Constraints S D w := constraints_congr_XS hlo hhi hw hcons0
  have hV : ValidityBox S α w := validityBox_congr_XS hlo hhi hw hV0
  have hcb : CoreBoxes S α w := CoreBoxes.congr_XS hlo hhi hw hcb0
  have hw1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := hr.w4.of_le (by norm_num)
  have hc3 : ContinuousOn (iteratedDeriv 3 w) (Icc S.xChi0 S.xChi1) :=
    (E02S.cont_wj hlo hr 3 (by norm_num)).mono fun x hx =>
      ⟨by
        have h1 := hx.1
        have h2 : S.xChi0 = 29 - S.sigmaTip := rfl
        linarith, hx.2⟩
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  have hs : StripSup S w 0.02 0.02 0.02 (max M3 0) := fun x hx => by
    obtain ⟨v0, v1, v2⟩ := valid_strip hlo hhi hV hx
    have := hM3 x hx
    rw [Real.norm_eq_abs] at this
    exact ⟨v0, v1, v2, this.trans (le_max_left _ _)⟩
  obtain ⟨G', g1, g2, g3, -⟩ := N.num.gb
  set v := gvOf S D G'
  set m := msOf S D α 0 0 0 w 0.02 0.02 0.02 (max M3 0)
  have hgm : GramMem modC v := gramMem_of N.arith N.num hhi g1 g2 g3
  have o := hgm.out N.arith
  have hD : detM v ≠ 0 := (lt_of_lt_of_le N.arith.kIdet_p o.o_det.1).ne'
  have hS : schur v ≠ 0 := (lt_of_lt_of_le N.arith.kIs_p o.o_schur.1).ne'
  have bx : MBox m :=
    { al0 := abs_nonneg α
      alM := by show |α| ≤ 0.0005; have := hV.alpha; norm_num at this ⊢; exact this
      A0 := Real.sqrt_nonneg _
      AM := by show Real.sqrt (shapeRhoSq S w 0) ≤ 0.001; exact (sqrt_le_milli hV.A).trans (by norm_num)
      W0 := Real.sqrt_nonneg _
      WM := by show Real.sqrt (shapeRhoSq S w 1) ≤ 0.001; exact (sqrt_le_milli hV.W1).trans (by norm_num)
      B0 := Real.sqrt_nonneg _
      F0 := Real.sqrt_nonneg _
      S00 := by show (0 : ℝ) ≤ 0.02; norm_num
      S0M := le_rfl
      S10 := by show (0 : ℝ) ≤ 0.02; norm_num
      S1M := le_rfl
      S20 := by show (0 : ℝ) ≤ 0.02; norm_num
      S2M := le_rfl
      S30 := le_max_right _ _ }
  have hEA := eA_of N.num hcons hcb.ebox hw1 hs 0 0 0
  have hEB := eB_of N.num hcb.ebox hw1 hs 0 0 0
  have hEH := eH_of N.arith N.num N.e0n hhi N.f3c (α := α) (w := w) (S0 := 0.02) (S1 := 0.02) (S2 := 0.02)
    (S3 := max M3 0) 0 0 0
  have h := N.arith
  have b00 : |EH00 v m| ≤ modC.Na_00 * 0.0005 + modC.Nw_00 * 0.001 + modC.Nv_00 * 0.0000005
      + modC.Ns_00 * 0.02 + modC.Nk_00 * 0.00001 := by
    have e := erow o.o_Hm00 o.o_Hm01 o.o_Hm02 hEA.1 hEA.2.1 hEA.2.2 h.Na_00_ub h.Nw_00_ub h.Nv_00_ub
      h.Ns_00_ub h.Nk_00_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH00] using e)
      (nref_of_box bx h.Na_00_nn h.Nw_00_nn h.Nv_00_nn h.Ns_00_nn h.Nk_00_nn)
  have b01 : |EH01 v m| ≤ modC.Na_01 * 0.0005 + modC.Nw_01 * 0.001 + modC.Nv_01 * 0.0000005
      + modC.Ns_01 * 0.02 + modC.Nk_01 * 0.00001 := by
    have e := erow o.o_Hm00 o.o_Hm01 o.o_Hm02 hEB.1 hEB.2.1 hEB.2.2 h.Na_01_ub h.Nw_01_ub h.Nv_01_ub
      h.Ns_01_ub h.Nk_01_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH01] using e)
      (nref_of_box bx h.Na_01_nn h.Nw_01_nn h.Nv_01_nn h.Ns_01_nn h.Nk_01_nn)
  have b02 : |EH02 v m| ≤ modC.Na_02 * 0.0005 + 0 * 0.001 + 0 * 0.0000005 + 0 * 0.02 + 0 * 0.00001 := by
    have e : |H00 v * m.e20 + H01 v * m.e21 + H02 v * m.e22| ≤ modC.Na_02 * m.al :=
      erow2 o.o_Hm00 o.o_Hm01 o.o_Hm02 hEH.1 hEH.2.1 hEH.2.2 h.Na_02_ub bx.al0
    have := mul_le_mul_of_nonneg_left bx.alM h.Na_02_nn
    unfold EH02; linarith
  have b10 : |EH10 v m| ≤ modC.Na_10 * 0.0005 + modC.Nw_10 * 0.001 + modC.Nv_10 * 0.0000005
      + modC.Ns_10 * 0.02 + modC.Nk_10 * 0.00001 := by
    have e := erow o.o_Hm10 o.o_Hm11 o.o_Hm12 hEA.1 hEA.2.1 hEA.2.2 h.Na_10_ub h.Nw_10_ub h.Nv_10_ub
      h.Ns_10_ub h.Nk_10_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH10] using e)
      (nref_of_box bx h.Na_10_nn h.Nw_10_nn h.Nv_10_nn h.Ns_10_nn h.Nk_10_nn)
  have b11 : |EH11 v m| ≤ modC.Na_11 * 0.0005 + modC.Nw_11 * 0.001 + modC.Nv_11 * 0.0000005
      + modC.Ns_11 * 0.02 + modC.Nk_11 * 0.00001 := by
    have e := erow o.o_Hm10 o.o_Hm11 o.o_Hm12 hEB.1 hEB.2.1 hEB.2.2 h.Na_11_ub h.Nw_11_ub h.Nv_11_ub
      h.Ns_11_ub h.Nk_11_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH11] using e)
      (nref_of_box bx h.Na_11_nn h.Nw_11_nn h.Nv_11_nn h.Ns_11_nn h.Nk_11_nn)
  have b12 : |EH12 v m| ≤ modC.Na_12 * 0.0005 + 0 * 0.001 + 0 * 0.0000005 + 0 * 0.02 + 0 * 0.00001 := by
    have e : |H10 v * m.e20 + H11 v * m.e21 + H12 v * m.e22| ≤ modC.Na_12 * m.al :=
      erow2 o.o_Hm10 o.o_Hm11 o.o_Hm12 hEH.1 hEH.2.1 hEH.2.2 h.Na_12_ub bx.al0
    have := mul_le_mul_of_nonneg_left bx.alM h.Na_12_nn
    unfold EH12; linarith
  have b20 : |EH20 v m| ≤ modC.Na_20 * 0.0005 + modC.Nw_20 * 0.001 + modC.Nv_20 * 0.0000005
      + modC.Ns_20 * 0.02 + modC.Nk_20 * 0.00001 := by
    have e := erow o.o_Hm20 o.o_Hm21 o.o_Hm22 hEA.1 hEA.2.1 hEA.2.2 h.Na_20_ub h.Nw_20_ub h.Nv_20_ub
      h.Ns_20_ub h.Nk_20_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH20] using e)
      (nref_of_box bx h.Na_20_nn h.Nw_20_nn h.Nv_20_nn h.Ns_20_nn h.Nk_20_nn)
  have b21 : |EH21 v m| ≤ modC.Na_21 * 0.0005 + modC.Nw_21 * 0.001 + modC.Nv_21 * 0.0000005
      + modC.Ns_21 * 0.02 + modC.Nk_21 * 0.00001 := by
    have e := erow o.o_Hm20 o.o_Hm21 o.o_Hm22 hEB.1 hEB.2.1 hEB.2.2 h.Na_21_ub h.Nw_21_ub h.Nv_21_ub
      h.Ns_21_ub h.Nk_21_ub bx.al0 bx.W0 bx.A0 bx.S10 bx.S00
    exact le_trans (by simpa [EH21] using e)
      (nref_of_box bx h.Na_21_nn h.Nw_21_nn h.Nv_21_nn h.Ns_21_nn h.Nk_21_nn)
  have b22 : |EH22 v m| ≤ modC.Na_22 * 0.0005 + 0 * 0.001 + 0 * 0.0000005 + 0 * 0.02 + 0 * 0.00001 := by
    have e : |H20 v * m.e20 + H21 v * m.e21 + ischur v * m.e22| ≤ modC.Na_22 * m.al :=
      erow2 o.o_Hm20 o.o_Hm21 o.o_Hm22 hEH.1 hEH.2.1 hEH.2.2 h.Na_22_ub bx.al0
    have := mul_le_mul_of_nonneg_left bx.alM h.Na_22_nn
    unfold EH22; linarith
  have hm_eq := mMod_eq_G_add_E hγ hsym N.tip N.f3c N.e0t N.agmin hOGS hw hr ht hcb.e0box G' 0.02 0.02 0.02 (max M3 0)
  intro hdet0
  have hdetT : ((mMod S D γ θtip P)ᵀ).det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨x, hxne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  have hj0 := congrFun hmul 0
  have hj1 := congrFun hmul 1
  have hj2 := congrFun hmul 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Pi.zero_apply] at hj0 hj1 hj2
  set x0 : ℝ := x 0
  set x1 : ℝ := -(x 1)
  set x2 : ℝ := x 2
  have hx0' : x 0 = x0 := rfl
  have hx1' : x 1 = -x1 := by simp [x1]
  have hx2' : x 2 = x2 := rfl
  have e0 : x0 * v.m00 + x1 * v.m01 + x2 * v.r0 = -(x0 * m.e00 + x1 * m.e10 + x2 * m.e20) := by
    rw [hm_eq.1.1, hm_eq.2.1.1, hm_eq.2.2.1, hx1'] at hj0
    linear_combination -hj0
  have e1 : x0 * v.m01 + x1 * v.m11 + x2 * v.r1 = -(x0 * m.e01 + x1 * m.e11 + x2 * m.e21) := by
    rw [hm_eq.1.2.1, hm_eq.2.1.2.1, hm_eq.2.2.2.1, hx1'] at hj1
    linear_combination -hj1
  have e2 : x0 * v.c0 + x1 * v.c1 + x2 * v.g33 = -(x0 * m.e02 + x1 * m.e12 + x2 * m.e22) := by
    rw [hm_eq.1.2.2, hm_eq.2.1.2.2, hm_eq.2.2.2.2, hx1'] at hj2
    linear_combination -hj2
  obtain ⟨s0, s1, s2⟩ := solve3 hD hS e0 e1 e2
  have hx0 : x0 = 0 - (EH00 v m * x0 + EH01 v m * x1 + EH02 v m * x2) := by
    unfold EH00 EH01 EH02; linear_combination s0
  have hx1 : x1 = 0 - (EH10 v m * x0 + EH11 v m * x1 + EH12 v m * x2) := by
    unfold EH10 EH11 EH12; linear_combination s1
  have hx2 : x2 = 0 - (EH20 v m * x0 + EH21 v m * x1 + EH22 v m * x2) := by
    unfold EH20 EH21 EH22; linear_combination s2
  obtain ⟨n0, n1, n2⟩ := neumann3 (τ := 0) hx0 hx1 hx2
    (by simp) (by simp) (by simp) b00 b01 b02 b10 b11 b12 b20 b21 b22
    h.nu_0 h.nu_1 h.nu_2 h.d_pos0 h.d_pos1 h.d_pos2 h.fac_ub h.nu_lt
  have z0 : x 0 = 0 := by
    have : |x 0| ≤ 0 := by simpa [x0] using n0
    exact abs_nonpos_iff.1 this
  have z1 : x 1 = 0 := by
    have : |-(x 1)| ≤ 0 := by simpa [x1] using n1
    simpa using abs_nonpos_iff.1 this
  have z2 : x 2 = 0 := by
    have : |x 2| ≤ 0 := by simpa [x2] using n2
    exact abs_nonpos_iff.1 this
  apply hxne
  ext i
  fin_cases i <;> simp [z0, z1, z2]

/-- **`ModM.subM_statement` proved**: `BmodM ⊆ OMod` via Neumann contraction `ν < 1` + `tlx P ∈ OGS`. -/
theorem subM_holds : subM_statement := fun _S _D _I _γ _θtip _Λbar _B hγ hsym N hreg _P hP =>
  subM_point hγ hsym N Subset.rfl hP (hreg _ hP)

/-! ### `cMod_chain_eq_wtTau`: `(c_j ∘ P)' = 0` along ODE paths in `OMod` via `hasFDerivAt_pint` + `w_eq` -/

/-- Along an ODE path solving `P' = modField(P)` inside `OMod`,
`HasDerivWithinAt (fun σ => cMod S D.toSlowData γ θtip j (P σ)) 0 (Icc τ₁ τ') τ`,
proved by `U1P.U1X_holds` (`U1Concl.w_eq`) + `U1P.hasFDerivAt_pint` + `ipRho_wtTau_eq_zero`. -/
theorem cMod_chain_eq_wtTau
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : ℝ → P4} {τ₁ τ' : ℝ} (hτ : τ₁ < τ')
    (hP : ∀ τ ∈ Icc τ₁ τ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ) :
    ∀ j : Fin 3, ∀ τ ∈ Icc τ₁ τ',
      HasDerivWithinAt (fun σ => cMod S D.toSlowData γ θtip j (P σ)) 0 (Icc τ₁ τ') τ := by
  set t : ℝ → ℝ := fun σ => (P σ).1
  set lam : ℝ → ℝ := fun σ => (P σ).2.1
  set xi : ℝ → ℝ := fun σ => (P σ).2.2.1
  set α : ℝ → ℝ := fun σ => (P σ).2.2.2
  have hpath : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ OMod S D.toSlowData I γ θtip ∧
      t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α τ) 0) * lam τ)
        (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α τ) 1))
        (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α τ) 2)
        (Icc τ₁ τ') τ := by
    intro τ hτm
    obtain ⟨hO, hd⟩ := hP τ hτm
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  obtain ⟨W, uC, hU⟩ := U1X_holds S D I γ θtip hγ hsym htip (OMod S D.toSlowData I γ θtip)
    (fun Q => AMod S D.toSlowData γ θtip Q 0) (fun Q => AMod S D.toSlowData γ θtip Q 1)
    (fun Q => AMod S D.toSlowData γ θtip Q 2)
    (OMod_open S D.toSlowData hγ hsym htip hf3)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    t lam xi α τ₁ τ' hτ hpath fun τ hτm => (hP τ hτm).1.1.2.2
  have hX0 : (0 : ℝ) ≤ S.xChi1 := xChi1_nonneg_of_tip htip
  have hXO : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-XS) XS := Icc_xChi1_sub_Ioo htip
  have hXS : Icc (0 : ℝ) S.xChi1 ⊆ Icc (-XS) XS := hXO.trans Ioo_subset_Icc_self
  intro j τ hτm
  have hsubW : ({τ} ×ˢ Icc (-XS) XS : Set (ℝ × ℝ)) ⊆ W := fun p hp =>
    hU.rect_sub ⟨by rw [hp.1]; exact hτm, hp.2⟩
  obtain ⟨Uτ, vτ, hUτo, hvτo, hτUτ, hXS_vτ, hUτvτ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU.W_open hsubW
  have hτU : τ ∈ Uτ := hτUτ rfl
  have hus : ContDiffOn ℝ ∞ uC (Uτ ×ˢ vτ) := hU.u_smooth.mono hUτvτ
  have hUτvτo : IsOpen (Uτ ×ˢ vτ) := hUτo.prod hvτo
  have hfc := continuous_fMod S D.toSlowData hf3 j
  have hchi : Continuous S.chi := E02S.cont_chi
  set g : ℝ → ℝ := fun x => rho x * S.chi x * fMod S D.toSlowData j x with hgdef
  have hgc : Continuous g := (E02S.continuous_rhoE.mul hchi).mul hfc
  have hpint := (hasFDerivAt_pint hX0 hgc.continuousOn hUτo hvτo (hXS.trans hXS_vτ) hus hτU).hasDerivAt
  have hφc : ContinuousOn (fun x => g x • pdE uC (τ, x)) (Icc 0 S.xChi1) :=
    hgc.continuousOn.smul ((pdE_smooth hUτvτo hus).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hτU, hXS_vτ (hXS hx)⟩)
  have hφi : IntervalIntegrable (fun x => g x • pdE uC (τ, x)) volume 0 S.xChi1 :=
    hφc.intervalIntegrable_of_Icc hX0
  have hpint_val : pint 0 S.xChi1 g (pdE uC) τ 1
      = ∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ uC (τ, x) (1, 0) := by
    unfold pint
    rw [ContinuousLinearMap.intervalIntegral_apply hφi 1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [pdE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  have hd_u : HasDerivWithinAt (fun σ => ∫ x in (0 : ℝ)..S.xChi1, g x * uC (σ, x))
      (∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ uC (τ, x) (1, 0)) (Icc τ₁ τ') τ := by
    have hpint' := hpint.hasDerivWithinAt (s := Icc τ₁ τ')
    rw [hpint_val] at hpint'
    first | exact hpint' | simpa only [pint, smul_eq_mul] using hpint'
  have hdα : HasDerivWithinAt α (D.lamt * α τ + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ τ') τ :=
    (hpath τ hτm).2.2.2.2.2.2
  set α' : ℝ := D.lamt * α τ + AMod S D.toSlowData γ θtip (P τ) 2
  set c1 : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * S.chi x * D.psi3 x * fMod S D.toSlowData j x
  set c2 : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * S.chi x * D.h2 x * fMod S D.toSlowData j x
  have hd_sub : HasDerivWithinAt
      (fun σ => (∫ x in (0 : ℝ)..S.xChi1, g x * uC (σ, x)) - α σ * c1 - α σ ^ 2 * c2)
      ((∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ uC (τ, x) (1, 0)) - α' * c1 - 2 * α τ * α' * c2)
      (Icc τ₁ τ') τ := by
    have h2 := hdα.mul_const c1
    have h3 := (hdα.pow 2).mul_const c2
    refine ((hd_u.sub h2).sub h3).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring
  have heq_cMod : ∀ σ ∈ Icc τ₁ τ',
      cMod S D.toSlowData γ θtip j (P σ)
        = (∫ x in (0 : ℝ)..S.xChi1, g x * uC (σ, x)) - α σ * c1 - α σ ^ 2 * c2 := by
    intro σ hσ
    have hsl : ContinuousOn (fun x => uC (σ, x)) (Icc 0 S.xChi1) :=
      hU.u_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => hU.rect_sub ⟨hσ, hXS hx⟩
    have h1 : IntervalIntegrable (fun x => g x * uC (σ, x)) volume 0 S.xChi1 :=
      (hgc.continuousOn.mul hsl).intervalIntegrable_of_Icc hX0
    have h2 : IntervalIntegrable (fun x => α σ * (rho x * S.chi x * D.psi3 x * fMod S D.toSlowData j x))
        volume 0 S.xChi1 :=
      ((((E02S.continuous_rhoE.mul hchi).mul D.psi3_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc
        hX0).const_mul _
    have h3 : IntervalIntegrable (fun x => α σ ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D.toSlowData j x))
        volume 0 S.xChi1 :=
      ((((E02S.continuous_rhoE.mul hchi).mul D.h2_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc
        hX0).const_mul _
    have hcong : EqOn (fun x => rho x * (S.chi x * (gsU S γ θtip (toFP (P σ)) x
        - α σ * D.psi3 x - α σ ^ 2 * D.h2 x)) * fMod S D.toSlowData j x)
        (fun x => g x * uC (σ, x) - α σ * (rho x * S.chi x * D.psi3 x * fMod S D.toSlowData j x)
          - α σ ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D.toSlowData j x)) (uIcc 0 S.xChi1) := by
      intro x hx
      rw [uIcc_of_le hX0] at hx
      have hgs := hU.u_gsU σ hσ x (hXS hx)
      simp only [hgdef, toFP, ← hgs]
      ring
    show (∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (gsU S γ θtip (toFP (P σ)) x
        - α σ * D.psi3 x - α σ ^ 2 * D.h2 x)) * fMod S D.toSlowData j x) = _
    rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hd_pint := hd_sub.congr (fun σ hσ => heq_cMod σ hσ) (heq_cMod τ hτm)
  have hu_deriv_pt : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      fderiv ℝ uC (τ, x) (1, 0) - α' * D.psi3 x - 2 * α τ * α' * D.h2 x
        = wRHS1 S D.toSlowData (α τ) (AMod S D.toSlowData γ θtip (P τ) 0)
            (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
            (wAt S D.toSlowData γ θtip (P τ)) x := by
    intro x hx
    have hdu : HasDerivAt (fun σ => uC (σ, x)) (fderiv ℝ uC (τ, x) (1, 0)) τ :=
      K5.hasDerivAt_t hus hUτvτo ⟨hτU, hXS_vτ (hXS hx)⟩
    have hdw : HasDerivWithinAt (fun σ => wFun D.toSlowData α uC (σ, x))
        (fderiv ℝ uC (τ, x) (1, 0) - α' * D.psi3 x - 2 * α τ * α' * D.h2 x) (Icc τ₁ τ') τ := by
      have h2 := hdα.mul_const (D.psi3 x)
      have h3 := (hdα.pow 2).mul_const (D.h2 x)
      refine ((hdu.hasDerivWithinAt.sub h2).sub h3).congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring
    have heq_w := hU.w_eq τ hτm x (hXS hx)
    have huniq_τ : UniqueDiffWithinAt ℝ (Icc τ₁ τ') τ := uniqueDiffOn_Icc hτ τ hτm
    have heq_deriv := huniq_τ.eq_deriv _ hdw heq_w
    have hweq : ∀ y ∈ Ioo (-XS) XS, K5.wPath D.toSlowData α uC τ y = wAt S D.toSlowData γ θtip (P τ) y := by
      intro y hy
      have huy := hU.u_gsU τ hτm y (Ioo_subset_Icc_self hy)
      simp only [K5.wPath, wAt, wOf, toFP, ← huy]; rfl
    have hRHS_eq := wRHS_eq_wRHS1_of_eqOn (S := S)
      (a := fun σ => AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α σ) 0)
      (bg := fun σ => -AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α σ) 1)
      (β := fun σ => AMod S D.toSlowData γ θtip (K5.framePt4 t lam xi α σ) 2)
      hweq (hXO hx)
    rw [heq_deriv]
    exact hRHS_eq
  have hi_u : IntervalIntegrable (fun x => g x * fderiv ℝ uC (τ, x) (1, 0)) volume 0 S.xChi1 := by
    have hf : ContinuousOn (fun x => fderiv ℝ uC (τ, x) (1, 0)) (Icc 0 S.xChi1) :=
      (K5.continuousOn_fderiv_apply hus hUτvτo (1, 0)).comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hτU, hXS_vτ (hXS hx)⟩
    exact (hgc.continuousOn.mul hf).intervalIntegrable_of_Icc hX0
  have hi_psi : IntervalIntegrable (fun x => rho x * S.chi x * D.psi3 x * fMod S D.toSlowData j x)
      volume 0 S.xChi1 :=
    (((E02S.continuous_rhoE.mul hchi).mul D.psi3_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc hX0
  have hi_h2 : IntervalIntegrable (fun x => rho x * S.chi x * D.h2 x * fMod S D.toSlowData j x)
      volume 0 S.xChi1 :=
    (((E02S.continuous_rhoE.mul hchi).mul D.h2_contDiff.continuous).mul hfc).continuousOn.intervalIntegrable_of_Icc hX0
  have hint_eq : (∫ x in (0 : ℝ)..S.xChi1, g x * fderiv ℝ uC (τ, x) (1, 0))
      - α' * c1 - 2 * α τ * α' * c2
      = ipRho S (wtTau S D.toSlowData (α τ) (AMod S D.toSlowData γ θtip (P τ) 0)
          (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
          (wAt S D.toSlowData γ θtip (P τ))) (fMod S D.toSlowData j) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hi_u (hi_psi.const_mul _),
      ← intervalIntegral.integral_sub (hi_u.sub (hi_psi.const_mul _)) (hi_h2.const_mul _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX0] at hx
    have hpt := hu_deriv_pt x hx
    calc g x * fderiv ℝ uC (τ, x) (1, 0)
          - α' * (rho x * S.chi x * D.psi3 x * fMod S D.toSlowData j x)
          - 2 * α τ * α' * (rho x * S.chi x * D.h2 x * fMod S D.toSlowData j x)
        = g x * (fderiv ℝ uC (τ, x) (1, 0) - α' * D.psi3 x - 2 * α τ * α' * D.h2 x) := by
            simp only [hgdef]; ring
      _ = g x * wRHS1 S D.toSlowData (α τ) (AMod S D.toSlowData γ θtip (P τ) 0)
            (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
            (wAt S D.toSlowData γ θtip (P τ)) x := by rw [hpt]
      _ = rho x * wtTau S D.toSlowData (α τ) (AMod S D.toSlowData γ θtip (P τ) 0)
            (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2)
            (wAt S D.toSlowData γ θtip (P τ)) x * fMod S D.toSlowData j x := by
            simp only [hgdef, wtTau]; ring
  have hzero := ipRho_wtTau_eq_zero S D.toSlowData hγ hsym htip hf3 (hP τ hτm).1 j
  rw [hint_eq, hzero] at hd_pint
  exact hd_pint

/-! ### Complete `U1.ContSet` instances for `BmodM` -/

/-- **Complete `U1.ContSet` instance for `BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar`** at
`cbarM Bbar` and `2.5e-4`, using `bmodM_closed_zero`, `contSetM_modBound`, `bridgeM_holds`, and `subM_holds`. -/
theorem contSet_BmodM
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip t₀ Tend Λbar Bbar : ℝ}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hIsub : Icc t₀ Tend ⊆ I)
    (hB0 : 0 ≤ Bbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2)
    (hreg : ∀ P ∈ BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar,
      ∃ wb : ℝ → ℝ, EIReg D.toSlowData B wb ∧ E02Tip wb ∧
        EqOn wb (wAt S D.toSlowData γ θtip P) (Icc (-XS) XS)) :
    U1.ContSet S D.toSlowData I γ θtip t₀ Tend
      (BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar) (cbarM Bbar) 2.5e-4 where
  sub := fun P hP => subM_point hγ hsym N hIsub hP (hreg P hP)
  modBound := contSetM_modBound Bbar S D.toSlowData (Icc t₀ Tend) γ θtip Λbar B N hB0 hΛ fun P hP =>
    ⟨hreg P hP,
      bridgeM_holds S D.toSlowData I γ θtip B P hγ hsym N.tip N.f3c
        (subM_point hγ hsym N hIsub hP (hreg P hP))
        (let ⟨wb, hr, _, hw⟩ := hreg P hP; ⟨wb, hr, hw⟩)⟩
  alphaBound := alphaBound_M
  closed := fun _s₀ _s _ℓ₀ _hs₀ _hs hℓ₀ =>
    bmodM_closed_zero S D hγ hsym N.tip N.f3c hIsub hℓ₀

/-- **Complete `U1.ContSet` instance for `BmodM` on `Iend t₀ Tend`** (`Tend : EReal`), directly matching
`U1P.modulation_bc` (`U1P/ContSetMod.lean:95`) via `subM_holds`, `bridgeM_holds`, `contSetM_modBound`,
`alphaBound_M`, and `bmodM_closed_zero_Iend`. -/
theorem contSet_BmodM_Iend
    (S : Shrinker) (D : SlowData5) {γ : ℝ × ℝ → ℂ} {θtip t₀ Λbar Bbar : ℝ} {Tend : EReal}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (hB0 : 0 ≤ Bbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2)
    (hreg : ∀ P ∈ BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar,
      ∃ wb : ℝ → ℝ, EIReg D.toSlowData B wb ∧ E02Tip wb ∧
        EqOn wb (wAt S D.toSlowData γ θtip P) (Icc (-XS) XS)) :
    U1.ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend
      (BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar) (cbarM Bbar) 2.5e-4 where
  sub := subM_holds S D.toSlowData (Iend t₀ Tend) γ θtip Λbar B hγ hsym N hreg
  modBound := contSetM_modBound Bbar S D.toSlowData (Iend t₀ Tend) γ θtip Λbar B N hB0 hΛ fun P hP =>
    ⟨hreg P hP,
      bridgeM_holds S D.toSlowData (Iend t₀ Tend) γ θtip B P hγ hsym N.tip N.f3c
        (subM_holds S D.toSlowData (Iend t₀ Tend) γ θtip Λbar B hγ hsym N hreg hP)
        (let ⟨wb, hr, _, hw⟩ := hreg P hP; ⟨wb, hr, hw⟩)⟩
  alphaBound := alphaBound_M
  closed := fun s₀ s ℓ₀ hs₀ hs hℓ₀ =>
    bmodM_closed_zero_Iend S D t₀ Tend hγ hsym N.tip N.f3c hs₀ hs hℓ₀

/-- Along an ODE path solving `P' = modField(P)` in `BmodM` on `[τ₁, τ']`, `cMod` is preserved
(discharging `(P2')` on `BmodM` via `subM_holds` + `cMod_chain_eq_wtTau`). -/
theorem bmodM_cMod_const_of_sol
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hreg : ∀ P ∈ BmodM S D.toSlowData I γ θtip Λbar,
      ∃ wb : ℝ → ℝ, EIReg D.toSlowData B wb ∧ E02Tip wb ∧
        EqOn wb (wAt S D.toSlowData γ θtip P) (Icc (-XS) XS))
    {P : ℝ → P4} {τ₁ τ' : ℝ} (hτ : τ₁ < τ')
    (hP : ∀ τ ∈ Icc τ₁ τ', P τ ∈ BmodM S D.toSlowData I γ θtip Λbar ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ)
    (j : Fin 3) (τ : ℝ) (hτm : τ ∈ Icc τ₁ τ') :
    cMod S D.toSlowData γ θtip j (P τ) = cMod S D.toSlowData γ θtip j (P τ₁) := by
  have hsub := subM_holds S D.toSlowData I γ θtip Λbar B hγ hsym N hreg
  have hc := cMod_chain_eq_wtTau S D hγ hsym N.tip N.f3c hτ
    (fun σ hσ => ⟨hsub (hP σ hσ).1, (hP σ hσ).2⟩) j
  have hcont : ContinuousOn (fun σ => cMod S D.toSlowData γ θtip j (P σ)) (Icc τ₁ τ') :=
    fun σ hσ => (hc σ hσ).continuousWithinAt
  have hd : ∀ x ∈ Ico τ₁ τ',
      HasDerivWithinAt (fun σ => cMod S D.toSlowData γ θtip j (P σ)) 0 (Ici x) x := fun x hx =>
    (hc x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici x) (Iio_mem_nhds hx.2))
        fun _z hz => ⟨hx.1.trans hz.1, hz.2.le⟩)
  exact constant_of_has_deriv_right_zero hcont hd τ hτm

/-- info: 'CWFlow.Hairclip.ModM.cMod_chain_eq_wtTau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cMod_chain_eq_wtTau

/-- info: 'CWFlow.Hairclip.ModM.bridgeM_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bridgeM_holds

/-- info: 'CWFlow.Hairclip.ModM.subM_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subM_point

/-- info: 'CWFlow.Hairclip.ModM.bmodM_cMod_const_of_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bmodM_cMod_const_of_sol

/-- info: 'CWFlow.Hairclip.ModM.subM_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subM_holds

/-- info: 'CWFlow.Hairclip.ModM.contSet_BmodM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSet_BmodM

/-- info: 'CWFlow.Hairclip.ModM.contSet_BmodM_Iend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSet_BmodM_Iend

end CWFlow.Hairclip.ModM
