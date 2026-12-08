import CWFlow.Hairclip.U1P.U1C
import CWFlow.Hairclip.EIS.KUDerive
import CWFlow.Hairclip.EI.ModLevel0
import CWFlow.Hairclip.EI.JoinSplit
import CWFlow.Hairclip.EI.JoinReg
import CWFlow.Hairclip.EI2.NlowD

/-!
# M2 (WP-19e / Flux2): guarded Theorem U-1 (c), `K^OR` part (`U1cK_guarded_holds`)

Proves `U1cKConcl` (continuity of `τ ↦ K₀^OR` and `τ ↦ K₂^OR` on `[τ₁, τ']`) for every U-1 chart satisfying
`U1ConclX`, guarded by the `E_I` table certificate `NumEIT S D.toSlowData B eiC` and the box hypothesis
`∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)`.

At `x ∈ (57, 60)` off `BU1 S`:
* `ζ =ᶠ[𝓝 x] zOR` where `zOR x = smooth7Poly ((xOR1 - x)/3)` is polynomial, so all `zj j` (`j ≤ 4`) and all
  derivatives of `vOf w` rewrite to smooth joint functions on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`;
* `1 - k u ≠ 0` and `1 - k u₀ ≠ 0` on `Icc xOR0 xOR1` via `EIS.kuBox_of`, `EIS.kuZero_of`, and `EIS.eiArith_eiC`;
* `deriv (cAt ...)`, `deriv (EAx ...)`, `deriv (EBx ...)`, `deriv (W ζ v)`, and `deriv (NlowAt ...)` rewrite on
  `Ioo xOR0 xOR1 \ BU1 S` to closed-form continuous expressions (`cA + cU1 * w''`, `DEAc`, `DEBc`, `cutoffDer`,
  `NlowD`), then `EIJoin.integral_congr_off` + `U1P.contOn_param` give continuity of `K₀^OR` and `K₂^OR`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp EIS

/-- **Theorem U-1 (c), guarded `K^OR` statement**: adds `NumEIT S D.toSlowData B eiC` and
`∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)` to `U1cK_statement`. -/
def U1cK_guarded_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData5) (B : Finset ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (Aa Ab Aβ : P4 → ℝ)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), τ₁ < τ' →
    U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC →
    EIS.NumEIT S D.toSlowData B EIS.eiC →
    (∀ τ ∈ Icc τ₁ τ', EIS.EIBox S (α τ) (wSl D.toSlowData α uC τ)) →
    U1cKConcl S D.toSlowData Aa Ab t lam xi α τ₁ τ' uC

section Helpers

private lemma xOR0_le_xOR1 : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]

private lemma Icc_OR_sub_II : Icc xOR0 xOR1 ⊆ EIMod.II :=
  Icc_subset_Icc (by norm_num [xIR0, xOR0]) le_rfl

private lemma Icc_OR_sub_O61 : Icc xOR0 xOR1 ⊆ EI.O61 :=
  Icc_OR_sub_II.trans EI.zone_sub_O61

private lemma Icc_OR_sub_Ow : Icc xOR0 xOR1 ⊆ EIMod.Ow :=
  Icc_OR_sub_II.trans EIMod.Icc_sub_Ow

private lemma Icc_OR_sub_Ioc28 : Icc xOR0 xOR1 ⊆ Ioc 28 XS := fun _ hx =>
  ⟨by have := hx.1; norm_num [xOR0] at this; linarith,
   by have := hx.2; norm_num [xOR1, XS] at this ⊢; exact this⟩

/-- Polynomial form of `ζ` on `(57, 60)`: `S₇((60 - x)/3)`. -/
def zOR (x : ℝ) : ℝ := smooth7Poly ((xOR1 - x) / 3)

private lemma contDiff_zOR : ContDiff ℝ ∞ zOR := by
  unfold zOR smooth7Poly; fun_prop

private lemma continuous_zjOR (j : ℕ) : Continuous (iteratedDeriv j zOR) :=
  (contDiff_zOR.of_le (Lift.natCast_le_infty j)).continuous_iteratedDeriv j le_rfl

private lemma zeta_eventuallyEq_zOR {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) : zeta =ᶠ[𝓝 x] zOR := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have hy' : y ∈ Icc (57 : ℝ) 60 :=
    ⟨by have := hy.1; norm_num [xOR0] at this; linarith,
     by have := hy.2; norm_num [xOR1] at this; linarith⟩
  rw [zeta_OR hy']
  exact smooth7_of_mem ⟨by linarith [hy'.2], by linarith [hy'.1]⟩

private lemma zj_eq_zOR {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) (j : ℕ) :
    zj j x = iteratedDeriv j zOR x :=
  (zeta_eventuallyEq_zOR hx).iteratedDeriv_eq j

private lemma zeta_eq_zOR {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) : zeta x = zOR x := by
  have h := zj_eq_zOR hx 0
  simpa [zj] using h

private lemma contDiffAt_U9_d010 {v : Fin 9 → ℝ} (h : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 (EI2.U9 d010C) v := by
  have hp := EI2.pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold EI2.U9 d010C d010 GraphOp.Cof GraphOp.c010 GraphOp.c110 GraphOp.Jinv GraphOp.Jg GraphOp.alG
  fun_prop (disch := assumption)

private lemma contDiffAt_U9_d100 {v : Fin 9 → ℝ} (h : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 (EI2.U9 d100C) v := by
  have hp := EI2.pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold EI2.U9 d100C d100 GraphOp.Cof GraphOp.c100 GraphOp.c200 GraphOp.c110 GraphOp.c300
    GraphOp.Jinv GraphOp.Jg GraphOp.alG
  fun_prop (disch := assumption)

private lemma contDiffAt_U9_d200 {v : Fin 9 → ℝ} (h : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 (EI2.U9 d200C) v := by
  have hp := EI2.pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold EI2.U9 d200C d200 GraphOp.Cof GraphOp.c200 GraphOp.c300 GraphOp.Jinv GraphOp.Jg GraphOp.alG
  fun_prop (disch := assumption)

private lemma contDiffAt_U9_d110 {v : Fin 9 → ℝ} (h : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 (EI2.U9 d110C) v := by
  have hp := EI2.pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold EI2.U9 d110C d110 GraphOp.Cof GraphOp.c110 GraphOp.Jinv GraphOp.Jg GraphOp.alG
  fun_prop (disch := assumption)

private lemma contDiffAt_U9_d300 {v : Fin 9 → ℝ} (h : 1 - v 0 * v 4 ≠ 0) :
    ContDiffAt ℝ 1 (EI2.U9 d300C) v := by
  have hp := EI2.pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold EI2.U9 d300C d300 GraphOp.Cof GraphOp.c300 GraphOp.Jinv GraphOp.Jg GraphOp.alG
  fun_prop (disch := assumption)

private lemma contOn_pd_of_contDiff {G : (Fin 9 → ℝ) → ℝ} {vec : ℝ × ℝ → Fin 9 → ℝ} {s : Set (ℝ × ℝ)}
    (hvec : ContinuousOn vec s) (hG : ∀ p ∈ s, ContDiffAt ℝ 1 G (vec p)) (i : Fin 9) :
    ContinuousOn (fun p => fderiv ℝ G (vec p) (Pi.single i 1)) s := by
  have hd : ContinuousOn (fun p => fderiv ℝ G (vec p)) s := fun p hp => by
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ G) (vec p) := (hG p hp).fderiv_right (m := 0) (by simp)
    exact h0.continuousAt.comp_continuousWithinAt (hvec p hp)
  exact hd.clm_apply continuousOn_const

private lemma contOn_U9_of_contDiff {G : (Fin 9 → ℝ) → ℝ} {vec : ℝ × ℝ → Fin 9 → ℝ} {s : Set (ℝ × ℝ)}
    (hvec : ContinuousOn vec s) (hG : ∀ p ∈ s, ContDiffAt ℝ 1 G (vec p)) :
    ContinuousOn (fun p => G (vec p)) s := fun p hp =>
  ((hG p hp).continuousAt).comp_continuousWithinAt (hvec p hp)

/-- Joint `u₀` jet on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`. -/
def u0Jet (D : SlowData5) (α : ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  α p.1 * iteratedDeriv j D.psi3 p.2 + α p.1 ^ 2 * iteratedDeriv j D.h2 p.2

private lemma u0Jet_eq (D : SlowData5) (α : ℝ → ℝ) (j : ℕ) (τ : ℝ) {x : ℝ} (hx : x ∈ Icc xOR0 xOR1) :
    iteratedDeriv j (u0 D.toSlowData (α τ)) x = u0Jet D α j (τ, x) := by
  have hp : ContDiffAt ℝ j D.psi3 x := (D.psi3_contDiffAt_far (OR_far hx)).of_le (Lift.natCast_le_infty j)
  have hh : ContDiffAt ℝ j D.h2 x := (D.h2_contDiffAt_far (OR_far hx)).of_le (Lift.natCast_le_infty j)
  show iteratedDeriv j (fun y => α τ * D.psi3 y + α τ ^ 2 * D.h2 y) x = _
  rw [iteratedDeriv_fun_add (contDiffAt_const.mul hp) (contDiffAt_const.mul hh),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  rfl

private lemma contOn_u0Jet {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (j : ℕ) :
    ContinuousOn (u0Jet D α j) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  have hα : ContinuousOn (fun p : ℝ × ℝ => α p.1) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :=
    hU.path_smooth.2.2.2.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have hp : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j D.psi3 p.2) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
    have hc : ContinuousOn (iteratedDeriv j D.psi3) (Icc xOR0 xOR1) :=
      EI.continuousOn_iteratedDeriv_of_forall (n := j)
        (fun x hx => (D.psi3_contDiffAt_far (OR_far hx)).of_le (Lift.natCast_le_infty j)) le_rfl
    exact hc.comp continuousOn_snd (fun _ hp => hp.2)
  have hh : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j D.h2 p.2) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
    have hc : ContinuousOn (iteratedDeriv j D.h2) (Icc xOR0 xOR1) :=
      EI.continuousOn_iteratedDeriv_of_forall (n := j)
        (fun x hx => (D.h2_contDiffAt_far (OR_far hx)).of_le (Lift.natCast_le_infty j)) le_rfl
    exact hc.comp continuousOn_snd (fun _ hp => hp.2)
  unfold u0Jet
  exact (hα.mul hp).add ((hα.pow 2).mul hh)

/-- Joint `v = ζ w′` jet on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`, using `zOR`. -/
def vORJet (D : SlowData5) (α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * iteratedDeriv i zOR p.2 * dxk (m - i + 1) (wFun D.toSlowData α uC) p

private lemma vORJet_eq {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) (m : ℕ) :
    iteratedDeriv m (vOf (wSl D.toSlowData α uC τ)) x = vORJet D α uC m (τ, x) := by
  have hv : vOf (wSl D.toSlowData α uC τ) =ᶠ[𝓝 x] fun y => zOR y * deriv (wSl D.toSlowData α uC τ) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [vOf, zeta_eq_zOR hy]
  rw [hv.iteratedDeriv_eq m]
  have hz : ContDiffAt ℝ m zOR x := (contDiff_zOR.contDiffAt).of_le (Lift.natCast_le_infty m)
  have hw : ContDiffAt ℝ m (deriv (wSl D.toSlowData α uC τ)) x :=
    EI.contDiffAt_deriv_of_succ
      ((wSl_contDiffAt hU hτ (OR_far (Ioo_subset_Icc_self hx))).of_le (Lift.natCast_le_infty (m + 1)))
  rw [iteratedDeriv_fun_mul hz hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← iteratedDeriv_succ']
  change (m.choose i : ℝ) * iteratedDeriv i zOR x * iteratedDeriv (m - i + 1) (fun y => wFun D.toSlowData α uC (τ, y)) x
    = (m.choose i : ℝ) * iteratedDeriv i zOR x * dxk (m - i + 1) (wFun D.toSlowData α uC) (τ, x)
  rfl

private lemma contOn_vORJet {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (m : ℕ) :
    ContinuousOn (vORJet D α uC m) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  unfold vORJet
  refine continuousOn_finsetSum _ fun i _ => ?_
  have cz : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv i zOR p.2) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :=
    (continuous_zjOR i).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cw : ContinuousOn (fun p : ℝ × ℝ => dxk (m - i + 1) (wFun D.toSlowData α uC) p)
      (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :=
    (hU.w_far (m - i + 1)).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  exact (continuousOn_const.mul cz).mul cw

/-- Smooth joint integrand replacing `wW * vOf * orRest` on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`. -/
def orMainSmooth (S : Shrinker) (D : SlowData5) (Aa Ab : P4 → ℝ) (t lam xi α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let x := p.2
  let a := Aa (K5.framePt4 t lam xi α p.1)
  let b := -(Ab (K5.framePt4 t lam xi α p.1))
  let w0 := dxk 0 (wFun D.toSlowData α uC) p
  let w1 := dxk 1 (wFun D.toSlowData α uC) p
  let w2 := dxk 2 (wFun D.toSlowData α uC) p
  let w3 := dxk 3 (wFun D.toSlowData α uC) p
  let w4 := dxk 4 (wFun D.toSlowData α uC) p
  let u00 := u0Jet D α 0 p
  let u01 := u0Jet D α 1 p
  let u02 := u0Jet D α 2 p
  let U0 := u00 + w0
  let U1 := u01 + w1
  let z0 := zOR x
  let z1 := iteratedDeriv 1 zOR x
  let z2 := iteratedDeriv 2 zOR x
  let z3 := iteratedDeriv 3 zOR x
  let z4 := iteratedDeriv 4 zOR x
  let v0 := z0 * w1
  let comm := K6.commL1 z1 z2 z3 z4 (S.k x) (K6.ccH S x) w1 w2 w3 w4
  let k4 := 4 * z1 * w4 + 6 * z2 * w3 + 4 * z3 * w2 + z4 * w1
  let k3 := 3 * z1 * w3 + 3 * z2 * w2 + z3 * w1
  let c := K6.cQ (S.k x) U0 U1
  let c' := K6.cA (S.k x) (S.m x) U0 U1 u02 + K6.cU1 (S.k x) U0 U1 * w2
  let qu := S.q x / (1 - S.k x * U0)
  let cu := GraphOp.cosTh S x / (1 - S.k x * U0)
  let ea' := EIMod.DEAc u01 u02 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u00
  let eb' := EIMod.DEBc u01 u02 (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x) U0 U1 u00
  wW x * v0 * (-comm - c * k4 - c' * k3 - z1 * (a * qu + b * cu) * w1 + z0 * EIS.c0x' S x * w0
    + z0 * (a * ea' + b * eb') * w0)

/-- Smooth joint integrand replacing `(W ζ v)′ * NlowAt` on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`. -/
def orNlowSmooth (S : Shrinker) (D : SlowData5) (α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := p.2
  let w0 := dxk 0 (wFun D.toSlowData α uC) p
  let w1 := dxk 1 (wFun D.toSlowData α uC) p
  let w2 := dxk 2 (wFun D.toSlowData α uC) p
  let w3 := dxk 3 (wFun D.toSlowData α uC) p
  let u00 := u0Jet D α 0 p
  let u01 := u0Jet D α 1 p
  let u02 := u0Jet D α 2 p
  let u03 := u0Jet D α 3 p
  let u04 := u0Jet D α 4 p
  let z0 := zOR x
  let z1 := iteratedDeriv 1 zOR x
  let v0 := z0 * w1
  let vd1v := z1 * w1 + z0 * w2
  let wderiv := wW x * (z0 * vd1v + (z1 - dpsi x * z0) * v0)
  let nlow := EIJoin.GN ![S.k x, S.m x, S.p x, S.q x, u00, u01, u02, u03, u04, w0, w1, w2, w3]
  wderiv * nlow

/-- Smooth joint integrand replacing `wW * D2v * (orRest + ζ * Nlow′)` on `Icc τ₁ τ' ×ˢ Icc xOR0 xOR1`. -/
def orK2Smooth (S : Shrinker) (D : SlowData5) (Aa Ab : P4 → ℝ) (t lam xi α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let x := p.2
  let a := Aa (K5.framePt4 t lam xi α p.1)
  let b := -(Ab (K5.framePt4 t lam xi α p.1))
  let w0 := dxk 0 (wFun D.toSlowData α uC) p
  let w1 := dxk 1 (wFun D.toSlowData α uC) p
  let w2 := dxk 2 (wFun D.toSlowData α uC) p
  let w3 := dxk 3 (wFun D.toSlowData α uC) p
  let w4 := dxk 4 (wFun D.toSlowData α uC) p
  let u00 := u0Jet D α 0 p
  let u01 := u0Jet D α 1 p
  let u02 := u0Jet D α 2 p
  let u03 := u0Jet D α 3 p
  let u04 := u0Jet D α 4 p
  let u05 := u0Jet D α 5 p
  let U0 := u00 + w0
  let U1 := u01 + w1
  let z0 := zOR x
  let z1 := iteratedDeriv 1 zOR x
  let z2 := iteratedDeriv 2 zOR x
  let z3 := iteratedDeriv 3 zOR x
  let z4 := iteratedDeriv 4 zOR x
  let comm := K6.commL1 z1 z2 z3 z4 (S.k x) (K6.ccH S x) w1 w2 w3 w4
  let k4 := 4 * z1 * w4 + 6 * z2 * w3 + 4 * z3 * w2 + z4 * w1
  let k3 := 3 * z1 * w3 + 3 * z2 * w2 + z3 * w1
  let c := K6.cQ (S.k x) U0 U1
  let c' := K6.cA (S.k x) (S.m x) U0 U1 u02 + K6.cU1 (S.k x) U0 U1 * w2
  let qu := S.q x / (1 - S.k x * U0)
  let cu := GraphOp.cosTh S x / (1 - S.k x * U0)
  let ea' := EIMod.DEAc u01 u02 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u00
  let eb' := EIMod.DEBc u01 u02 (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x) U0 U1 u00
  let orR := -comm - c * k4 - c' * k3 - z1 * (a * qu + b * cu) * w1 + z0 * EIS.c0x' S x * w0
    + z0 * (a * ea' + b * eb') * w0
  let d2v := vORJet D α uC 4 p - 2 * dpsi x * vORJet D α uC 3 p + (dpsi x ^ 2 - K6.psiP2 x) * vORJet D α uC 2 p
  let vecU := EI2.v9 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u02 u03 u04
  let vec0 := EI2.v9 (S.k x) (S.m x) (S.p x) (S.q x) u00 u01 u02 u03 u04
  let rU := EI2.r9 (S.k x) (S.m x) (S.p x) (S.q x) U1 u02 u03 u04 u05
  let r0 := EI2.r9 (S.k x) (S.m x) (S.p x) (S.q x) u01 u02 u03 u04 u05
  let sumPd := fun (F : Coef9) (v r : Fin 9 → ℝ) => ∑ i, EI2.pd F v i * r i
  let e0c := sumPd FlowC vecU rU - sumPd FlowC vec0 r0
    - c0p (S.k x) (S.m x) (S.p x) (S.q x) * w0
    + (l1p (S.k x) (S.m x) (S.p x) - GraphOp.c0 (S.k x) (S.m x) (S.p x)) * w1
  let a1c := EI2.pd FlowC vecU 5 + GraphOp.l1 (S.k x) (S.m x) (S.q x)
  let nlow' :=
    (sumPd d010C vecU rU + EI2.pd d010C vecU 5 * w2) * w3 + EI2.U9 d010C vecU * w4
    + ((sumPd d100C vecU rU + EI2.pd d100C vecU 5 * w2) * w2 + EI2.U9 d100C vecU * w3)
    + ((sumPd d200C vecU rU + EI2.pd d200C vecU 5 * w2) * w2 ^ 2 + EI2.U9 d200C vecU * (2 * w2 * w3))
    + ((sumPd d110C vecU rU + EI2.pd d110C vecU 5 * w2) * (w2 * w3)
        + EI2.U9 d110C vecU * (w3 * w3 + w2 * w4))
    + ((sumPd d300C vecU rU + EI2.pd d300C vecU 5 * w2) * w2 ^ 3 + EI2.U9 d300C vecU * (3 * w2 ^ 2 * w3))
    + (a1c * w2 + e0c)
  wW x * d2v * (orR + z0 * nlow')

section Continuity

variable {S : Shrinker} {D : SlowData5} {B : Finset ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

private lemma al_ne_rect (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {p : ℝ × ℝ} (hp : p ∈ Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :
    1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p) ≠ 0 := by
  have hx := Icc_OR_sub_II hp.2
  have h := EIMod.al_ne hT eiArith_eiC (hB p.1 hp.1) hx
  simpa [uOf, ← u0Jet_eq D α 0 p.1 hp.2, wSl, dxk, iteratedDeriv_zero] using h

private lemma al0_ne_rect (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {p : ℝ × ℝ} (hp : p ∈ Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :
    1 - S.k p.2 * u0Jet D α 0 p ≠ 0 := by
  have hx := Icc_OR_sub_II hp.2
  have h := EIMod.al0_ne (w := wSl D.toSlowData α uC p.1) hT eiArith_eiC (hB p.1 hp.1) hx
  simpa [← u0Jet_eq D α 0 p.1 hp.2, iteratedDeriv_zero] using h

private lemma Qc_ne_rect (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {p : ℝ × ℝ} (hp : p ∈ Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) :
    K6.Qc (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) ≠ 0 := by
  have hx := Icc_OR_sub_II hp.2
  have hku := kuBox_of hT eiArith_eiC (hB p.1 hp.1) p.2 hx
  have he : u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p =
      uOf D.toSlowData (α p.1) (wSl D.toSlowData α uC p.1) p.2 := by
    simp [uOf, ← u0Jet_eq D α 0 p.1 hp.2, wSl, dxk]
  rw [he]
  exact EI.Qc_ne_of_ku hku

private lemma contOn_orRest (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      -K6.commL1 (iteratedDeriv 1 zOR p.2) (iteratedDeriv 2 zOR p.2) (iteratedDeriv 3 zOR p.2)
          (iteratedDeriv 4 zOR p.2) (S.k p.2) (K6.ccH S p.2)
          (dxk 1 (wFun D.toSlowData α uC) p) (dxk 2 (wFun D.toSlowData α uC) p)
          (dxk 3 (wFun D.toSlowData α uC) p) (dxk 4 (wFun D.toSlowData α uC) p)
        - K6.cQ (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)
          * (4 * iteratedDeriv 1 zOR p.2 * dxk 4 (wFun D.toSlowData α uC) p
            + 6 * iteratedDeriv 2 zOR p.2 * dxk 3 (wFun D.toSlowData α uC) p
            + 4 * iteratedDeriv 3 zOR p.2 * dxk 2 (wFun D.toSlowData α uC) p
            + iteratedDeriv 4 zOR p.2 * dxk 1 (wFun D.toSlowData α uC) p)
        - (K6.cA (S.k p.2) (S.m p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
              (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p)
            + K6.cU1 (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
              (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) * dxk 2 (wFun D.toSlowData α uC) p)
          * (3 * iteratedDeriv 1 zOR p.2 * dxk 3 (wFun D.toSlowData α uC) p
            + 3 * iteratedDeriv 2 zOR p.2 * dxk 2 (wFun D.toSlowData α uC) p
            + iteratedDeriv 3 zOR p.2 * dxk 1 (wFun D.toSlowData α uC) p)
        - iteratedDeriv 1 zOR p.2 *
            (Aa (K5.framePt4 t lam xi α p.1) * (S.q p.2 / (1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)))
              + -(Ab (K5.framePt4 t lam xi α p.1)) * (GraphOp.cosTh S p.2 / (1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p))))
            * dxk 1 (wFun D.toSlowData α uC) p
        + zOR p.2 * EIS.c0x' S p.2 * dxk 0 (wFun D.toSlowData α uC) p
        + zOR p.2 * (Aa (K5.framePt4 t lam xi α p.1) *
              EIMod.DEAc (u0Jet D α 1 p) (u0Jet D α 2 p) (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
                (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
                (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 0 p)
            + -(Ab (K5.framePt4 t lam xi α p.1)) *
              EIMod.DEBc (u0Jet D α 1 p) (u0Jet D α 2 p) (S.k p.2) (S.m p.2) (GraphOp.cosTh S p.2)
                (GraphOp.sinTh S p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
                (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 0 p))
          * dxk 0 (wFun D.toSlowData α uC) p) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  let R := Icc τ₁ τ' ×ˢ Icc xOR0 xOR1
  have hal : ∀ p ∈ R, 1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p) ≠ 0 :=
    fun p hp => al_ne_rect hT hB hp
  have hal0 : ∀ p ∈ R, 1 - S.k p.2 * u0Jet D α 0 p ≠ 0 := fun p hp => al0_ne_rect hT hB hp
  have hQ : ∀ p ∈ R, K6.Qc (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) ≠ 0 := fun p hp => Qc_ne_rect hT hB hp
  have ca : ContinuousOn (fun p : ℝ × ℝ => Aa (K5.framePt4 t lam xi α p.1)) R :=
    hU.mod_smooth.1.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have cb : ContinuousOn (fun p : ℝ × ℝ => Ab (K5.framePt4 t lam xi α p.1)) R :=
    hU.mod_smooth.2.1.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have cw0 : ContinuousOn (dxk 0 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 0).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw1 : ContinuousOn (dxk 1 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 1).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw2 : ContinuousOn (dxk 2 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 2).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw3 : ContinuousOn (dxk 3 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 3).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw4 : ContinuousOn (dxk 4 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 4).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cu0 := contOn_u0Jet hU 0
  have cu1 := contOn_u0Jet hU 1
  have cu2 := contOn_u0Jet hU 2
  have cU0 : ContinuousOn (fun p : ℝ × ℝ => u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p) R := cu0.add cw0
  have cU1 : ContinuousOn (fun p : ℝ × ℝ => u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) R := cu1.add cw1
  have cz0 : ContinuousOn (fun p : ℝ × ℝ => zOR p.2) R :=
    (continuous_zjOR 0).continuousOn.comp continuousOn_snd (fun _ hp => hp.2) |>.congr fun p _ => by simp
  have cz1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 1 zOR p.2) R :=
    (continuous_zjOR 1).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz2 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 2 zOR p.2) R :=
    (continuous_zjOR 2).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz3 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 3 zOR p.2) R :=
    (continuous_zjOR 3).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz4 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 4 zOR p.2) R :=
    (continuous_zjOR 4).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have ck : ContinuousOn (fun p : ℝ × ℝ => S.k p.2) R :=
    (EIMod.continuous_k S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cm : ContinuousOn (fun p : ℝ × ℝ => S.m p.2) R :=
    (EIMod.continuous_m S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cpr : ContinuousOn (fun p : ℝ × ℝ => S.p p.2) R :=
    (EIMod.continuous_p S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cq : ContinuousOn (fun p : ℝ × ℝ => S.q p.2) R :=
    (EIMod.continuous_q S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have ccos : ContinuousOn (fun p : ℝ × ℝ => GraphOp.cosTh S p.2) R :=
    (EIMod.continuous_cosTh S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have csin : ContinuousOn (fun p : ℝ × ℝ => GraphOp.sinTh S p.2) R :=
    (EIMod.continuous_sinTh S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cc0p : ContinuousOn (fun p : ℝ × ℝ => EIS.c0x' S p.2) R :=
    (EI.continuous_c0x' S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cccH : ContinuousOn (fun p : ℝ × ℝ => K6.ccH S p.2) R := by unfold K6.ccH; fun_prop
  have cal : ContinuousOn (fun p : ℝ × ℝ => 1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)) R :=
    continuousOn_const.sub (ck.mul cU0)
  have cal0 : ContinuousOn (fun p : ℝ × ℝ => 1 - S.k p.2 * u0Jet D α 0 p) R :=
    continuousOn_const.sub (ck.mul cu0)
  have cQc : ContinuousOn (fun p : ℝ × ℝ => K6.Qc (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.Qc; exact (cal.pow 2).add (cU1.pow 2)
  have ccQ : ContinuousOn (fun p : ℝ × ℝ => K6.cQ (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.cQ; exact continuousOn_const.sub ((cQc.pow 2).inv₀ fun p hp => pow_ne_zero 2 (hQ p hp))
  have ccK : ContinuousOn (fun p : ℝ × ℝ => K6.cK (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.cK
    exact (continuousOn_const.mul ((cQc.pow 3).inv₀ fun p hp => pow_ne_zero 3 (hQ p hp))).mul
      ((continuousOn_const.mul cU0).mul cal).neg
  have ccU0 : ContinuousOn (fun p : ℝ × ℝ => K6.cU0 (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.cU0
    exact (continuousOn_const.mul ((cQc.pow 3).inv₀ fun p hp => pow_ne_zero 3 (hQ p hp))).mul
      ((continuousOn_const.mul ck).mul cal).neg
  have ccU1 : ContinuousOn (fun p : ℝ × ℝ => K6.cU1 (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.cU1
    exact (continuousOn_const.mul ((cQc.pow 3).inv₀ fun p hp => pow_ne_zero 3 (hQ p hp))).mul
      (continuousOn_const.mul cU1)
  have ccA : ContinuousOn (fun p : ℝ × ℝ => K6.cA (S.k p.2) (S.m p.2)
      (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p)) R := by
    unfold K6.cA; exact ((ccK.mul cm).add (ccU0.mul cU1)).add (ccU1.mul cu2)
  have ccomm : ContinuousOn (fun p : ℝ × ℝ => K6.commL1 (iteratedDeriv 1 zOR p.2) (iteratedDeriv 2 zOR p.2)
      (iteratedDeriv 3 zOR p.2) (iteratedDeriv 4 zOR p.2) (S.k p.2) (K6.ccH S p.2)
      (dxk 1 (wFun D.toSlowData α uC) p) (dxk 2 (wFun D.toSlowData α uC) p)
      (dxk 3 (wFun D.toSlowData α uC) p) (dxk 4 (wFun D.toSlowData α uC) p)) R := by
    unfold K6.commL1; fun_prop
  have ck4 : ContinuousOn (fun p : ℝ × ℝ =>
      4 * iteratedDeriv 1 zOR p.2 * dxk 4 (wFun D.toSlowData α uC) p
      + 6 * iteratedDeriv 2 zOR p.2 * dxk 3 (wFun D.toSlowData α uC) p
      + 4 * iteratedDeriv 3 zOR p.2 * dxk 2 (wFun D.toSlowData α uC) p
      + iteratedDeriv 4 zOR p.2 * dxk 1 (wFun D.toSlowData α uC) p) R := by fun_prop
  have ck3 : ContinuousOn (fun p : ℝ × ℝ =>
      3 * iteratedDeriv 1 zOR p.2 * dxk 3 (wFun D.toSlowData α uC) p
      + 3 * iteratedDeriv 2 zOR p.2 * dxk 2 (wFun D.toSlowData α uC) p
      + iteratedDeriv 3 zOR p.2 * dxk 1 (wFun D.toSlowData α uC) p) R := by fun_prop
  have cqu : ContinuousOn (fun p : ℝ × ℝ => S.q p.2 / (1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p))) R :=
    cq.div cal hal
  have ccu : ContinuousOn (fun p : ℝ × ℝ => GraphOp.cosTh S p.2 / (1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p))) R :=
    ccos.div cal hal
  have cDEA : ContinuousOn (fun p : ℝ × ℝ =>
      EIMod.DEAc (u0Jet D α 1 p) (u0Jet D α 2 p) (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
        (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
        (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 0 p)) R := by
    unfold EIMod.DEAc
    fun_prop (disch := (intro p hp; apply_rules [pow_ne_zero, mul_ne_zero, hal p hp, hal0 p hp]))
  have cDEB : ContinuousOn (fun p : ℝ × ℝ =>
      EIMod.DEBc (u0Jet D α 1 p) (u0Jet D α 2 p) (S.k p.2) (S.m p.2) (GraphOp.cosTh S p.2)
        (GraphOp.sinTh S p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
        (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 0 p)) R := by
    unfold EIMod.DEBc
    fun_prop (disch := (intro p hp; apply_rules [pow_ne_zero, mul_ne_zero, hal p hp, hal0 p hp]))
  exact (((((ccomm.neg.sub (ccQ.mul ck4)).sub ((ccA.add (ccU1.mul cw2)).mul ck3)).sub
      ((cz1.mul ((ca.mul cqu).add (cb.neg.mul ccu))).mul cw1)).add
      ((cz0.mul cc0p).mul cw0)).add
      ((cz0.mul ((ca.mul cDEA).add (cb.neg.mul cDEB))).mul cw0))

private lemma contOn_orMainSmooth (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)) :
    ContinuousOn (orMainSmooth S D Aa Ab t lam xi α uC) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  let R := Icc τ₁ τ' ×ˢ Icc xOR0 xOR1
  have cW : ContinuousOn (fun p : ℝ × ℝ => wW p.2) R :=
    K6.continuous_wW.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz0 : ContinuousOn (fun p : ℝ × ℝ => zOR p.2) R :=
    (continuous_zjOR 0).continuousOn.comp continuousOn_snd (fun _ hp => hp.2) |>.congr fun p _ => by simp
  have cw1 : ContinuousOn (dxk 1 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 1).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  exact ((cW.mul (cz0.mul cw1)).mul (contOn_orRest hU hT hB))

private lemma contOn_orNlowSmooth (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)) :
    ContinuousOn (orNlowSmooth S D α uC) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  let R := Icc τ₁ τ' ×ˢ Icc xOR0 xOR1
  have hal : ∀ p ∈ R, 1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p) ≠ 0 :=
    fun p hp => al_ne_rect hT hB hp
  have hal0 : ∀ p ∈ R, 1 - S.k p.2 * u0Jet D α 0 p ≠ 0 := fun p hp => al0_ne_rect hT hB hp
  have cw0 : ContinuousOn (dxk 0 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 0).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw1 : ContinuousOn (dxk 1 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 1).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw2 : ContinuousOn (dxk 2 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 2).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw3 : ContinuousOn (dxk 3 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 3).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cu0 := contOn_u0Jet hU 0
  have cu1 := contOn_u0Jet hU 1
  have cu2 := contOn_u0Jet hU 2
  have cu3 := contOn_u0Jet hU 3
  have cu4 := contOn_u0Jet hU 4
  have cz0 : ContinuousOn (fun p : ℝ × ℝ => zOR p.2) R :=
    (continuous_zjOR 0).continuousOn.comp continuousOn_snd (fun _ hp => hp.2) |>.congr fun p _ => by simp
  have cz1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 1 zOR p.2) R :=
    (continuous_zjOR 1).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have ck : ContinuousOn (fun p : ℝ × ℝ => S.k p.2) R :=
    (EIMod.continuous_k S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cm : ContinuousOn (fun p : ℝ × ℝ => S.m p.2) R :=
    (EIMod.continuous_m S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cpr : ContinuousOn (fun p : ℝ × ℝ => S.p p.2) R :=
    (EIMod.continuous_p S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cq : ContinuousOn (fun p : ℝ × ℝ => S.q p.2) R :=
    (EIMod.continuous_q S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cW : ContinuousOn (fun p : ℝ × ℝ => wW p.2) R :=
    K6.continuous_wW.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cdpsi : ContinuousOn (fun p : ℝ × ℝ => dpsi p.2) R :=
    K6.continuous_dpsi.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  let vecN : ℝ × ℝ → Fin 13 → ℝ := fun p =>
    ![S.k p.2, S.m p.2, S.p p.2, S.q p.2, u0Jet D α 0 p, u0Jet D α 1 p, u0Jet D α 2 p,
      u0Jet D α 3 p, u0Jet D α 4 p, dxk 0 (wFun D.toSlowData α uC) p,
      dxk 1 (wFun D.toSlowData α uC) p, dxk 2 (wFun D.toSlowData α uC) p,
      dxk 3 (wFun D.toSlowData α uC) p]
  have cvecN : ContinuousOn vecN R := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [ck, cm, cpr, cq, cu0, cu1, cu2, cu3, cu4, cw0, cw1, cw2, cw3]
  have cGN : ContinuousOn (fun p => EIJoin.GN (vecN p)) R := fun p hp => by
    have h1 : 1 - vecN p 0 * (vecN p 4 + vecN p 9) ≠ 0 := by
      simpa [vecN] using hal p hp
    have h2 : 1 - vecN p 0 * vecN p 4 ≠ 0 := by
      simpa [vecN] using hal0 p hp
    exact ((EIJoin.GN_contDiffAt (vecN p) h1 h2).continuousAt).comp_continuousWithinAt (cvecN p hp)
  unfold orNlowSmooth
  exact ((cW.mul ((cz0.mul ((cz1.mul cw1).add (cz0.mul cw2))).add
    ((cz1.sub (cdpsi.mul cz0)).mul (cz0.mul cw1)))).mul cGN)

private lemma contOn_orK2Smooth (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ)) :
    ContinuousOn (orK2Smooth S D Aa Ab t lam xi α uC) (Icc τ₁ τ' ×ˢ Icc xOR0 xOR1) := by
  let R := Icc τ₁ τ' ×ˢ Icc xOR0 xOR1
  have hal : ∀ p ∈ R, 1 - S.k p.2 * (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p) ≠ 0 :=
    fun p hp => al_ne_rect hT hB hp
  have hal0 : ∀ p ∈ R, 1 - S.k p.2 * u0Jet D α 0 p ≠ 0 := fun p hp => al0_ne_rect hT hB hp
  have hQ : ∀ p ∈ R, K6.Qc (S.k p.2) (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) ≠ 0 := fun p hp => Qc_ne_rect hT hB hp
  have ca : ContinuousOn (fun p : ℝ × ℝ => Aa (K5.framePt4 t lam xi α p.1)) R :=
    hU.mod_smooth.1.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have cb : ContinuousOn (fun p : ℝ × ℝ => Ab (K5.framePt4 t lam xi α p.1)) R :=
    hU.mod_smooth.2.1.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have cw0 : ContinuousOn (dxk 0 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 0).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw1 : ContinuousOn (dxk 1 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 1).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw2 : ContinuousOn (dxk 2 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 2).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw3 : ContinuousOn (dxk 3 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 3).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cw4 : ContinuousOn (dxk 4 (wFun D.toSlowData α uC)) R :=
    (hU.w_far 4).mono (prod_mono subset_rfl Icc_OR_sub_Ioc28)
  have cu0 := contOn_u0Jet hU 0
  have cu1 := contOn_u0Jet hU 1
  have cu2 := contOn_u0Jet hU 2
  have cu3 := contOn_u0Jet hU 3
  have cu4 := contOn_u0Jet hU 4
  have cu5 := contOn_u0Jet hU 5
  have cz0 : ContinuousOn (fun p : ℝ × ℝ => zOR p.2) R :=
    (continuous_zjOR 0).continuousOn.comp continuousOn_snd (fun _ hp => hp.2) |>.congr fun p _ => by simp
  have cz1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 1 zOR p.2) R :=
    (continuous_zjOR 1).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz2 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 2 zOR p.2) R :=
    (continuous_zjOR 2).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz3 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 3 zOR p.2) R :=
    (continuous_zjOR 3).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cz4 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 4 zOR p.2) R :=
    (continuous_zjOR 4).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have ck : ContinuousOn (fun p : ℝ × ℝ => S.k p.2) R :=
    (EIMod.continuous_k S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cm : ContinuousOn (fun p : ℝ × ℝ => S.m p.2) R :=
    (EIMod.continuous_m S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cpr : ContinuousOn (fun p : ℝ × ℝ => S.p p.2) R :=
    (EIMod.continuous_p S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cq : ContinuousOn (fun p : ℝ × ℝ => S.q p.2) R :=
    (EIMod.continuous_q S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have ccos : ContinuousOn (fun p : ℝ × ℝ => GraphOp.cosTh S p.2) R :=
    (EIMod.continuous_cosTh S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have csin : ContinuousOn (fun p : ℝ × ℝ => GraphOp.sinTh S p.2) R :=
    (EIMod.continuous_sinTh S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cW : ContinuousOn (fun p : ℝ × ℝ => wW p.2) R :=
    K6.continuous_wW.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cdpsi : ContinuousOn (fun p : ℝ × ℝ => dpsi p.2) R :=
    K6.continuous_dpsi.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cpsi2 : ContinuousOn (fun p : ℝ × ℝ => K6.psiP2 p.2) R :=
    K6.dpsi_jets.2.1.continuous.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cc0p : ContinuousOn (fun p : ℝ × ℝ => EIS.c0x' S p.2) R :=
    (EI.continuous_c0x' S).continuousOn.comp continuousOn_snd (fun _ hp => hp.2)
  have cccH : ContinuousOn (fun p : ℝ × ℝ => K6.ccH S p.2) R := by
    unfold K6.ccH; fun_prop
  have cv2 := contOn_vORJet hU 2
  have cv3 := contOn_vORJet hU 3
  have cv4 := contOn_vORJet hU 4
  let vecU : ℝ × ℝ → Fin 9 → ℝ := fun p =>
    EI2.v9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
      (u0Jet D α 0 p + dxk 0 (wFun D.toSlowData α uC) p)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p)
      (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
  let vec0 : ℝ × ℝ → Fin 9 → ℝ := fun p =>
    EI2.v9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
      (u0Jet D α 0 p) (u0Jet D α 1 p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
  have cvecU : ContinuousOn vecU R := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact ck
    · exact cm
    · exact cpr
    · exact cq
    · exact cu0.add cw0
    · exact cu1.add cw1
    · exact cu2
    · exact cu3
    · exact cu4
  have cvec0 : ContinuousOn vec0 R := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact ck
    · exact cm
    · exact cpr
    · exact cq
    · exact cu0
    · exact cu1
    · exact cu2
    · exact cu3
    · exact cu4
  have hU_ne : ∀ p ∈ R, 1 - vecU p 0 * vecU p 4 ≠ 0 := fun p hp => by
    simpa [vecU, EI2.v9] using hal p hp
  have h0_ne : ∀ p ∈ R, 1 - vec0 p 0 * vec0 p 4 ≠ 0 := fun p hp => by
    simpa [vec0, EI2.v9] using hal0 p hp
  have crU : ∀ i : Fin 9, ContinuousOn (fun p => EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
      (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
      (u0Jet D α 5 p) i) R := fun i => by
    fin_cases i <;> simp [EI2.r9] <;> fun_prop
  have cr0 : ∀ i : Fin 9, ContinuousOn (fun p => EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
      (u0Jet D α 1 p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p) (u0Jet D α 5 p) i) R := fun i => by
    fin_cases i <;> simp [EI2.r9] <;> fun_prop
  have cFlU : ContinuousOn (fun p => ∑ i, EI2.pd FlowC (vecU p) i *
      EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
        (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
        (u0Jet D α 5 p) i) R :=
    continuousOn_finset_sum _ fun i _ =>
      (contOn_pd_of_contDiff cvecU (fun p hp => (EI2.contDiffAt_U9_Flow (hU_ne p hp)).of_le (by norm_num)) i).mul
        (crU i)
  have cFl0 : ContinuousOn (fun p => ∑ i, EI2.pd FlowC (vec0 p) i *
      EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
        (u0Jet D α 1 p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p) (u0Jet D α 5 p) i) R :=
    continuousOn_finset_sum _ fun i _ =>
      (contOn_pd_of_contDiff cvec0 (fun p hp => (EI2.contDiffAt_U9_Flow (h0_ne p hp)).of_le (by norm_num)) i).mul
        (cr0 i)
  have cFl5 : ContinuousOn (fun p => EI2.pd FlowC (vecU p) 5) R :=
    contOn_pd_of_contDiff cvecU (fun p hp => (EI2.contDiffAt_U9_Flow (hU_ne p hp)).of_le (by norm_num)) 5
  have cCoef : ∀ (F : Coef9), (∀ {v : Fin 9 → ℝ}, 1 - v 0 * v 4 ≠ 0 → ContDiffAt ℝ 1 (EI2.U9 F) v) →
      ContinuousOn (fun p => EI2.U9 F (vecU p)) R ∧
      ContinuousOn (fun p => EI2.pd F (vecU p) 5) R ∧
      ContinuousOn (fun p => ∑ i, EI2.pd F (vecU p) i *
        EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
          (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
          (u0Jet D α 5 p) i) R := fun F hF =>
    ⟨contOn_U9_of_contDiff cvecU (fun p hp => hF (hU_ne p hp)),
     contOn_pd_of_contDiff cvecU (fun p hp => hF (hU_ne p hp)) 5,
     continuousOn_finset_sum _ fun i _ =>
       (contOn_pd_of_contDiff cvecU (fun p hp => hF (hU_ne p hp)) i).mul (crU i)⟩
  have h010 := cCoef d010C contDiffAt_U9_d010
  have h100 := cCoef d100C contDiffAt_U9_d100
  have h200 := cCoef d200C contDiffAt_U9_d200
  have h110 := cCoef d110C contDiffAt_U9_d110
  have h300 := cCoef d300C contDiffAt_U9_d300
  have corR := contOn_orRest hU hT hB
  have cd2v : ContinuousOn (fun p : ℝ × ℝ =>
      vORJet D α uC 4 p - 2 * dpsi p.2 * vORJet D α uC 3 p + (dpsi p.2 ^ 2 - K6.psiP2 p.2) * vORJet D α uC 2 p) R := by
    fun_prop
  have ce0c : ContinuousOn (fun p : ℝ × ℝ =>
      (∑ i, EI2.pd FlowC (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
          (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
          (u0Jet D α 5 p) i)
      - (∑ i, EI2.pd FlowC (vec0 p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
          (u0Jet D α 1 p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p) (u0Jet D α 5 p) i)
      - c0p (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2) * dxk 0 (wFun D.toSlowData α uC) p
      + (l1p (S.k p.2) (S.m p.2) (S.p p.2) - GraphOp.c0 (S.k p.2) (S.m p.2) (S.p p.2))
          * dxk 1 (wFun D.toSlowData α uC) p) R := by
    unfold c0p l1p GraphOp.c0
    exact (((cFlU.sub cFl0).sub (by fun_prop)).add (by fun_prop))
  have ca1c : ContinuousOn (fun p : ℝ × ℝ =>
      EI2.pd FlowC (vecU p) 5 + GraphOp.l1 (S.k p.2) (S.m p.2) (S.q p.2)) R := by
    unfold GraphOp.l1
    exact cFl5.add (by fun_prop)
  have cnlow' : ContinuousOn (fun p : ℝ × ℝ =>
      ((∑ i, EI2.pd d010C (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i + EI2.pd d010C (vecU p) 5 * dxk 2 (wFun D.toSlowData α uC) p)
          * dxk 3 (wFun D.toSlowData α uC) p + EI2.U9 d010C (vecU p) * dxk 4 (wFun D.toSlowData α uC) p)
      + (((∑ i, EI2.pd d100C (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i + EI2.pd d100C (vecU p) 5 * dxk 2 (wFun D.toSlowData α uC) p)
          * dxk 2 (wFun D.toSlowData α uC) p + EI2.U9 d100C (vecU p) * dxk 3 (wFun D.toSlowData α uC) p))
      + (((∑ i, EI2.pd d200C (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i + EI2.pd d200C (vecU p) 5 * dxk 2 (wFun D.toSlowData α uC) p)
          * dxk 2 (wFun D.toSlowData α uC) p ^ 2
        + EI2.U9 d200C (vecU p) * (2 * dxk 2 (wFun D.toSlowData α uC) p * dxk 3 (wFun D.toSlowData α uC) p)))
      + (((∑ i, EI2.pd d110C (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i + EI2.pd d110C (vecU p) 5 * dxk 2 (wFun D.toSlowData α uC) p)
          * (dxk 2 (wFun D.toSlowData α uC) p * dxk 3 (wFun D.toSlowData α uC) p)
        + EI2.U9 d110C (vecU p) * (dxk 3 (wFun D.toSlowData α uC) p * dxk 3 (wFun D.toSlowData α uC) p
          + dxk 2 (wFun D.toSlowData α uC) p * dxk 4 (wFun D.toSlowData α uC) p)))
      + (((∑ i, EI2.pd d300C (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i + EI2.pd d300C (vecU p) 5 * dxk 2 (wFun D.toSlowData α uC) p)
          * dxk 2 (wFun D.toSlowData α uC) p ^ 3
        + EI2.U9 d300C (vecU p) * (3 * dxk 2 (wFun D.toSlowData α uC) p ^ 2 * dxk 3 (wFun D.toSlowData α uC) p)))
      + ((EI2.pd FlowC (vecU p) 5 + GraphOp.l1 (S.k p.2) (S.m p.2) (S.q p.2)) * dxk 2 (wFun D.toSlowData α uC) p
      + ((∑ i, EI2.pd FlowC (vecU p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p + dxk 1 (wFun D.toSlowData α uC) p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p)
            (u0Jet D α 5 p) i)
        - (∑ i, EI2.pd FlowC (vec0 p) i * EI2.r9 (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2)
            (u0Jet D α 1 p) (u0Jet D α 2 p) (u0Jet D α 3 p) (u0Jet D α 4 p) (u0Jet D α 5 p) i)
        - c0p (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2) * dxk 0 (wFun D.toSlowData α uC) p
        + (l1p (S.k p.2) (S.m p.2) (S.p p.2) - GraphOp.c0 (S.k p.2) (S.m p.2) (S.p p.2))
            * dxk 1 (wFun D.toSlowData α uC) p))) R := by
    have t1 := ((h010.2.2.add (h010.2.1.mul cw2)).mul cw3).add (h010.1.mul cw4)
    have t2 := ((h100.2.2.add (h100.2.1.mul cw2)).mul cw2).add (h100.1.mul cw3)
    have t3 := ((h200.2.2.add (h200.2.1.mul cw2)).mul (cw2.pow 2)).add
      (h200.1.mul (((continuousOn_const (c := (2 : ℝ))).mul cw2).mul cw3))
    have t4 := ((h110.2.2.add (h110.2.1.mul cw2)).mul (cw2.mul cw3)).add
      (h110.1.mul ((cw3.mul cw3).add (cw2.mul cw4)))
    have t5 := ((h300.2.2.add (h300.2.1.mul cw2)).mul (cw2.pow 3)).add
      (h300.1.mul (((continuousOn_const (c := (3 : ℝ))).mul (cw2.pow 2)).mul cw3))
    have t6 := (ca1c.mul cw2).add ce0c
    exact (((((t1.add t2).add t3).add t4).add t5).add t6)
  exact ((cW.mul cd2v).mul (corR.add (cz0.mul cnlow'))).congr fun _ _ => rfl

end Continuity

section Congruence

variable {S : Shrinker} {D : SlowData5} {B : Finset ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

private lemma orRest_eq_off (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) :
    let w := wSl D.toSlowData α uC τ
    let a := Aa (K5.framePt4 t lam xi α τ)
    let b := -(Ab (K5.framePt4 t lam xi α τ))
    let w0 := dxk 0 (wFun D.toSlowData α uC) (τ, x)
    let w1 := dxk 1 (wFun D.toSlowData α uC) (τ, x)
    let w2 := dxk 2 (wFun D.toSlowData α uC) (τ, x)
    let w3 := dxk 3 (wFun D.toSlowData α uC) (τ, x)
    let w4 := dxk 4 (wFun D.toSlowData α uC) (τ, x)
    let u00 := u0Jet D α 0 (τ, x)
    let u01 := u0Jet D α 1 (τ, x)
    let u02 := u0Jet D α 2 (τ, x)
    let U0 := u00 + w0
    let U1 := u01 + w1
    let z0 := zOR x
    let z1 := iteratedDeriv 1 zOR x
    let z2 := iteratedDeriv 2 zOR x
    let z3 := iteratedDeriv 3 zOR x
    let z4 := iteratedDeriv 4 zOR x
    orRest S D.toSlowData (α τ) a b w x =
      -K6.commL1 z1 z2 z3 z4 (S.k x) (K6.ccH S x) w1 w2 w3 w4
      - K6.cQ (S.k x) U0 U1 * (4 * z1 * w4 + 6 * z2 * w3 + 4 * z3 * w2 + z4 * w1)
      - (K6.cA (S.k x) (S.m x) U0 U1 u02 + K6.cU1 (S.k x) U0 U1 * w2) * (3 * z1 * w3 + 3 * z2 * w2 + z3 * w1)
      - z1 * (a * (S.q x / (1 - S.k x * U0)) + b * (GraphOp.cosTh S x / (1 - S.k x * U0))) * w1
      + z0 * EIS.c0x' S x * w0
      + z0 * (a * EIMod.DEAc u01 u02 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u00
        + b * EIMod.DEBc u01 u02 (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x) U0 U1 u00) * w0 := by
  intro w a b w0 w1 w2 w3 w4 u00 u01 u02 U0 U1 z0 z1 z2 z3 z4
  have hxI := Ioo_subset_Icc_self hx
  have hxII := Icc_OR_sub_II hxI
  have hxO := EI.zone_sub_O61 hxII
  have hxOw := EIMod.Icc_sub_Ow hxII
  have hr := eiReg_of_U1ConclX hU hτ
  have hal := EIMod.al_ne hT eiArith_eiC (hB τ hτ) hxII
  have hal0 := EIMod.al0_ne (w := w) hT eiArith_eiC (hB τ hτ) hxII
  have hku := kuBox_of hT eiArith_eiC (hB τ hτ) x hxII
  have ew0 : w x = w0 := by simp [w0, w, wSl, dxk]
  have ew1 : deriv w x = w1 := by rw [← iteratedDeriv_one]; rfl
  have egj : ∀ j, gj w j x = dxk (j + 1) (wFun D.toSlowData α uC) (τ, x) := fun j => rfl
  have eu0 : u0 D.toSlowData (α τ) x = u00 := by
    simpa using u0Jet_eq D α 0 τ hxI
  have eu1 : deriv (u0 D.toSlowData (α τ)) x = u01 := by
    simpa [iteratedDeriv_one] using u0Jet_eq D α 1 τ hxI
  have eu2 : iteratedDeriv 2 (u0 D.toSlowData (α τ)) x = u02 := u0Jet_eq D α 2 τ hxI
  have hQ : K6.Qc (S.k x) (K6.NumK6.u0j D.toSlowData (α τ) x 0 + wFun D.toSlowData α uC (τ, x))
      (K6.NumK6.u0j D.toSlowData (α τ) x 1 + deriv (fun y => wFun D.toSlowData α uC (τ, y)) x) ≠ 0 := by
    simpa [K6.NumK6.u0j, uOf, wSl, iteratedDeriv_zero, iteratedDeriv_one] using
      EI.Qc_ne_of_ku (U1 := deriv (u0 D.toSlowData (α τ)) x + deriv (fun y => wFun D.toSlowData α uC (τ, y)) x) hku
  have hd_c' : HasDerivAt (cAt S D.toSlowData (α τ) w)
      (K6.cA (S.k x) (S.m x) (K6.NumK6.u0j D.toSlowData (α τ) x 0 + w x)
          (K6.NumK6.u0j D.toSlowData (α τ) x 1 + deriv w x)
          (K6.NumK6.u0j D.toSlowData (α τ) x 2) +
        K6.cU1 (S.k x) (K6.NumK6.u0j D.toSlowData (α τ) x 0 + w x)
            (K6.NumK6.u0j D.toSlowData (α τ) x 1 + deriv w x) *
          iteratedDeriv 2 w x) x :=
    EI.hasDerivAt_cAt (S := S) (α := α τ) hr hxO hQ
  have hd_EA' : HasDerivAt (EAx S D.toSlowData (α τ) w) (EIMod.EA1x S D.toSlowData (α τ) w x) x :=
    EIMod.hasDerivAt_EAx hr hxOw hal hal0
  have hd_EB' : HasDerivAt (EBx S D.toSlowData (α τ) w) (EIMod.EB1x S D.toSlowData (α τ) w x) x :=
    EIMod.hasDerivAt_EBx hr hxOw hal hal0
  have hal' : 1 - S.k x * (u00 + w0) ≠ 0 := by
    rw [← eu0, ← ew0]
    exact hal
  have eEA : EIMod.EA1x S D.toSlowData (α τ) w x =
      EIMod.DEAc u01 u02 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u00 := by
    unfold EIMod.EA1x
    rw [EIMod.DEA_eq (by unfold EIMod.U0x; exact hal') (by simpa [eu0] using hal0)]
    simp [EIMod.U0x, EIMod.U1x, eu0, eu1, eu2, ew0, ew1, U0, U1]
  have eEB : EIMod.EB1x S D.toSlowData (α τ) w x =
      EIMod.DEBc u01 u02 (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x) U0 U1 u00 := by
    unfold EIMod.EB1x
    rw [EIMod.DEB_eq (by unfold EIMod.U0x; exact hal') (by simpa [eu0] using hal0)]
    simp [EIMod.U0x, EIMod.U1x, eu0, eu1, eu2, ew0, ew1, U0, U1]
  have ew2 : iteratedDeriv 2 w x = w2 := rfl
  have hz1 : deriv zOR x = z1 := (congrFun iteratedDeriv_one x).symm
  unfold orRest commG K4 K3 Qu Cu
  rw [K6.cAt_eq, hd_c'.deriv, hd_EA'.deriv, hd_EB'.deriv, eEA, eEB,
    zeta_eq_zOR hx, zj_eq_zOR hx 1, zj_eq_zOR hx 2, zj_eq_zOR hx 3, zj_eq_zOR hx 4]
  simp only [uOf, K6.NumK6.u0j, iteratedDeriv_zero, iteratedDeriv_one, egj, ew0, ew1, ew2, eu0, eu1, eu2, hz1, U0, U1]
  rfl

private lemma orMain_eq_off (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) :
    wW x * vOf (wSl D.toSlowData α uC τ) x *
        orRest S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
          (-(Ab (K5.framePt4 t lam xi α τ))) (wSl D.toSlowData α uC τ) x =
      orMainSmooth S D Aa Ab t lam xi α uC (τ, x) := by
  have hv : vOf (wSl D.toSlowData α uC τ) x = zOR x * dxk 1 (wFun D.toSlowData α uC) (τ, x) := by
    simp only [vOf, zeta_eq_zOR hx]
    rw [← iteratedDeriv_one]
    rfl
  rw [hv, orRest_eq_off hU hT hB hτ hx]
  rfl

private lemma orNlow_eq_off (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) :
    deriv (fun y => wW y * zeta y * vOf (wSl D.toSlowData α uC τ) y) x *
        NlowAt S D.toSlowData (α τ) (wSl D.toSlowData α uC τ) x =
      orNlowSmooth S D α uC (τ, x) := by
  have hxI := Ioo_subset_Icc_self hx
  have hxO := Icc_OR_sub_O61 hxI
  have hr := eiReg_of_U1ConclX hU hτ
  have hwv := EI.deriv_Wzv hr hxO
  have evd1 : EI.vd1 (wSl D.toSlowData α uC τ) x =
      iteratedDeriv 1 zOR x * dxk 1 (wFun D.toSlowData α uC) (τ, x)
        + zOR x * dxk 2 (wFun D.toSlowData α uC) (τ, x) := by
    unfold EI.vd1
    rw [zj_eq_zOR hx 1, zeta_eq_zOR hx, ← iteratedDeriv_one]
    rfl
  have ev0 : vOf (wSl D.toSlowData α uC τ) x = zOR x * dxk 1 (wFun D.toSlowData α uC) (τ, x) := by
    simp only [vOf, zeta_eq_zOR hx]
    rw [← iteratedDeriv_one]
    rfl
  have hN : NlowAt S D.toSlowData (α τ) (wSl D.toSlowData α uC τ) x =
      EIJoin.GN ![S.k x, S.m x, S.p x, S.q x, u0Jet D α 0 (τ, x), u0Jet D α 1 (τ, x),
        u0Jet D α 2 (τ, x), u0Jet D α 3 (τ, x), u0Jet D α 4 (τ, x),
        dxk 0 (wFun D.toSlowData α uC) (τ, x), dxk 1 (wFun D.toSlowData α uC) (τ, x),
        dxk 2 (wFun D.toSlowData α uC) (τ, x), dxk 3 (wFun D.toSlowData α uC) (τ, x)] := by
    rw [EIJoin.NlowAt_eq_GN]
    simp only [EIJoin.fN]
    congr 1
    funext i
    fin_cases i <;> dsimp only
    · rfl
    · rfl
    · rfl
    · rfl
    · simpa using u0Jet_eq D α 0 τ hxI
    · simpa [iteratedDeriv_one] using u0Jet_eq D α 1 τ hxI
    · exact u0Jet_eq D α 2 τ hxI
    · exact u0Jet_eq D α 3 τ hxI
    · exact u0Jet_eq D α 4 τ hxI
    · simp [dxk, wSl]
    · simp [dxk, wSl, iteratedDeriv_one]; rfl
    · rfl
    · rfl
  have hwv' : deriv (fun y => wW y * zeta y * vOf (wSl D.toSlowData α uC τ) y) x =
      wW x * Toolkit.cutoffDer dpsi zeta (zj 1) (vOf (wSl D.toSlowData α uC τ)) (EI.vd1 (wSl D.toSlowData α uC τ)) x :=
    hwv
  rw [hwv', hN]
  unfold Toolkit.cutoffDer orNlowSmooth
  rw [zeta_eq_zOR hx, zj_eq_zOR hx 1, evd1, ev0]

private lemma orK2_eq_off (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hT : NumEIT S D.toSlowData B eiC)
    (hB : ∀ τ ∈ Icc τ₁ τ', EIBox S (α τ) (wSl D.toSlowData α uC τ))
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {x : ℝ} (hx : x ∈ Ioo xOR0 xOR1) (hxB : x ∉ BU1 S) :
    wW x * D2v (wSl D.toSlowData α uC τ) x *
        (orRest S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
            (-(Ab (K5.framePt4 t lam xi α τ))) (wSl D.toSlowData α uC τ) x
          + zeta x * deriv (NlowAt S D.toSlowData (α τ) (wSl D.toSlowData α uC τ)) x) =
      orK2Smooth S D Aa Ab t lam xi α uC (τ, x) := by
  let w := wSl D.toSlowData α uC τ
  have hxI := Ioo_subset_Icc_self hx
  have hxII := Icc_OR_sub_II hxI
  have hxO : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_le_of_lt (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩
  have hr := eiReg_of_U1ConclX hU hτ
  have hal := EIMod.al_ne hT eiArith_eiC (hB τ hτ) hxII
  have hal0 := EIMod.al0_ne (w := w) hT eiArith_eiC (hB τ hτ) hxII
  have hdN : HasDerivAt (NlowAt S D.toSlowData (α τ) w) (EI2.NlowD S D.toSlowData (α τ) w x) x :=
    EI2.hasDerivAt_NlowD hr hxO hxB (by simpa [u0d, uOf, w, wSl, iteratedDeriv_zero] using hal)
      (by simpa [u0d, iteratedDeriv_zero] using hal0)
  have hd2v : D2v w x = vORJet D α uC 4 (τ, x) - 2 * dpsi x * vORJet D α uC 3 (τ, x) +
      (dpsi x ^ 2 - K6.psiP2 x) * vORJet D α uC 2 (τ, x) := by
    unfold EIS.D2v
    rw [vORJet_eq hU hτ hx 4, vORJet_eq hU hτ hx 3, vORJet_eq hU hτ hx 2]
  let w0 := dxk 0 (wFun D.toSlowData α uC) (τ, x)
  let w1 := dxk 1 (wFun D.toSlowData α uC) (τ, x)
  let w2 := dxk 2 (wFun D.toSlowData α uC) (τ, x)
  let w3 := dxk 3 (wFun D.toSlowData α uC) (τ, x)
  let w4 := dxk 4 (wFun D.toSlowData α uC) (τ, x)
  let u00 := u0Jet D α 0 (τ, x)
  let u01 := u0Jet D α 1 (τ, x)
  let u02 := u0Jet D α 2 (τ, x)
  let u03 := u0Jet D α 3 (τ, x)
  let u04 := u0Jet D α 4 (τ, x)
  let u05 := u0Jet D α 5 (τ, x)
  let U0 := u00 + w0
  let U1 := u01 + w1
  let vecU := EI2.v9 (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u02 u03 u04
  let vec0 := EI2.v9 (S.k x) (S.m x) (S.p x) (S.q x) u00 u01 u02 u03 u04
  let rU := EI2.r9 (S.k x) (S.m x) (S.p x) (S.q x) U1 u02 u03 u04 u05
  let r0 := EI2.r9 (S.k x) (S.m x) (S.p x) (S.q x) u01 u02 u03 u04 u05
  have hU_ne : 1 - vecU 0 * vecU 4 ≠ 0 := by
    simpa [vecU, EI2.v9, U0, u00, w0, ← u0Jet_eq D α 0 τ hxI, uOf, wSl, dxk, iteratedDeriv_zero] using hal
  have h0_ne : 1 - vec0 0 * vec0 4 ≠ 0 := by
    simpa [vec0, EI2.v9, u00, ← u0Jet_eq D α 0 τ hxI, iteratedDeriv_zero] using hal0
  have hFlU : DifferentiableAt ℝ (EI2.U9 FlowC) vecU :=
    (EI2.contDiffAt_U9_Flow hU_ne).differentiableAt (by norm_num)
  have hFl0 : DifferentiableAt ℝ (EI2.U9 FlowC) vec0 :=
    (EI2.contDiffAt_U9_Flow h0_ne).differentiableAt (by norm_num)
  have hd010 := (contDiffAt_U9_d010 hU_ne).differentiableAt (by norm_num)
  have hd100 := (contDiffAt_U9_d100 hU_ne).differentiableAt (by norm_num)
  have hd200 := (contDiffAt_U9_d200 hU_ne).differentiableAt (by norm_num)
  have hd110 := (contDiffAt_U9_d110 hU_ne).differentiableAt (by norm_num)
  have hd300 := (contDiffAt_U9_d300 hU_ne).differentiableAt (by norm_num)
  have eu0 : u0d D.toSlowData (α τ) x 0 = u00 := by simpa [u0d] using u0Jet_eq D α 0 τ hxI
  have eu1 : u0d D.toSlowData (α τ) x 1 = u01 := by simpa [u0d] using u0Jet_eq D α 1 τ hxI
  have eu2 : u0d D.toSlowData (α τ) x 2 = u02 := by simpa [u0d] using u0Jet_eq D α 2 τ hxI
  have eu3 : u0d D.toSlowData (α τ) x 3 = u03 := by simpa [u0d] using u0Jet_eq D α 3 τ hxI
  have eu4 : u0d D.toSlowData (α τ) x 4 = u04 := by simpa [u0d] using u0Jet_eq D α 4 τ hxI
  have eu5 : u0d D.toSlowData (α τ) x 5 = u05 := by simpa [u0d] using u0Jet_eq D α 5 τ hxI
  have ew0 : w x = w0 := by dsimp only [w0, dxk]; rw [iteratedDeriv_zero]; rfl
  have ew1 : deriv w x = w1 := by rw [← iteratedDeriv_one]; rfl
  have ew2 : iteratedDeriv 2 w x = w2 := rfl
  have ew3 : iteratedDeriv 3 w x = w3 := rfl
  have ew4 : iteratedDeriv 4 w x = w4 := rfl
  have hN' : deriv (NlowAt S D.toSlowData (α τ) w) x =
      ((∑ i, EI2.pd d010C vecU i * rU i + EI2.pd d010C vecU 5 * w2) * w3 + EI2.U9 d010C vecU * w4
      + ((∑ i, EI2.pd d100C vecU i * rU i + EI2.pd d100C vecU 5 * w2) * w2 + EI2.U9 d100C vecU * w3)
      + ((∑ i, EI2.pd d200C vecU i * rU i + EI2.pd d200C vecU 5 * w2) * w2 ^ 2 + EI2.U9 d200C vecU * (2 * w2 * w3))
      + ((∑ i, EI2.pd d110C vecU i * rU i + EI2.pd d110C vecU 5 * w2) * (w2 * w3)
          + EI2.U9 d110C vecU * (w3 * w3 + w2 * w4))
      + ((∑ i, EI2.pd d300C vecU i * rU i + EI2.pd d300C vecU 5 * w2) * w2 ^ 3 + EI2.U9 d300C vecU * (3 * w2 ^ 2 * w3))
      + ((EI2.pd FlowC vecU 5 + GraphOp.l1 (S.k x) (S.m x) (S.q x)) * w2
          + (∑ i, EI2.pd FlowC vecU i * rU i - ∑ i, EI2.pd FlowC vec0 i * r0 i
              - c0p (S.k x) (S.m x) (S.p x) (S.q x) * w0
              + (l1p (S.k x) (S.m x) (S.p x) - GraphOp.c0 (S.k x) (S.m x) (S.p x)) * w1))) := by
    rw [hdN.deriv]
    unfold EI2.NlowD EI2.E0c atB atBa atBb
    rw [ew0, ew1, ew2, ew3, ew4, eu0, eu1, eu2, eu3, eu4, eu5]
    have hA1 : A1C (S.k x) (S.m x) (S.p x) (S.q x) U0 U1 u02 u03 u04 =
        EI2.pd FlowC vecU 5 + GraphOp.l1 (S.k x) (S.m x) (S.q x) := by
      rw [← EI2.dU1_eq_pd FlowC hFlU]; rfl
    rw [hA1]
    rw [EI2.Dtot_eq_pd d010C hd010, EI2.dU1_eq_pd d010C hd010,
      EI2.Dtot_eq_pd d100C hd100, EI2.dU1_eq_pd d100C hd100,
      EI2.Dtot_eq_pd d200C hd200, EI2.dU1_eq_pd d200C hd200,
      EI2.Dtot_eq_pd d110C hd110, EI2.dU1_eq_pd d110C hd110,
      EI2.Dtot_eq_pd d300C hd300, EI2.dU1_eq_pd d300C hd300,
      EI2.Dtot_eq_pd FlowC hFlU, EI2.Dtot_eq_pd FlowC hFl0]
    rfl
  rw [hd2v, orRest_eq_off hU hT hB hτ hx, zeta_eq_zOR hx, hN']
  rfl

end Congruence

end Helpers

/-- **Theorem U-1 (c), guarded `K^OR` part, proved.** -/
theorem U1cK_guarded_holds : U1cK_guarded_statement := by
  intro S D B γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC hlt hU hT hB
  have hC1 : ContinuousOn (fun τ => ∫ x in xOR0..xOR1,
      wW x * vOf (wSl D.toSlowData α uC τ) x *
        orRest S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ))
          (-(Ab (K5.framePt4 t lam xi α τ))) (wSl D.toSlowData α uC τ) x) (Icc τ₁ τ') := by
    have hp := contOn_param hlt.le xOR0_le_xOR1 (contOn_orMainSmooth hU hT hB)
    refine hp.congr fun τ hτ => ?_
    exact EIJoin.integral_congr_off xOR0_le_xOR1 (BU1 S) fun x hx _ => orMain_eq_off hU hT hB hτ hx
  have hC2 : ContinuousOn (fun τ => ∫ x in xOR0..xOR1,
      deriv (fun y => wW y * zeta y * vOf (wSl D.toSlowData α uC τ) y) x *
        NlowAt S D.toSlowData (α τ) (wSl D.toSlowData α uC τ) x) (Icc τ₁ τ') := by
    have hp := contOn_param hlt.le xOR0_le_xOR1 (contOn_orNlowSmooth hU hT hB)
    refine hp.congr fun τ hτ => ?_
    exact EIJoin.integral_congr_off xOR0_le_xOR1 (BU1 S) fun x hx _ => orNlow_eq_off hU hτ hx
  have hK0 : ContinuousOn (fun τ => EIS.K0OR S D.toSlowData (α τ)
      (Aa (K5.framePt4 t lam xi α τ)) (-(Ab (K5.framePt4 t lam xi α τ)))
      (wSl D.toSlowData α uC τ)) (Icc τ₁ τ') := by
    unfold EIS.K0OR
    exact hC1.sub hC2
  have hK2 : ContinuousOn (fun τ => EIS.K2OR S D.toSlowData (α τ)
      (Aa (K5.framePt4 t lam xi α τ)) (-(Ab (K5.framePt4 t lam xi α τ)))
      (wSl D.toSlowData α uC τ)) (Icc τ₁ τ') := by
    have hp := contOn_param hlt.le xOR0_le_xOR1 (contOn_orK2Smooth hU hT hB)
    refine hp.congr fun τ hτ => ?_
    exact EIJoin.integral_congr_off xOR0_le_xOR1 (BU1 S) fun x hx hxB => orK2_eq_off hU hT hB hτ hx hxB
  exact ⟨hK0, hK2⟩

/-- info: 'CWFlow.Hairclip.U1P.U1cK_guarded_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1cK_guarded_holds

end CWFlow.Hairclip.U1P
