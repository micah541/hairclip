import CWFlow.Hairclip.P2T.Tube
import CWFlow.Hairclip.P2.Angle
import CWFlow.Hairclip.Cert4Split.Statements

/-!
# P2T 4: the arc of the real flow (T0 of `P2NEW/PROOF_v2.md`)

`γ` is the flow of `Cert4P2` (`IsCDF (Ioo 0 T) γ`, symmetric about the parameter `0`). At every time and for every scale `λ > 0` the curve,
read through `x ↦ aInv γ π (t, -λx)` (arclength from the tip `π`, in units `λ`, running with DEcreasing parameter), is an `Arc` with angle
`φ₀ = -π/2 - ang(t, λx)`, once the unit tangent at the tip is `+i`; this orientation comes from `P1End` at one time (`tip_tan`).
Also: the second axis point is `x = l`, `l λ = -aLen(t, 0)` (`far_tip`).
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Curve CWFlow.Hairclip Step3

/-- An arc seen in the frame `(λ₁, ξ)`. -/
theorem Arc.frame {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) {l : ℝ} (hl : 0 < l) (ξ : ℂ) :
    Arc (fun θ => (c θ - ξ) / (l : ℂ)) (v / l) P φ where
  v_pos := div_pos A.v_pos hl
  cd := (A.cd.sub_const ξ).div_const _
  Ps := A.Ps
  Pne := A.Pne
  tan x := (((A.tan x).sub_const ξ).div_const (l : ℂ)).congr_deriv (by push_cast; ring)
  jet := A.jet

/-- The parameter at distance `x` (unit `λ`) from the tip on the arm of decreasing parameter. -/
def armP (γ : ℝ × ℝ → ℂ) (t l x : ℝ) : ℝ := P2.aInv γ π (t, -(l * x))

/-- The angle jets on that arm. -/
def armJ (γ : ℝ × ℝ → ℂ) (t l : ℝ) (j : ℕ) (x : ℝ) : ℝ := -P2.scJ γ π t l j x - if j = 0 then π / 2 else 0

section

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ)
include h

theorem aInv_deriv {t : ℝ} (ht : t ∈ I) (s : ℝ) : HasDerivAt (fun x => P2.aInv γ π (t, x)) (cSpd γ (t, P2.aInv γ π (t, s)))⁻¹ s := by
  have hc : ContinuousAt (fun x => P2.aInv γ π (t, x)) s := (P2.slice_cont (P2.inv_smooth h π) ht).continuousAt
  exact HasDerivAt.of_local_left_inverse hc (P2.len_deriv h π ht _) (P2.spd_pos h ht _).ne' (Eventually.of_forall fun x => P2.len_inv h π ht x)

theorem armP_deriv {t : ℝ} (ht : t ∈ I) (l x : ℝ) : HasDerivAt (armP γ t l) (-(l * (cSpd γ (t, armP γ t l x))⁻¹)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(l * y)) (-l) x := ((hasDerivAt_id x).const_mul l).neg.congr_deriv (by ring)
  exact (HasDerivAt.comp x (aInv_deriv h ht (-(l * x))) h1).congr_deriv (by show _ = -(l * (cSpd γ (t, P2.aInv γ π (t, -(l * x))))⁻¹); ring)

theorem armP_neg {t l : ℝ} (ht : t ∈ I) (hl : 0 < l) (x : ℝ) : deriv (armP γ t l) x < 0 := by
  rw [(armP_deriv h ht l x).deriv]
  exact neg_lt_zero.2 (mul_pos hl (inv_pos.2 (P2.spd_pos h ht _)))

theorem armP_zero {t : ℝ} (ht : t ∈ I) (l : ℝ) : armP γ t l 0 = π := by
  unfold armP; rw [mul_zero, neg_zero]; exact P2.inv_zero h π ht

/-- **The far axis point.** -/
theorem far_tip {t l : ℝ} (ht : t ∈ I) (hl : l ≠ 0) : armP γ t l (-P2.aLen γ π (t, 0) / l) = 0 := by
  unfold armP
  rw [mul_div_cancel₀ _ hl, neg_neg]; exact P2.inv_len h π ht 0

variable (hs : U1.SymAbout I γ π)
include hs

/-- **T0.** The flow at time `t`, read on the arm, is an `Arc`. -/
theorem flowArc {t l : ℝ} (ht : t ∈ I) (hl : 0 < l) (hT : cTan γ (t, π) = Complex.I) :
    Arc (fun θ => γ (t, θ)) l (armP γ t l) (armJ γ t l) where
  v_pos := hl
  cd := fun θ => (hasDerivAt_pθ (h.smooth.differentiableAt' (isOpen_U h.isOpen) (q := (t, θ)) ⟨ht, trivial⟩)).differentiableAt
  Ps := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ => (t, -(l * x)) := by fun_prop
    exact contDiffOn_univ.1 ((P2.inv_smooth h π).comp h1.contDiffOn fun x _ => ⟨ht, trivial⟩)
  Pne x := (armP_neg h ht hl x).ne
  tan x := by
    set θ := armP γ t l x with hθ
    have hv := (P2.spd_pos h ht θ).ne'
    have h1 := hasDerivAt_pθ (h.smooth.differentiableAt' (isOpen_U h.isOpen) (q := (t, θ)) ⟨ht, trivial⟩)
    have h2 : HasDerivAt (fun x => γ (t, armP γ t l x)) (-(l * (cSpd γ (t, θ))⁻¹) • pθ γ (t, θ)) x :=
      HasDerivAt.scomp (g₁ := fun y => γ (t, y)) (h := armP γ t l) x h1 (armP_deriv h ht l x)
    refine h2.congr_deriv ?_
    have h3 := P2.ang_tangent h π ht θ
    have h4 : pθ γ (t, θ) = ((cSpd γ (t, θ) : ℝ) : ℂ) * cTan γ (t, θ) := by
      unfold cTan; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hv)]
    have h5 : P2.aTurn γ π (t, θ) = -P2.scJ γ π t l 0 x := by
      have := P2.ang_odd h hs ht (l * x)
      simp only [P2.scJ, pow_zero, one_mul]
      rw [show P2.angJ γ π t 0 (l * x) = P2.ang γ π (t, l * x) from rfl, ← this]; rfl
    rw [h4, h3, h5, hT, Complex.real_smul]
    simp only [armJ, if_true]
    push_cast
    rw [sub_mul, Complex.exp_sub, show (π : ℂ) / 2 * Complex.I = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I ((π / 2 : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hvc : ((cSpd γ (t, θ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, Complex.div_I]
    field_simp
  jet j x := by
    have h0 : HasDerivAt (fun y : ℝ => l * y) l x := ((hasDerivAt_id x).const_mul l).congr_deriv (by ring)
    have h1 : HasDerivAt (P2.scJ γ π t l j) (P2.scJ γ π t l (j + 1) x) x :=
      ((HasDerivAt.comp x (P2.angJ_deriv h π ht j (l * x)) h0).const_mul (l ^ j)).congr_deriv (by unfold P2.scJ; ring)
    refine (h1.neg.sub_const _).congr_deriv ?_
    simp [armJ]

theorem armP_sym {t : ℝ} (ht : t ∈ I) (l x : ℝ) : armP γ t l (-x) = 2 * π - armP γ t l x := by
  have hc : Function.Injective fun s => P2.aInv γ π (t, s) := fun a b hab => by
    have := congrArg (fun u => P2.aLen γ π (t, u)) hab
    simpa only [P2.len_inv h π ht] using this
  -- the arclength is odd about the tip
  have hodd : ∀ y, P2.aLen γ π (t, π + -y) = -P2.aLen γ π (t, π + y) := by
    intro y
    have h1 : ∀ y, HasDerivAt (fun y => P2.aLen γ π (t, π + -y) + P2.aLen γ π (t, π + y)) 0 y := fun y => by
      have e1 : HasDerivAt (fun y : ℝ => π + -y) (-1) y := by simpa using (hasDerivAt_neg y).const_add π
      have e2 : HasDerivAt (fun y : ℝ => π + y) 1 y := by simpa using (hasDerivAt_id y).const_add π
      have d1 := HasDerivAt.comp (h₂ := fun u => P2.aLen γ π (t, u)) y (P2.len_deriv h π ht (π + -y)) e1
      have d2 := HasDerivAt.comp (h₂ := fun u => P2.aLen γ π (t, u)) y (P2.len_deriv h π ht (π + y)) e2
      refine (d1.add d2).congr_deriv ?_
      rw [P2.spd_sym h hs ht]; ring
    have h2 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) y 0
    simp only [neg_zero, add_zero] at h2
    rw [show P2.aLen γ π (t, π) = 0 from P2.primP_self π _ t] at h2
    linarith
  unfold armP
  have h3 : P2.aLen γ π (t, 2 * π - P2.aInv γ π (t, -(l * x))) = l * x := by
    have := hodd (P2.aInv γ π (t, -(l * x)) - π)
    rw [add_sub_cancel, P2.len_inv h π ht] at this
    rw [show 2 * π - P2.aInv γ π (t, -(l * x)) = π + -(P2.aInv γ π (t, -(l * x)) - π) by ring, this, neg_neg]
  rw [mul_neg, neg_neg, ← h3, P2.inv_len h π ht, h3]

/-- The arm in a frame with centre on the axis is a symmetric arc. -/
theorem flowSym {t : ℝ} (ht : t ∈ I) (l : ℝ) (P₁ : FramePt) (hP : P₁.t = t) : SymArc (P₁.curve γ) (armP γ t l) (armJ γ t l 0) where
  c_sym x := by
    have h1 := hs t ht (π - armP γ t l x)
    rw [sub_sub_cancel, show π + (π - armP γ t l x) = 2 * π - armP γ t l x by ring] at h1
    unfold FramePt.curve
    rw [armP_sym h hs ht, hP, h1]
    simp
  φ_odd x := by
    have := P2.ang_odd h hs ht (l * x)
    simp only [armJ, if_true, P2.scJ, pow_zero, one_mul, mul_neg]
    rw [show P2.angJ γ π t 0 (-(l * x)) = P2.ang γ π (t, -(l * x)) from rfl, this]
    show _ = -π - (-P2.ang γ π (t, l * x) - π / 2)
    ring

/-- The tip tangent is vertical. -/
theorem tan_vert {t : ℝ} (ht : t ∈ I) : (cTan γ (t, π)).re = 0 := by
  have hd := hasDerivAt_pθ (h.smooth.differentiableAt' (isOpen_U h.isOpen) (q := (t, π)) ⟨ht, trivial⟩)
  have e1 : HasDerivAt (fun y : ℝ => π - y) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub π
  have e2 : HasDerivAt (fun y : ℝ => π + y) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add π
  have d1 : HasDerivAt (fun y => γ (t, π - y)) ((-1 : ℝ) • pθ γ (t, π)) 0 :=
    HasDerivAt.scomp (g₁ := fun u => γ (t, u)) (h := fun y : ℝ => π - y) 0 (by rw [sub_zero]; exact hd) e1
  have d2 : HasDerivAt (fun y => γ (t, π + y)) ((1 : ℝ) • pθ γ (t, π)) 0 :=
    HasDerivAt.scomp (g₁ := fun u => γ (t, u)) (h := fun y : ℝ => π + y) 0 (by rw [add_zero]; exact hd) e2
  have d3 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := γ (t, π + 0))).comp_hasDerivAt (0 : ℝ) d2
  have h1 := (d1.congr_of_eventuallyEq (Eventually.of_forall fun y => (hs t ht y).symm)).unique d3
  have h2 : -(pθ γ (t, π)) = conj (pθ γ (t, π)) := by simpa using h1
  have h3 := congrArg Complex.re h2
  rw [Complex.neg_re, Complex.conj_re] at h3
  have h4 : (pθ γ (t, π)).re = 0 := by linarith
  unfold cTan; rw [Complex.div_ofReal_re, h4, zero_div]

/-- The orientation at the tip is constant in time. -/
theorem tan_const (hI : IsPreconnected I) {ts t : ℝ} (hts : ts ∈ I) (ht : t ∈ I) (h0 : cTan γ (ts, π) = Complex.I) : cTan γ (t, π) = Complex.I := by
  have hc : ContinuousOn (fun r => (cTan γ (r, π)).im) I :=
    Complex.continuous_im.comp_continuousOn ((contDiffOn_cTan h.isOpen h.smooth h.reg').continuousOn.comp (by fun_prop) fun r hr => ⟨hr, trivial⟩)
  have hn : ∀ r ∈ I, (cTan γ (r, π)).im ^ 2 = 1 := fun r hr => by
    have h1 : ‖cTan γ (r, π)‖ = 1 := by
      have hv := P2.spd_pos h hr π
      unfold cTan
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
      exact div_self hv.ne'
    have h2 := Complex.sq_norm (cTan γ (r, π))
    rw [h1, Complex.normSq_apply, tan_vert h hs hr] at h2
    nlinarith
  have hpos : 0 < (cTan γ (t, π)).im := by
    by_contra hneg
    have h3 : (0 : ℝ) ∈ (fun r => (cTan γ (r, π)).im) '' I :=
      hI.intermediate_value ht hts hc ⟨not_lt.1 hneg, by simp [h0]⟩
    obtain ⟨r, hr, hr0⟩ := h3
    have := hn r hr
    simp only at hr0
    rw [hr0] at this; norm_num at this
  have him : (cTan γ (t, π)).im = 1 := by have := hn t ht; nlinarith
  exact Complex.ext (by rw [tan_vert h hs ht]; rfl) (by rw [him]; rfl)

end

/-- `P1End` fixes the tangent at the tip parameter `π`. -/
theorem p1End_tan {γ : ℝ × ℝ → ℂ} {ts : ℝ} (H : Cert4Split.P1End (fun θ => γ (ts, θ))) : cTan γ (ts, π) = Complex.I := by
  obtain ⟨L, th, a, hg, -⟩ := H
  have ha := hg.a_pi.2
  have ht : th π = 0 := by
    have h1 := hg.th_periodic (-π)
    rw [show -π + 2 * π = π by ring, hg.th_odd] at h1
    linarith
  have h1 := hg.tangent π
  rw [ha, ht, add_zero, show -(π / 2) + π = π / 2 by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at h1
  have hp : 0 < L / (2 * π) * deriv a π := mul_pos (div_pos hg.L_pos (by positivity)) (hg.a_pos π)
  have h2 : pθ γ (ts, π) = ((L / (2 * π) * deriv a π : ℝ) : ℂ) * Complex.I := h1.deriv
  have h3 : cSpd γ (ts, π) = L / (2 * π) * deriv a π := by
    unfold cSpd; rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold cTan
  rw [h3, h2]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hp.ne')

/-- **T0 for the flow of `Cert4P2`.** -/
theorem flowArc_of_P1End {T : ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF (Ioo 0 T) γ) (h0 : U1.SymAbout (Ioo 0 T) γ 0) {ts : ℝ} (hts : ts ∈ Ioo 0 T)
    (hE : Cert4Split.P1End (fun θ => γ (ts, θ))) {t l : ℝ} (ht : t ∈ Ioo 0 T) (hl : 0 < l) :
    Arc (fun θ => γ (t, θ)) l (armP γ t l) (armJ γ t l) :=
  have hs := P2.symAbout_pi h h0
  flowArc h hs ht hl (tan_const h hs isPreconnected_Ioo hts ht (p1End_tan hE))

/-- info: 'CWFlow.Hairclip.P2T.flowArc_of_P1End' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowArc_of_P1End
/-- info: 'CWFlow.Hairclip.P2T.flowSym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowSym
/-- info: 'CWFlow.Hairclip.P2T.far_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_tip

end CWFlow.Hairclip.P2T
