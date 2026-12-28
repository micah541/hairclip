import CWFlow.Hairclip.P2.Angle

/-!
# P2A 1: the P1 end set in terms of the angle of the flow

`γ` is the flow of `Cert4P2`, `P1Gauge (γ(ts, ·)) L th a`. In arclength `s` from the tip `π`: `ang(ts, s) = 2πs/L + th(π + 2πs/L)`, the length is `L`,
the total turning `2π` (`gauge_ang`, `gauge_len`, `gauge_tot`); all `x`-derivatives in the scale `l`: `gauge_scJ`.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Curve CWFlow.Hairclip Step3 Cert4Split

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {ts L : ℝ} {th a : ℝ → ℝ}

theorem P1Gauge.th_pi {c : ℝ → ℂ} (H : P1Gauge c L th a) : th π = 0 := by
  have h1 := H.th_periodic (-π)
  rw [show -π + 2 * π = π by ring, H.th_odd] at h1
  linarith

theorem eq_of_deriv {f g f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (f' x) x) {p : ℝ} (e : f p = g p) (x : ℝ) : f x = g x := by
  have hd : ∀ x, HasDerivAt (fun x => f x - g x) 0 x := fun x => ((hf x).sub (hg x)).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x p
  linarith

section
variable (H : P1Gauge (fun θ => γ (ts, θ)) L th a)
include H

/-- Speed and unit tangent. -/
theorem gauge_spd (θ : ℝ) : cSpd γ (ts, θ) = L / (2 * π) * deriv a θ ∧
    cTan γ (ts, θ) = Complex.exp (((-(π / 2) + (a θ + th (a θ)) : ℝ) : ℂ) * Complex.I) := by
  have hp : 0 < L / (2 * π) * deriv a θ := mul_pos (div_pos H.L_pos (by positivity)) (H.a_pos θ)
  have h2 : pθ γ (ts, θ) = _ := (H.tangent θ).deriv
  have h3 : cSpd γ (ts, θ) = L / (2 * π) * deriv a θ := by
    unfold cSpd; rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨h3, ?_⟩
  unfold cTan
  rw [h3, h2]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hp.ne')

theorem a_hasDeriv (θ : ℝ) : HasDerivAt a (deriv a θ) θ := ((H.a_smooth.differentiable (by simp)) θ).hasDerivAt
theorem th_hasDeriv (x : ℝ) : HasDerivAt th (deriv th x) x := ((H.th_smooth.differentiable (by simp)) x).hasDerivAt

include h
theorem gauge_len (ht : ts ∈ I) (θ : ℝ) : P2.aLen γ π (ts, θ) = L / (2 * π) * (a θ - π) := by
  refine eq_of_deriv (g := fun θ => L / (2 * π) * (a θ - π)) (p := π) (P2.len_deriv h π ht) (fun x => ?_) ?_ θ
  · rw [(gauge_spd H x).1]; exact ((a_hasDeriv H x).sub_const π).const_mul _
  · show P2.aLen γ π (ts, π) = _
    rw [show P2.aLen γ π (ts, π) = 0 from P2.primP_self π _ ts]
    show (0 : ℝ) = L / (2 * π) * (a π - π)
    rw [H.a_pi.2]; ring

theorem gauge_turn (ht : ts ∈ I) (θ : ℝ) : P2.aTurn γ π (ts, θ) = a θ + th (a θ) - π := by
  have d1 : ∀ x, HasDerivAt (fun x => a x + th (a x) - π) (deriv a x + deriv th (a x) * deriv a x) x := fun x =>
    ((a_hasDeriv H x).add (HasDerivAt.comp x (th_hasDeriv H (a x)) (a_hasDeriv H x))).sub_const π
  refine eq_of_deriv (f := fun θ => P2.aTurn γ π (ts, θ)) (g := fun θ => a θ + th (a θ) - π) (p := π) (fun x => P2.primP_deriv ((P2.kap_cd h).mul (P2.spd_cd h)) π ht x) (fun x => ?_) ?_ θ
  · refine (d1 x).congr_deriv ?_
    have e1 := hasDerivAt_pθ ((contDiffOn_cTan h.isOpen h.smooth h.reg').differentiableAt' (isOpen_U h.isOpen) (q := (ts, x)) ⟨ht, trivial⟩)
    rw [pθ_cTan h.isOpen h.smooth h.reg' ht] at e1
    have e2 : HasDerivAt (fun x => cTan γ (ts, x))
        (Complex.exp (((-(π / 2) + (a x + th (a x)) : ℝ) : ℂ) * Complex.I) * (((deriv a x + deriv th (a x) * deriv a x : ℝ) : ℂ) * Complex.I)) x := by
      rw [show (fun x => cTan γ (ts, x)) = fun x => Complex.exp (((-(π / 2) + (a x + th (a x)) : ℝ) : ℂ) * Complex.I) from funext fun y => (gauge_spd H y).2]
      have e3 : HasDerivAt (fun x => -(π / 2) + (a x + th (a x))) (deriv a x + deriv th (a x) * deriv a x) x :=
        ((a_hasDeriv H x).add (HasDerivAt.comp x (th_hasDeriv H (a x)) (a_hasDeriv H x))).const_add _
      exact ((e3.ofReal_comp).mul_const Complex.I).cexp
    have e4 := e1.unique e2
    rw [cNor, (gauge_spd H x).2] at e4
    have e5 := Complex.exp_ne_zero (((-(π / 2) + (a x + th (a x)) : ℝ) : ℂ) * Complex.I)
    have e6 : ((cKap γ (ts, x) * cSpd γ (ts, x) : ℝ) : ℂ) = ((deriv a x + deriv th (a x) * deriv a x : ℝ) : ℂ) := by
      apply mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero e5)
      rw [e4]; ring
    exact (Complex.ofReal_injective e6).symm
  · show P2.aTurn γ π (ts, π) = a π + th (a π) - π
    rw [show P2.aTurn γ π (ts, π) = 0 from P2.primP_self π _ ts, H.a_pi.2, P1Gauge.th_pi H]; ring

/-- Half the length, from the far axis point; and the full length and turning. -/
theorem gauge_far (ht : ts ∈ I) : -P2.aLen γ π (ts, 0) = L / 2 := by
  rw [gauge_len h H ht, H.a_pi.1]; field_simp; ring
theorem gauge_full (ht : ts ∈ I) : P2.aLen γ π (ts, π + 2 * π) = L := by
  rw [gauge_len h H ht, H.a_period, H.a_pi.2]; field_simp; ring
theorem gauge_tot (ht : ts ∈ I) : P2.aTurn γ π (ts, π + 2 * π) = 2 * π := by
  rw [gauge_turn h H ht, H.a_period, H.a_pi.2, H.th_periodic, P1Gauge.th_pi H]; ring

theorem gauge_ang (ht : ts ∈ I) (s : ℝ) : P2.ang γ π (ts, s) = 2 * π / L * s + th (π + 2 * π / L * s) := by
  have hL := H.L_pos.ne'
  have e := gauge_len h H ht (P2.aInv γ π (ts, s))
  rw [P2.len_inv h π ht] at e
  have e1 : a (P2.aInv γ π (ts, s)) = π + 2 * π / L * s := by
    have hp := Real.pi_pos.ne'
    have : a (P2.aInv γ π (ts, s)) - π = 2 * π / L * s := by
      calc a (P2.aInv γ π (ts, s)) - π = 2 * π / L * (L / (2 * π) * (a (P2.aInv γ π (ts, s)) - π)) := by field_simp
        _ = 2 * π / L * s := by rw [← e]
    linarith
  show P2.aTurn γ π (ts, P2.aInv γ π (ts, s)) = _
  rw [gauge_turn h H ht, e1]; ring

/-- The angle jets at the start, in the scale `l`. -/
theorem gauge_scJ (ht : ts ∈ I) (l : ℝ) (j : ℕ) :
    P2.scJ γ π ts l j = iteratedDeriv j fun x => 2 * π * l / L * x + th (π + 2 * π * l / L * x) := by
  induction j with
  | zero =>
    funext x
    rw [iteratedDeriv_zero]
    show l ^ 0 * P2.ang γ π (ts, l * x) = _
    rw [gauge_ang h H ht, pow_zero, one_mul, show 2 * π / L * (l * x) = 2 * π * l / L * x by ring]
  | succ j ih =>
    rw [iteratedDeriv_succ, ← ih]
    funext x
    have h0 : HasDerivAt (fun y : ℝ => l * y) l x := ((hasDerivAt_id x).const_mul l).congr_deriv (by ring)
    have h1 : HasDerivAt (P2.scJ γ π ts l j) (P2.scJ γ π ts l (j + 1) x) x :=
      ((HasDerivAt.comp x (P2.angJ_deriv h π ht j (l * x)) h0).const_mul (l ^ j)).congr_deriv (by unfold P2.scJ; ring)
    exact h1.deriv.symm

end

/-- info: 'CWFlow.Hairclip.P2A.gauge_scJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gauge_scJ

end CWFlow.Hairclip.P2A
