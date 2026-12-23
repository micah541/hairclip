import CWFlow.Hairclip.S1Ex.Sys
import CWFlow.Hairclip.Shrinker
import CWFlow.Hairclip.Lift.PathSmooth
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# S1Ex: a `Shrinker` from a solution of (Sys) with `m = q = 0` at the tip

`TipSol u st`: `u = (k, m, p, q)` solves (Sys) on `[0, ∞)` in the arclength from the tip, `m(0) = q(0) = 0`, `k` decays
exponentially and `q − (x + st) → 0` exponentially. `exists_shrinker`: then there is a `Shrinker` with `σ_tip = st` whose
`k, m, p, q` are the components of `u` on `[0, ∞)`.

Construction: reflect `(k, m, p, q)(−x) = (k, −m, p, −q)(x)` (again a solution, and it glues at `0`); the solution on `ℝ`
is `C^∞` by the ODE bootstrap; `θ = −π/2 + ∫₀ˣ k`, `T = e^{iθ}`, `Γ = T (q + i p)`; then `Γ′ = T`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.S1Ex

open CWFlow.Curve

/-- A solution of (Sys) on `[0, ∞)`, in the arclength from the tip. -/
structure TipSol (u : ℝ → E4) (st : ℝ) : Prop where
  ode : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u x)) (Ici 0) x
  m0 : u 0 1 = 0
  q0 : u 0 3 = 0
  decay_k : ∃ C, ∀ x ∈ Ici (0 : ℝ), |u x 0| ≤ C * Real.exp (-x)
  decay_q : ∃ C, ∀ x ∈ Ici (0 : ℝ), |u x 3 - (x + st)| ≤ C * Real.exp (-x)

/-- `(k, m, p, q) ↦ (k, −m, p, −q)`. -/
def Refl (v : E4) : E4 := ![v 0, -v 1, v 2, -v 3]

@[simp] theorem Refl_0 (v : E4) : Refl v 0 = v 0 := rfl
@[simp] theorem Refl_1 (v : E4) : Refl v 1 = -v 1 := rfl
@[simp] theorem Refl_2 (v : E4) : Refl v 2 = v 2 := rfl
@[simp] theorem Refl_3 (v : E4) : Refl v 3 = -v 3 := rfl

theorem ext4 {v w : E4} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) : v = w := by
  funext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Refl_Refl (v : E4) : Refl (Refl v) = v := by apply ext4 <;> simp

theorem contDiff_F : ContDiff ℝ ∞ F := by
  have c : ∀ j : Fin 4, ContDiff ℝ ∞ fun u : E4 => u j := fun j => contDiff_apply ℝ ℝ j
  rw [contDiff_pi]
  intro j; fin_cases j
  · exact c 1
  · exact (c 2).div_const 4
  · exact ((c 0).mul (c 3)).neg
  · exact contDiff_const.add ((c 0).mul (c 2))

/-- The reflected solution on the left half line. -/
theorem refl_deriv {u : ℝ → E4} (h : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u x)) (Ici 0) x) {x : ℝ}
    (hx : x ∈ Iic (0 : ℝ)) :
    HasDerivWithinAt (fun x => Refl (u (-x))) (F (Refl (u (-x)))) (Iic 0) x := by
  have hm : MapsTo (fun x : ℝ => -x) (Iic 0) (Ici 0) := fun t ht => by
    have ht' : t ≤ 0 := ht
    show (0 : ℝ) ≤ -t
    linarith
  have h' : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Iic 0) x := (hasDerivAt_neg x).hasDerivWithinAt
  have d := HasDerivWithinAt.scomp x (h (-x) (hm hx)) h' hm
  have dj := hasDerivWithinAt_pi.1 d
  have e : ∀ j, ((-1 : ℝ) • F (u (-x))) j = -(F (u (-x)) j) := fun j => by simp
  rw [hasDerivWithinAt_pi]
  intro j; fin_cases j
  · have := dj 0; rw [e] at this
    exact this
  · have := (dj 1).neg; rw [e, neg_neg] at this
    exact this
  · have := dj 2; rw [e] at this
    refine this.congr_deriv ?_
    show -(-(u (-x) 0 * u (-x) 3)) = -(u (-x) 0 * -(u (-x) 3))
    ring
  · have := (dj 3).neg; rw [e, neg_neg] at this
    exact this

variable {u : ℝ → E4} {st : ℝ}

/-- The solution on `ℝ`. -/
def Vx (u : ℝ → E4) (x : ℝ) : E4 := if 0 ≤ x then u x else Refl (u (-x))

theorem Vx_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Vx u x = u x := if_pos hx

theorem Vx_of_nonpos (h : TipSol u st) {x : ℝ} (hx : x ≤ 0) : Vx u x = Refl (u (-x)) := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · subst h0
    rw [Vx_of_nonneg le_rfl, neg_zero]
    apply ext4 <;> simp [h.m0, h.q0]
  · exact if_neg (not_le.2 h0)

theorem Vx_neg (h : TipSol u st) (x : ℝ) : Vx u (-x) = Refl (Vx u x) := by
  rcases le_total 0 x with hx | hx
  · rw [Vx_of_nonpos h (neg_nonpos.2 hx), neg_neg, Vx_of_nonneg hx]
  · rw [Vx_of_nonneg (neg_nonneg.2 hx), Vx_of_nonpos h hx, Refl_Refl]

theorem hasDerivAt_Vx (h : TipSol u st) (x : ℝ) : HasDerivAt (Vx u) (F (Vx u x)) x := by
  have d1 : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (Vx u) (F (Vx u x)) (Ici 0) x := fun x hx => by
    rw [Vx_of_nonneg hx]
    exact (h.ode x hx).congr (fun t ht => Vx_of_nonneg ht) (Vx_of_nonneg hx)
  have d2 : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt (Vx u) (F (Vx u x)) (Iic 0) x := fun x hx => by
    rw [Vx_of_nonpos h hx]
    exact (refl_deriv h.ode hx).congr (fun t ht => Vx_of_nonpos h ht) (Vx_of_nonpos h hx)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact (d2 x hx.le).hasDerivAt (Iic_mem_nhds hx)
  · subst hx
    have := (d2 0 self_mem_Iic).union (d1 0 self_mem_Ici)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (d1 x hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem contDiff_Vx (h : TipSol u st) : ContDiff ℝ ∞ (Vx u) :=
  contDiffOn_univ.1 (Lift.contDiffOn_of_ode (contDiffOn_univ.2 contDiff_F) isOpen_univ
    (fun x _ => hasDerivAt_Vx h x) fun _ _ => mem_univ _)

theorem Vx_comp (h : TipSol u st) (j : Fin 4) (x : ℝ) : HasDerivAt (fun x => Vx u x j) (F (Vx u x) j) x :=
  hasDerivAt_pi.1 (hasDerivAt_Vx h x) j

theorem contDiff_Vx_comp (h : TipSol u st) (j : Fin 4) : ContDiff ℝ ∞ fun x => Vx u x j :=
  contDiff_pi.1 (contDiff_Vx h) j

/-- The tangent angle. -/
def th (u : ℝ → E4) (x : ℝ) : ℝ := -(Real.pi / 2) + ∫ t in (0 : ℝ)..x, Vx u t 0

theorem hasDerivAt_th (h : TipSol u st) (x : ℝ) : HasDerivAt (th u) (Vx u x 0) x := by
  have hc := (contDiff_Vx_comp h 0).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem contDiff_th (h : TipSol u st) : ContDiff ℝ ∞ (th u) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_th h x).differentiableAt, ?_⟩
  rw [show deriv (th u) = fun x => Vx u x 0 from funext fun x => (hasDerivAt_th h x).deriv]
  exact contDiff_Vx_comp h 0

theorem th_neg (h : TipSol u st) (x : ℝ) : th u (-x) = -Real.pi - th u x := by
  have e : ∫ t in (0 : ℝ)..(-x), Vx u t 0 = -∫ t in (0 : ℝ)..x, Vx u t 0 := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t => Vx u t 0
    simp only [Vx_neg h, Refl_0, neg_zero] at h1
    rw [h1, intervalIntegral.integral_symm]
  rw [th, th, e]; ring

/-- The unit tangent. -/
def Tg (u : ℝ → E4) (x : ℝ) : ℂ := Complex.exp ((th u x : ℂ) * Complex.I)

/-- The curve. -/
def Gam (u : ℝ → E4) (x : ℝ) : ℂ := Tg u x * ((Vx u x 3 : ℂ) + (Vx u x 2 : ℂ) * Complex.I)

theorem norm_Tg (x : ℝ) : ‖Tg u x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem conj_Tg_mul (x : ℝ) : conj (Tg u x) * Tg u x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_Tg]; simp

theorem hasDerivAt_Tg (h : TipSol u st) (x : ℝ) :
    HasDerivAt (Tg u) (Tg u x * ((Vx u x 0 : ℂ) * Complex.I)) x :=
  ((hasDerivAt_th h x).ofReal_comp.mul_const Complex.I).cexp

theorem hasDerivAt_Gam (h : TipSol u st) (x : ℝ) : HasDerivAt (Gam u) (Tg u x) x := by
  have hq := (Vx_comp h 3 x).ofReal_comp
  have hp := (Vx_comp h 2 x).ofReal_comp.mul_const Complex.I
  refine ((hasDerivAt_Tg h x).mul (hq.add hp)).congr_deriv ?_
  simp only [F_2, F_3, Pi.add_apply]
  push_cast
  linear_combination (Tg u x * (Vx u x 0 : ℂ) * (Vx u x 2 : ℂ)) * Complex.I_mul_I

theorem deriv_Gam (h : TipSol u st) : deriv (Gam u) = Tg u := funext fun x => (hasDerivAt_Gam h x).deriv

theorem contDiff_Tg (h : TipSol u st) : ContDiff ℝ ∞ (Tg u) := by
  have : ContDiff ℝ ∞ fun x => (th u x : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_th h)
  exact (this.mul contDiff_const).cexp

theorem contDiff_Gam (h : TipSol u st) : ContDiff ℝ ∞ (Gam u) := by
  rw [contDiff_infty_iff_deriv, deriv_Gam h]
  exact ⟨fun x => (hasDerivAt_Gam h x).differentiableAt, contDiff_Tg h⟩

/-- `⟨Γ, iT⟩ = p`. -/
theorem inner_p (x : ℝ) : inner ℝ (Gam u x) (Complex.I * Tg u x) = Vx u x 2 := by
  rw [Complex.inner, mul_comm, Gam]
  have e : conj (Tg u x * ((Vx u x 3 : ℂ) + (Vx u x 2 : ℂ) * Complex.I)) * (Complex.I * Tg u x) =
      (conj (Tg u x) * Tg u x) * (conj ((Vx u x 3 : ℂ) + (Vx u x 2 : ℂ) * Complex.I) * Complex.I) := by
    rw [map_mul]; ring
  rw [e, conj_Tg_mul]
  simp

/-- `⟨Γ, T⟩ = q`. -/
theorem inner_q (x : ℝ) : inner ℝ (Gam u x) (Tg u x) = Vx u x 3 := by
  rw [Complex.inner, mul_comm, Gam]
  have e : conj (Tg u x * ((Vx u x 3 : ℂ) + (Vx u x 2 : ℂ) * Complex.I)) * Tg u x =
      (conj (Tg u x) * Tg u x) * conj ((Vx u x 3 : ℂ) + (Vx u x 2 : ℂ) * Complex.I) := by
    rw [map_mul]; ring
  rw [e, conj_Tg_mul]
  simp

theorem curv_Gam (h : TipSol u st) : curv (Gam u) = fun x => Vx u x 0 := by
  funext x
  rw [curv, deriv_Gam h, (hasDerivAt_Tg h x).deriv, norm_Tg, one_pow, div_one, Complex.inner, mul_comm]
  have e : conj (Tg u x * ((Vx u x 0 : ℂ) * Complex.I)) * (Complex.I * Tg u x) =
      (conj (Tg u x) * Tg u x) * (conj ((Vx u x 0 : ℂ) * Complex.I) * Complex.I) := by
    rw [map_mul]; ring
  rw [e, conj_Tg_mul]
  simp

theorem Gam_neg (h : TipSol u st) (x : ℝ) : Gam u (-x) = conj (Gam u x) := by
  have hT : Tg u (-x) = -conj (Tg u x) := by
    rw [Tg, Tg, th_neg h, ← Complex.exp_conj]
    have e : (((-Real.pi - th u x : ℝ) : ℂ)) * Complex.I = conj ((th u x : ℂ) * Complex.I) - Real.pi * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  rw [Gam, Gam, hT, Vx_neg h, Refl_3, Refl_2, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast; ring

theorem Tg_zero : Tg u 0 = -Complex.I := by
  rw [Tg, th, intervalIntegral.integral_same, add_zero]
  have e : ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The limit of the tangent angle. -/
def thInf (u : ℝ → E4) : ℝ := -(Real.pi / 2) + ∫ t in Ioi (0 : ℝ), Vx u t 0

theorem tendsto_th (h : TipSol u st) : Tendsto (th u) atTop (𝓝 (thInf u)) := by
  obtain ⟨C, hC⟩ := h.decay_k
  have hi : IntegrableOn (fun t => Vx u t 0) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => C * Real.exp (-1 * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 one_pos).const_mul C
    refine h1.mono' (contDiff_Vx_comp h 0).continuous.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Vx_of_nonneg ht', Real.norm_eq_abs, neg_one_mul]
    exact hC t ht'
  exact (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_add _

/-- **The `Shrinker`.** -/
def mkShrinker (h : TipSol u st) : Shrinker where
  Γ := Gam u
  smooth := contDiff_Gam h
  unit x := by rw [deriv_Gam h]; exact norm_Tg x
  sym := Gam_neg h
  tip_tangent := by rw [deriv_Gam h]; exact Tg_zero
  profile x := by
    have e1 : deriv (fun x => Vx u x 0) = fun x => Vx u x 1 := funext fun x => (Vx_comp h 0 x).deriv
    rw [curv_Gam h, e1, (Vx_comp h 1 x).deriv, deriv_Gam h, inner_p, F_1]
    ring
  sigmaTip := st
  q_asymp := by
    obtain ⟨C, hC⟩ := h.decay_q
    rw [deriv_Gam h]
    simp only [inner_q]
    have h0 : Tendsto (fun x : ℝ => C * Real.exp (-x)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
      rwa [mul_zero] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Vx_of_nonneg hx, Real.norm_eq_abs, sub_sub]
    exact hC x hx
  rayDir := Complex.exp ((thInf u : ℂ) * Complex.I)
  rayDir_tendsto := by
    rw [deriv_Gam h]
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_th h)).mul_const Complex.I)

/-- **Existence of the `Shrinker`**, with its functions on the half line. -/
theorem exists_shrinker (h : TipSol u st) : ∃ S : Shrinker, S.sigmaTip = st ∧
    ∀ x, 0 ≤ x → S.k x = u x 0 ∧ S.m x = u x 1 ∧ S.p x = u x 2 ∧ S.q x = u x 3 := by
  have hk : (mkShrinker h).k = fun x => Vx u x 0 := curv_Gam h
  have hT : ∀ x, (mkShrinker h).T x = Tg u x := fun x => congrFun (deriv_Gam h) x
  refine ⟨mkShrinker h, rfl, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hk]; simp only; rw [Vx_of_nonneg hx]
  · rw [Shrinker.m, hk, (Vx_comp h 0 x).deriv, F_0, Vx_of_nonneg hx]
  · rw [Shrinker.p, Shrinker.nu, hT, ← Vx_of_nonneg (u := u) hx]; exact inner_p x
  · rw [Shrinker.q, hT, ← Vx_of_nonneg (u := u) hx]; exact inner_q x

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.exists_shrinker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_shrinker
