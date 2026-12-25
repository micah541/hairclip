import CWFlow.Hairclip.P2T.Tube
import CWFlow.Hairclip.GraphOpFrenet
import CWFlow.Hairclip.EI.ModShape
import CWFlow.Hairclip.EI.SupsCut
import CWFlow.Hairclip.EI.ModCalc

/-!
# P2T 5: the jets of the tip chart and the integrands of `Λ` (T2, T4 of `P2NEW/PROOF_v3.md`)

At `σ` the graph function `u` of `TubeOut` and its first three derivatives are explicit functions of `U = u(σ)`, `t = tan d`, `q = 1/cos d`
(`d` = angle between arc and shrinker at the foot) and the first two angle derivatives `a₁, a₂` of the arc at the foot.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Hairclip Step3

/-- `u′`. -/
def J1 (k U t : ℝ) : ℝ := (1 - k * U) * t
/-- Speed of the foot along the arc. -/
def JM (v k U q : ℝ) : ℝ := (1 - k * U) * q / v
/-- `d′`. -/
def JD1 (v k U q a1 : ℝ) : ℝ := JM v k U q * a1 - k
/-- `(1 - k u)′`. -/
def JE1 (k m U t : ℝ) : ℝ := -(m * U + k * J1 k U t)
/-- `u″`. -/
def J2 (v k m U t q a1 : ℝ) : ℝ := JE1 k m U t * t + (1 - k * U) * ((1 + t ^ 2) * JD1 v k U q a1)
/-- `(1 - k u)″`. -/
def JE2 (v k m n U t q a1 : ℝ) : ℝ := -(n * U + 2 * m * J1 k U t + k * J2 v k m U t q a1)
/-- Derivative of the foot speed. -/
def JM1 (v k m U t q a1 : ℝ) : ℝ := (JE1 k m U t * q + (1 - k * U) * (q * t * JD1 v k U q a1)) / v
/-- `d″`. -/
def JD2 (v k m U t q a1 a2 : ℝ) : ℝ := JM1 v k m U t q a1 * a1 + JM v k U q ^ 2 * a2 - m
/-- `u‴`. -/
def J3 (v k m n U t q a1 a2 : ℝ) : ℝ :=
  JE2 v k m n U t q a1 * t + 2 * JE1 k m U t * ((1 + t ^ 2) * JD1 v k U q a1)
    + (1 - k * U) * (2 * t * (1 + t ^ 2) * JD1 v k U q a1 ^ 2 + (1 + t ^ 2) * JD2 v k m U t q a1 a2)

/-- If `f_j′ = f_{j+1}` on an open set then `f₀^{(j)} = f_j` there. -/
theorem iter_of_jets {O : Set ℝ} (hO : IsOpen O) {f : ℕ → ℝ → ℝ} {n : ℕ} (h : ∀ j < n, ∀ x ∈ O, HasDerivAt (f j) (f (j + 1) x) x) :
    ∀ j ≤ n, ∀ x ∈ O, iteratedDeriv j (f 0) x = f j x := by
  intro j
  induction j with
  | zero => intro _ x _; rw [iteratedDeriv_zero]
  | succ j ih =>
    intro hj x hx
    rw [iteratedDeriv_succ]
    have : iteratedDeriv j (f 0) =ᶠ[𝓝 x] f j := by
      filter_upwards [hO.mem_nhds hx] with y hy using ih (by omega) y hy
    rw [this.deriv_eq]; exact (h j (by omega) x hx).deriv

/-- The jets of `u` at the foot, as functions of `σ`. -/
def uJ (S : Shrinker) (v : ℝ) (φ : ℕ → ℝ → ℝ) (u y : ℝ → ℝ) (j : ℕ) (σ : ℝ) : ℝ :=
  let d := φ 0 (y σ) - thS S σ
  match j with
  | 0 => u σ
  | 1 => J1 (S.k σ) (u σ) (Real.tan d)
  | 2 => J2 v (S.k σ) (S.m σ) (u σ) (Real.tan d) (cos d)⁻¹ (φ 1 (y σ))
  | _ => J3 v (S.k σ) (S.m σ) (S.p σ / 4) (u σ) (Real.tan d) (cos d)⁻¹ (φ 1 (y σ)) (φ 2 (y σ))

theorem hasDerivAt_thS (S : Shrinker) (σ : ℝ) : HasDerivAt (thS S) (S.k σ) σ :=
  (intervalIntegral.integral_hasDerivAt_right (S.continuous_k.intervalIntegrable 0 σ)
      (S.continuous_k.stronglyMeasurableAtFilter _ _) S.continuous_k.continuousAt).sub_const _

theorem uJ_deriv {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) {X : ℝ} {r δ u y : ℝ → ℝ}
    (O : TubeOut S c v P (φ 0) X r δ u y) (hcos : ∀ σ ∈ Icc (-X) X, cos (φ 0 (y σ) - thS S σ) ≠ 0) :
    ∀ j < 3, ∀ σ ∈ Ioo (-X) X, HasDerivAt (uJ S v φ u y j) (uJ S v φ u y (j + 1) σ) σ := by
  intro j hj σ hσ
  have hσ' := Ioo_subset_Icc_self hσ
  have hnb : Icc (-X) X ∈ 𝓝 σ := Icc_mem_nhds hσ.1 hσ.2
  have hv := A.v_pos.ne'
  have hc := hcos σ hσ'
  have hu : HasDerivAt u (J1 (S.k σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ))) σ := (O.u_der σ hσ').hasDerivAt hnb
  have hy : HasDerivAt y (JM v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹) σ :=
    ((O.y_der σ hσ').hasDerivAt hnb).congr_deriv (by unfold JM; field_simp)
  have hd : HasDerivAt (fun σ => φ 0 (y σ) - thS S σ) (JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ :=
    (((A.jet 0 (y σ)).comp σ hy).sub (hasDerivAt_thS S σ)).congr_deriv (by unfold JD1; ring)
  have ht : HasDerivAt (fun σ => Real.tan (φ 0 (y σ) - thS S σ))
      ((1 + Real.tan (φ 0 (y σ) - thS S σ) ^ 2) * JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ := by
    refine ((Real.hasDerivAt_tan hc).comp σ hd).congr_deriv ?_
    rw [one_div, ← Real.inv_one_add_tan_sq hc, inv_inv]
  have hq : HasDerivAt (fun σ => (cos (φ 0 (y σ) - thS S σ))⁻¹)
      ((cos (φ 0 (y σ) - thS S σ))⁻¹ * Real.tan (φ 0 (y σ) - thS S σ) * JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ := by
    refine (((Real.hasDerivAt_cos _).comp σ hd).inv hc).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; simp only [Function.comp]; field_simp
  have h1 := (A.jet 1 (y σ)).comp σ hy
  have hk := GraphOp.Fr.hasDerivAt_k S σ
  have hm := GraphOp.Fr.hasDerivAt_m S σ
  have fu : ∀ i, uJ S v φ u y i = fun σ => uJ S v φ u y i σ := fun i => rfl
  interval_cases j
  · exact hu
  · refine (((hasDerivAt_const σ (1 : ℝ)).sub (hk.mul hu)).mul ht).congr_deriv ?_
    simp only [uJ, J2, JE1, Pi.sub_apply, Pi.mul_apply]; ring
  · have hE : HasDerivAt (fun σ => 1 - S.k σ * u σ) (JE1 (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ))) σ :=
      ((hk.mul hu).const_sub 1).congr_deriv (by unfold JE1; ring)
    have hJ1 : HasDerivAt (fun σ => J1 (S.k σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)))
        (J2 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ :=
      (hE.mul ht).congr_deriv (by unfold J2; ring)
    have hE1 : HasDerivAt (fun σ => JE1 (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)))
        (JE2 v (S.k σ) (S.m σ) (S.p σ / 4) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ :=
      ((hm.mul hu).add (hk.mul hJ1)).neg.congr_deriv (by unfold JE2; ring)
    have hM : HasDerivAt (fun σ => JM v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹)
        (JM1 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) σ :=
      ((hE.mul hq).div_const v).congr_deriv (by unfold JM1; ring)
    have hD : HasDerivAt (fun σ => JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ)))
        (JD2 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ)) (φ 2 (y σ))) σ :=
      ((hM.mul h1).sub hk).congr_deriv (by unfold JD2; simp only [Function.comp]; ring)
    refine ((hE1.mul ht).add (hE.mul (((ht.pow 2).const_add 1).mul hD))).congr_deriv ?_
    simp only [uJ, J3, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

/-- `w^{(j)} = u^{(j)} - α ψ̂₃^{(j)} - α² ĥ₂^{(j)}`, `j ≤ 3`, from the jet `z` of `u`. -/
def wJ (D : SlowData) (α σ : ℝ) (z : ℕ → ℝ) (j : ℕ) : ℝ := z j - α * iteratedDeriv j D.psi3 σ - α ^ 2 * iteratedDeriv j D.h2 σ

/-- `w̃″`. -/
def wt2 (S : Shrinker) (σ : ℝ) (w : ℕ → ℝ) : ℝ := iteratedDeriv 2 S.chi σ * w 0 + 2 * iteratedDeriv 1 S.chi σ * w 1 + S.chi σ * w 2
/-- `(ζ w′)″`. -/
def vt2 (σ : ℝ) (w : ℕ → ℝ) : ℝ := iteratedDeriv 2 zeta σ * w 1 + 2 * iteratedDeriv 1 zeta σ * w 2 + zeta σ * w 3

/-- The four integrands of `Λ = ‖w̃‖² + ε‖w̃″‖² + μ(V₀² + ε_I V₂²)`. -/
def lamI (S : Shrinker) (σ : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => rho σ * (S.chi σ * w 0) ^ 2
  | 1 => rho σ * wt2 S σ w ^ 2
  | 2 => wW σ * (zeta σ * w 1) ^ 2
  | _ => wW σ * vt2 σ w ^ 2

theorem jets_of_contDiff {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) {j : ℕ} (hj : j < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)) x).hasDerivAt

theorem prod2 {f g : ℕ → ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ∀ j < 2, ∀ x ∈ O, HasDerivAt (f j) (f (j + 1) x) x)
    (hg : ∀ j < 2, ∀ x ∈ O, HasDerivAt (g j) (g (j + 1) x) x) {x : ℝ} (hx : x ∈ O) :
    iteratedDeriv 2 (fun x => f 0 x * g 0 x) x = f 2 x * g 0 x + 2 * f 1 x * g 1 x + f 0 x * g 2 x := by
  have := iter_of_jets hO (f := fun j x => match j with
      | 0 => f 0 x * g 0 x
      | 1 => f 1 x * g 0 x + f 0 x * g 1 x
      | _ => f 2 x * g 0 x + 2 * f 1 x * g 1 x + f 0 x * g 2 x) (n := 2) (fun j hj x hx => by
    interval_cases j
    · exact (hf 0 (by norm_num) x hx).mul (hg 0 (by norm_num) x hx)
    · refine (((hf 1 (by norm_num) x hx).mul (hg 0 (by norm_num) x hx)).add ((hf 0 (by norm_num) x hx).mul (hg 1 (by norm_num) x hx))).congr_deriv ?_
      simp only [Nat.reduceAdd, zero_add]; ring) 2 le_rfl x hx
  exact this

/-- `∫ f ≤ ∫ M` when `0 ≤ f ≤ M` inside and `M` is integrable; `f` need not be known to be integrable. -/
theorem integral_le_of_bound {a b : ℝ} (hab : a ≤ b) {f M : ℝ → ℝ} (hM : IntervalIntegrable M MeasureTheory.volume a b)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) (h : ∀ x ∈ Ioo a b, f x ≤ M x) : ∫ x in a..b, f x ≤ ∫ x in a..b, M x := by
  have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Ioc a b), x ∈ Ioo a b := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume b] with x hx hx' using ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_mono_of_nonneg (hae.mono h0) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hM) (hae.mono h)

/-- **`Λ` from pointwise majorants of the explicit integrands.** -/
theorem lam_le {S : Shrinker} {D : SlowData} {α X : ℝ} {u : ℝ → ℝ} {z : ℕ → ℝ → ℝ} (hX : X = 60) (hchi : S.xChi1 ≤ X) (hchi0 : 0 ≤ S.xChi1)
    (h0 : z 0 = u) (hz : ∀ j < 3, ∀ σ ∈ Ioo (-X) X, HasDerivAt (z j) (z (j + 1) σ) σ) {M : ℕ → ℝ → ℝ}
    (iE : ∀ i < 2, IntervalIntegrable (M i) MeasureTheory.volume 0 S.xChi1) (iI : ∀ i, 2 ≤ i → i < 4 → IntervalIntegrable (M i) MeasureTheory.volume xIR0 xOR1)
    (bE : ∀ i < 2, ∀ σ ∈ Ioo 0 S.xChi1, lamI S σ (wJ D α σ fun j => z j σ) i ≤ M i σ)
    (bI : ∀ i, 2 ≤ i → i < 4 → ∀ σ ∈ Ioo xIR0 xOR1, lamI S σ (wJ D α σ fun j => z j σ) i ≤ M i σ) :
    LamOf S D α u ≤ (∫ σ in (0 : ℝ)..S.xChi1, M 0 σ) + epsE * (∫ σ in (0 : ℝ)..S.xChi1, M 1 σ)
      + muL * ((∫ σ in xIR0..xOR1, M 2 σ) + epsI * ∫ σ in xIR0..xOR1, M 3 σ) := by
  set w := wOf D α u with hw
  have hwj : ∀ j < 3, ∀ σ ∈ Ioo (-X) X, HasDerivAt (fun σ => wJ D α σ (fun j => z j σ) j) (wJ D α σ (fun j => z j σ) (j + 1)) σ :=
    fun j hj σ hσ => ((hz j hj σ hσ).sub ((jets_of_contDiff (n := 4) (by exact_mod_cast D.psi3_contDiff) (by omega) σ).const_mul α)).sub
      ((jets_of_contDiff (n := 4) (by exact_mod_cast D.h2_contDiff) (by omega) σ).const_mul (α ^ 2))
  have hw0 : (fun σ => wJ D α σ (fun j => z j σ) 0) = w := by
    funext σ; simp only [wJ, iteratedDeriv_zero, h0, hw, wOf]
  have hw0' : ∀ σ, w σ = wJ D α σ (fun j => z j σ) 0 := fun σ => (congrFun hw0 σ).symm
  have hchi3 : ContDiff ℝ (3 : ℕ) S.chi := EI.contDiff_chi S
  have hz3 : ContDiff ℝ (3 : ℕ) zeta := EI.contDiff_zeta
  have e1 : ∀ σ ∈ Ioo (-X) X, iteratedDeriv 2 (wTilde S w) σ = wt2 S σ (wJ D α σ fun j => z j σ) := fun σ hσ => by
    have := prod2 (f := fun j => iteratedDeriv j S.chi) (g := fun j σ => wJ D α σ (fun j => z j σ) j) isOpen_Ioo
      (fun j hj x _ => jets_of_contDiff hchi3 (by omega) x) (fun j hj x hx => hwj j (by omega) x hx) hσ
    rw [← hw0]; simp only [iteratedDeriv_zero] at this; exact this
  have e2 : ∀ σ ∈ Ioo (-X) X, deriv w σ = wJ D α σ (fun j => z j σ) 1 := fun σ hσ => by
    rw [← hw0]; exact (hwj 0 (by norm_num) σ hσ).deriv
  have e3 : ∀ σ ∈ Ioo (-X) X, iteratedDeriv 2 (vOf w) σ = vt2 σ (wJ D α σ fun j => z j σ) := fun σ hσ => by
    have h1 := prod2 (f := fun j => iteratedDeriv j zeta) (g := fun j σ => wJ D α σ (fun j => z j σ) (j + 1)) isOpen_Ioo
      (fun j hj x _ => jets_of_contDiff hz3 (by omega) x) (fun j hj x hx => hwj (j + 1) (by omega) x hx) hσ
    have h2 : vOf w =ᶠ[𝓝 σ] fun x => iteratedDeriv 0 zeta x * wJ D α x (fun j => z j x) (0 + 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hσ] with x hx
      simp only [vOf, iteratedDeriv_zero, e2 x hx, zero_add]
    rw [h2.iteratedDeriv_eq 2]; simp only [iteratedDeriv_zero] at h1 ⊢; exact h1
  have hr : ∀ x, 0 ≤ rho x := fun x => (Real.exp_pos _).le
  have hW : ∀ x, 0 ≤ wW x := fun x => (wW_pos x).le
  have sE : ∀ σ ∈ Ioo 0 S.xChi1, σ ∈ Ioo (-X) X := fun σ hσ => ⟨by linarith [hσ.1], hσ.2.trans_le hchi⟩
  have sI : ∀ σ ∈ Ioo xIR0 xOR1, σ ∈ Ioo (-X) X := fun σ hσ => by
    unfold xIR0 xOR1 at hσ; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIR : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]
  have p0 : shapeRhoSq S w 0 ≤ ∫ σ in (0 : ℝ)..S.xChi1, M 0 σ :=
    integral_le_of_bound hchi0 (iE 0 (by norm_num)) (fun x _ => mul_nonneg (hr x) (sq_nonneg _)) fun x hx => by
      have := bE 0 (by norm_num) x hx
      simp only [lamI] at this
      rw [iteratedDeriv_zero, wTilde, hw0']; exact this
  have p1 : shapeRhoSq S w 2 ≤ ∫ σ in (0 : ℝ)..S.xChi1, M 1 σ :=
    integral_le_of_bound hchi0 (iE 1 (by norm_num)) (fun x _ => mul_nonneg (hr x) (sq_nonneg _)) fun x hx => by
      have := bE 1 (by norm_num) x hx
      simp only [lamI] at this
      rw [e1 x (sE x hx)]; exact this
  have p2 : VSq w 0 ≤ ∫ σ in xIR0..xOR1, M 2 σ :=
    integral_le_of_bound hIR (iI 2 le_rfl (by norm_num)) (fun x _ => mul_nonneg (hW x) (sq_nonneg _)) fun x hx => by
      have := bI 2 le_rfl (by norm_num) x hx
      simp only [lamI] at this
      rw [iteratedDeriv_zero, vOf, e2 x (sI x hx)]; exact this
  have p3 : VSq w 2 ≤ ∫ σ in xIR0..xOR1, M 3 σ :=
    integral_le_of_bound hIR (iI 3 (by norm_num) (by norm_num)) (fun x _ => mul_nonneg (hW x) (sq_nonneg _)) fun x hx => by
      have := bI 3 (by norm_num) (by norm_num) x hx
      simp only [lamI] at this
      rw [e3 x (sI x hx)]; exact this
  have q1 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ epsE by norm_num [epsE])
  have q3 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ epsI by norm_num [epsI])
  have q4 := mul_le_mul_of_nonneg_left (add_le_add p2 q3) (show 0 ≤ muL by norm_num [muL])
  exact add_le_add (add_le_add p0 q1) q4

/-- info: 'CWFlow.Hairclip.P2T.uJ_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uJ_deriv
/-- info: 'CWFlow.Hairclip.P2T.lam_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_le

end CWFlow.Hairclip.P2T
