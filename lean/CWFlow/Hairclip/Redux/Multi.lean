import Mathlib.Analysis.Calculus.Deriv.Pi
import CWFlow.Hairclip.Prelude

/-!
# REDUX, review R_LEAN23 F-2 (cubic remainder fields): Taylor along a line in `ℝ³` with coordinate partial derivatives

`pdv i G h` is the partial derivative of `G : (Fin 3 → ℝ) → ℝ` in the `i`-th coordinate, as the derivative of a function of
one variable (what a computer algebra system differentiates). `taylor3_line`: if `|φ‴(t)| ≤ A + B t` for `φ(t) = G(th)` then
`|G(h) − G(0) − φ′(0) − φ″(0)/2| ≤ A/6 + B/24`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux

/-- Partial derivative in the coordinate `i`. -/
def pdv (i : Fin 3) (G : (Fin 3 → ℝ) → ℝ) (h : Fin 3 → ℝ) : ℝ := deriv (fun t => G (Function.update h i t)) (h i)

variable {G : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)} {h : Fin 3 → ℝ}

theorem pdv_eq (hG : DifferentiableAt ℝ G h) (i : Fin 3) : pdv i G h = fderiv ℝ G h (Pi.single i 1) := by
  have h1 := hasDerivAt_update h i (h i)
  have h2 : HasFDerivAt G (fderiv ℝ G h) (Function.update h i (h i)) := by rw [Function.update_eq_self]; exact hG.hasFDerivAt
  exact (h2.comp_hasDerivAt (h i) h1).deriv

theorem cd_pdv {n : ℕ} (hU : IsOpen U) (hG : ContDiffOn ℝ (n + 1 : ℕ) G U) (i : Fin 3) : ContDiffOn ℝ n (pdv i G) U := by
  have h1 : ContDiffOn ℝ n (fun y => fderiv ℝ G y (Pi.single i 1)) U :=
    (hG.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const
  refine h1.congr fun y hy => pdv_eq ((hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) i

theorem pdv_congr {F : (Fin 3 → ℝ) → ℝ} (hU : IsOpen U) (e : EqOn F G U) (hh : h ∈ U) (i : Fin 3) : pdv i F h = pdv i G h := by
  unfold pdv
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : ContinuousAt (fun t : ℝ => Function.update h i t) (h i) := (hasDerivAt_update h i (h i)).continuousAt
  have : ∀ᶠ t in 𝓝 (h i), Function.update h i t ∈ U := hc (hU.mem_nhds (by simpa using hh))
  exact this.mono fun t ht => e ht

/-- `d/ds G(sh) = Σ hᵢ ∂ᵢG(sh)`. -/
theorem hasDerivAt_line {s : ℝ} (hG : DifferentiableAt ℝ G (s • h)) :
    HasDerivAt (fun s : ℝ => G (s • h)) (∑ i, h i * pdv i G (s • h)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s • h) h s := by simpa using (hasDerivAt_id s).smul_const h
  refine (hG.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv ?_
  have e : fderiv ℝ G (s • h) h = fderiv ℝ G (s • h) (∑ i, Pi.single i (h i)) := by rw [Finset.univ_sum_single]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pdv_eq hG i]
  have : (Pi.single i (h i) : Fin 3 → ℝ) = h i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul]

/-- Comparison: `f(0) = 0`, `|f′| ≤ g′`, `g(0) = 0` ⇒ `|f| ≤ g` on `[0,1]`. -/
theorem abs_le_of_deriv_le {f g f' g' : ℝ → ℝ} (f0 : f 0 = 0) (g0 : g 0 = 0) (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ g' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ g t := by
  have key : ∀ {u u' : ℝ → ℝ}, u 0 = 0 → (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u' t) →
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t := by
    intro u u' h0 hu hp t ht
    have hm : MonotoneOn u (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hu t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      rw [(hu t (interior_subset ht)).deriv]; exact hp t (interior_subset ht)
    have := hm ⟨le_rfl, zero_le_one⟩ ht ht.1
    rwa [h0] at this
  intro t ht
  have a1 := key (u := fun t => g t - f t) (by simp [f0, g0]) (fun t ht => (hg t ht).sub (hf t ht))
    (fun t ht => by linarith [(abs_le.1 (hb t ht)).2]) t ht
  have a2 := key (u := fun t => g t + f t) (by simp [f0, g0]) (fun t ht => (hg t ht).add (hf t ht))
    (fun t ht => by linarith [(abs_le.1 (hb t ht)).1]) t ht
  rw [abs_le]; constructor <;> linarith

/-- **Third order Taylor with a linear bound of the third derivative.** -/
theorem taylor3 {φ φ1 φ2 φ3 : ℝ → ℝ} {A B : ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t) (h3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ2 (φ3 t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ A + B * t) : |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ A / 6 + B / 24 := by
  have p : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℕ) * t ^ n) t := fun n t => by
    simpa using hasDerivAt_pow (n + 1) t
  have s2 := abs_le_of_deriv_le (f := fun t => φ2 t - φ2 0) (g := fun t => A * t ^ (0 + 1) + B / 2 * t ^ (1 + 1)) (by simp) (by simp)
    (fun t ht => (h3 t ht).sub_const _) (fun t _ => ((p 0 t).const_mul A).add ((p 1 t).const_mul (B / 2)))
    (fun t ht => (hb t ht).trans (le_of_eq (by push_cast; ring)))
  have s1 := abs_le_of_deriv_le (f := fun t => φ1 t - φ1 0 - φ2 0 * t ^ (0 + 1))
    (g := fun t => A / 2 * t ^ (1 + 1) + B / 6 * t ^ (2 + 1)) (by simp) (by simp)
    (fun t ht => ((h2 t ht).sub_const _).sub ((p 0 t).const_mul (φ2 0)))
    (fun t _ => ((p 1 t).const_mul (A / 2)).add ((p 2 t).const_mul (B / 6)))
    (fun t ht => by
      have := s2 t ht
      simp only [pow_zero, mul_one, Nat.cast_one, zero_add] at this ⊢
      refine this.trans (le_of_eq (by push_cast; ring)))
  have s0 := abs_le_of_deriv_le (f := fun t => φ t - φ 0 - φ1 0 * t ^ (0 + 1) - φ2 0 / 2 * t ^ (1 + 1))
    (g := fun t => A / 6 * t ^ (2 + 1) + B / 24 * t ^ (3 + 1)) (by simp) (by simp)
    (fun t ht => (((h1 t ht).sub_const _).sub ((p 0 t).const_mul (φ1 0))).sub ((p 1 t).const_mul (φ2 0 / 2)))
    (fun t _ => ((p 2 t).const_mul (A / 6)).add ((p 3 t).const_mul (B / 24)))
    (fun t ht => by
      have := s1 t ht
      have e : φ1 t - φ1 0 * ((0 + 1 : ℕ) * t ^ 0) - φ2 0 / 2 * ((1 + 1 : ℕ) * t ^ 1) = φ1 t - φ1 0 - φ2 0 * t ^ (0 + 1) := by
        push_cast; ring
      rw [e]
      exact this.trans (le_of_eq (by push_cast; ring)))
  simpa using s0 1 ⟨zero_le_one, le_rfl⟩

/-- The first three derivatives of `t ↦ G(th)` on `[0,1]`. -/
theorem line_derivs (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (hs : ∀ t ∈ Icc (0 : ℝ) 1, t • h ∈ U) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (t • h)) (∑ i, h i * pdv i G (t • h)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ∑ i, h i * pdv i G (t • h))
      (∑ i, h i * ∑ j, h j * pdv j (pdv i G) (t • h)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ∑ i, h i * ∑ j, h j * pdv j (pdv i G) (t • h))
      (∑ i, h i * ∑ j, h j * ∑ l, h l * pdv l (pdv j (pdv i G)) (t • h)) t) := by
  have g1 : ∀ i, ContDiffOn ℝ 2 (pdv i G) U := fun i => cd_pdv (n := 2) hU hG i
  have g2 : ∀ i j, ContDiffOn ℝ 1 (pdv j (pdv i G)) U := fun i j => cd_pdv (n := 1) hU (g1 i) j
  have d : ∀ {F : (Fin 3 → ℝ) → ℝ} {n : ℕ}, n ≠ 0 → ContDiffOn ℝ n F U → ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (t • h) :=
    fun hn hF t ht => (hF.contDiffAt (hU.mem_nhds (hs t ht))).differentiableAt (by exact_mod_cast hn)
  refine ⟨fun t ht => hasDerivAt_line (d (n := 3) (by norm_num) hG t ht), fun t ht => ?_, fun t ht => ?_⟩
  · exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_line (d (n := 2) (by norm_num) (g1 i) t ht)).const_mul (h i)
  · exact HasDerivAt.fun_sum fun i _ =>
      (HasDerivAt.fun_sum fun j _ => (hasDerivAt_line (d (n := 1) (by norm_num) (g2 i j) t ht)).const_mul (h j)).const_mul (h i)

/-- **Taylor along the segment `[0, h]`** with bounds `|∂ₗ∂ⱼ∂ᵢG(th)| ≤ T₀ᵢⱼₗ + t·T₁ᵢⱼₗ`. -/
theorem taylor3_line {T0 T1 : Fin 3 → Fin 3 → Fin 3 → ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, t • h ∈ U)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j l, |pdv l (pdv j (pdv i G)) (t • h)| ≤ T0 i j l + T1 i j l * t) :
    |G h - G 0 - (∑ i, h i * pdv i G 0) - (∑ i, h i * ∑ j, h j * pdv j (pdv i G) 0) / 2|
      ≤ ∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * (T0 i j l / 6 + T1 i j l / 24) := by
  obtain ⟨h1, h2, h3⟩ := line_derivs hU hG hs
  have := taylor3 (A := ∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * T0 i j l) (B := ∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * T1 i j l)
    h1 h2 h3 (fun t ht => by
      have e : (∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * T0 i j l) + (∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * T1 i j l) * t
          = ∑ i, |h i| * ∑ j, |h j| * ∑ l, |h l| * (T0 i j l + T1 i j l * t) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      have ab : ∀ (c b : Fin 3 → ℝ), (∀ i, |c i| ≤ b i) → |∑ i, h i * c i| ≤ ∑ i, |h i| * b i := fun c b hcb =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcb i) (abs_nonneg _))
      exact ab _ _ fun i => ab _ _ fun j => ab _ _ fun l => hb t ht i j l)
  simp only [one_smul, zero_smul] at this
  refine this.trans (le_of_eq ?_)
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- info: 'CWFlow.Hairclip.Redux.taylor3_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor3_line

end CWFlow.Hairclip.Redux
