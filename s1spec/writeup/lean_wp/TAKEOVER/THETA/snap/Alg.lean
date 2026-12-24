import CWFlow.Hairclip.ThetaL.Defs
import Mathlib.Tactic

/-!
# THETA: the pointwise identity and the derivative of `sᵀ W s`

* `RTab.w_hasDerivAt`, `RTab.w_node`: the entries of `W` are differentiable on each cell and continuous across the nodes.
* `quadW_hasDerivAt`: `(sᵀWs)′ = sᵀW′s + 2 s′ᵀWs`.
* `point_identity`: `ℓ + (sᵀWs)′ = K⁻¹(c + Kσ·s)² + sᵀNs` at one point (completion of the square in `c = r v″`).
-/

open Matrix

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

theorem eIx_comm (i j : ℕ) : eIx i j = eIx j i := by simp only [eIx, max_comm, min_comm]

theorem RTab.W_symm (T : RTab) (n : ℕ) (x : ℝ) (i j : Fin 5) : T.W n x i j = T.W n x j i := by
  simp only [RTab.W, eIx_comm]

theorem RTab.dW_symm (T : RTab) (n : ℕ) (x : ℝ) (i j : Fin 5) : T.dW n x i j = T.dW n x j i := by
  simp only [RTab.dW, eIx_comm]

theorem RTab.w_hasDerivAt (T : RTab) (n e : ℕ) (x : ℝ) : HasDerivAt (T.w n e) (T.dw n e x) x := by
  have ht : HasDerivAt (fun y : ℝ => 2 * y - n) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const (n : ℝ)
  have hp : ∀ t : ℝ, HasDerivAt (T.pI n e) (T.dpI n e t) t := by
    intro t
    have i := hasDerivAt_id t
    have h := ((i.mul (((i.mul (((i.mul ((i.mul_const (T.C n e 4)).const_add (T.C n e 3)))).const_add
      (T.C n e 2)))).const_add (T.C n e 1)))).const_add (T.C n e 0)
    refine h.congr_deriv ?_
    simp only [RTab.dpI, id, Pi.mul_apply]
    ring
  have hpx := (hp (2 * x - n)).comp x ht
  have h := (((ht.const_sub 1).mul_const (T.Y n e)).add (ht.mul_const (T.Y (n + 1) e))).add
    ((ht.mul (ht.const_sub 1)).mul hpx)
  refine h.congr_deriv ?_
  simp only [RTab.dw, Function.comp, Pi.mul_apply]
  ring

theorem RTab.w_node (T : RTab) (n e : ℕ) {x : ℝ} (hx : x = ((n : ℝ) + 1) / 2) : T.w n e x = T.w (n + 1) e x := by
  subst hx
  simp only [RTab.w]
  push_cast
  ring

theorem RTab.W_node (T : RTab) (n : ℕ) {x : ℝ} (hx : x = ((n : ℝ) + 1) / 2) : T.W n x = T.W (n + 1) x := by
  funext i j; exact T.w_node n _ hx

theorem RTab.w_zero (T : RTab) (e : ℕ) : T.w 0 e 0 = T.Y 0 e := by simp [RTab.w]

/-- `(sᵀ W s)′ = sᵀ W′ s + 2 s′ᵀ W s`. -/
theorem quadW_hasDerivAt (T : RTab) (n : ℕ) {s : ℝ → Fin 5 → ℝ} {s' : Fin 5 → ℝ} {x : ℝ}
    (hs : ∀ i, HasDerivAt (fun y => s y i) (s' i) x) :
    HasDerivAt (fun y => s y ⬝ᵥ (T.W n y *ᵥ s y))
      (s x ⬝ᵥ (T.dW n x *ᵥ s x) + 2 * (s' ⬝ᵥ (T.W n x *ᵥ s x))) x := by
  have hin : ∀ i, HasDerivAt (fun y => ∑ j, T.W n y i j * s y j)
      (∑ j, (T.dW n x i j * s x j + T.W n x i j * s' j)) x := fun i =>
    HasDerivAt.fun_sum fun j _ => (T.w_hasDerivAt n _ x).mul (hs j)
  have h : HasDerivAt (fun y => ∑ i, s y i * ∑ j, T.W n y i j * s y j)
      (∑ i, (s' i * (∑ j, T.W n x i j * s x j) + s x i * ∑ j, (T.dW n x i j * s x j + T.W n x i j * s' j))) x :=
    HasDerivAt.fun_sum fun i _ => (hs i).mul (hin i)
  refine h.congr_deriv ?_
  have hsw : ∑ i, s x i * ∑ j, T.W n x i j * s' j = ∑ i, s' i * ∑ j, T.W n x i j * s x j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [T.W_symm n x j i]; ring
  simp only [dotProduct, mulVec, Finset.sum_add_distrib, mul_add, hsw]
  ring

/-- The pointwise form of `−⟨Lv,v⟩ − (1−1/K)‖v″‖² − ω‖v‖²` in `a = r v, b = r v′, c = r v″`. -/
def ellP (S : Shrinker) (K ω x a b c : ℝ) : ℝ :=
  K⁻¹ * c ^ 2 - 2 * dphi x * b * c + (dphi x ^ 2 - dphi2 x + S.k x ^ 2) * a * c + l1 (S.k x) (S.m x) (S.q x) * a * b
    - (GraphOp.c0 (S.k x) (S.m x) (S.p x) + ω) * a ^ 2

/-- `s′ = A s + c e_b`. -/
def sDot (S : Shrinker) (D : SlowData) (x c : ℝ) (s : Fin 5 → ℝ) : Fin 5 → ℝ :=
  driftM S D x *ᵥ s + ![0, c, 0, 0, 0]

theorem quad_mul_comm (S : Shrinker) (D : SlowData) (T : RTab) (n : ℕ) (x : ℝ) (s : Fin 5 → ℝ) :
    s ⬝ᵥ (((driftM S D x)ᵀ * T.W n x + T.W n x * driftM S D x) *ᵥ s)
      = 2 * ((driftM S D x *ᵥ s) ⬝ᵥ (T.W n x *ᵥ s)) := by
  have hW : (T.W n x)ᵀ = T.W n x := by ext i j; exact T.W_symm n x j i
  have h1 : s ⬝ᵥ (((driftM S D x)ᵀ * T.W n x) *ᵥ s) = (driftM S D x *ᵥ s) ⬝ᵥ (T.W n x *ᵥ s) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : s ⬝ᵥ ((T.W n x * driftM S D x) *ᵥ s) = (driftM S D x *ᵥ s) ⬝ᵥ (T.W n x *ᵥ s) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, dotProduct_comm]
    congr 1
    rw [← hW, vecMul_transpose, hW]
  rw [add_mulVec, dotProduct_add, h1, h2]; ring

/-- **Completion of the square**: `ℓ + (sᵀWs)′ = K⁻¹(c + Kσ·s)² + sᵀNs`. -/
theorem point_identity (S : Shrinker) (D : SlowData) (T : RTab) (n : ℕ) {K : ℝ} (hK : K ≠ 0) (ω x c : ℝ)
    (s : Fin 5 → ℝ) :
    ellP S K ω x (s 0) (s 1) c + (s ⬝ᵥ (T.dW n x *ᵥ s) + 2 * (sDot S D x c s ⬝ᵥ (T.W n x *ᵥ s)))
      = K⁻¹ * (c + K * (sigV S T n x ⬝ᵥ s)) ^ 2 + s ⬝ᵥ (Nmat S D K ω T n x *ᵥ s) := by
  have hN : s ⬝ᵥ (Nmat S D K ω T n x *ᵥ s)
      = s ⬝ᵥ (T.dW n x *ᵥ s) + 2 * ((driftM S D x *ᵥ s) ⬝ᵥ (T.W n x *ᵥ s)) + s ⬝ᵥ (Qm S ω x *ᵥ s)
        - K * (sigV S T n x ⬝ᵥ s) ^ 2 := by
    rw [Nmat, sub_mulVec, add_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add, quad_mul_comm,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    rw [vecMulVec_mulVec]
    simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : sDot S D x c s ⬝ᵥ (T.W n x *ᵥ s)
      = (driftM S D x *ᵥ s) ⬝ᵥ (T.W n x *ᵥ s) + c * (T.W n x *ᵥ s) 1 := by
    rw [sDot, add_dotProduct]
    congr 1
    simp [dotProduct, Fin.sum_univ_five]
  have hQ : s ⬝ᵥ (Qm S ω x *ᵥ s) = l1 (S.k x) (S.m x) (S.q x) * s 0 * s 1
      - (GraphOp.c0 (S.k x) (S.m x) (S.p x) + ω) * s 0 ^ 2 := by
    simp [Qm, dotProduct, mulVec, Fin.sum_univ_five]
    ring
  have hσ : sigV S T n x ⬝ᵥ s = (T.W n x *ᵥ s) 1 + (dphi x ^ 2 - dphi2 x + S.k x ^ 2) / 2 * s 0 - dphi x * s 1 := by
    simp [sigV, dotProduct, mulVec, Fin.sum_univ_five]
    ring
  rw [hN, hS, hQ, hσ, ellP]
  field_simp
  ring

/-- info: 'CWFlow.Hairclip.ThetaL.point_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms point_identity
/-- info: 'CWFlow.Hairclip.ThetaL.quadW_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quadW_hasDerivAt

end CWFlow.Hairclip.ThetaL
