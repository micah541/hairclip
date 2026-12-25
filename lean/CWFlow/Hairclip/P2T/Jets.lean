import CWFlow.Hairclip.Prelude

/-!
# P2T 1: an arc given by its tangent angle, as a graph over a fixed direction (T3 of `P2NEW/PROOF_v2.md`)

* `graphJets`: derivatives of a function along a monotone reparametrisation, on a closed interval, one-sided at the ends;
* `Arc`: a curve `c`, a parameter `P(x)` with `P′ > 0` and `(c ∘ P)′ = v e^{iφ}`, with all derivatives of `φ`;
* `Hj`: the jets `h′, …, h⁽⁵⁾` of the graph over a direction as polynomials in `t = tan ψ`, `q = 1/cos ψ` and the curvature jets.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2T

/-- `m` increasing on `[a, b]` with derivative `m′ > 0`: strictly monotone. -/
theorem mono_of_pos {a b : ℝ} {m m' : ℝ → ℝ} (hm : ∀ x ∈ Icc a b, HasDerivAt m (m' x) x) (hp : ∀ x ∈ Icc a b, 0 < m' x) :
    StrictMonoOn m (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (fun x hx => (hm x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [(hm x (interior_subset hx)).deriv]; exact hp x (interior_subset hx)

theorem image_of_pos {a b : ℝ} (hab : a ≤ b) {m m' : ℝ → ℝ} (hm : ∀ x ∈ Icc a b, HasDerivAt m (m' x) x)
    (_hp : ∀ x ∈ Icc a b, 0 < m' x) {y : ℝ} (hy : y ∈ Icc (m a) (m b)) : ∃ x ∈ Icc a b, m x = y :=
  intermediate_value_Icc hab (fun x hx => (hm x hx).continuousAt.continuousWithinAt) hy

/-- Derivative of `G ∘ m⁻¹` on the closed image interval. -/
theorem derivWithin_along {a b : ℝ} {m m' G G' h : ℝ → ℝ}
    (hm : ∀ x ∈ Icc a b, HasDerivAt m (m' x) x) (hc : ContinuousOn m' (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < m' x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (G' x * m' x) x) (h0 : ∀ x ∈ Icc a b, h (m x) = G x) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt h (G' x) (Icc (m a) (m b)) (m x) := by
  have hab : a ≤ b := hx.1.trans hx.2
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc
  set μ := m' x₀ with hμ
  have hμ0 : 0 < μ := hp _ hx₀
  have hlow : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y ≤ z → μ * (z - y) ≤ m z - m y :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (fun y hy => (hm y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hm y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => by rw [(hm y (interior_subset hy)).deriv]; exact hmin (interior_subset hy)
  have hdist : ∀ y ∈ Icc a b, |y - x| ≤ μ⁻¹ * |m y - m x| := fun y hy => by
    rw [← div_eq_inv_mul, le_div_iff₀ hμ0]
    rcases le_total y x with h1 | h1
    · have := hlow y hy x hx h1
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]; linarith
    · have := hlow x hx y hy h1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]; linarith
  -- the inverse
  choose! w hw hmw using fun y (hy : y ∈ Icc (m a) (m b)) => image_of_pos hab hm hp hy
  have hmx : m x ∈ Icc (m a) (m b) := by
    have := (mono_of_pos hm hp).monotoneOn
    exact ⟨this (left_mem_Icc.2 hab) hx hx.1, this hx (right_mem_Icc.2 hab) hx.2⟩
  have hwx : w (m x) = x := (mono_of_pos hm hp).injOn (hw _ hmx) hx (hmw _ hmx)
  have hwc : Tendsto w (𝓝[Icc (m a) (m b)] (m x)) (𝓝[Icc a b] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => hw y hy⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun y => μ⁻¹ * |y - m x|) (𝓝[Icc (m a) (m b)] (m x)) (𝓝 0) := by
      have : Continuous fun y => μ⁻¹ * |y - m x| := by fun_prop
      have h2 := this.tendsto (m x)
      simp only [sub_self, abs_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hz
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have := hdist _ (hw y hy)
    rwa [hmw y hy] at this
  have hne := (hp x hx).ne'
  have hwd : HasDerivWithinAt w (m' x)⁻¹ (Icc (m a) (m b)) (m x) := by
    have h1 : HasDerivAt m (m' x) (w (m x)) := by rw [hwx]; exact hm x hx
    exact HasFDerivWithinAt.of_local_left_inverse (t := Icc a b) (by rw [hwx]; exact hwc)
      (h1.hasFDerivAt_equiv hne).hasFDerivWithinAt hmx (eventually_mem_nhdsWithin.mono hmw)
  have hG' : HasDerivWithinAt (G ∘ w) (G' x * m' x * (m' x)⁻¹) (Icc (m a) (m b)) (m x) := by
    refine HasDerivAt.comp_hasDerivWithinAt (m x) ?_ hwd
    rw [hwx]; exact hG x hx
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one] at hG'
  refine hG'.congr_of_mem (fun y hy => ?_) hmx
  have := h0 _ (hw y hy)
  rwa [hmw y hy] at this

/-- **Jets along a reparametrisation.** `h(m(x)) = G₀(x)`, `G_j′ = G_{j+1} m′` on `[a, b]`, `m′ > 0` continuous: the one-sided derivatives of
`h` on `[m(a), m(b)]` are `h^{(j)}(m(x)) = G_j(x)`. -/
theorem graphJets {n : ℕ} {a b : ℝ} (hab : a < b) {m m' : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hm : ∀ x ∈ Icc a b, HasDerivAt m (m' x) x) (hc : ContinuousOn m' (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < m' x)
    (hG : ∀ j < n, ∀ x ∈ Icc a b, HasDerivAt (G j) (G (j + 1) x * m' x) x) (h0 : ∀ x ∈ Icc a b, h (m x) = G 0 x) :
    ∀ j ≤ n, ∀ x ∈ Icc a b, iteratedDerivWithin j h (Icc (m a) (m b)) (m x) = G j x := by
  have hlt : m a < m b := mono_of_pos hm hp (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  intro j
  induction j with
  | zero => intro _ x hx; rw [iteratedDerivWithin_zero]; exact h0 x hx
  | succ j ih =>
    intro hj x hx
    have hmx : m x ∈ Icc (m a) (m b) := by
      have := (mono_of_pos hm hp).monotoneOn
      exact ⟨this (left_mem_Icc.2 hab.le) hx hx.1, this hx (right_mem_Icc.2 hab.le) hx.2⟩
    rw [iteratedDerivWithin_succ]
    exact (derivWithin_along hm hc hp (hG j (by omega)) (ih (by omega)) hx).derivWithin (uniqueDiffOn_Icc hlt _ hmx)

/-! ### Arcs -/

/-- The curve `c`, read through a parameter `P(x)`, has constant speed `v` and tangent angle `φ 0`; `φ j` is the `j`-th derivative of the angle. -/
structure Arc (c : ℝ → ℂ) (v : ℝ) (P : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) : Prop where
  v_pos : 0 < v
  cd : Differentiable ℝ c
  Ps : ContDiff ℝ ∞ P
  Pne : ∀ x, deriv P x ≠ 0
  tan : ∀ x, HasDerivAt (fun x => c (P x)) ((v : ℂ) * Complex.exp ((φ 0 x : ℂ) * Complex.I)) x
  jet : ∀ j x, HasDerivAt (φ j) (φ (j + 1) x) x

/-- The angle jets of the arc read backwards from `xc`. -/
def revJ (φ : ℕ → ℝ → ℝ) (xc : ℝ) (j : ℕ) (y : ℝ) : ℝ := (-1) ^ j * φ j (xc - y) + if j = 0 then π else 0

namespace Arc

variable {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

theorem cont (A : Arc c v P φ) (j : ℕ) : Continuous (φ j) := continuous_iff_continuousAt.2 fun x => (A.jet j x).continuousAt

theorem rev (A : Arc c v P φ) (xc : ℝ) : Arc c v (fun y => P (xc - y)) (revJ φ xc) where
  v_pos := A.v_pos
  cd := A.cd
  Ps := A.Ps.comp (by fun_prop)
  Pne y := by
    rw [deriv_comp_const_sub]; exact neg_ne_zero.2 (A.Pne _)
  tan y := by
    have hs : HasDerivAt (fun y : ℝ => xc - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub xc
    refine ((A.tan (xc - y)).scomp y hs).congr_deriv ?_
    simp only [revJ, pow_zero, one_mul, if_true, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    simp
  jet j y := by
    have hs : HasDerivAt (fun y : ℝ => xc - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub xc
    refine ((((A.jet j (xc - y)).comp y hs).const_mul ((-1) ^ j)).add_const (if j = 0 then π else 0)).congr_deriv ?_
    simp only [revJ, Nat.succ_ne_zero, if_false]; ring

/-- Coordinates over the direction `e^{iβ}` from the origin `z₀`. -/
def xi (c : ℝ → ℂ) (P : ℝ → ℝ) (β : ℝ) (z₀ : ℂ) (x : ℝ) : ℝ := ((c (P x) - z₀) * conj (Complex.exp ((β : ℂ) * Complex.I))).re
/-- See `xi`. -/
def eta (c : ℝ → ℂ) (P : ℝ → ℝ) (β : ℝ) (z₀ : ℂ) (x : ℝ) : ℝ := ((c (P x) - z₀) * conj (Complex.exp ((β : ℂ) * Complex.I))).im

theorem coord (A : Arc c v P φ) (β : ℝ) (z₀ : ℂ) (x : ℝ) :
    HasDerivAt (fun x => (c (P x) - z₀) * conj (Complex.exp ((β : ℂ) * Complex.I)))
      ((v : ℂ) * Complex.exp (((φ 0 x - β : ℝ) : ℂ) * Complex.I)) x := by
  refine (((A.tan x).sub_const z₀).mul_const _).congr_deriv ?_
  rw [← Complex.exp_conj, mul_assoc, ← Complex.exp_add]
  congr 2
  simp; ring

theorem xi_deriv (A : Arc c v P φ) (β : ℝ) (z₀ : ℂ) (x : ℝ) :
    HasDerivAt (xi c P β z₀) (v * cos (φ 0 x - β)) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (A.coord β z₀ x)
  refine h.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem eta_deriv (A : Arc c v P φ) (β : ℝ) (z₀ : ℂ) (x : ℝ) :
    HasDerivAt (eta c P β z₀) (v * sin (φ 0 x - β)) x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (A.coord β z₀ x)
  refine h.congr_deriv ?_
  rw [Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end Arc

/-! ### The jets of the graph -/

/-- Curvature jets in the unit of the graph: `K_j = φ^{(j+1)} / r^{j+1}`, `r` = speed in that unit. -/
def Kj (φ : ℕ → ℝ → ℝ) (r : ℝ) (j : ℕ) (x : ℝ) : ℝ := φ (j + 1) x / r ^ (j + 1)

/-- `h′, …, h⁽⁵⁾` over a direction as polynomials in `t = tan ψ`, `q = 1/cos ψ` and the curvature jets (T3). -/
def Hpoly (t q K0 K1 K2 K3 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => t
  | 2 => q ^ 3 * K0
  | 3 => q ^ 4 * (K1 + 3 * K0 ^ 2 * t)
  | 4 => q ^ 5 * (K2 + 10 * K0 * K1 * t + 12 * K0 ^ 3 * t ^ 2 + 3 * K0 ^ 3 * q ^ 2)
  | _ => q ^ 6 * (K3 + (15 * K0 * K2 * t + 10 * K1 ^ 2 * t + 19 * K0 ^ 2 * K1 * q ^ 2 + 86 * K0 ^ 2 * K1 * t ^ 2
      + 60 * K0 ^ 4 * t ^ 3 + 45 * K0 ^ 4 * t * q ^ 2))

/-- The jet `h^{(j)}`, `1 ≤ j ≤ 5`, at the point `x` of the arc, over the direction `e^{iβ}`. -/
def Hj (φ : ℕ → ℝ → ℝ) (r β : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Hpoly (Real.tan (φ 0 x - β)) (Real.cos (φ 0 x - β))⁻¹ (Kj φ r 0 x) (Kj φ r 1 x) (Kj φ r 2 x) (Kj φ r 3 x) j

/-- **T3.** `d h^{(j)}/dx = h^{(j+1)} · r cos ψ` for `1 ≤ j ≤ 4`. -/
theorem Hj_deriv {φ : ℕ → ℝ → ℝ} (hφ : ∀ j x, HasDerivAt (φ j) (φ (j + 1) x) x) {r β : ℝ} (hr : r ≠ 0) {x : ℝ}
    (hcs : cos (φ 0 x - β) ≠ 0) {j : ℕ} (h1 : 1 ≤ j) (h5 : j < 5) :
    HasDerivAt (Hj φ r β j) (Hj φ r β (j + 1) x * (r * cos (φ 0 x - β))) x := by
  have hψ : HasDerivAt (fun x => φ 0 x - β) (φ 1 x) x := (hφ 0 x).sub_const β
  have hK : ∀ i, HasDerivAt (Kj φ r i) (r * Kj φ r (i + 1) x) x := fun i => by
    refine ((hφ (i + 1) x).div_const _).congr_deriv ?_
    unfold Kj; rw [pow_succ r (i + 1)]; field_simp
  have hφ1 : φ 1 x = r * Kj φ r 0 x := by unfold Kj; field_simp; simp
  set cs := cos (φ 0 x - β) with hcs'
  have ht : HasDerivAt (fun x => Real.tan (φ 0 x - β)) (cs⁻¹ ^ 2 * (r * Kj φ r 0 x)) x := by
    refine ((Real.hasDerivAt_tan hcs).comp x hψ).congr_deriv ?_
    rw [hφ1, ← hcs', one_div, inv_pow]
  have hq : HasDerivAt (fun x => (cos (φ 0 x - β))⁻¹) (cs⁻¹ * Real.tan (φ 0 x - β) * (r * Kj φ r 0 x)) x := by
    refine ((Real.hasDerivAt_cos _).comp x hψ |>.inv hcs).congr_deriv ?_
    rw [hφ1, Real.tan_eq_sin_div_cos, ← hcs']; simp only [Function.comp]; rw [← hcs']; field_simp
  have k0 := hK 0
  have k1 := hK 1
  have k2 := hK 2
  have hqc : cs⁻¹ * cs = 1 := inv_mul_cancel₀ hcs
  simp only [Nat.reduceAdd, zero_add] at k0 k1 k2
  generalize hT : (fun x => Real.tan (φ 0 x - β)) = T at ht
  generalize hQ : (fun x => (cos (φ 0 x - β))⁻¹) = Q at hq
  have eT : ∀ y, Real.tan (φ 0 y - β) = T y := fun y => congrFun hT y
  have eQ : ∀ y, (cos (φ 0 y - β))⁻¹ = Q y := fun y => congrFun hQ y
  have eQx : cs⁻¹ = Q x := eQ x
  rw [eQx] at ht hq hqc
  rw [eT] at hq
  have hfun : ∀ i, Hj φ r β i = fun y => Hpoly (T y) (Q y) (Kj φ r 0 y) (Kj φ r 1 y) (Kj φ r 2 y) (Kj φ r 3 y) i := fun i => by
    funext y; unfold Hj; rw [eT, eQ]
  rw [hfun, hfun]
  generalize Kj φ r 0 = A0 at *
  generalize Kj φ r 1 = A1 at *
  generalize Kj φ r 2 = A2 at *
  generalize Kj φ r 3 = A3 at *
  interval_cases j
  · simp only [Hpoly, Nat.reduceAdd]
    refine ht.congr_deriv ?_
    linear_combination (-(Q x) ^ 2 * A0 x * r) * hqc
  · simp only [Hpoly, Nat.reduceAdd]
    refine ((hq.pow 3).mul k0).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast
    linear_combination (-(Q x) ^ 3 * (A1 x + 3 * A0 x ^ 2 * T x) * r) * hqc
  · simp only [Hpoly, Nat.reduceAdd]
    refine ((hq.pow 4).mul (k1.add (((k0.pow 2).const_mul 3).mul ht))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply]; push_cast
    linear_combination (-(Q x) ^ 4 * (A2 x + 10 * A0 x * A1 x * T x + 12 * A0 x ^ 3 * T x ^ 2 + 3 * A0 x ^ 3 * Q x ^ 2) * r) * hqc
  · simp only [Hpoly, Nat.reduceAdd]
    refine ((hq.pow 5).mul (((k2.add (((k0.const_mul 10).mul k1).mul ht)).add (((k0.pow 3).const_mul 12).mul (ht.pow 2))).add
      (((k0.pow 3).const_mul 3).mul (hq.pow 2)))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply]; push_cast
    linear_combination (-(Q x) ^ 5 * (A3 x + (15 * A0 x * A2 x * T x + 10 * A1 x ^ 2 * T x + 19 * A0 x ^ 2 * A1 x * Q x ^ 2
      + 86 * A0 x ^ 2 * A1 x * T x ^ 2 + 60 * A0 x ^ 4 * T x ^ 3 + 45 * A0 x ^ 4 * T x * Q x ^ 2)) * r) * hqc

/-- info: 'CWFlow.Hairclip.P2T.graphJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphJets
/-- info: 'CWFlow.Hairclip.P2T.Hj_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hj_deriv

end CWFlow.Hairclip.P2T
