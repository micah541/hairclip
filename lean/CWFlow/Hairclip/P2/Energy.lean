import CWFlow.Hairclip.P2.Defs

/-!
# P2: the level-0 energy identity at one time (unit P2L1, KC2)

`PROOF.md` §3, level 0, with the hypotheses of `R_P2NEW/REVIEW.md` F-4: the weight `W` has a continuous derivative `W1`, and `W1`
has a RIGHT derivative `W2`, integrable (piecewise `C²`, no node list is needed); `W(X) = W1(X) = 0` (cut-off inside `W`);
`u(0) = u″(0) = 0`.  `W′(0) = 0` is not needed.  No time derivative under an integral is taken here (that is KC3): the statements are
about `∫ W u u_τ` with `u_τ` given by the error equation.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

/-- A weight on `[0, X]`: `C¹`, with derivative `W1` that has an integrable right derivative `W2`. -/
structure Wgt (X : ℝ) (W W1 W2 : ℝ → ℝ) : Prop where
  der1 : ∀ x ∈ Icc 0 X, HasDerivAt W (W1 x) x
  cont1 : ContinuousOn W1 (Icc 0 X)
  der2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt W1 (W2 x) (Ioi x) x
  int2 : IntegrableOn W2 (Icc 0 X)

theorem Wgt.cont {X : ℝ} {W W1 W2 : ℝ → ℝ} (h : Wgt X W W1 W2) : ContinuousOn W (Icc 0 X) :=
  fun x hx => (h.der1 x hx).continuousAt.continuousWithinAt

/-- An exact right derivative with equal end values integrates to zero. -/
theorem flux_int {X : ℝ} (hX : 0 ≤ X) {F f : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 X))
    (hd : ∀ x ∈ Ioo 0 X, HasDerivWithinAt F (f x) (Ioi x) x) (hi : IntegrableOn f (Icc 0 X)) (he : F X = F 0) :
    ∫ x in (0 : ℝ)..X, f x = 0 := by
  rw [integral_eq_sub_of_hasDeriv_right_of_le hX hc hd ((intervalIntegrable_iff_integrableOn_Icc_of_le hX).2 hi), he, sub_self]

theorem ii_of {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 X)) : IntervalIntegrable f volume 0 X :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hX).2 hi

/-- The integrand of the form `F_W(u)`; `V` is the nonlocal function. -/
def Fint (W W1 W2 : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (c : ℝ) (u : ℕ → ℝ → ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  -W x * u 2 x ^ 2 - 2 * W1 x * u 1 x * u 2 x - W2 x * (u 0 x * u 2 x) + W x * k 0 x ^ 2 * u 1 x ^ 2
    + (W1 x * k 0 x ^ 2 + 2 * W x * k 0 x * k 1 x) * u 0 x * u 1 x
    + (W1 x * (c * x - Qf k x) + W x * (c - k 1 x ^ 2)) / 2 * u 0 x ^ 2 - 2 * W x * k 0 x * k 2 x * u 0 x ^ 2
    + 2 * W x * k 0 x * u 0 x * V x

section

variable {X : ℝ} {W W1 W2 : ℝ → ℝ} {k u : ℕ → ℝ → ℝ} {c : ℝ}

theorem Qf_cont (hX : 0 ≤ X) (hk : Jet 3 X k) : ContinuousOn (Qf k) (Icc 0 X) :=
  prim_cont hX ((hk.cont (j := 1) (by norm_num)).pow 2)
theorem Vf_cont (hX : 0 ≤ X) (hk : Jet 3 X k) (hu : ContinuousOn (u 0) (Icc 0 X)) : ContinuousOn (Vf k u) (Icc 0 X) :=
  prim_cont hX ((hk.cont le_rfl).mul hu)
theorem Sf_cont (hX : 0 ≤ X) (hu : ContinuousOn (u 2) (Icc 0 X)) : ContinuousOn (Sf u) (Icc 0 X) :=
  prim_cont hX (hu.pow 2)
theorem Rf_cont (hX : 0 ≤ X) (hk : Jet 3 X k) (hu : Jet 2 X u) : ContinuousOn (Rf k u) (Icc 0 X) :=
  continuousOn_const.mul ((((hk.cont (j := 1) (by norm_num)).mul (hu.cont (j := 1) (by norm_num))).sub
    ((hk.cont (j := 2) (by norm_num)).mul (hu.cont (j := 0) (by norm_num)))).add
    (Vf_cont hX hk (hu.cont (j := 0) (by norm_num))))

theorem Fint_int (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 2 X u) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 X)) :
    IntegrableOn (Fint W W1 W2 k c u V) (Icc 0 X) := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  have k0 := hk.cont (j := 0) (by norm_num)
  have k1 := hk.cont (j := 1) (by norm_num)
  have k2 := hk.cont (j := 2) (by norm_num)
  have q := Qf_cont hX hk
  have h2 : IntegrableOn (fun x => W2 x * (u 0 x * u 2 x)) (Icc 0 X) := hW.int2.mul_continuousOn (u0.mul u2) isCompact_Icc
  have hA : ContinuousOn (fun x => -W x * u 2 x ^ 2 - 2 * W1 x * u 1 x * u 2 x) (Icc 0 X) := by fun_prop
  have hB : ContinuousOn (fun x => W x * k 0 x ^ 2 * u 1 x ^ 2
    + (W1 x * k 0 x ^ 2 + 2 * W x * k 0 x * k 1 x) * u 0 x * u 1 x
    + (W1 x * (c * x - Qf k x) + W x * (c - k 1 x ^ 2)) / 2 * u 0 x ^ 2 - 2 * W x * k 0 x * k 2 x * u 0 x ^ 2
    + 2 * W x * k 0 x * u 0 x * V x) (Icc 0 X) := by fun_prop
  refine ((hA.integrableOn_Icc.sub h2).add hB.integrableOn_Icc).congr_fun (fun x _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply, Pi.sub_apply, Fint]
  ring

theorem Lop_cont (hX : 0 ≤ X) (hk : Jet 3 X k) (hu : Jet 4 X u) : ContinuousOn (Lop k u c) (Icc 0 X) := by
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) (by norm_num)
  have u4 := hu.cont (j := 4) le_rfl
  have k0 := hk.cont (j := 0) (by norm_num)
  have k2 := hk.cont (j := 2) (by norm_num)
  have q := Qf_cont hX hk
  have v := Vf_cont hX hk u0
  unfold Lop
  fun_prop

theorem Jet.two {n : ℕ} (hu : Jet n X u) (hn : 2 ≤ n) : Jet 2 X u := ⟨fun j hj => hu.der j (by omega), hu.cont hn⟩

/-- **KC2, static part**: `⟨L u, u⟩_W = F_W(u)`. -/
theorem static_form (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 4 X u) (h0 : u 0 0 = 0) (h2 : u 2 0 = 0)
    (eW : W X = 0) (eW1 : W1 X = 0) :
    ∫ x in (0 : ℝ)..X, W x * u 0 x * Lop k u c x = ∫ x in (0 : ℝ)..X, Fint W W1 W2 k c u (Vf k u) x := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) (by norm_num)
  have u3 := hu.cont (j := 3) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have q := Qf_cont hX hk
  have hL : IntegrableOn (fun x => W x * u 0 x * Lop k u c x) (Icc 0 X) :=
    ((w0.mul u0).mul (Lop_cont hX hk hu)).integrableOn_Icc
  have hF := Fint_int (c := c) hX hW hk (hu.two (by norm_num)) (Vf_cont hX hk u0)
  have key := flux_int hX (F := fun x => -W x * u 0 x * u 3 x + (W1 x * u 0 x + W x * u 1 x) * u 2 x
      - W x * k 0 x ^ 2 * u 0 x * u 1 x + W x * (Qf k x - c * x) * u 0 x ^ 2 / 2)
    (f := fun x => W x * u 0 x * Lop k u c x - Fint W W1 W2 k c u (Vf k u) x) (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have d0 := (hW.der1 x hx').hasDerivWithinAt (s := Ioi x)
      have d1 := hW.der2 x hx
      have a0 := (hu.der 0 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have a1 := (hu.der 1 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have a2 := (hu.der 2 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have a3 := (hu.der 3 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have b0 := (hk.der 0 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have dq : HasDerivWithinAt (Qf k) (k 1 x ^ 2) (Ioi x) x :=
        (prim_deriv ((hk.cont (j := 1) (by norm_num)).pow 2) hx).hasDerivWithinAt
      have dx : HasDerivWithinAt (fun y : ℝ => c * y) c (Ioi x) x := by
        simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt (s := Ioi x)
      refine (((((d0.neg.mul a0).mul a3).add (((d1.mul a0).add (d0.mul a1)).mul a2)).sub
        (((d0.mul (b0.pow 2)).mul a0).mul a1)).add (((d0.mul (dq.sub dx)).mul (a0.pow 2)).div_const 2)).congr_deriv ?_
      unfold Lop Fint
      simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      push_cast
      ring)
    (hL.sub hF) (by simp only [h0, h2, eW, eW1]; ring)
  rw [intervalIntegral.integral_sub (ii_of hX hL) (ii_of hX hF)] at key
  linarith

/-- Pairing with a primitive: `∫ W u ρ = −∫ (∫₀ˣ ρ) (W u)′`. -/
theorem residual_pairing (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hu : Jet 1 X u) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 X))
    (eW : W X = 0) :
    ∫ x in (0 : ℝ)..X, W x * u 0 x * ρ x = -∫ x in (0 : ℝ)..X, (∫ y in (0 : ℝ)..x, ρ y) * (W1 x * u 0 x + W x * u 1 x) := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have s := prim_cont hX hρ
  have hA : IntegrableOn (fun x => W x * u 0 x * ρ x) (Icc 0 X) := ((w0.mul u0).mul hρ).integrableOn_Icc
  have hB : IntegrableOn (fun x => (∫ y in (0 : ℝ)..x, ρ y) * (W1 x * u 0 x + W x * u 1 x)) (Icc 0 X) :=
    (s.mul ((w1.mul u0).add (w0.mul u1))).integrableOn_Icc
  have key := flux_int hX (F := fun x => (∫ y in (0 : ℝ)..x, ρ y) * (W x * u 0 x))
    (f := fun x => W x * u 0 x * ρ x + (∫ y in (0 : ℝ)..x, ρ y) * (W1 x * u 0 x + W x * u 1 x)) (s.mul (w0.mul u0))
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      refine ((prim_deriv hρ hx).mul ((hW.der1 x hx').mul (hu.der 0 (by norm_num) x hx'))).hasDerivWithinAt.congr_deriv ?_
      simp only [Pi.mul_apply, zero_add]
      ring)
    (hA.add hB) (by simp [eW])
  rw [intervalIntegral.integral_add (ii_of hX hA) (ii_of hX hB)] at key
  linarith

/-- The integrand of the nonlinear terms at level `0`. -/
def NLint (W W1 : ℝ → ℝ) (k u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (W1 x * u 0 x + W x * u 1 x) * (k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3)
    + W x * u 0 x * (u 1 x * (Rf k u x + Sf u x) + k 0 x * Sf u x)

theorem Nop_cont (hX : 0 ≤ X) (hk : Jet 3 X k) (hu : Jet 2 X u) : ContinuousOn (Nop k u) (Icc 0 X) := by
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  have k0 := hk.cont (j := 0) (by norm_num)
  have k1 := hk.cont (j := 1) (by norm_num)
  have r := Rf_cont hX hk hu
  have s := Sf_cont hX u2
  unfold Nop
  fun_prop

theorem NLint_int (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 2 X u) :
    IntegrableOn (NLint W W1 k u) (Icc 0 X) := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have r := Rf_cont hX hk hu
  have s := Sf_cont hX (hu.cont (j := 2) le_rfl)
  have : ContinuousOn (NLint W W1 k u) (Icc 0 X) := by unfold NLint; fun_prop
  exact this.integrableOn_Icc

theorem nonlin_pairing (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 2 X u) (h0 : u 0 0 = 0) (eW : W X = 0) :
    ∫ x in (0 : ℝ)..X, W x * u 0 x * Nop k u x = ∫ x in (0 : ℝ)..X, NLint W W1 k u x := by
  have w0 := hW.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have hA : IntegrableOn (fun x => W x * u 0 x * Nop k u x) (Icc 0 X) := ((w0.mul u0).mul (Nop_cont hX hk hu)).integrableOn_Icc
  have hB := NLint_int hX hW hk hu
  have key := flux_int hX (F := fun x => -(W x * u 0 x * (k 0 x * u 1 x ^ 2 + u 1 x ^ 3 / 3)))
    (f := fun x => W x * u 0 x * Nop k u x - NLint W W1 k u x) (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have a0 := hu.der 0 (by norm_num) x hx'
      have a1 := hu.der 1 (by norm_num) x hx'
      have b0 := hk.der 0 (by norm_num) x hx'
      refine (((hW.der1 x hx').mul a0).mul ((b0.mul (a1.pow 2)).add ((a1.pow 3).div_const 3))).neg.hasDerivWithinAt.congr_deriv ?_
      unfold Nop NLint
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      push_cast
      ring)
    (hA.sub hB) (by simp only [h0, eW]; ring)
  rw [intervalIntegral.integral_sub (ii_of hX hA) (ii_of hX hB)] at key
  linarith

/-- The feedback functional `g = ∫ W x k u`. -/
def gf (W : ℝ → ℝ) (k u : ℕ → ℝ → ℝ) (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, W x * (x * k 0 x) * u 0 x

/-- The feedback term: `∫ W u · x(k + u′) = g − ½ ∫ (x W)′ u²`. -/
theorem feedback_pairing (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 1 X u) (eW : W X = 0) :
    ∫ x in (0 : ℝ)..X, W x * u 0 x * (x * (k 0 x + u 1 x)) =
      gf W k u X - 1 / 2 * ∫ x in (0 : ℝ)..X, (W x + x * W1 x) * u 0 x ^ 2 := by
  have w0 := hW.cont
  have w1 := hW.cont1
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have hA : IntegrableOn (fun x => W x * u 0 x * (x * (k 0 x + u 1 x))) (Icc 0 X) := (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have hG : IntegrableOn (fun x => W x * (x * k 0 x) * u 0 x) (Icc 0 X) := (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have hB : IntegrableOn (fun x => (W x + x * W1 x) * u 0 x ^ 2) (Icc 0 X) := (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have key := flux_int hX (F := fun x => 1 / 2 * (x * W x * u 0 x ^ 2))
    (f := fun x => W x * u 0 x * (x * (k 0 x + u 1 x)) - W x * (x * k 0 x) * u 0 x + 1 / 2 * ((W x + x * W1 x) * u 0 x ^ 2))
    (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      refine ((((hasDerivAt_id x).mul (hW.der1 x hx')).mul ((hu.der 0 (by norm_num) x hx').pow 2)).const_mul
        (1 / 2)).hasDerivWithinAt.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, id]
      push_cast
      ring)
    ((hA.sub hG).add (hB.const_mul _)) (by simp [eW])
  rw [intervalIntegral.integral_add ((ii_of hX hA).sub (ii_of hX hG)) ((ii_of hX hB).const_mul _), intervalIntegral.integral_sub (ii_of hX hA) (ii_of hX hG),
    intervalIntegral.integral_const_mul] at key
  unfold gf
  linarith

/-- **KC2, the level-0 identity.** `u_τ` is the right side of the error equation with `c − c̃ = K g`, `g = ∫ W x k u`.
`½ d/dτ ∫ W u²` is the left side as soon as differentiation under the integral is justified (KC3). -/
theorem level0_identity (hX : 0 ≤ X) (hW : Wgt X W W1 W2) (hk : Jet 3 X k) (hu : Jet 4 X u) (h0 : u 0 0 = 0) (h2 : u 2 0 = 0)
    (eW : W X = 0) (eW1 : W1 X = 0) {K : ℝ} {ρ uτ Wτ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 X))
    (hE : ∀ x ∈ Icc 0 X, uτ x = Lop k u c x - K * gf W k u X * x * (k 0 x + u 1 x) + Nop k u x - ρ x) :
    (∫ x in (0 : ℝ)..X, W x * u 0 x * uτ x) + 1 / 2 * (∫ x in (0 : ℝ)..X, Wτ x * u 0 x ^ 2) =
      (∫ x in (0 : ℝ)..X, Fint W W1 W2 k c u (Vf k u) x) - K * gf W k u X ^ 2
        + 1 / 2 * (∫ x in (0 : ℝ)..X, Wτ x * u 0 x ^ 2)
        + K * gf W k u X / 2 * (∫ x in (0 : ℝ)..X, (W x + x * W1 x) * u 0 x ^ 2)
        + (∫ x in (0 : ℝ)..X, NLint W W1 k u x)
        + ∫ x in (0 : ℝ)..X, (∫ y in (0 : ℝ)..x, ρ y) * (W1 x * u 0 x + W x * u 1 x) := by
  have w0 := hW.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have u12 := hu.two (by norm_num)
  have u11 : Jet 1 X u := ⟨fun j hj => hu.der j (by omega), u1⟩
  have iL : IntervalIntegrable (fun x => W x * u 0 x * Lop k u c x) volume 0 X := ii_of hX ((w0.mul u0).mul (Lop_cont (c := c) hX hk hu)).integrableOn_Icc
  have iN : IntervalIntegrable (fun x => W x * u 0 x * Nop k u x) volume 0 X := ii_of hX ((w0.mul u0).mul (Nop_cont hX hk u12)).integrableOn_Icc
  have iρ : IntervalIntegrable (fun x => W x * u 0 x * ρ x) volume 0 X := ii_of hX ((w0.mul u0).mul hρ).integrableOn_Icc
  have iG : IntervalIntegrable (fun x => W x * u 0 x * (x * (k 0 x + u 1 x))) volume 0 X :=
    (by fun_prop : ContinuousOn _ (Icc 0 X)).intervalIntegrable_of_Icc hX
  have e : (∫ x in (0 : ℝ)..X, W x * u 0 x * uτ x) =
      ∫ x in (0 : ℝ)..X, (W x * u 0 x * Lop k u c x - K * gf W k u X * (W x * u 0 x * (x * (k 0 x + u 1 x)))
        + W x * u 0 x * Nop k u x - W x * u 0 x * ρ x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hX] at hx
      simp only [hE x hx]
      ring
  rw [e, intervalIntegral.integral_sub ((iL.sub (iG.const_mul _)).add iN) iρ, intervalIntegral.integral_add (iL.sub (iG.const_mul _)) iN,
    intervalIntegral.integral_sub iL (iG.const_mul _), intervalIntegral.integral_const_mul, static_form hX hW hk hu h0 h2 eW eW1, nonlin_pairing hX hW hk u12 h0 eW,
    residual_pairing hX hW u11 hρ eW, feedback_pairing hX hW hk u11 eW]
  ring

end

/-- info: 'CWFlow.Hairclip.P2.level0_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level0_identity

end CWFlow.Hairclip.P2
