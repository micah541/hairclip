import CWFlow.Hairclip.Prelude

/-!
# P2 by comparison of tangent angles: objects and the error equation (unit P2L1, KC1)

`TAKEOVER/P2NEW/PROOF.md` §1.  `θ` is the tangent angle of the flow in scaled arclength from the tip, `θ̃` the angle of the base,
`u = θ − θ̃`, `k = θ̃′`.  Everything here is at one fixed time.  A function is given with its derivatives: `f j` is the `j`-th
derivative (`Jet`).  The base is an abstract function; its residual `ρ` is a definition, not an assumption.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

/-- `f 0, …, f n` are a function and its derivatives on `[0, X]`; `f n` is continuous. -/
structure Jet (n : ℕ) (X : ℝ) (f : ℕ → ℝ → ℝ) : Prop where
  der : ∀ j < n, ∀ x ∈ Icc 0 X, HasDerivAt (f j) (f (j + 1) x) x
  top : ContinuousOn (f n) (Icc 0 X)

theorem Jet.cont {n : ℕ} {X : ℝ} {f : ℕ → ℝ → ℝ} (h : Jet n X f) {j : ℕ} (hj : j ≤ n) : ContinuousOn (f j) (Icc 0 X) := by
  rcases hj.lt_or_eq with h1 | h1
  · exact fun x hx => (h.der j h1 x hx).continuousAt.continuousWithinAt
  · rw [h1]; exact h.top

/-! ### Primitives from `0` -/

theorem prim_cont {X : ℝ} {f : ℝ → ℝ} (hX : 0 ≤ X) (hf : ContinuousOn f (Icc 0 X)) :
    ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, f y) (Icc 0 X) := by
  have := continuousOn_primitive_interval (μ := volume) (f := f) (a := 0) (b := X)
    (by rw [uIcc_of_le hX]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hX] at this

theorem prim_deriv {X : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X)) {x : ℝ} (hx : x ∈ Ioo 0 X) :
    HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, f y) (f x) x := by
  have hn : Icc 0 X ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  refine integral_hasDerivAt_right ?_ ?_ (hf.continuousAt hn)
  · exact (hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx

/-! ### The operators -/

/-- `Q(x) = ∫₀ˣ k′²`. -/
def Qf (k : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, k 1 y ^ 2
/-- The nonlocal term `V(x) = ∫₀ˣ k‴ u`. -/
def Vf (k u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, k 3 y * u 0 y
/-- `S(x) = ∫₀ˣ u″²`. -/
def Sf (u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, u 2 y ^ 2
/-- `R = 2(k′u′ − k″u + V) = 2 ∫₀ˣ k′u″` (`Rf_eq`). -/
def Rf (k u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := 2 * (k 1 x * u 1 x - k 2 x * u 0 x + Vf k u x)

/-- The linear part. -/
def Lop (k u : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ :=
  -u 4 x - k 0 x ^ 2 * u 2 x + (Qf k x - c * x) * u 1 x - 2 * k 0 x * k 2 x * u 0 x + 2 * k 0 x * Vf k u x

/-- The nonlinear part `-(k u′²)′ − (u′³/3)′ + u′(R + S) + k S`. -/
def Nop (k u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  -(k 1 x * u 1 x ^ 2 + 2 * k 0 x * u 1 x * u 2 x) - u 1 x ^ 2 * u 2 x + u 1 x * (Rf k u x + Sf u x) + k 0 x * Sf u x

/-- The right side of the scaled angle equation (T): `-θ⁗ − c x θ′ − θ′² θ″ + θ′ ∫₀ˣ θ″²`. -/
def angRHS (θ : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ :=
  -θ 4 x - c * x * θ 1 x - θ 1 x ^ 2 * θ 2 x + θ 1 x * ∫ y in (0 : ℝ)..x, θ 2 y ^ 2

theorem Rf_eq {X : ℝ} {k u : ℕ → ℝ → ℝ} (hk : Jet 3 X k) (hu : Jet 2 X u) (h0 : u 0 0 = 0) (hk0 : k 1 0 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 X) : Rf k u x = 2 * ∫ y in (0 : ℝ)..x, k 1 y * u 2 y := by
  have hs : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have hc0 := (hu.cont (j := 0) (by norm_num)).mono hs
  have hc2 := (hu.cont (j := 2) le_rfl).mono hs
  have hk1 := (hk.cont (j := 1) (by norm_num)).mono hs
  have hk3 := (hk.cont (j := 3) le_rfl).mono hs
  have i1 : IntervalIntegrable (fun y => k 1 y * u 2 y) volume 0 x := (hk1.mul hc2).intervalIntegrable_of_Icc hx.1
  have i2 : IntervalIntegrable (fun y => k 3 y * u 0 y) volume 0 x := (hk3.mul hc0).intervalIntegrable_of_Icc hx.1
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (f := fun y => k 1 y * u 1 y - k 2 y * u 0 y)
    (f' := fun y => k 1 y * u 2 y - k 3 y * u 0 y) (fun y hy => by
      rw [uIcc_of_le hx.1] at hy
      have hy' := hs hy
      exact (((hk.der 1 (by norm_num) y hy').mul (hu.der 1 (by norm_num) y hy')).sub
        ((hk.der 2 (by norm_num) y hy').mul (hu.der 0 (by norm_num) y hy'))).congr_deriv (by ring)) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, h0, hk0] at key
  unfold Rf Vf
  linarith

/-- **KC1, the error equation.** `θ`, `θ̃` jets of order `4` on `[0, X]`, `θ(0) = θ̃(0)`, `θ̃″(0) = 0`; `θ` satisfies (T) with rate
`c` at `x`; the residual of the base is `ρ = θ̃_τ − (right side of (T) for θ̃ with rate c̃)`. Then `u = θ − θ̃` satisfies
`u_τ = L u − (c − c̃) x (k + u′) + N(u) − ρ`. -/
theorem errEq {X c cb θτ θbτ ρ x : ℝ} {θ θb : ℕ → ℝ → ℝ} (hθ : Jet 4 X θ) (hb : Jet 4 X θb) (h0 : θ 0 0 = θb 0 0)
    (hb2 : θb 2 0 = 0) (hx : x ∈ Icc 0 X) (hT : θτ = angRHS θ c x) (hρ : ρ = θbτ - angRHS θb cb x) :
    θτ - θbτ = Lop (fun j => θb (j + 1)) (fun j y => θ j y - θb j y) cb x
      - (c - cb) * x * (θb 1 x + (θ 1 x - θb 1 x)) + Nop (fun j => θb (j + 1)) (fun j y => θ j y - θb j y) x - ρ := by
  have hk : Jet 3 X (fun j => θb (j + 1)) := ⟨fun j hj => hb.der (j + 1) (by omega), hb.top⟩
  have hu : Jet 4 X (fun j y => θ j y - θb j y) :=
    ⟨fun j hj y hy => (hθ.der j hj y hy).sub (hb.der j hj y hy), hθ.top.sub hb.top⟩
  have hR := Rf_eq hk ⟨fun j hj => hu.der j (by omega), hu.cont (by norm_num)⟩ (sub_eq_zero.2 h0) hb2 hx
  have hs : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have c2 := (hθ.cont (j := 2) (by norm_num)).mono hs
  have d2 := (hb.cont (j := 2) (by norm_num)).mono hs
  have hQ : (∫ y in (0 : ℝ)..x, θ 2 y ^ 2) = Qf (fun j => θb (j + 1)) x + Rf (fun j => θb (j + 1)) (fun j y => θ j y - θb j y) x
      + Sf (fun j y => θ j y - θb j y) x := by
    rw [hR]
    unfold Qf Sf
    have i1 : IntervalIntegrable (fun y => θb 2 y ^ 2) volume 0 x := (d2.pow 2).intervalIntegrable_of_Icc hx.1
    have i2 : IntervalIntegrable (fun y => θb 2 y * (θ 2 y - θb 2 y)) volume 0 x :=
      (d2.mul (c2.sub d2)).intervalIntegrable_of_Icc hx.1
    have i3 : IntervalIntegrable (fun y => (θ 2 y - θb 2 y) ^ 2) volume 0 x := ((c2.sub d2).pow 2).intervalIntegrable_of_Icc hx.1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul 2), ← intervalIntegral.integral_add (i1.add (i2.const_mul 2)) i3]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hV : 2 * (θb 1 x * Vf (fun j => θb (j + 1)) (fun j y => θ j y - θb j y) x) =
      θb 1 x * (Rf (fun j => θb (j + 1)) (fun j y => θ j y - θb j y) x
        - 2 * (θb 2 x * (θ 1 x - θb 1 x) - θb 3 x * (θ 0 x - θb 0 x))) := by unfold Rf; ring
  have hQb : (∫ y in (0 : ℝ)..x, θb 2 y ^ 2) = Qf (fun j => θb (j + 1)) x := rfl
  rw [hρ, hT]
  unfold angRHS
  rw [hQ, hQb]
  unfold Lop Nop
  simp only [Nat.reduceAdd, zero_add]
  linear_combination (-1) * hV

/-- info: 'CWFlow.Hairclip.P2.errEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms errEq

end CWFlow.Hairclip.P2
