import Mathlib.Tactic

/-!
# TipRay RB, numeric part: the verifier's far sups over all shapes on the `Λ`-ellipse (pure reals)

Unit RB of `R_A5/DESIGN_A5.md` §3.4, main-session decision: no `RampSupNum` premise. The joint sup over shapes is
bounded *analytically*: one AM-GM step `2pq ≤ t p² + q²/t` (the tangent at the optimum) turns the derived-sup formula,
after the interpolation bound `z² ≤ xy + cx²`, into a quadratic form in `(x, y)`, and a Lagrange multiplier `λ` with the
discriminant condition `b² ≤ 4(λ − a)(λε − d)` bounds the form by `λ(x² + εy²) ≤ λR²`. The witnesses `t, λ` are exact
rationals (`W2A/tools/rb_witness.py`, `rb_check.py`, `rb_slack.py`); every side condition is checked by `norm_num`.

Rows (at `SA.peak = 5.3085e-8`, `μ = 2/25`, `ε_I = 3·10⁻⁵`, `ε = 10⁻⁵`; `eiC` literals `KW, PSI1W, C1W, PHX, c1`):
* `sI1_num`: `V₀K_W(Ψ_{1W}V₀ + 2V₁) ≤ (1.16045·10⁻³)²` (room 1.7e-4 in the square);
* `sI2_num`: `V₁K_W(Ψ_{1W}V₁ + 2V₂) ≤ (1.5458·10⁻²)²` (room 1.6e-4);
* `sset0_num`, `sset1_num` (`K ≤ 30300`): `≤ (10⁻⁴)²`, `≤ (10⁻³)²`;
* `V0_num`: `V₀ ≤ 1.8769·10⁻⁷`.
Certified cross-check of the same rows: `s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json` (c).
Records `writeup/lean_wp/TAKEOVER/W2A/LOG_RB.md`.
-/

noncomputable section

namespace CWFlow.Hairclip.TipRay

/-- A quadratic form below a multiple of the ellipse form (discriminant condition). -/
theorem quad_le_lam {a b d lam eps x y : ℝ} (hm : a < lam) (hdisc : b ^ 2 ≤ 4 * (lam - a) * (lam * eps - d)) :
    a * x ^ 2 + b * x * y + d * y ^ 2 ≤ lam * (x ^ 2 + eps * y ^ 2) := by
  have hm' : 0 < 4 * (lam - a) := by linarith
  have e : (2 * (lam - a) * x - b * y) ^ 2 + (4 * (lam - a) * (lam * eps - d) - b ^ 2) * y ^ 2 =
      4 * (lam - a) * (lam * (x ^ 2 + eps * y ^ 2) - (a * x ^ 2 + b * x * y + d * y ^ 2)) := by ring
  have h0 : 0 ≤ 4 * (lam - a) * (lam * (x ^ 2 + eps * y ^ 2) - (a * x ^ 2 + b * x * y + d * y ^ 2)) := by
    rw [← e]
    have := sq_nonneg (2 * (lam - a) * x - b * y)
    have := mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg y)
    linarith
  have := (mul_nonneg_iff_of_pos_left hm').mp h0
  linarith

/-- **Row of type `sI1`/`sset0`**: `x K(Ψx + 2z) ≤ T²` from `z² ≤ xy + cx²`, `x² + εy² ≤ R²`. -/
theorem row_u {x y z K Ψ c eps R2 t lam T : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hK : 0 ≤ K) (ht : 0 < t)
    (hI : z ^ 2 ≤ x * y + c * x ^ 2) (hE : x ^ 2 + eps * y ^ 2 ≤ R2)
    (hm : K * (Ψ + 1 / t + t * c) < lam) (hdisc : (K * t) ^ 2 ≤ 4 * (lam - K * (Ψ + 1 / t + t * c)) * (lam * eps - 0))
    (hlam : 0 ≤ lam) (hT : lam * R2 ≤ T ^ 2) :
    x * (K * (Ψ * x + 2 * z)) ≤ T ^ 2 := by
  have h1 : 2 * x * z ≤ x ^ 2 / t + t * z ^ 2 := by
    have hs := sq_nonneg (x - t * z)
    have e : x ^ 2 / t + t * z ^ 2 - 2 * x * z = (x - t * z) ^ 2 / t := by field_simp; ring
    have : 0 ≤ (x - t * z) ^ 2 / t := div_nonneg hs ht.le
    linarith
  have h2 : x * (K * (Ψ * x + 2 * z)) ≤ K * (Ψ + 1 / t + t * c) * x ^ 2 + K * t * x * y + 0 * y ^ 2 := by
    have h3 : 2 * x * z ≤ x ^ 2 / t + t * (x * y + c * x ^ 2) := by nlinarith
    have e : K * (Ψ + 1 / t + t * c) * x ^ 2 + K * t * x * y + 0 * y ^ 2 =
        K * (Ψ * x ^ 2 + (x ^ 2 / t + t * (x * y + c * x ^ 2))) := by field_simp; ring
    rw [e]
    have : x * (K * (Ψ * x + 2 * z)) = K * (Ψ * x ^ 2 + 2 * x * z) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have h4 := quad_le_lam (x := x) (y := y) hm hdisc
  have h5 : lam * (x ^ 2 + eps * y ^ 2) ≤ lam * R2 := mul_le_mul_of_nonneg_left hE hlam
  linarith

/-- **Row of type `sI2`/`sset1`**: `z K(Ψz + 2y) ≤ T²` from `z² ≤ xy + cx²`, `x² + εy² ≤ R²`. -/
theorem row_v {x y z K Ψ c eps R2 t lam T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hK : 0 ≤ K) (hΨ : 0 ≤ Ψ)
    (ht : 0 < t) (hI : z ^ 2 ≤ x * y + c * x ^ 2) (hE : x ^ 2 + eps * y ^ 2 ≤ R2)
    (hm : K * (Ψ + t) * c < lam) (hdisc : (K * (Ψ + t)) ^ 2 ≤ 4 * (lam - K * (Ψ + t) * c) * (lam * eps - K / t))
    (hlam : 0 ≤ lam) (hT : lam * R2 ≤ T ^ 2) :
    z * (K * (Ψ * z + 2 * y)) ≤ T ^ 2 := by
  have h1 : 2 * z * y ≤ t * z ^ 2 + y ^ 2 / t := by
    have hs := sq_nonneg (t * z - y)
    have e : t * z ^ 2 + y ^ 2 / t - 2 * z * y = (t * z - y) ^ 2 / t := by field_simp; ring
    have : 0 ≤ (t * z - y) ^ 2 / t := div_nonneg hs ht.le
    linarith
  have hKΨ : 0 ≤ K * (Ψ + t) := mul_nonneg hK (by linarith)
  have h2 : z * (K * (Ψ * z + 2 * y)) ≤ K * (Ψ + t) * c * x ^ 2 + K * (Ψ + t) * x * y + K / t * y ^ 2 := by
    have h3 : K * (Ψ + t) * z ^ 2 ≤ K * (Ψ + t) * (x * y + c * x ^ 2) := mul_le_mul_of_nonneg_left hI hKΨ
    have h4 : z * (K * (Ψ * z + 2 * y)) ≤ K * (Ψ + t) * z ^ 2 + K * (y ^ 2 / t) := by
      have : z * (K * (Ψ * z + 2 * y)) = K * (Ψ * z ^ 2 + 2 * z * y) := by ring
      rw [this]
      have : K * (Ψ * z ^ 2 + 2 * z * y) ≤ K * (Ψ * z ^ 2 + (t * z ^ 2 + y ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      linarith [show K * (Ψ * z ^ 2 + (t * z ^ 2 + y ^ 2 / t)) = K * (Ψ + t) * z ^ 2 + K * (y ^ 2 / t) by ring]
    have e : K * (y ^ 2 / t) = K / t * y ^ 2 := by ring
    linarith
  have h4 := quad_le_lam (x := x) (y := y) hm hdisc
  have h5 : lam * (x ^ 2 + eps * y ^ 2) ≤ lam * R2 := mul_le_mul_of_nonneg_left hE hlam
  linarith

/-! ### The numeric rows -/

/-- `sI1` at the peak: `V₀ K_W (Ψ_{1W} V₀ + 2V₁) ≤ (1.16045·10⁻³)²`. -/
theorem sI1_num {V0 V1 V2 : ℝ} (h0 : 0 ≤ V0) (h1 : 0 ≤ V1)
    (hI : V1 ^ 2 ≤ V0 * V2 + 0.8477000000000001 * V0 ^ 2)
    (hE : 2 / 25 * (V0 ^ 2 + 3 / 100000 * V2 ^ 2) ≤ (5.3085e-8 : ℝ) ^ 2) :
    V0 * (2323000.0000000005 * (1.3050000000000002 * V0 + 2 * V1)) ≤ (1.16045e-3 : ℝ) ^ 2 := by
  refine row_u (y := V2) (c := 0.8477000000000001) (eps := 3 / 100000) (R2 := (5.3085e-8 : ℝ) ^ 2 / (2 / 25))
    (t := 0.0993) (lam := 38223000) h0 h1 (by norm_num) (by norm_num) hI ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by norm_num)]; linarith

/-- `sI2` at the peak: `V₁ K_W (Ψ_{1W} V₁ + 2V₂) ≤ (1.5458·10⁻²)²`. -/
theorem sI2_num {V0 V1 V2 : ℝ} (h0 : 0 ≤ V0) (h1 : 0 ≤ V1) (h2 : 0 ≤ V2)
    (hI : V1 ^ 2 ≤ V0 * V2 + 0.8477000000000001 * V0 ^ 2)
    (hE : 2 / 25 * (V0 ^ 2 + 3 / 100000 * V2 ^ 2) ≤ (5.3085e-8 : ℝ) ^ 2) :
    V1 * (2323000.0000000005 * (1.3050000000000002 * V1 + 2 * V2)) ≤ (1.5458e-2 : ℝ) ^ 2 := by
  refine row_v (c := 0.8477000000000001) (eps := 3 / 100000) (R2 := (5.3085e-8 : ℝ) ^ 2 / (2 / 25))
    (t := 17.53) (lam := 6782400000) h0 h2 h1 (by norm_num) (by norm_num) (by norm_num) hI ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by norm_num)]; linarith

/-- `sset0` (any `0 ≤ K ≤ 30300`) at the peak: `A K (Φ₁A + 2W₁) ≤ (10⁻⁴)²`. -/
theorem sset0_num {A W1 B K : ℝ} (h0 : 0 ≤ A) (h1 : 0 ≤ W1) (hK0 : 0 ≤ K) (hK : K ≤ 30300)
    (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    A * (K * (1.0830000000000002 * A + 2 * W1)) ≤ (1e-4 : ℝ) ^ 2 := by
  have h := row_u (y := B) (K := 30300) (Ψ := 1.0830000000000002) (c := 0.5804000000000001) (eps := 1 / 100000)
    (t := 0.0743) (lam := 700000) (T := 1e-4) h0 h1 (by norm_num) (by norm_num) hI hE (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hp : 0 ≤ A * (1.0830000000000002 * A + 2 * W1) := by positivity
  have : A * (K * (1.0830000000000002 * A + 2 * W1)) ≤ A * (30300 * (1.0830000000000002 * A + 2 * W1)) := by
    have := mul_le_mul_of_nonneg_right hK hp
    linarith [show A * (K * (1.0830000000000002 * A + 2 * W1)) = K * (A * (1.0830000000000002 * A + 2 * W1)) by ring,
      show A * (30300 * (1.0830000000000002 * A + 2 * W1)) = 30300 * (A * (1.0830000000000002 * A + 2 * W1)) by ring]
  linarith

/-- `sset1` (any `0 ≤ K ≤ 30300`) at the peak: `W₁ K (Φ₁W₁ + 2B) ≤ (10⁻³)²`. -/
theorem sset1_num {A W1 B K : ℝ} (h0 : 0 ≤ A) (h1 : 0 ≤ W1) (h2 : 0 ≤ B) (hK0 : 0 ≤ K) (hK : K ≤ 30300)
    (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    W1 * (K * (1.0830000000000002 * W1 + 2 * B)) ≤ (1e-3 : ℝ) ^ 2 := by
  have h := row_v (x := A) (y := B) (z := W1) (K := 30300) (Ψ := 1.0830000000000002) (c := 0.5804000000000001)
    (eps := 1 / 100000) (t := 23.1) (lam := 200000000) (T := 1e-3) h0 h2 h1 (by norm_num) (by norm_num)
    (by norm_num) hI hE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 ≤ W1 * (1.0830000000000002 * W1 + 2 * B) := by positivity
  have := mul_le_mul_of_nonneg_right hK hp
  linarith [show W1 * (K * (1.0830000000000002 * W1 + 2 * B)) = K * (W1 * (1.0830000000000002 * W1 + 2 * B)) by ring,
    show W1 * (30300 * (1.0830000000000002 * W1 + 2 * B)) = 30300 * (W1 * (1.0830000000000002 * W1 + 2 * B)) by ring]

/-- `V₀ ≤ 1.8769·10⁻⁷` from `μV₀² ≤ peak²`. -/
theorem V0_num {V0 V2 : ℝ} (h0 : 0 ≤ V0) (h2 : 0 ≤ V2)
    (hE : 2 / 25 * (V0 ^ 2 + 3 / 100000 * V2 ^ 2) ≤ (5.3085e-8 : ℝ) ^ 2) : V0 ≤ 1.8769e-7 := by
  nlinarith [sq_nonneg V2, sq_nonneg (V0 - 1.8769e-7)]

/-- info: 'CWFlow.Hairclip.TipRay.sI1_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sI1_num

/-- info: 'CWFlow.Hairclip.TipRay.sI2_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sI2_num

end CWFlow.Hairclip.TipRay
