import CWFlow.Hairclip.LemmaU.PUBaseRate

/-!
# Lemma U, unit M5 (2/n): the norm-level algebra of Step 1 (`PUBaseNorm`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file; pure real arithmetic (no integrals). `LU:n` =
`lemmaU_v44.tex`. These are the scalar steps between the global identities of Step 1 (`LU:293–315`) and the `Ĝ`
form; the route is the one checked exactly by `LU_M5/tools/pre_base.py` (PASS).

* `young_ab` / `young_top`: `w a b ≤ w²/(4δ) a² + δ b²` (one Young step against the dissipation, `δ > 0`);
* `young_merged`: the merged level-2 step for one column `x` with `c` items (`LU_PLAN` F-4, u_export decision (b)):
  `(Σ w_i) a b ≤ (Σ w_i)²/(4cδ') a² + cδ' b²`;
* `interp_young`: from `N₁² ≤ N₀N₂ + κ₂N₀²/2 + R` (interpolation with remainder `R`), for `Y ≥ 0`, `B_c > 0`:
  `Y N₁² ≤ B_c N₂² + (Y²/(4B_c) + Yκ₂/2) N₀² + Y R` (the `Ĝ_jj` formula, `LU:301`);
* `l4_foot`: from `X² ≤ X A + b_in X_in √F_in + b_out X_out √F_out` and `X_in² + X_out² ≤ X²`:
  `X ≤ A + √(b_in²F_in + b_out²F_out)` (`LU:303–306`, Cauchy–Schwarz in `ℝ²`);
* `foot_reserve`: `√(a² + b²) N ≤ δ_r N² + a²/(4δ_r) + b²/(4δ_r)` (one Young step with the reserve, `LU:308`);
* `sqrt_add_le`: `√(p + q) ≤ √p + √q` (the `N_r`, `r ≤ 3` feet, `LU:311`).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BN

open Real

theorem young_ab {w a b δ : ℝ} (hδ : 0 < δ) : w * a * b ≤ w ^ 2 / (4 * δ) * a ^ 2 + δ * b ^ 2 := by
  have h : 0 ≤ (w * a - 2 * δ * b) ^ 2 / (4 * δ) := div_nonneg (sq_nonneg _) (by positivity)
  have e : (w * a - 2 * δ * b) ^ 2 / (4 * δ) = w ^ 2 / (4 * δ) * a ^ 2 + δ * b ^ 2 - w * a * b := by
    field_simp; ring
  linarith

/-- The symmetric split `w a b ≤ w(a² + b²)/2` (`w ≥ 0`). -/
theorem young_half {w a b : ℝ} (hw : 0 ≤ w) : w * a * b ≤ w / 2 * a ^ 2 + w / 2 * b ^ 2 := by
  nlinarith [mul_nonneg hw (sq_nonneg (a - b))]

/-- The merged level-2 Young step for one column (`c ≥ 1` items, total weight `W = Σ w_i`). -/
theorem young_merged {W a b c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    W * a * b ≤ W ^ 2 / (4 * c * δ) * a ^ 2 + c * δ * b ^ 2 := by
  have := young_ab (w := W) (a := a) (b := b) (mul_pos hc hδ)
  simpa [mul_assoc] using this

theorem interp_young {N0 N1 N2 κ2 R Y Bc : ℝ} (hY : 0 ≤ Y) (hBc : 0 < Bc)
    (hI : N1 ^ 2 ≤ N0 * N2 + κ2 / 2 * N0 ^ 2 + R) :
    Y * N1 ^ 2 ≤ Bc * N2 ^ 2 + (Y ^ 2 / (4 * Bc) + Y * κ2 / 2) * N0 ^ 2 + Y * R := by
  have h1 := mul_le_mul_of_nonneg_left hI hY
  have h2 := young_ab (w := Y) (a := N0) (b := N2) hBc
  nlinarith

/-- `√(p + q) ≤ √p + √q` for `p, q ≥ 0`. -/
theorem sqrt_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : √(p + q) ≤ √p + √q := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_nonneg p, Real.sqrt_nonneg q,
    mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]

/-- Cauchy–Schwarz in `ℝ²`: `u₁v₁ + u₂v₂ ≤ √(u₁² + u₂²) √(v₁² + v₂²)`. -/
theorem cs2 (u1 u2 v1 v2 : ℝ) : u1 * v1 + u2 * v2 ≤ √(u1 ^ 2 + u2 ^ 2) * √(v1 ^ 2 + v2 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]

/-- **The `L⁴` bound with both feet** (`LU:303–306`): `X ≤ A + √(b_in²F_in + b_out²F_out)`. -/
theorem l4_foot {X A Xi Xo bi bo Fi Fo : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hFi : 0 ≤ Fi) (hFo : 0 ≤ Fo)
    (hsplit : Xi ^ 2 + Xo ^ 2 ≤ X ^ 2) (hL4 : X ^ 2 ≤ X * A + bi * Xi * √Fi + bo * Xo * √Fo) :
    X ≤ A + √(bi ^ 2 * Fi + bo ^ 2 * Fo) := by
  set S := √(bi ^ 2 * Fi + bo ^ 2 * Fo)
  have hcs : bi * Xi * √Fi + bo * Xo * √Fo ≤ X * S := by
    have h := cs2 Xi Xo (bi * √Fi) (bo * √Fo)
    have e : (bi * √Fi) ^ 2 + (bo * √Fo) ^ 2 = bi ^ 2 * Fi + bo ^ 2 * Fo := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hFi, Real.sq_sqrt hFo]
    rw [e] at h
    have hs : √(Xi ^ 2 + Xo ^ 2) ≤ X := by
      rw [Real.sqrt_le_left hX]; exact hsplit
    calc bi * Xi * √Fi + bo * Xo * √Fo = Xi * (bi * √Fi) + Xo * (bo * √Fo) := by ring
      _ ≤ √(Xi ^ 2 + Xo ^ 2) * S := h
      _ ≤ X * S := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  rcases hX.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : X * X ≤ X * (A + S) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- **The reserve step** (`LU:308`): `√(a² + b²) N ≤ δ N² + a²/(4δ) + b²/(4δ)`. -/
theorem foot_reserve {a b N δ : ℝ} (hδ : 0 < δ) :
    √(a ^ 2 + b ^ 2) * N ≤ δ * N ^ 2 + a ^ 2 / (4 * δ) + b ^ 2 / (4 * δ) := by
  have h := young_ab (w := 1) (a := √(a ^ 2 + b ^ 2)) (b := N) hδ
  rw [Real.sq_sqrt (by positivity)] at h
  have e : (1 : ℝ) ^ 2 / (4 * δ) * (a ^ 2 + b ^ 2) = a ^ 2 / (4 * δ) + b ^ 2 / (4 * δ) := by
    field_simp
  linarith

/-- The `N_r` (`r ≤ 3`) foot part: `w N √(c² F) ≤ w(δ N² + c² F/(4δ))`… in the chain's (looser) form
`w c N √F ≤ w c (δ N² + F/δ)` (`g_ghat.run_levels`: `fadd += w c δ`, `footw += w c/δ`). -/
theorem foot_lin {w c N F δ : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hF : 0 ≤ F) (hδ : 0 < δ) :
    w * c * N * √F ≤ w * c * δ * N ^ 2 + w * c / δ * F := by
  have h := young_ab (w := 1) (a := √F) (b := N) hδ
  rw [Real.sq_sqrt hF] at h
  have h2 : (1 : ℝ) ^ 2 / (4 * δ) * F ≤ F / δ := by
    rw [one_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hδ]; nlinarith
  have h3 : N * √F ≤ δ * N ^ 2 + F / δ := by nlinarith
  have hwc : 0 ≤ w * c := mul_nonneg hw hc
  have := mul_le_mul_of_nonneg_left h3 hwc
  calc w * c * N * √F = w * c * (N * √F) := by ring
    _ ≤ w * c * (δ * N ^ 2 + F / δ) := this
    _ = w * c * δ * N ^ 2 + w * c / δ * F := by ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BN.l4_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4_foot
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BN.interp_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_young
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BN.foot_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot_reserve
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BN.foot_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot_lin
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BN.young_merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms young_merged

end CWFlow.Hairclip.Step3.LemmaU.PU.BN
