import CWFlow.Hairclip.S1Ex.TailAnsatz

/-!
# S1Ex, far field (2): the barrier inequalities at a point

Records: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_T/LOG.md` §2 (hand proof), §3 (exact pre-check `tools/pre.py`).
`d = η − ε Y` is the deviation from the ansatz, `A = d₀ − d₁ + d₂`, `V = |d|² − A²/3`, `ρ = (μ₀/μ)¹⁶`, `t = 1/(3μ⁴)`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.S1Ex.Tail

/-- radius of the part orthogonal to `(1,−1,1)` (over `√6`) -/
def zt : ℝ := 809411 / 10 ^ 44
/-- radius of the component along `(1,−1,1)` -/
def al : ℝ := 64753 / 10 ^ 44
/-- radius of `q − σ` -/
def vr : ℝ := 92013 / 10 ^ 38
/-- bound of `|η_j|` -/
def HH : ℝ := 156407 / 10 ^ 22
/-- bound of `ε` -/
def eb : ℝ := 155628669731413737415527 / 10 ^ 40
/-- constant of the coupling with `q − σ` -/
def k0 : ℝ := 45 / 32 * vr * HH

/-- `V = |d|² − A²/3`. -/
def VV (d0 d1 d2 : ℝ) : ℝ := d0 ^ 2 + d1 ^ 2 + d2 ^ 2 - (d0 - d1 + d2) ^ 2 / 3

section point
variable {d0 d1 d2 ρ : ℝ}

theorem comp_le (hρ : 0 < ρ) (hV : VV d0 d1 d2 ≤ 6 * zt ^ 2 * ρ ^ 2) :
    |d0 - (d0 - d1 + d2) / 3| ≤ 2 * zt * ρ ∧ |d1 + (d0 - d1 + d2) / 3| ≤ 2 * zt * ρ ∧
      |d2 - (d0 - d1 + d2) / 3| ≤ 2 * zt * ρ ∧ |d0 - d2| ≤ 3.4642 * zt * ρ := by
  have hz : 0 < zt := by norm_num [zt]
  have hzr : 0 < zt * ρ := by positivity
  rw [VV] at hV
  refine ⟨abs_le_of_sq_le_sq ?_ (by positivity), abs_le_of_sq_le_sq ?_ (by positivity),
    abs_le_of_sq_le_sq ?_ (by positivity), abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · nlinarith [sq_nonneg (d1 + d2)]
  · nlinarith [sq_nonneg (d0 - d2)]
  · nlinarith [sq_nonneg (d0 + d1)]
  · nlinarith [sq_nonneg (d1 + (d0 - d1 + d2) / 3), sq_nonneg (zt * ρ)]

theorem dev_le (hρ : 0 < ρ) (hV : VV d0 d1 d2 ≤ 6 * zt ^ 2 * ρ ^ 2) (hA : |d0 - d1 + d2| ≤ 3 * al * ρ) :
    |d0| ≤ (al + 2 * zt) * ρ ∧ |d1| ≤ (al + 2 * zt) * ρ ∧ |d2| ≤ (al + 2 * zt) * ρ := by
  obtain ⟨h0, h1, h2, -⟩ := comp_le hρ hV
  simp only [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hA.1, hA.2]

/-- the barrier for `±A` -/
theorem A_pos {t g : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hV : VV d0 d1 d2 ≤ 6 * zt ^ 2 * ρ ^ 2)
    (hg : |g| ≤ k0 * t * ρ) : |t * (d0 - d2) / 4 - g| < 12 * al * t * ρ := by
  obtain ⟨-, -, -, h⟩ := comp_le hρ hV
  have hw : |t * (d0 - d2) / 4| ≤ t * (3.4642 * zt * ρ) / 4 := by
    rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  refine (abs_sub _ _).trans_lt ?_
  have hc : 3.4642 * zt / 4 + k0 < 12 * al := by norm_num [zt, k0, al, vr, HH]
  have htr : 0 < t * ρ := by positivity
  nlinarith [mul_lt_mul_of_pos_right hc htr]

/-- the numerical inequality behind `V_pos` -/
theorem num_V : ((t0 : ℚ) : ℝ) * (1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * (B : ℚ) * ((t0 : ℚ) : ℝ) ^ 22) <
    18 * zt + 48 * zt * ((t0 : ℚ) : ℝ) := by
  norm_num [zt, k0, al, vr, HH, eb, B, t0]

theorem cs3 (a b c x y z : ℝ) : (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

theorem cross_le (x z : ℝ) : -(0.58 * (x ^ 2 + (x + z) ^ 2 + z ^ 2)) ≤ (x - z) * (x + z) := by
  have h : (x - z) * (x + z) + 0.58 * (x ^ 2 + (x + z) ^ 2 + z ^ 2) =
      (0.93 * (x + z) + (x - z) / 1.86) ^ 2 + 0.0051 * (x + z) ^ 2 + 0.003284 / 3.4596 * (x - z) ^ 2 := by ring
  have h2 : 0 ≤ (x - z) * (x + z) + 0.58 * (x ^ 2 + (x + z) ^ 2 + z ^ 2) := by rw [h]; positivity
  linarith

/-- the barrier for `V` -/
theorem V_pos {t g ε t23 : ℝ} (ht : 0 < t) (ht0 : t ≤ (t0 : ℚ)) (hρ : 0 < ρ)
    (hV : VV d0 d1 d2 = 6 * zt ^ 2 * ρ ^ 2) (hA : |d0 - d1 + d2| ≤ 3 * al * ρ)
    (hg : |g| ≤ k0 * t * ρ) (hε : |ε| ≤ eb) (h23 : 0 ≤ t23) (h23' : t23 ≤ ((t0 : ℚ) : ℝ) ^ 22 * t * ρ) :
    0 < 2 * (d0 * (d0 + d1 + t * d0 / 4 + ε * ((r0 : ℚ) * t23)) + d1 * (d1 + d2 + ε * ((r1 : ℚ) * t23)) +
        d2 * (d2 - d0 - t * d2 / 4 - g + ε * ((r2 : ℚ) * t23))) -
      2 / 3 * (d0 - d1 + d2) * (t * (d0 - d2) / 4 - g) + 48 * zt ^ 2 * t * ρ ^ 2 := by
  obtain ⟨-, -, h2, hw⟩ := comp_le hρ hV.le
  have hz : 0 < zt := by norm_num [zt]
  have hal : 0 < al := by norm_num [al]
  have hk : 0 < k0 := by norm_num [k0, vr, HH]
  have heb : 0 < eb := by norm_num [eb]
  have hB : (0 : ℝ) < (B : ℚ) := by norm_num [B]
  have hT : (0 : ℝ) < ((t0 : ℚ) : ℝ) ^ 22 := by norm_num [t0]
  have hp : ((r0 : ℚ) : ℝ) - (r1 : ℚ) + (r2 : ℚ) = 0 := by exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) r_perp
  have hq : ((r0 : ℚ) : ℝ) ^ 2 + ((r1 : ℚ) : ℝ) ^ 2 + ((r2 : ℚ) : ℝ) ^ 2 ≤ ((B : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast r_sq
  generalize ((r0 : ℚ) : ℝ) = R0 at *
  generalize ((r1 : ℚ) : ℝ) = R1 at *
  generalize ((r2 : ℚ) : ℝ) = R2 at *
  have hnum := num_V
  generalize ((B : ℚ) : ℝ) = b at *
  generalize ((t0 : ℚ) : ℝ) = τ at *
  generalize τ ^ 22 = T at *
  obtain ⟨A, hAd⟩ : ∃ A, A = d0 - d1 + d2 := ⟨_, rfl⟩
  obtain ⟨v0, e0⟩ : ∃ v0, v0 = d0 - A / 3 := ⟨_, rfl⟩
  obtain ⟨v1, e1⟩ : ∃ v1, v1 = d1 + A / 3 := ⟨_, rfl⟩
  obtain ⟨v2, e2⟩ : ∃ v2, v2 = d2 - A / 3 := ⟨_, rfl⟩
  have hv1 : v1 = v0 + v2 := by rw [e0, e1, e2, hAd]; ring
  have hR1 : R1 = R0 + R2 := by linarith
  have hVV : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 6 * zt ^ 2 * ρ ^ 2 := by
    rw [← hV, VV, e0, e1, e2, hAd]; ring
  rw [← hAd, ← e2] at h2
  rw [← hAd] at hA
  -- the four bounds
  have b1 : -(0.58 * (6 * zt ^ 2 * ρ ^ 2)) ≤ (v0 - v2) * v1 := by
    rw [← hVV, hv1]; exact cross_le v0 v2
  have hw' : v0 - v2 = d0 - d2 := by rw [e0, e2]; ring
  have b2 : |(v0 - v2) * (A / 3)| ≤ 3.4642 * zt * ρ * (al * ρ) := by
    rw [abs_mul, hw']
    have : |A / 3| ≤ al * ρ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    gcongr
  have b3 : |v2 * g| ≤ 2 * zt * ρ * (k0 * t * ρ) := by rw [abs_mul]; gcongr
  have b4 : |R0 * v0 + R1 * v1 + R2 * v2| ≤ 2.4495 * b * zt * ρ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have cs : (R0 * v0 + R1 * v1 + R2 * v2) ^ 2 ≤ (R0 ^ 2 + R1 ^ 2 + R2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) :=
      cs3 _ _ _ _ _ _
    have hX : 0 ≤ b ^ 2 * (zt ^ 2 * ρ ^ 2) := by positivity
    calc _ ≤ _ := cs
      _ ≤ b ^ 2 * (6 * zt ^ 2 * ρ ^ 2) := by rw [hVV]; gcongr
      _ = 6 * (b ^ 2 * (zt ^ 2 * ρ ^ 2)) := by ring
      _ ≤ 2.4495 ^ 2 * (b ^ 2 * (zt ^ 2 * ρ ^ 2)) := by gcongr; norm_num
      _ = _ := by ring
  have b5 : |ε * (R0 * v0 + R1 * v1 + R2 * v2) * t23| ≤ eb * (2.4495 * b * zt * ρ) * (T * t * ρ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h23]; gcongr
  have key : 2 * (d0 * (d0 + d1 + t * d0 / 4 + ε * (R0 * t23)) + d1 * (d1 + d2 + ε * (R1 * t23)) +
        d2 * (d2 - d0 - t * d2 / 4 - g + ε * (R2 * t23))) -
      2 / 3 * (d0 - d1 + d2) * (t * (d0 - d2) / 4 - g) =
      3 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) + t / 2 * ((v0 - v2) * v1 + (v0 - v2) * (A / 3)) - 2 * (v2 * g) +
        2 * (ε * (R0 * v0 + R1 * v1 + R2 * v2) * t23) := by
    rw [e0, e1, e2, hAd, hR1]; ring
  rw [key, hVV]
  have c2 := (abs_le.1 b2).1
  have c3 := (abs_le.1 b3).2
  have c5 := (abs_le.1 b5).1
  have c12 : t / 2 * (-(0.58 * (6 * zt ^ 2 * ρ ^ 2)) - 3.4642 * zt * ρ * (al * ρ)) ≤
      t / 2 * ((v0 - v2) * v1 + (v0 - v2) * (A / 3)) := by
    gcongr; linarith
  have hS : 0 < 1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * b * T := by positivity
  have fin : 0 < zt * ρ ^ 2 * (18 * zt + 48 * zt * t - t * (1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * b * T)) := by
    have : 0 < 18 * zt + 48 * zt * t - t * (1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * b * T) := by
      generalize 1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * b * T = Q at *
      have hτ : 0 < τ := ht.trans_le ht0
      have h1 : 0 ≤ (τ - t) * (18 * zt) := mul_nonneg (sub_nonneg.2 ht0) (by positivity)
      have h2 : 0 < t * (18 * zt + 48 * zt * τ - τ * Q) := mul_pos ht (by linarith)
      have h3 : 0 < τ * (18 * zt + 48 * zt * t - t * Q) := by linarith
      exact pos_of_mul_pos_right h3 hτ.le
    positivity
  have expand : zt * ρ ^ 2 * (18 * zt + 48 * zt * t - t * (1.74 * zt + 1.7321 * al + 4 * k0 + 4.899 * eb * b * T)) =
      3 * (6 * zt ^ 2 * ρ ^ 2) + t / 2 * (-(0.58 * (6 * zt ^ 2 * ρ ^ 2)) - 3.4642 * zt * ρ * (al * ρ)) -
        2 * (2 * zt * ρ * (k0 * t * ρ)) - 2 * (eb * (2.4495 * b * zt * ρ) * (T * t * ρ)) + 48 * zt ^ 2 * t * ρ ^ 2 := by
    ring
  linarith

end point

/-- `|η| ≤ H` from `|η − ε Y| ≤ (α + 2ζ) ρ`, `|Y| ≤ Yb`, `ρ ≤ 1` -/
theorem eta_le {x ε y ρ : ℝ} (hρ1 : ρ ≤ 1) (h : |x - ε * y| ≤ (al + 2 * zt) * ρ) (hε : |ε| ≤ eb)
    (hy : |y| ≤ (Yb : ℚ)) : |x| ≤ HH := by
  have hc : 0 < al + 2 * zt := by norm_num [al, zt]
  have h1 : |ε * y| ≤ eb * (Yb : ℚ) := by
    rw [abs_mul]; gcongr
    exact (abs_nonneg _).trans hε
  have h2 : |x| ≤ |x - ε * y| + |ε * y| := by simpa using abs_add_le (x - ε * y) (ε * y)
  have h3 : eb * (Yb : ℚ) + (al + 2 * zt) ≤ HH := by norm_num [eb, Yb, al, zt, HH]
  nlinarith

/-- the barrier for `±(q − σ)` -/
theorem r_pos {μ e x y : ℝ} (hμ : 15 / 8 ≤ μ) (he : 0 < e) (hx : |x| ≤ HH) (hy : |y| ≤ HH) :
    |48 * μ ^ 2 * (15 / 8) ^ 2 * (x * y) * e ^ 2| < 24 * μ ^ 3 * vr * e ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hH : 0 < HH := by norm_num [HH]
  have hxy : |x * y| ≤ HH * HH := by rw [abs_mul]; gcongr
  have hv : 48 * (15 / 8) ^ 2 * (HH * HH) < 24 * (15 / 8) * vr := by norm_num [HH, vr]
  have hv0 : 0 < vr := by norm_num [vr]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < e ^ 2), abs_of_pos (by positivity : 0 < 48 * μ ^ 2 * (15 / 8) ^ 2)]
  calc _ ≤ 48 * μ ^ 2 * (15 / 8) ^ 2 * (HH * HH) * e ^ 2 := by gcongr
    _ = μ ^ 2 * e ^ 2 * (48 * (15 / 8) ^ 2 * (HH * HH)) := by ring
    _ < μ ^ 2 * e ^ 2 * (24 * (15 / 8) * vr) := by gcongr
    _ ≤ μ ^ 2 * e ^ 2 * (24 * μ * vr) := by gcongr
    _ = _ := by ring

/-- `e^{−2(s−s₀)} ≤ (μ₀/μ)¹⁷`, `s = 3μ⁴` -/
theorem exp_decay {μ : ℝ} (hμ : 15 / 8 ≤ μ) :
    Real.exp (-(3 * μ ^ 4 - 3 * (15 / 8) ^ 4)) ^ 2 ≤ (15 / 8 / μ) ^ 17 := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = μ / (15 / 8) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by norm_num)]; linarith
  have hx0 : 0 < x := by linarith
  have hm : μ = 15 / 8 * x := by rw [hx]; ring
  have e1 : 15 / 8 / μ = x⁻¹ := by rw [hm]; field_simp
  have h1 : Real.exp (-(x - 1)) ≤ x⁻¹ := by
    rw [Real.exp_neg]
    gcongr
    linarith [Real.add_one_le_exp (x - 1)]
  have hx4 : 4 * (x - 1) ≤ x ^ 4 - 1 := by nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by positivity : 0 ≤ x ^ 2 + 2 * x + 3)]
  rw [e1, ← Real.exp_nat_mul]
  calc _ ≤ Real.exp (((17 : ℕ) : ℝ) * (-(x - 1))) := by
        apply Real.exp_le_exp.2
        rw [hm]; push_cast; nlinarith
    _ = Real.exp (-(x - 1)) ^ 17 := Real.exp_nat_mul _ _
    _ ≤ _ := by gcongr

/-- the coupling with `q − σ` -/
theorem g_le {μ x r : ℝ} (hμ : 15 / 8 ≤ μ) (hx : |x| ≤ HH)
    (hr : |r| ≤ vr * Real.exp (-(3 * μ ^ 4 - 3 * (15 / 8) ^ 4)) ^ 2) :
    |r * x / (4 * μ ^ 3)| ≤ k0 * (1 / (3 * μ ^ 4)) * (15 / 8 / μ) ^ 16 := by
  have hμ0 : 0 < μ := by linarith
  have hv0 : 0 < vr := by norm_num [vr]
  have hH : 0 < HH := by norm_num [HH]
  have h := hr.trans (mul_le_mul_of_nonneg_left (exp_decay hμ) hv0.le)
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * μ ^ 3)]
  calc _ ≤ vr * (15 / 8 / μ) ^ 17 * HH / (4 * μ ^ 3) := by gcongr
    _ = _ := by rw [k0]; field_simp; ring

/-- `t²³ ≤ t₀²² t (μ₀/μ)¹⁶` -/
theorem t23_le {μ : ℝ} (hμ : 15 / 8 ≤ μ) :
    (1 / (3 * μ ^ 4)) ^ 23 ≤ ((t0 : ℚ) : ℝ) ^ 22 * (1 / (3 * μ ^ 4)) * (15 / 8 / μ) ^ 16 := by
  have hμ0 : 0 < μ := by linarith
  have hθ : 15 / 8 / μ ≤ 1 := by rw [div_le_one hμ0]; exact hμ
  have hθ0 : 0 < 15 / 8 / μ := by positivity
  have e1 : 1 / (3 * μ ^ 4) = ((t0 : ℚ) : ℝ) * (15 / 8 / μ) ^ 4 := by
    rw [t0]; push_cast; field_simp; norm_num
  have hT : (0 : ℝ) < ((t0 : ℚ) : ℝ) := by norm_num [t0]
  have h2 : ((15 / 8 / μ) ^ 4) ^ 22 ≤ (15 / 8 / μ) ^ 16 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hθ0.le hθ (by norm_num)
  calc (1 / (3 * μ ^ 4)) ^ 23 = (1 / (3 * μ ^ 4)) ^ 22 * (1 / (3 * μ ^ 4)) := by ring
    _ = ((t0 : ℚ) : ℝ) ^ 22 * ((15 / 8 / μ) ^ 4) ^ 22 * (1 / (3 * μ ^ 4)) := by rw [e1]; ring
    _ ≤ ((t0 : ℚ) : ℝ) ^ 22 * (15 / 8 / μ) ^ 16 * (1 / (3 * μ ^ 4)) := by gcongr
    _ = _ := by ring

end CWFlow.Hairclip.S1Ex.Tail

/-- info: 'CWFlow.Hairclip.S1Ex.Tail.V_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.V_pos
/-- info: 'CWFlow.Hairclip.S1Ex.Tail.t23_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.t23_le
