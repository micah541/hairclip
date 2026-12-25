import CWFlow.Hairclip.P2.Defs

/-!
# P2K: the outer zone `x ≥ 35` — the `4 × 4` matrix inequality from one scalar inequality

Entries `A = N_aa, B = N_ab, D = N_bb, E = N_aV, F = 3/7 = N_VV, G = N_aG, H = N_GG`; `N_bV = N_bG = N_VG = 0`.
-/

noncomputable section

namespace CWFlow.Hairclip.P2K

/-- Sum of squares: Schur complements in `b`, `V`, `G`. -/
theorem quad4 {A B D E F G H a b v g β ε γ : ℝ} (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hB : B ^ 2 ≤ β * D) (hE : E ^ 2 ≤ ε * F)
    (hG : G ^ 2 ≤ γ * H) (hA : β + ε + γ ≤ A) :
    0 ≤ A * a ^ 2 + 2 * B * a * b + D * b ^ 2 + 2 * E * a * v + F * v ^ 2 + 2 * G * a * g + H * g ^ 2 := by
  have k : ∀ {P Q R t y : ℝ}, 0 < R → P ^ 2 ≤ Q * R → 0 ≤ Q * a ^ 2 + 2 * P * a * y + R * y ^ 2 := by
    intro P Q R t y hR h
    have h1 : 0 ≤ R * (Q * a ^ 2 + 2 * P * a * y + R * y ^ 2) := by
      nlinarith [sq_nonneg (P * a + R * y), mul_le_mul_of_nonneg_right h (sq_nonneg a)]
    exact nonneg_of_mul_nonneg_right h1 hR
  have h1 := k (t := 0) (y := b) hD hB
  have h2 := k (t := 0) (y := v) hF hE
  have h3 := k (t := 0) (y := g) hH hG
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg a)]

theorem budD {z b1 b2 : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 35) (p1 : 3 / 50 - 1 / 10 ^ 9 ≤ b1) (q1 : -(1 / 20) - 1 / 10 ^ 9 ≤ b2)
    (q2 : b2 ≤ -(1 / 20) + 1 / 10 ^ 9) : 9407 / 100000 ≤ b2 * (-(5 / 2 * z)) + 2 * b1 - 2 * (b2 - 5 / 2 * z) ^ 2 := by
  have e : b2 * (-(5 / 2 * z)) + 2 * b1 - 2 * (b2 - 5 / 2 * z) ^ 2 = 2 * b1 + 15 / 2 * (z * b2) - 2 * b2 ^ 2 - 25 / 2 * z ^ 2 := by ring
  have h1 : z * b2 ≥ 1 / 35 * (-(1 / 20) - 1 / 10 ^ 9) := by nlinarith
  have h2 : b2 ^ 2 ≤ (1 / 20 + 1 / 10 ^ 9) ^ 2 := by nlinarith
  have h3 : z ^ 2 ≤ (1 / 35) ^ 2 := pow_le_pow_left₀ hz0 hz 2
  rw [e]
  norm_num at h1 h2 h3 p1 ⊢
  linarith

theorem budB {z b1 b2 Sa : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 35) (p1 : 0 ≤ b1) (p2 : b1 ≤ 600001 / 10000000) (q1 : -(500001 / 10000000) ≤ b2)
    (q2 : b2 ≤ 0) (S0 : 0 ≤ Sa) (S1 : Sa ≤ 51395 / 10000000) :
    0 ≤ b1 * (-(5 / 2 * z)) - 2 * (b1 + Sa) * (b2 - 5 / 2 * z) ∧
      b1 * (-(5 / 2 * z)) - 2 * (b1 + Sa) * (b2 - 5 / 2 * z) ≤ 1154 / 100000 := by
  have e : b1 * (-(5 / 2 * z)) - 2 * (b1 + Sa) * (b2 - 5 / 2 * z) = 5 / 2 * (z * b1) + 2 * (b1 * (-b2)) + 2 * (Sa * (5 / 2 * z - b2)) := by ring
  have h1 := mul_nonneg hz0 p1
  have h2 := mul_nonneg p1 (neg_nonneg.2 q2)
  have m0 : 0 ≤ 5 / 2 * z - b2 := by linarith
  have h3 := mul_nonneg S0 m0
  have h4 := mul_le_mul hz p2 p1 (by norm_num)
  have h5 := mul_le_mul p2 (neg_le.1 q1) (neg_nonneg.2 q2) (by norm_num)
  have h6 := mul_le_mul S1 (show 5 / 2 * z - b2 ≤ 1214287 / 10000000 by linarith) m0 (by norm_num)
  norm_num at h4 h5 h6
  rw [e]
  constructor <;> linarith

theorem budE {k x3 : ℝ} (hk : |k| ≤ 7 / 125) (h3 : |x3| ≤ 3 / 1000) : (-k - 2 / 7 * x3) ^ 2 ≤ 755 / 100000 * (3 / 7) := by
  obtain ⟨r1, r2⟩ := abs_le.1 hk
  obtain ⟨t1, t2⟩ := abs_le.1 h3
  have : |-k - 2 / 7 * x3| ≤ 7 / 125 + 2 / 7 * (3 / 1000) := by rw [abs_le]; constructor <;> linarith
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)

theorem budA {z c Q k k1 k2 b1 Sa : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 35) (hc : 1 / 4 ≤ c) (hQ : Q ≤ 17 / 25) (hkk : |k * k2| ≤ 1 / 100000)
    (p1 : 0 ≤ b1) (p2 : b1 ≤ 600001 / 10000000) (S0 : 0 ≤ Sa) (S1 : Sa ≤ 51395 / 10000000) :
    142 / 100000 + 755 / 100000 + 855475 / 10000000 ≤ -(c - k1 ^ 2) / 2 + 5 / 4 * (c - Q * z) + 2 * k * k2 - 3 / 50 - 2 * (b1 + Sa) ^ 2 := by
  have hQz : Q * z ≤ 17 / 25 * (1 / 35) := mul_le_mul hQ hz hz0 (by norm_num)
  have hs2 : (b1 + Sa) ^ 2 ≤ (651396 / 10000000) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have u1 := (abs_le.1 hkk).1
  have := sq_nonneg k1
  norm_num at hQz hs2
  linarith

theorem budS {z k Sa : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 35) (hk : |k| ≤ 7 / 125) (hS : Sa = (35 / 4 * z ^ 2 + k ^ 2) / 2) :
    0 ≤ Sa ∧ Sa ≤ 51395 / 10000000 := by
  have h1 : k ^ 2 ≤ (7 / 125) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  have h2 : z ^ 2 ≤ (1 / 35) ^ 2 := pow_le_pow_left₀ hz0 hz 2
  norm_num at h1 h2
  exact ⟨by rw [hS]; positivity, by rw [hS]; linarith⟩

/-- info: 'CWFlow.Hairclip.P2K.budA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms budA

end CWFlow.Hairclip.P2K
