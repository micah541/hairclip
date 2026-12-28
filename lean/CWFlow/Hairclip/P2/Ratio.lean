import CWFlow.Hairclip.Prelude

/-!
# P2: the ratio lemma (unit P2L1, KC8; `P2NEW/PROOF_v2.md` Lemma 6.2)

`M_a² ≤ M_{a-1} M_{a+1} + s_a M_{a-1} M_a` for `a = 3, 4, 5` gives, for every `r > 0`, a bound of `M₅, M₄, M₃` by the next norm divided by `r`
and `M₂`.
-/

open Real

namespace CWFlow.Hairclip.P2

/-- One step: `b² ≤ a c + s a b`, `c ≤ q b` give `b ≤ (q + s) a`. -/
theorem ratio_step {a b c s q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hs : 0 ≤ s) (h : b ^ 2 ≤ a * c + s * a * b) (hc : c ≤ q * b) :
    b ≤ (q + s) * a := by
  rcases hb.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h1 := mul_le_mul_of_nonneg_left hc ha
    have h2 : b * b ≤ (q + s) * a * b := by nlinarith
    exact le_of_mul_le_mul_right h2 h0

variable {M2 M3 M4 M5 M6 s3 s4 s5 r : ℝ}

theorem ratio3 (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (hs3 : 0 ≤ s3) (hr : 0 < r) (e3 : M3 ^ 2 ≤ M2 * M4 + s3 * M2 * M3) :
    M3 ≤ M4 / r + (r + s3) * M2 := by
  rcases le_total (r * M3) M4 with h | h
  · have h5 : M3 ≤ M4 / r := by rw [le_div_iff₀ hr]; linarith
    have := mul_nonneg (add_nonneg hr.le hs3) h2
    linarith
  · have := ratio_step h2 h3 hr.le hs3 e3 h
    have := div_nonneg h4 hr.le
    linarith

theorem ratio4 (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4) (hr : 0 < r)
    (e3 : M3 ^ 2 ≤ M2 * M4 + s3 * M2 * M3) (e4 : M4 ^ 2 ≤ M3 * M5 + s4 * M3 * M4) :
    M4 ≤ M5 / r + (r + s3 + s4) * (r + s4) * M2 := by
  rcases le_total (r * M4) M5 with h | h
  · have h6 : M4 ≤ M5 / r := by rw [le_div_iff₀ hr]; linarith
    have : 0 ≤ (r + s3 + s4) * (r + s4) * M2 := by positivity
    linarith
  · have a := ratio_step h3 h4 hr.le hs4 e4 h
    have b := ratio_step h2 h3 (add_nonneg hr.le hs4) hs3 e3 a
    have c := mul_le_mul_of_nonneg_left b (add_nonneg hr.le hs4)
    have := div_nonneg h5 hr.le
    have e : (r + s4) * ((r + s4 + s3) * M2) = (r + s3 + s4) * (r + s4) * M2 := by ring
    linarith

/-- **KC8.** -/
theorem ratio5 (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5) (h6 : 0 ≤ M6) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4) (hs5 : 0 ≤ s5)
    (hr : 0 < r) (e3 : M3 ^ 2 ≤ M2 * M4 + s3 * M2 * M3) (e4 : M4 ^ 2 ≤ M3 * M5 + s4 * M3 * M4) (e5 : M5 ^ 2 ≤ M4 * M6 + s5 * M4 * M5) :
    M5 ≤ M6 / r + (r + s3 + s4 + s5) * (r + s4 + s5) * (r + s5) * M2 := by
  rcases le_total (r * M5) M6 with h | h
  · have h7 : M5 ≤ M6 / r := by rw [le_div_iff₀ hr]; linarith
    have : 0 ≤ (r + s3 + s4 + s5) * (r + s4 + s5) * (r + s5) * M2 := by positivity
    linarith
  · have a := ratio_step h4 h5 hr.le hs5 e5 h
    have b := ratio_step h3 h4 (add_nonneg hr.le hs5) hs4 e4 a
    have d := ratio_step h2 h3 (by positivity) hs3 e3 b
    have q5 : 0 ≤ r + s5 := by positivity
    have q4 : 0 ≤ r + s5 + s4 := by positivity
    have c : M5 ≤ (r + s5) * ((r + s5 + s4) * ((r + s5 + s4 + s3) * M2)) :=
      a.trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left d q4)) q5)
    have := div_nonneg h6 hr.le
    have e : (r + s5) * ((r + s5 + s4) * ((r + s5 + s4 + s3) * M2)) = (r + s3 + s4 + s5) * (r + s4 + s5) * (r + s5) * M2 := by ring
    linarith

/-- info: 'CWFlow.Hairclip.P2.ratio5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ratio5

end CWFlow.Hairclip.P2
