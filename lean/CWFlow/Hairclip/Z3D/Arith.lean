import CWFlow.Hairclip.H6.Numbers
import CWFlow.Hairclip.Zone3V2.Strip

/-!
# D5A Wave 1, U0/Arith: sharp elementary bounds for Zone III

Supports D5A units `U4`–`U8`:
* `tanAdd_sharp`: `tan(arctan s + d) ≤ (s + d/(1 - d²/2)) / (1 - s·d/(1 - d²/2))`, avoiding the `s·d²/2` loss of
  `H6.tanAdd_bounds` (required for `boxIII.b0 ≤ 0.10032` under `H6.devC`, `U0b`);
* `arctan_add_lt_pi_div_two`, `tanAdd_mono`;
* `ell1_ge_sharp`: `(0.4054651 : ℝ) ≤ LemmaU.ell1` (`Real.exp_bound` at order 12);
* `log_le_of_taylor`: `Real.log x ≤ q` from `x ≤ ∑_{k < n} q^k / k!` (`Real.sum_le_exp_of_nonneg`);
* `rpow_pExp_cert_rat`, `Uprof_cert_rat`: rational `pExp = 5123/5000` certificates (`a^123 * 10^(5000*k) ≤ m^5000 * b^123`);
* `sob_H3_le`, `p52`, `p52_le`, `rpow14_le`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open Step3 H6

/-! ### Sharp `tan(arctan s + d)` and monotonicity -/

theorem tanAdd_sharp {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : 0 < 1 - d ^ 2 / 2) (hD : 0 < 1 - s * (d / (1 - d ^ 2 / 2))) :
    0 ≤ tanAdd s d ∧ tanAdd s d ≤ (s + d / (1 - d ^ 2 / 2)) / (1 - s * (d / (1 - d ^ 2 / 2))) := by
  have hr : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsin : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.two_le_pi])
  have hsin' : Real.sin d ≤ d := Real.sin_le hd
  have hcos : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have hcos0 : 0 < Real.cos d := lt_of_lt_of_le hc hcos
  set tu := d / (1 - d ^ 2 / 2) with htu
  have htu0 : 0 ≤ tu := div_nonneg hd hc.le
  have htu_eq : (1 - d ^ 2 / 2) * tu = d := mul_div_cancel₀ d hc.ne'
  have hctu : Real.sin d ≤ Real.cos d * tu := by
    have : d ≤ Real.cos d * tu := by
      calc d = (1 - d ^ 2 / 2) * tu := htu_eq.symm
        _ ≤ Real.cos d * tu := mul_le_mul_of_nonneg_right hcos htu0
    exact hsin'.trans this
  have hden0 : 0 < Real.cos d - s * Real.sin d := by
    have h1 : 0 < Real.cos d * (1 - s * tu) := mul_pos hcos0 hD
    have h2 : s * Real.sin d ≤ s * (Real.cos d * tu) := mul_le_mul_of_nonneg_left hctu hs
    linarith
  have key : tanAdd s d = (s * Real.cos d + Real.sin d) / (Real.cos d - s * Real.sin d) := by
    unfold tanAdd
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan]
    have e1 : s / √(1 + s ^ 2) * Real.cos d + 1 / √(1 + s ^ 2) * Real.sin d =
        (s * Real.cos d + Real.sin d) / √(1 + s ^ 2) := by field_simp
    have e2 : 1 / √(1 + s ^ 2) * Real.cos d - s / √(1 + s ^ 2) * Real.sin d =
        (Real.cos d - s * Real.sin d) / √(1 + s ^ 2) := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hr.ne']
  have hnum0 : 0 ≤ s * Real.cos d + Real.sin d := by positivity
  rw [key]
  refine ⟨div_nonneg hnum0 hden0.le, ?_⟩
  rw [div_le_div_iff₀ hden0 hD]
  have hdiff : (s * Real.cos d + Real.sin d) * (1 - s * tu) - (s + tu) * (Real.cos d - s * Real.sin d) =
      (1 + s ^ 2) * (Real.sin d - Real.cos d * tu) := by ring
  have hneg : (1 + s ^ 2) * (Real.sin d - Real.cos d * tu) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

theorem arctan_add_lt_pi_div_two {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : 0 < 1 - d ^ 2 / 2) (hD : 0 < 1 - s * (d / (1 - d ^ 2 / 2))) :
    Real.arctan s + d < π / 2 := by
  have hr : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcos : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have hcos0 : 0 < Real.cos d := lt_of_lt_of_le hc hcos
  have hsin' : Real.sin d ≤ d := Real.sin_le hd
  have hctu : Real.sin d ≤ Real.cos d * (d / (1 - d ^ 2 / 2)) :=
    hsin'.trans (by
      calc d = (1 - d ^ 2 / 2) * (d / (1 - d ^ 2 / 2)) := (mul_div_cancel₀ d hc.ne').symm
        _ ≤ Real.cos d * (d / (1 - d ^ 2 / 2)) := mul_le_mul_of_nonneg_right hcos (div_nonneg hd hc.le))
  have hden0 : 0 < Real.cos d - s * Real.sin d := by
    have h1 : 0 < Real.cos d * (1 - s * (d / (1 - d ^ 2 / 2))) := mul_pos hcos0 hD
    have h2 : s * Real.sin d ≤ s * (Real.cos d * (d / (1 - d ^ 2 / 2))) := mul_le_mul_of_nonneg_left hctu hs
    linarith
  have hcos_sum : 0 < Real.cos (Real.arctan s + d) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    have e : 1 / √(1 + s ^ 2) * Real.cos d - s / √(1 + s ^ 2) * Real.sin d =
        (Real.cos d - s * Real.sin d) / √(1 + s ^ 2) := by field_simp
    rw [e]
    exact div_pos hden0 hr
  have hx0 : 0 ≤ Real.arctan s + d := by
    have : 0 ≤ Real.arctan s := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hs
    linarith
  have hxpi : Real.arctan s + d ≤ π := by linarith [Real.arctan_lt_pi_div_two s, Real.two_le_pi]
  by_contra hge
  push Not at hge
  have hc_le : Real.cos (Real.arctan s + d) ≤ Real.cos (π / 2) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hx0, hxpi⟩ hge
  rw [Real.cos_pi_div_two] at hc_le
  linarith

theorem tanAdd_mono {s₁ s₂ d₁ d₂ : ℝ} (hs1 : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hd1 : 0 ≤ d₁) (hd : d₁ ≤ d₂)
    (hlt : Real.arctan s₂ + d₂ < π / 2) :
    tanAdd s₁ d₁ ≤ tanAdd s₂ d₂ := by
  have ha1 : 0 ≤ Real.arctan s₁ := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hs1
  have ha : Real.arctan s₁ ≤ Real.arctan s₂ := Real.arctan_strictMono.monotone hs
  have hmem1 : Real.arctan s₁ + d₁ ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hmem2 : Real.arctan s₂ + d₂ ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], hlt⟩
  unfold tanAdd
  exact Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 (by linarith)

/-! ### Logarithm & `rpow` certificates -/

/-- `0.4054651 ≤ ln(3/2)` via `Real.exp_bound` at degree 12 (for `(H3)` continuous windows). -/
theorem ell1_ge_sharp : (0.4054651 : ℝ) ≤ Step3.ell1 := by
  unfold Step3.ell1
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := 0.4054651) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 12) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢
  linarith

/-- `ln x ≤ q` for `x > 0`, `q ≥ 0` from a Taylor partial sum `x ≤ ∑_{k < n} q^k / k!`. -/
theorem log_le_of_taylor {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (n : ℕ)
    (h : x ≤ ∑ k ∈ Finset.range n, q ^ k / k.factorial) : Real.log x ≤ q :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hq n))

/-- Rational `pExp = 5123/5000` certificate: `(a/b)^pExp ≤ (a/b) * (m/10^k)` from `a^123 * 10^(5000*k) ≤ m^5000 * b^123`. -/
theorem rpow_pExp_cert_rat {a b m k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 123 * 10 ^ (5000 * k) ≤ m ^ 5000 * b ^ 123) :
    ((a : ℝ) / b) ^ pExp ≤ ((a : ℝ) / b) * ((m : ℝ) / 10 ^ k) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hc : ((a : ℝ) / b) ^ 123 ≤ ((m : ℝ) / 10 ^ k) ^ 5000 := by
    have h' : ((a ^ 123 * 10 ^ (5000 * k) : ℕ) : ℝ) ≤ ((m ^ 5000 * b ^ 123 : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hb' 123) (by positivity), ← pow_mul, mul_comm k 5000]
    linarith
  exact Zone3V2.rpow_pExp_le_of (div_pos ha' hb') (by positivity) hc

/-- `U(α₁, a/b) ≤ c_U α₁ ((a/b) * (m/10^k))` from natural-number `decide +kernel` certificate. -/
theorem Uprof_cert_rat {a b m k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 123 * 10 ^ (5000 * k) ≤ m ^ 5000 * b ^ 123) :
    Uprof alpha1 ((a : ℝ) / b) ≤ cU * alpha1 * (((a : ℝ) / b) * ((m : ℝ) / 10 ^ k)) := by
  unfold Uprof
  exact mul_le_mul_of_nonneg_left (rpow_pExp_cert_rat ha hb h) (by norm_num [cU, alpha1])

/-! ### `(H3)` Sobolev numeric wrapper & fractional-power helpers -/

/-- The `(H3)` window Sobolev bound `√(W/28 · t₀ / ℓ₁ + 2 √(W/28 · t₀ · (W/28 · t₁))) ≤ r`. -/
theorem sob_H3_le {W t0 t1 s r : ℝ} (hW : 0 ≤ W) (ht0 : 0 ≤ t0) (_ht1 : 0 ≤ t1)
    (hs0 : 0 ≤ s) (hs : t0 * t1 ≤ s ^ 2) (hr0 : 0 ≤ r)
    (hr : W / 28 * t0 / 0.4054651 + 2 * (W / 28 * s) ≤ r ^ 2) :
    √(W / 28 * t0 / Step3.ell1 + 2 * √(W / 28 * t0 * (W / 28 * t1))) ≤ r := by
  have hi : √(W / 28 * t0 * (W / 28 * t1)) ≤ W / 28 * s := by
    apply sqrt_le_q (by positivity)
    have e : W / 28 * t0 * (W / 28 * t1) = (W / 28) ^ 2 * (t0 * t1) := by ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hdiv : W / 28 * t0 / Step3.ell1 ≤ W / 28 * t0 / 0.4054651 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ell1_ge_sharp
  exact sqrt_le_q hr0 (by linarith)

def p52 (x : ℝ) : ℝ := x ^ 2 * √x

theorem p52_nonneg {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ p52 x := by unfold p52; positivity

theorem p52_le {x y : ℝ} (_hx : 0 ≤ x) (h : √x ≤ y) : p52 x ≤ x ^ 2 * y := by
  unfold p52; exact mul_le_mul_of_nonneg_left h (sq_nonneg x)

theorem rpow14_le {x q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (h1 : x ≤ q1 ^ 2) (h2 : q1 ≤ q2 ^ 2) :
    √(√x) ≤ q2 :=
  (Real.sqrt_le_sqrt (sqrt_le_q hq1 h1)).trans (sqrt_le_q hq2 h2)

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.tanAdd_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tanAdd_sharp

/-- info: 'CWFlow.Hairclip.Glue.Z3D.arctan_add_lt_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arctan_add_lt_pi_div_two

/-- info: 'CWFlow.Hairclip.Glue.Z3D.tanAdd_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tanAdd_mono

/-- info: 'CWFlow.Hairclip.Glue.Z3D.ell1_ge_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ell1_ge_sharp

/-- info: 'CWFlow.Hairclip.Glue.Z3D.log_le_of_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log_le_of_taylor

/-- info: 'CWFlow.Hairclip.Glue.Z3D.Uprof_cert_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uprof_cert_rat

/-- info: 'CWFlow.Hairclip.Glue.Z3D.sob_H3_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sob_H3_le

end CWFlow.Hairclip.Glue.Z3D
