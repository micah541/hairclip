import CWFlow.Hairclip.Redux.StepFn

/-!
# REDUX, review R_LEAN23 F-2: `∫ w Λ(α,·)² ≤ (Cα)²`, `∫|Λ(α,·)| ≤ C|α|`, `|∫ w Λ₀Λ₁| ≤ C α²` from fixed functions

`Λ(α,x) = α(L(x) + r(α,x))` with `|r| ≤ A·M(x)` for `|α| ≤ A`: `L = ∂_αΛ(0,·)` and `M ≥ ½ sup|∂²_αΛ|` (a step function).
The finite data: the integrals of `wL²` (of `|L|`, of `wL₀L₁`) and of `wM²` (of `M`). This is the evaluation of
`S1LINK/scripts/nl0.py lin, sl` (Minkowski) with the hand step in Lean.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Redux

variable {w F L M L' M' F' : ℝ → ℝ} {a b α A : ℝ}

/-- Monotonicity where the left side need not be integrable. -/
theorem int_le_of_ae {f g : ℝ → ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) (hg0 : ∀ᵐ x, x ∈ Ioc a b → 0 ≤ g x)
    (h : ∀ᵐ x, x ∈ Ioc a b → f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_of_le hab]
  by_cases hf : IntegrableOn f (Ioc a b)
  · exact setIntegral_mono_ae_restrict hf hg.1 ((ae_restrict_iff' measurableSet_Ioc).2 h)
  · rw [integral_undef hf]
    exact setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).2 hg0)

/-- **Weighted `L²` form** (`NumNl0.lin0–2`; `w = 1/ρ`). -/
theorem l2_env {N1 N2 C : ℝ} (hab : a ≤ b) (hw : ∀ x ∈ Ioc a b, 0 ≤ w x) (hA : 0 ≤ A) (h1 : 0 < N1) (h2 : 0 < N2)
    (hF : ∀ᵐ x, x ∈ Ioc a b → |F x| ≤ |α| * (|L x| + A * M x)) (hM : ∀ x ∈ Ioc a b, 0 ≤ M x)
    (iL : IntervalIntegrable (fun x => w x * L x ^ 2) volume a b) (iM : IntervalIntegrable (fun x => w x * M x ^ 2) volume a b)
    (eL : ∫ x in a..b, w x * L x ^ 2 ≤ N1 ^ 2) (eM : ∫ x in a..b, w x * M x ^ 2 ≤ N2 ^ 2) (hC : N1 + A * N2 ≤ C) :
    ∫ x in a..b, w x * F x ^ 2 ≤ (C * α) ^ 2 := by
  set K := N1 + A * N2 with hK
  have hK0 : 0 < K := by positivity
  set g : ℝ → ℝ := fun x => α ^ 2 * (K / N1 * (w x * L x ^ 2) + K * A / N2 * (w x * M x ^ 2)) with hg
  have ig : IntervalIntegrable g volume a b := ((iL.const_mul _).add (iM.const_mul _)).const_mul _
  have hle : ∀ᵐ x, x ∈ Ioc a b → w x * F x ^ 2 ≤ g x := by
    filter_upwards [hF] with x hx hxm
    have h := hx hxm; have hwx := hw x hxm; have hm := hM x hxm
    have e1 : F x ^ 2 ≤ α ^ 2 * (|L x| + A * M x) ^ 2 := by
      rw [← sq_abs (F x), ← sq_abs α, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have e2 : (|L x| + A * M x) ^ 2 ≤ K / N1 * L x ^ 2 + K * A / N2 * M x ^ 2 := by
      have e3 : K / N1 * L x ^ 2 + K * A / N2 * M x ^ 2 - (|L x| + A * M x) ^ 2
          = A * (N2 * |L x| - N1 * M x) ^ 2 / (N1 * N2) := by
        rw [← sq_abs (L x)]; field_simp; rw [hK]; ring
      have : 0 ≤ A * (N2 * |L x| - N1 * M x) ^ 2 / (N1 * N2) := by positivity
      linarith
    calc w x * F x ^ 2 ≤ w x * (α ^ 2 * (K / N1 * L x ^ 2 + K * A / N2 * M x ^ 2)) :=
          mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2 (sq_nonneg α))) hwx
      _ = g x := by simp only [hg]; ring
  have hg0 : ∀ᵐ x, x ∈ Ioc a b → 0 ≤ g x := Filter.Eventually.of_forall fun x hx => by
    have := hw x hx; simp only [hg]; positivity
  refine (int_le_of_ae hab ig hg0 hle).trans ?_
  simp only [hg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iL.const_mul _) (iM.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have t1 : K / N1 * ∫ x in a..b, w x * L x ^ 2 ≤ K / N1 * N1 ^ 2 := mul_le_mul_of_nonneg_left eL (by positivity)
  have t2 : K * A / N2 * ∫ x in a..b, w x * M x ^ 2 ≤ K * A / N2 * N2 ^ 2 := mul_le_mul_of_nonneg_left eM (by positivity)
  have t3 : K / N1 * N1 ^ 2 + K * A / N2 * N2 ^ 2 = K ^ 2 := by field_simp; rw [hK]
  calc _ ≤ α ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α)
    _ ≤ α ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0.le hC 2) (sq_nonneg α)
    _ = (C * α) ^ 2 := by ring

/-- **`L¹` form** (`NumNl0.sl0–2`). -/
theorem l1_env {I1 I2 C : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (hF : ∀ᵐ x, x ∈ Ioc a b → |F x| ≤ |α| * (|L x| + A * M x)) (hM : ∀ x ∈ Ioc a b, 0 ≤ M x)
    (iL : IntervalIntegrable L volume a b) (iM : IntervalIntegrable M volume a b)
    (eL : ∫ x in a..b, |L x| ≤ I1) (eM : ∫ x in a..b, M x ≤ I2) (hC : I1 + A * I2 ≤ C) :
    ∫ x in a..b, |F x| ≤ C * |α| := by
  have ig := (iL.abs.add (iM.const_mul A)).const_mul |α|
  refine (int_le_of_ae hab ig (Filter.Eventually.of_forall fun x hx => ?_) hF).trans ?_
  · have := hM x hx; positivity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iL.abs (iM.const_mul A),
    intervalIntegral.integral_const_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left eM hA; linarith) (abs_nonneg _)

/-- **Product form** (`NumNl0.off`): `F = α(L + r)`, `F′ = α(L′ + r′)`, `|r| ≤ A M`, `|r′| ≤ A M′`. -/
theorem prod_env {N1 N2 N1' N2' I C : ℝ} {r r' : ℝ → ℝ} (hab : a ≤ b) (hw : ∀ x ∈ Ioc a b, 0 ≤ w x) (hA : 0 ≤ A)
    (h1 : 0 < N1) (h2 : 0 < N2) (h1' : 0 < N1') (h2' : 0 < N2')
    (hF : ∀ᵐ x, x ∈ Ioc a b → F x = α * (L x + r x) ∧ |r x| ≤ A * M x)
    (hF' : ∀ᵐ x, x ∈ Ioc a b → F' x = α * (L' x + r' x) ∧ |r' x| ≤ A * M' x)
    (hM : ∀ x ∈ Ioc a b, 0 ≤ M x) (hM' : ∀ x ∈ Ioc a b, 0 ≤ M' x)
    (iL : IntervalIntegrable (fun x => w x * L x ^ 2) volume a b) (iM : IntervalIntegrable (fun x => w x * M x ^ 2) volume a b)
    (iL' : IntervalIntegrable (fun x => w x * L' x ^ 2) volume a b)
    (iM' : IntervalIntegrable (fun x => w x * M' x ^ 2) volume a b)
    (iP : IntervalIntegrable (fun x => w x * (L x * L' x)) volume a b)
    (eL : ∫ x in a..b, w x * L x ^ 2 ≤ N1 ^ 2) (eM : ∫ x in a..b, w x * M x ^ 2 ≤ N2 ^ 2)
    (eL' : ∫ x in a..b, w x * L' x ^ 2 ≤ N1' ^ 2) (eM' : ∫ x in a..b, w x * M' x ^ 2 ≤ N2' ^ 2)
    (eP : |∫ x in a..b, w x * (L x * L' x)| ≤ I)
    (hC : I + (A * (N1 * N2' + N1' * N2) + A ^ 2 * (N2 * N2')) ≤ C) :
    |∫ x in a..b, w x * (F x * F' x)| ≤ C * α ^ 2 := by
  have hI0 : 0 ≤ I := (abs_nonneg _).trans eP
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  by_cases hi : IntervalIntegrable (fun x => w x * (F x * F' x)) volume a b
  swap
  · rw [intervalIntegral.integral_undef hi, abs_zero]; positivity
  set E := A * (N1 * N2' + N1' * N2) + A ^ 2 * (N2 * N2') with hE
  -- the error density
  set g : ℝ → ℝ := fun x => A * N2' / (2 * N1) * (w x * L x ^ 2) + (A * N1 / (2 * N2') * (w x * M' x ^ 2)
    + (A * N2 / (2 * N1') * (w x * L' x ^ 2) + (A * N1' / (2 * N2) * (w x * M x ^ 2)
    + (A ^ 2 * N2' / (2 * N2) * (w x * M x ^ 2) + A ^ 2 * N2 / (2 * N2') * (w x * M' x ^ 2))))) with hg
  have j5 := (iM.const_mul (A ^ 2 * N2' / (2 * N2))).add (iM'.const_mul (A ^ 2 * N2 / (2 * N2')))
  have j4 := (iM.const_mul (A * N1' / (2 * N2))).add j5
  have j3 := (iL'.const_mul (A * N2 / (2 * N1'))).add j4
  have j2 := (iM'.const_mul (A * N1 / (2 * N2'))).add j3
  have ig : IntervalIntegrable g volume a b := (iL.const_mul (A * N2' / (2 * N1))).add j2
  have amgm : ∀ {p q s t : ℝ}, 0 < s → 0 < t → p * q ≤ t / (2 * s) * p ^ 2 + s / (2 * t) * q ^ 2 := by
    intro p q s t hs ht
    have e : t / (2 * s) * p ^ 2 + s / (2 * t) * q ^ 2 - p * q = (t * p - s * q) ^ 2 / (2 * s * t) := by
      field_simp; ring
    have : 0 ≤ (t * p - s * q) ^ 2 / (2 * s * t) := by positivity
    linarith
  have hd : ∀ᵐ x, x ∈ Ioc a b → |w x * (F x * F' x) - α ^ 2 * (w x * (L x * L' x))| ≤ α ^ 2 * g x := by
    filter_upwards [hF, hF'] with x hx hx' hxm
    obtain ⟨e, hr⟩ := hx hxm; obtain ⟨e', hr'⟩ := hx' hxm
    have hwx := hw x hxm; have hm := hM x hxm; have hm' := hM' x hxm
    have e1 : w x * (F x * F' x) - α ^ 2 * (w x * (L x * L' x)) = α ^ 2 * (w x * (L x * r' x + L' x * r x + r x * r' x)) := by
      rw [e, e']; ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg hwx]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
    have b1 : |L x * r' x| ≤ A * (|L x| * M' x) := by
      rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hr' (abs_nonneg (L x))]
    have b2 : |L' x * r x| ≤ A * (|L' x| * M x) := by
      rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg (L' x))]
    have b3 : |r x * r' x| ≤ A ^ 2 * (M x * M' x) := by
      rw [abs_mul]
      calc |r x| * |r' x| ≤ (A * M x) * (A * M' x) := mul_le_mul hr hr' (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have c1 := mul_le_mul_of_nonneg_left (amgm (p := |L x|) (q := M' x) h1 h2') hA
    have c2 := mul_le_mul_of_nonneg_left (amgm (p := |L' x|) (q := M x) h1' h2) hA
    have c3 := mul_le_mul_of_nonneg_left (amgm (p := M x) (q := M' x) h2 h2') (sq_nonneg A)
    rw [sq_abs] at c1 c2
    have s := (abs_add_three (L x * r' x) (L' x * r x) (r x * r' x)).trans (add_le_add (add_le_add (b1.trans c1) (b2.trans c2)) (b3.trans c3))
    refine (mul_le_mul_of_nonneg_left s hwx).trans (le_of_eq ?_)
    simp only [hg]; ring
  have key : |(∫ x in a..b, w x * (F x * F' x)) - α ^ 2 * ∫ x in a..b, w x * (L x * L' x)| ≤ α ^ 2 * E := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi (iP.const_mul _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (int_le_of_ae hab (ig.const_mul (α ^ 2)) (Filter.Eventually.of_forall fun x hx => ?_) hd).trans ?_
    · have := hw x hx; simp only [hg]; positivity
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
    simp only [hg]
    rw [intervalIntegral.integral_add (iL.const_mul _) j2, intervalIntegral.integral_add (iM'.const_mul _) j3,
      intervalIntegral.integral_add (iL'.const_mul _) j4, intervalIntegral.integral_add (iM.const_mul _) j5,
      intervalIntegral.integral_add (iM.const_mul _) (iM'.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    have q1 := mul_le_mul_of_nonneg_left eL (show 0 ≤ A * N2' / (2 * N1) by positivity)
    have q2 := mul_le_mul_of_nonneg_left eM' (show 0 ≤ A * N1 / (2 * N2') by positivity)
    have q3 := mul_le_mul_of_nonneg_left eL' (show 0 ≤ A * N2 / (2 * N1') by positivity)
    have q4 := mul_le_mul_of_nonneg_left eM (show 0 ≤ A * N1' / (2 * N2) by positivity)
    have q5 := mul_le_mul_of_nonneg_left eM (show 0 ≤ A ^ 2 * N2' / (2 * N2) by positivity)
    have q6 := mul_le_mul_of_nonneg_left eM' (show 0 ≤ A ^ 2 * N2 / (2 * N2') by positivity)
    have tot : A * N2' / (2 * N1) * N1 ^ 2 + (A * N1 / (2 * N2') * N2' ^ 2 + (A * N2 / (2 * N1') * N1' ^ 2
        + (A * N1' / (2 * N2) * N2 ^ 2 + (A ^ 2 * N2' / (2 * N2) * N2 ^ 2 + A ^ 2 * N2 / (2 * N2') * N2' ^ 2)))) = E := by
      rw [hE]; field_simp; ring
    linarith
  have h3 : |α ^ 2 * ∫ x in a..b, w x * (L x * L' x)| ≤ α ^ 2 * I := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg α)]; exact mul_le_mul_of_nonneg_left eP (sq_nonneg α)
  have h4 := mul_le_mul_of_nonneg_left hC (sq_nonneg α)
  rw [abs_le] at key h3 ⊢
  constructor <;> nlinarith [key.1, key.2, h3.1, h3.2]

/-- info: 'CWFlow.Hairclip.Redux.prod_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prod_env
/-- info: 'CWFlow.Hairclip.Redux.l2_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_env

end CWFlow.Hairclip.Redux
