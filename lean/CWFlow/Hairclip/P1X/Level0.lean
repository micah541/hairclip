import CWFlow.Hairclip.P1X.Jets

/-!
# P1X: the level-0 inequality

`TAKEOVER/P1X/DESIGN.md` §3.  Everything is at one fixed time.  `k j = θ_c^{(j+1)}` are the derivatives of the tangent angle of the
centre (`k 0` is the curvature in normalised arclength), `z j` those of the error `z = θ - θ_c`.  The equation is
`θ_σ = -θ'''' + F`, `F = -θ'² θ'' + θ' S`, `S(x) = ∫₀ˣ θ''² - x ⟨θ''²⟩`.

`rate0`: `∫ z (-z'''' + F(θ) - F(θ_c)) ≤ (μ + η) ‖z‖²`, where `μ` is certified for the centre alone (`Rate`), and `η` is tiny.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

/-! ### Primitives and integration by parts -/

theorem prim_der {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) : HasDerivAt (fun x => ∫ y in a..x, f y) (f x) x :=
  (hf.integral_hasStrictDerivAt a x).hasDerivAt

theorem ibpf {f f' g g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (cf : Continuous f')
    (cg : Continuous g') (h0 : f 0 * g 0 = 0) (h1 : f π * g π = 0) : (I0 fun x => f x * g' x) = -I0 fun x => f' x * g x := by
  have c1 : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have c2 : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => f x * g x)
    (f' := fun x => f' x * g x + f x * g' x) (fun x _ => (hf x).mul (hg x)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h0, h1, sub_zero] at h
  have h2 := I0_add (f := fun x => f' x * g x) (g := fun x => f x * g' x) (by fun_prop) (by fun_prop)
  unfold I0 at *
  linarith

/-! ### The operator -/

/-- `⟨θ''²⟩`. -/
def mm (t : ℕ → ℝ → ℝ) : ℝ := (I0 fun x => t 1 x ^ 2) / π
/-- `S(x) = ∫₀ˣ θ''² - x ⟨θ''²⟩`. -/
def Sx (t : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := (∫ y in (0 : ℝ)..x, t 1 y ^ 2) - x * mm t
/-- `F = -θ'² θ'' + θ' S`. -/
def Ff (t : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := -(t 0 x ^ 2 * t 1 x) + t 0 x * Sx t x
/-- The jets of `θ_c + z`. -/
def tp (k z : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun j x => k j x + z (j + 1) x
/-- Even function: the odd derivatives vanish at the ends. -/
def KEnd (k : ℕ → ℝ → ℝ) : Prop := ∀ i, k (2 * i + 1) 0 = 0 ∧ k (2 * i + 1) π = 0

variable {k z : ℕ → ℝ → ℝ}

theorem tp_SJ (hk : SJ k) (hz : SJ z) : SJ (tp k z) := fun j x => (hk j x).add (hz (j + 1) x)
theorem tp_end (hk : KEnd k) (hz : PEnd z) : KEnd (tp k z) := fun i => by
  have h := hz (i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at h
  simp [tp, hk i, h]

theorem Sx_der (hk : SJ k) (x : ℝ) : HasDerivAt (Sx k) (k 1 x ^ 2 - mm k) x := by
  have c : Continuous fun y => k 1 y ^ 2 := (hk.cont 1).pow 2
  exact ((prim_der c 0 x).fun_sub ((hasDerivAt_id' x).mul_const (mm k))).congr_deriv (by rw [one_mul])
theorem Sx_cont (hk : SJ k) : Continuous (Sx k) := continuous_iff_continuousAt.2 fun x => (Sx_der hk x).continuousAt
theorem Sx_zero : Sx k 0 = 0 := by simp [Sx]
theorem Sx_pi : Sx k π = 0 := by
  have : π ≠ 0 := pi_ne_zero
  simp only [Sx, mm, I0]; field_simp; ring

/-- Mean-zero primitive of `g`. -/
def Zp (g : ℝ → ℝ) (x : ℝ) : ℝ := (∫ y in (0 : ℝ)..x, g y) - I0 fun y => (1 - y / π) * g y

theorem Zp_der {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) : HasDerivAt (Zp g) (g x) x := (prim_der hg 0 x).sub_const _
theorem Zp_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (Zp g) :=
  continuous_iff_continuousAt.2 fun x => (Zp_der hg x).continuousAt

theorem Zp_mean {g : ℝ → ℝ} (hg : Continuous g) : I0 (Zp g) = 0 := by
  have cz := Zp_cont hg
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun x => (x - π) * Zp g x)
    (f' := fun x => 1 * Zp g x + (x - π) * g x) (fun x _ => ((hasDerivAt_id x).sub_const π).mul (Zp_der hg x))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1 := I0_add (f := fun x => 1 * Zp g x) (g := fun x => (x - π) * g x) (by fun_prop) (by fun_prop)
  have h2 : (I0 fun x => (x - π) * g x) = -(π * I0 fun y => (1 - y / π) * g y) := by
    rw [← I0_mul, ← neg_one_mul, ← I0_mul]
    exact I0_congr fun y => by field_simp; ring
  have h3 : Zp g 0 = -I0 fun y => (1 - y / π) * g y := by simp [Zp]
  have e : (I0 fun x => 1 * Zp g x) = I0 (Zp g) := I0_congr fun y => one_mul _
  rw [h3] at h
  change I0 _ = _ at h
  rw [h1, h2, e] at h
  linarith

theorem Zp_repr {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Zp g x = (∫ y in (0 : ℝ)..x, y / π * g y) - ∫ y in x..π, (1 - y / π) * g y := by
  have i : ∀ u : ℝ → ℝ, Continuous u → ∀ a b, IntervalIntegrable u volume a b := fun u hu _ _ => hu.intervalIntegrable _ _
  have c1 : Continuous fun y => (1 - y / π) * g y := by fun_prop
  have c2 : Continuous fun y => y / π * g y := by fun_prop
  have h1 := integral_add_adjacent_intervals (i _ c1 0 x) (i _ c1 x π)
  have h2 : (∫ y in (0 : ℝ)..x, g y) = (∫ y in (0 : ℝ)..x, (1 - y / π) * g y) + ∫ y in (0 : ℝ)..x, y / π * g y := by
    rw [← intervalIntegral.integral_add (i _ c1 _ _) (i _ c2 _ _)]
    exact integral_congr fun y _ => by ring
  unfold Zp I0
  rw [h2, ← h1]; ring

theorem Zp_abs {g : ℝ → ℝ} (hg : Continuous g) {c x : ℝ} (h : ∀ y ∈ Icc 0 π, |g y| ≤ c) (hx : x ∈ Icc 0 π) : |Zp g x| ≤ π * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h x hx)
  have hp := pi_pos
  have a1 : |∫ y in (0 : ℝ)..x, y / π * g y| ≤ c * |x - 0| := by
    refine norm_integral_le_of_norm_le_const (f := fun y => y / π * g y) fun y hy => ?_
    rw [uIoc_of_le hx.1] at hy
    have h1 := h y ⟨hy.1.le, hy.2.trans hx.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hy.1.le hp.le)]
    have h2 : y / π ≤ 1 := (div_le_one hp).2 (hy.2.trans hx.2)
    exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul c)
  have a2 : |∫ y in x..π, (1 - y / π) * g y| ≤ c * |π - x| := by
    refine norm_integral_le_of_norm_le_const (f := fun y => (1 - y / π) * g y) fun y hy => ?_
    rw [uIoc_of_le hx.2] at hy
    have h1 := h y ⟨hx.1.trans hy.1.le, hy.2⟩
    have h2 : y / π ≤ 1 := (div_le_one hp).2 hy.2
    have h3 : 0 ≤ y / π := div_nonneg (hx.1.trans hy.1.le) hp.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul (by linarith) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul c)
  rw [Zp_repr hg]
  rw [sub_zero, abs_of_nonneg hx.1] at a1
  rw [abs_of_nonneg (sub_nonneg.2 hx.2)] at a2
  refine (abs_sub _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))

/-! ### The exact level-0 identity -/

/-- The local coefficient `w²/2 + k k'' + ⟨w²⟩/2`. -/
def loc (k : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := k 1 x ^ 2 / 2 + k 0 x * k 2 x + mm k / 2

theorem level0_id (hk : SJ k) (hz : SJ z) (hkE : KEnd k) (hzE : PEnd z) :
    (I0 fun x => z 0 x * (-z 4 x + (Ff (tp k z) x - Ff k x))) =
      (I0 fun x => -z 2 x ^ 2 - (k 0 x ^ 2 * z 0 x + 2 * k 1 x * Zp (fun y => k 0 y * z 0 y) x) * z 2 x + loc k x * z 0 x ^ 2)
      + (I0 fun x => k 0 x * z 1 x ^ 3 + z 1 x ^ 4 / 3 - k 1 x * z 2 x * z 0 x ^ 2 - z 0 x ^ 2 * z 2 x ^ 2 / 2
          - Zp (fun y => k 0 y * z 0 y) x * z 2 x ^ 2)
      + (mm (tp k z) - mm k) / 2 * I0 fun x => z 0 x ^ 2 := by
  have ck := hk.cont
  have cz := hz.cont
  have hT := tp_SJ hk hz
  have cT := hT.cont
  have cS := Sx_cont hk
  have cS' := Sx_cont hT
  have cg : Continuous fun y => k 0 y * z 0 y := (ck 0).mul (cz 0)
  set Z := Zp (fun y => k 0 y * z 0 y) with hZ
  have cZ : Continuous Z := Zp_cont cg
  have z00 := (hzE 0).1
  have z0p := (hzE 0).2
  simp only [mul_zero] at z00 z0p
  -- (a)
  have a1 : (I0 fun x => z 0 x * z 4 x) = I0 fun x => z 2 x ^ 2 := by
    have h1 := ibp hz hz 0 3 (by rw [z00, zero_mul]) (by rw [z0p, zero_mul])
    have h2 := ibp hz hz 1 2 (hzE.mul0 1 2 (by norm_num)).1 (hzE.mul0 1 2 (by norm_num)).2
    simp only [Nat.reduceAdd] at h1 h2
    rw [h1, h2, neg_neg]
    exact I0_congr fun x => by ring
  -- (b)
  have b1 : (I0 fun x => z 0 x * (tp k z 0 x ^ 2 * tp k z 1 x - k 0 x ^ 2 * k 1 x)) =
      -I0 fun x => z 1 x * ((tp k z 0 x ^ 3 - k 0 x ^ 3) / 3) :=
    ibpf (f := z 0) (g := fun x => (tp k z 0 x ^ 3 - k 0 x ^ 3) / 3) (hz 0)
      (fun x => ((((hT 0 x).pow 3).sub ((hk 0 x).pow 3)).div_const 3).congr_deriv (by norm_num; ring))
      (cz 1) (by fun_prop) (by rw [z00, zero_mul]) (by rw [z0p, zero_mul])
  -- (c)
  have c1 : (I0 fun x => z 0 x ^ 2 / 2 * (tp k z 1 x ^ 2 - mm (tp k z))) = -I0 fun x => z 0 x * z 1 x * Sx (tp k z) x :=
    ibpf (f := fun x => z 0 x ^ 2 / 2) (g := Sx (tp k z))
      (fun x => (((hz 0 x).pow 2).div_const 2).congr_deriv (by norm_num; ring)) (Sx_der hT)
      (by fun_prop) (by fun_prop) (by rw [z00]; ring) (by rw [z0p]; ring)
  have c2 : (I0 fun x => Z x * ((tp k z 1 x ^ 2 - mm (tp k z)) - (k 1 x ^ 2 - mm k))) =
      -I0 fun x => k 0 x * z 0 x * (Sx (tp k z) x - Sx k x) :=
    ibpf (f := Z) (g := fun x => Sx (tp k z) x - Sx k x) (Zp_der cg) (fun x => (Sx_der hT x).sub (Sx_der hk x))
      cg (by fun_prop) (by rw [Sx_zero, Sx_zero]; ring) (by rw [Sx_pi, Sx_pi]; ring)
  have c3 : I0 Z = 0 := Zp_mean cg
  -- (d) `∫ k² z'²`
  have k10 := (hkE 0).1
  have k1p := (hkE 0).2
  simp only [mul_zero, zero_add] at k10 k1p
  have d1 : (I0 fun x => k 0 x ^ 2 * z 1 x * z 1 x) = -I0 fun x => (2 * k 0 x * k 1 x * z 1 x + k 0 x ^ 2 * z 2 x) * z 0 x :=
    ibpf (f := fun x => k 0 x ^ 2 * z 1 x) (g := z 0)
      (fun x => (((hk 0 x).pow 2).mul (hz 1 x)).congr_deriv (by norm_num)) (hz 0) (by fun_prop) (cz 1)
      (by rw [z00]; ring) (by rw [z0p]; ring)
  have d2 : (I0 fun x => k 0 x * k 1 x * (2 * z 0 x * z 1 x)) = -I0 fun x => (k 1 x ^ 2 + k 0 x * k 2 x) * z 0 x ^ 2 :=
    ibpf (f := fun x => k 0 x * k 1 x) (g := fun x => z 0 x ^ 2)
      (fun x => ((hk 0 x).mul (hk 1 x)).congr_deriv (by ring))
      (fun x => ((hz 0 x).pow 2).congr_deriv (by norm_num)) (by fun_prop) (by fun_prop) (by rw [z00]; ring) (by rw [z0p]; ring)
  -- assemble
  have L : (I0 fun x => z 0 x * (-z 4 x + (Ff (tp k z) x - Ff k x))) =
      -(I0 fun x => z 0 x * z 4 x) - (I0 fun x => z 0 x * (tp k z 0 x ^ 2 * tp k z 1 x - k 0 x ^ 2 * k 1 x))
        + (I0 fun x => z 0 x * z 1 x * Sx (tp k z) x) + I0 fun x => k 0 x * z 0 x * (Sx (tp k z) x - Sx k x) := by
    rw [← neg_one_mul, ← I0_mul, ← I0_sub (by fun_prop) (by fun_prop), ← I0_add (by fun_prop) (by fun_prop),
      ← I0_add (by fun_prop) (by fun_prop)]
    exact I0_congr fun x => by simp only [Ff, tp, zero_add]; ring
  have R : (I0 fun x => -z 2 x ^ 2 - (k 0 x ^ 2 * z 0 x + 2 * k 1 x * Z x) * z 2 x + loc k x * z 0 x ^ 2)
      + (I0 fun x => k 0 x * z 1 x ^ 3 + z 1 x ^ 4 / 3 - k 1 x * z 2 x * z 0 x ^ 2 - z 0 x ^ 2 * z 2 x ^ 2 / 2 - Z x * z 2 x ^ 2)
      + (mm (tp k z) - mm k) / 2 * (I0 fun x => z 0 x ^ 2) =
      -(I0 fun x => z 2 x ^ 2) + (I0 fun x => z 1 x * ((tp k z 0 x ^ 3 - k 0 x ^ 3) / 3))
        - (I0 fun x => z 0 x ^ 2 / 2 * (tp k z 1 x ^ 2 - mm (tp k z)))
        - (I0 fun x => Z x * ((tp k z 1 x ^ 2 - mm (tp k z)) - (k 1 x ^ 2 - mm k)))
        - (mm (tp k z) - mm k) * I0 Z
        - (I0 fun x => k 0 x ^ 2 * z 1 x * z 1 x) - (I0 fun x => (2 * k 0 x * k 1 x * z 1 x + k 0 x ^ 2 * z 2 x) * z 0 x)
        + (I0 fun x => k 0 x * k 1 x * (2 * z 0 x * z 1 x)) + I0 fun x => (k 1 x ^ 2 + k 0 x * k 2 x) * z 0 x ^ 2 := by
    have cl : Continuous (loc k) := by unfold loc; fun_prop
    rw [← I0_mul, ← I0_mul, ← neg_one_mul, ← I0_mul, ← I0_add (by fun_prop) (by fun_prop), ← I0_add (by fun_prop) (by fun_prop),
      ← I0_add (by fun_prop) (by fun_prop), ← I0_sub (by fun_prop) (by fun_prop), ← I0_sub (by fun_prop) (by fun_prop),
      ← I0_sub (by fun_prop) (by fun_prop), ← I0_sub (by fun_prop) (by fun_prop), ← I0_sub (by fun_prop) (by fun_prop),
      ← I0_add (by fun_prop) (by fun_prop), ← I0_add (by fun_prop) (by fun_prop)]
    exact I0_congr fun x => by simp only [loc, tp, zero_add, Nat.reduceAdd]; ring
  rw [L, R, a1, b1]
  linear_combination c1 + c2 + (mm (tp k z) - mm k) * c3 + d1 - d2

/-! ### The rate of the linear part: a Riccati certificate -/

/-- `∑ P_ij y_i y_j`. -/
def qP (P : Fin 4 → Fin 4 → ℝ → ℝ) (x : ℝ) (y : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, P i j x * (y i * y j)

/-- **The certified rate at one time.** On a grid `0 = t 0 ≤ … ≤ t n = π` there is a `4 × 4` matrix function `P`, continuous on `[0, π]`,
differentiable in each cell, such that for the state `y = (z, z', Z, ∫Z)`, `y' = (y₁, v, k y₀, y₂)`, the explicit quadratic form in the five
numbers `(y, v)` is `≤ 0` at each point; `P(0) ≤ 0` and `P(π) ≥ 0` on `{y₀ = y₃ = 0}`.  Only the centre `k` occurs. -/
structure Rate (k : ℕ → ℝ → ℝ) (ε μ : ℝ) (n : ℕ) (t : ℕ → ℝ) (P dP : Fin 4 → Fin 4 → ℝ → ℝ) : Prop where
  t0 : t 0 = 0
  tn : t n = π
  mono : ∀ c < n, t c ≤ t (c + 1)
  cont : ∀ i j, ContinuousOn (P i j) (Icc 0 π)
  der : ∀ c < n, ∀ x ∈ Ioo (t c) (t (c + 1)), ∀ i j, HasDerivAt (P i j) (dP i j x) x
  form : ∀ c < n, ∀ x ∈ Ioo (t c) (t (c + 1)), ∀ (y : Fin 4 → ℝ) (v : ℝ),
    -(1 - ε) * v ^ 2 - (k 0 x ^ 2 * y 0 + 2 * k 1 x * y 2) * v + (loc k x - μ) * y 0 ^ 2 + qP dP x y
      + ∑ i, ∑ j, P i j x * (![y 1, v, k 0 x * y 0, y 2] i * y j + y i * ![y 1, v, k 0 x * y 0, y 2] j) ≤ 0
  left : ∀ y : Fin 4 → ℝ, y 0 = 0 → y 3 = 0 → qP P 0 y ≤ 0
  right : ∀ y : Fin 4 → ℝ, y 0 = 0 → y 3 = 0 → 0 ≤ qP P π y

/-- The linear part is at most `μ ‖z‖² - ε ‖z''‖²`. -/
theorem lin_le {ε μ : ℝ} {n : ℕ} {t : ℕ → ℝ} {P dP : Fin 4 → Fin 4 → ℝ → ℝ} (hk : SJ k) (hz : SJ z) (hzE : PEnd z)
    (hR : Rate k ε μ n t P dP) :
    (I0 fun x => -z 2 x ^ 2 - (k 0 x ^ 2 * z 0 x + 2 * k 1 x * Zp (fun y => k 0 y * z 0 y) x) * z 2 x + loc k x * z 0 x ^ 2) ≤
      μ * nm (z 0) ^ 2 - ε * nm (z 2) ^ 2 := by
  have ck := hk.cont
  have cz := hz.cont
  have cg : Continuous fun y => k 0 y * z 0 y := (ck 0).mul (cz 0)
  have cl : Continuous (loc k) := by unfold loc; fun_prop
  have hZm := Zp_mean cg
  have hZd := Zp_der cg
  set Z := Zp (fun y => k 0 y * z 0 y)
  have cZ : Continuous Z := Zp_cont cg
  set g : ℝ → ℝ := fun x => -(1 - ε) * z 2 x ^ 2 - (k 0 x ^ 2 * z 0 x + 2 * k 1 x * Z x) * z 2 x + (loc k x - μ) * z 0 x ^ 2 with hg
  have cgg : Continuous g := by fun_prop
  -- the state
  set Y : Fin 4 → ℝ → ℝ := ![z 0, z 1, Z, fun x => ∫ y in (0 : ℝ)..x, Z y] with hY
  set Y' : ℝ → Fin 4 → ℝ := fun x => ![z 1 x, z 2 x, k 0 x * z 0 x, Z x] with hY'
  have hYd : ∀ i x, HasDerivAt (Y i) (Y' x i) x := by
    intro i x
    fin_cases i
    · exact hz 0 x
    · exact hz 1 x
    · exact hZd x
    · exact prim_der cZ 0 x
  have hYc : ∀ i, Continuous (Y i) := fun i => continuous_iff_continuousAt.2 fun x => (hYd i x).continuousAt
  set G : ℝ → ℝ := fun x => (∫ y in (0 : ℝ)..x, g y) + qP P x fun i => Y i x with hG
  have cG : ContinuousOn G (Icc 0 π) := by
    refine ContinuousOn.add (Continuous.continuousOn (continuous_iff_continuousAt.2 fun x => (prim_der cgg 0 x).continuousAt)) ?_
    unfold qP
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hR.cont i j).mul ((hYc i).mul (hYc j)).continuousOn
  have htm : ∀ c ≤ n, 0 ≤ t c ∧ ∀ e ≤ n, c ≤ e → t c ≤ t e := by
    have hm : ∀ e ≤ n, ∀ c ≤ e, t c ≤ t e := by
      intro e
      induction e with
      | zero => intro _ c hc; rw [Nat.le_zero.1 hc]
      | succ e ih =>
        intro he c hc
        rcases Nat.lt_or_ge c (e + 1) with h | h
        · exact (ih (by omega) c (by omega)).trans (hR.mono e (by omega))
        · rw [le_antisymm hc h]
    intro c hc
    exact ⟨by rw [← hR.t0]; exact hm c hc 0 (Nat.zero_le _), fun e he h => hm e he c h⟩
  have step : ∀ c < n, G (t (c + 1)) ≤ G (t c) := by
    intro c hc
    have hsub : Icc (t c) (t (c + 1)) ⊆ Icc 0 π :=
      Icc_subset_Icc (htm c hc.le).1 (by rw [← hR.tn]; exact (htm (c + 1) hc).2 n le_rfl hc)
    have hd : ∀ x ∈ Ioo (t c) (t (c + 1)), HasDerivAt G (g x + ∑ i, ∑ j, (dP i j x * (Y i x * Y j x)
        + P i j x * (Y' x i * Y j x + Y i x * Y' x j))) x := by
      intro x hx
      refine (prim_der cgg 0 x).add ?_
      unfold qP
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      exact (hR.der c hc x hx i j).mul ((hYd i x).mul (hYd j x))
    have anti : AntitoneOn G (Icc (t c) (t (c + 1))) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cG.mono hsub) ?_ ?_
      · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hd x hx).deriv]
        refine le_trans (le_of_eq ?_) (hR.form c hc x hx (fun i => Y i x) (z 2 x))
        have e0 : Y 0 x = z 0 x := rfl
        have e1 : Y 1 x = z 1 x := rfl
        have e2 : Y 2 x = Z x := rfl
        have e3 : ∀ i, Y' x i = ![Y 1 x, z 2 x, k 0 x * Y 0 x, Y 2 x] i := fun i => by simp only [hY', e0, e1, e2]
        simp only [hg, qP, Finset.sum_add_distrib, e3, e0, e2]
        ring
    exact anti (left_mem_Icc.2 (hR.mono c hc)) (right_mem_Icc.2 (hR.mono c hc)) (hR.mono c hc)
  have all : ∀ c ≤ n, G (t c) ≤ G (t 0) := by
    intro c
    induction c with
    | zero => intro _; exact le_rfl
    | succ c ih => intro hc; exact (step c (by omega)).trans (ih (by omega))
  have h := all n le_rfl
  rw [hR.tn, hR.t0] at h
  have l := hR.left (fun i => Y i 0) (by simpa [hY] using (hzE 0).1) (by simp [hY])
  have r := hR.right (fun i => Y i π) (by simpa [hY] using (hzE 0).2) (by change I0 Z = 0; exact hZm)
  simp only [hG, integral_same, zero_add] at h
  have hI : I0 g ≤ 0 := by change (∫ y in (0 : ℝ)..π, g y) ≤ 0; linarith
  have e : I0 g = (I0 fun x => -z 2 x ^ 2 - (k 0 x ^ 2 * z 0 x + 2 * k 1 x * Z x) * z 2 x + loc k x * z 0 x ^ 2)
      + ε * nm (z 2) ^ 2 - μ * nm (z 0) ^ 2 := by
    rw [nm_sq, nm_sq, ← I0_mul, ← I0_mul, ← I0_add (by fun_prop) (by fun_prop), ← I0_sub (by fun_prop) (by fun_prop)]
    exact I0_congr fun x => by simp only [hg]; ring
  linarith

/-! ### The nonlinear part -/

/-- **Level 0.** `∫ z (-z'''' + F(θ_c+z) - F(θ_c)) ≤ (μ + c²/(2ε)) ‖z‖²`, `c = (K+s₁)s₁ + 2 W s₀`. -/
theorem level0 {ε μ K W s0 s1 : ℝ} {n : ℕ} {t : ℕ → ℝ} {P dP : Fin 4 → Fin 4 → ℝ → ℝ} (hk : SJ k) (hz : SJ z) (hkE : KEnd k) (hzE : PEnd z)
    (he : 0 < ε) (hR : Rate k ε μ n t P dP) (hK : ∀ x ∈ Icc 0 π, |k 0 x| ≤ K)
    (hW : ∀ x ∈ Icc 0 π, |k 1 x| ≤ W) (h0 : ∀ x ∈ Icc 0 π, |z 0 x| ≤ s0) (h1 : ∀ x ∈ Icc 0 π, |z 1 x| ≤ s1)
    (hs : π * (K * s0) + s0 ^ 2 / 2 ≤ ε / 2) :
    (I0 fun x => z 0 x * (-z 4 x + (Ff (tp k z) x - Ff k x))) ≤ (μ + ((K + s1) * s1 + 2 * W * s0) ^ 2 / (2 * ε)) * nm (z 0) ^ 2 := by
  have ck := hk.cont
  have cz := hz.cont
  have o : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have K0 := (abs_nonneg _).trans (hK 0 o)
  have W0 := (abs_nonneg _).trans (hW 0 o)
  have s00 := (abs_nonneg _).trans (h0 0 o)
  have s10 := (abs_nonneg _).trans (h1 0 o)
  have cg : Continuous fun y => k 0 y * z 0 y := (ck 0).mul (cz 0)
  have hZ : ∀ x ∈ Icc 0 π, |Zp (fun y => k 0 y * z 0 y) x| ≤ π * (K * s0) := fun x hx =>
    Zp_abs cg (fun y hy => by rw [abs_mul]; exact mul_le_mul (hK y hy) (h0 y hy) (abs_nonneg _) K0) hx
  rw [level0_id hk hz hkE hzE]
  have L := lin_le hk hz hzE hR
  set Z := Zp (fun y => k 0 y * z 0 y)
  have cZ : Continuous Z := Zp_cont cg
  set A := nm (z 0) with hA
  set B := nm (z 2) with hB
  have A0 : 0 ≤ A := nm_nonneg _
  have B0 : 0 ≤ B := nm_nonneg _
  have hm : nm (z 1) ^ 2 ≤ A * B := logconv hz hzE 0
  have cAB : (I0 fun x => |z 0 x| * |z 2 x|) ≤ A * B := by
    have h := cs' (cz 0).abs (cz 2).abs
    have e : ∀ f : ℝ → ℝ, nm (fun y => |f y|) = nm f := fun f => by simp [nm, sq_abs]
    rwa [e, e] at h
  -- the cubic and quartic terms
  have N : (I0 fun x => k 0 x * z 1 x ^ 3 + z 1 x ^ 4 / 3 - k 1 x * z 2 x * z 0 x ^ 2 - z 0 x ^ 2 * z 2 x ^ 2 / 2 - Z x * z 2 x ^ 2) ≤
      (K + s1) * s1 * nm (z 1) ^ 2 + W * s0 * (I0 fun x => |z 0 x| * |z 2 x|) + π * (K * s0) * B ^ 2 := by
    rw [nm_sq, hB, nm_sq, ← I0_mul, ← I0_mul, ← I0_mul, ← I0_add (by fun_prop) (by fun_prop), ← I0_add (by fun_prop) (by fun_prop)]
    refine I0_mono (by fun_prop) (by fun_prop) fun x hx => ?_
    have a0 := h0 x hx
    have a1 := h1 x hx
    have t1 : k 0 x * z 1 x ^ 3 ≤ K * s1 * z 1 x ^ 2 := by
      have : k 0 x * z 1 x ≤ K * s1 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hK x hx) a1 (abs_nonneg _) K0)
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (z 1 x))]
    have t2 : z 1 x ^ 4 / 3 ≤ s1 * s1 * z 1 x ^ 2 := by
      have : z 1 x ^ 2 ≤ s1 * s1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1 x)]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (z 1 x)), sq_nonneg (z 1 x ^ 2)]
    have t3 : -(k 1 x * z 2 x * z 0 x ^ 2) ≤ W * s0 * (|z 0 x| * |z 2 x|) := by
      refine (neg_le_abs _).trans ?_
      have e : |k 1 x * z 2 x * z 0 x ^ 2| = |k 1 x| * |z 0 x| * (|z 0 x| * |z 2 x|) := by
        rw [abs_mul, abs_mul, abs_pow]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hW x hx) a0 (abs_nonneg _) W0) (by positivity)
    have t4 : -(Z x * z 2 x ^ 2) ≤ π * (K * s0) * z 2 x ^ 2 := by
      have := (neg_le_abs _).trans (hZ x hx)
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (z 2 x))]
    have t5 : 0 ≤ z 0 x ^ 2 * z 2 x ^ 2 := by positivity
    linarith
  -- the mean
  have M : (mm (tp k z) - mm k) / 2 * (I0 fun x => z 0 x ^ 2) ≤ W * s0 * (A * B) + s0 ^ 2 / 2 * B ^ 2 := by
    have e : mm (tp k z) - mm k = ((I0 fun x => 2 * (k 1 x * z 2 x)) + I0 fun x => z 2 x ^ 2) / π := by
      unfold mm
      have ct := (tp_SJ hk hz).cont 1
      rw [← sub_div, ← I0_sub (by fun_prop) (by fun_prop), ← I0_add (by fun_prop) (by fun_prop)]
      congr 1
      exact I0_congr fun x => by simp only [tp]; ring
    have m1 : (I0 fun x => 2 * (k 1 x * z 2 x)) ≤ 2 * W * (√π * B) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (I0_abs_le (cz 2)) (by positivity))
      rw [← I0_mul]
      refine I0_mono (by fun_prop) (by fun_prop) fun x hx => ?_
      have h' : k 1 x * z 2 x ≤ W * |z 2 x| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hW x hx) (abs_nonneg _))
      linarith
    have m2 : A ^ 2 ≤ π * s0 ^ 2 := by
      rw [hA, nm_sq, ← I0_const]
      exact I0_mono (by fun_prop) (by fun_prop) fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h0 x hx) 2
    have m3 : A ≤ √π * s0 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt pi_pos.le]; exact m2
    have hpi := pi_pos
    rw [e, ← nm_sq, ← nm_sq, ← hA, ← hB]
    have q1 : ((I0 fun x => 2 * (k 1 x * z 2 x)) + B ^ 2) / π / 2 * A ^ 2 ≤ (2 * W * (√π * B) + B ^ 2) / π / 2 * A ^ 2 := by gcongr
    refine q1.trans ?_
    have e3 : (2 * W * (√π * B) + B ^ 2) / π / 2 * A ^ 2 = W * B * A * (√π * A / π) + B ^ 2 / 2 * (A ^ 2 / π) := by
      field_simp
    have q2 : √π * A / π ≤ s0 := by
      rw [div_le_iff₀ hpi]
      calc √π * A ≤ √π * (√π * s0) := by gcongr
        _ = s0 * π := by rw [← mul_assoc, mul_self_sqrt hpi.le]; ring
    have q3 : A ^ 2 / π ≤ s0 ^ 2 := by rw [div_le_iff₀ hpi]; linarith
    rw [e3]
    have := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ W * B * A)
    have := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ B ^ 2 / 2)
    linarith
  -- absorb
  set c := (K + s1) * s1 + 2 * W * s0 with hc
  have hN2 : (K + s1) * s1 * nm (z 1) ^ 2 ≤ (K + s1) * s1 * (A * B) := mul_le_mul_of_nonneg_left hm (by positivity)
  have hN3 : W * s0 * (I0 fun x => |z 0 x| * |z 2 x|) ≤ W * s0 * (A * B) := mul_le_mul_of_nonneg_left cAB (by positivity)
  have y : c * (A * B) ≤ ε / 2 * B ^ 2 + c ^ 2 / (2 * ε) * A ^ 2 := by
    have h : 0 ≤ (ε * B - c * A) ^ 2 / (2 * ε) := by positivity
    have e : (ε * B - c * A) ^ 2 / (2 * ε) = ε / 2 * B ^ 2 + c ^ 2 / (2 * ε) * A ^ 2 - c * (A * B) := by field_simp; ring
    linarith
  have hB2 := mul_le_mul_of_nonneg_right hs (sq_nonneg B)
  have : c * (A * B) = (K + s1) * s1 * (A * B) + 2 * (W * s0 * (A * B)) := by rw [hc]; ring
  nlinarith

/-- info: 'CWFlow.Hairclip.P1X.level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level0

end CWFlow.Hairclip.P1X
