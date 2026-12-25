import CWFlow.Hairclip.P2.Zone

/-!
# P2K: the spline of the step-4 base at one time, and its reflection

Knots `x 0 < x 1 < … < x (n+1) = ℓ`; on `[x e, x (e+1)]` the curvature is the polynomial of degree 11 in `u = (x - x e)/h` with prescribed
derivatives `v e m`, `v (e+1) m` of order `m ≤ 4` at both ends, plus `u⁵(1-u)⁵(p e + q e u)`.  (Program: `step4/t1/rep.py`, `t6/base.py`.)
`kB`: this spline on `(-∞, ℓ)`, its mirror image `k(2ℓ - x)` beyond.  `kB_jet`: if `v (n+1) 1 = v (n+1) 3 = 0` then `kB` is `C⁴` on `ℝ`, across `ℓ` too.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.P2 (JetR)

/-! ### Gluing -/

def glue (c : ℝ) (f g : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := if x < c then f j x else g j x
def glueL (c : ℝ) (f g : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := if x ≤ c then f j x else g j x
/-- Mirror image at `l`. -/
def rf (l : ℝ) (f : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := (-1) ^ j * f j (2 * l - x)

section
variable {n : ℕ} {c l : ℝ} {f g : ℕ → ℝ → ℝ}

theorem JetR.congr' (h : JetR n f) (e : ∀ j ≤ n, f j = g j) : JetR n g :=
  ⟨fun j hj => by rw [← e j hj.le, ← e (j + 1) hj]; exact h.der j hj, by rw [← e n le_rfl]; exact h.top⟩

theorem glue_eq_glueL {j : ℕ} (e : f j c = g j c) : glue c f g j = glueL c f g j := by
  funext x
  unfold glue glueL
  rcases lt_trichotomy x c with h | h | h
  · rw [if_pos h, if_pos h.le]
  · subst h; rw [if_neg (lt_irrefl _), if_pos le_rfl, e]
  · rw [if_neg (not_lt.2 h.le), if_neg (not_le.2 h)]

theorem glue_jet (hf : JetR n f) (hg : JetR n g) (e : ∀ j ≤ n, f j c = g j c) : JetR n (glue c f g) where
  der j hj x := by
    rcases lt_trichotomy x c with h | h | h
    · refine ((hf.der j hj x).congr_of_eventuallyEq ?_).congr_deriv (by unfold glue; rw [if_pos h])
      filter_upwards [Iio_mem_nhds h] with y hy
      unfold glue; rw [if_pos (mem_Iio.1 hy)]
    · subst h
      have a : HasDerivWithinAt (glue x f g j) (glue x f g (j + 1) x) (Iic x) x := by
        refine ((hf.der j hj x).hasDerivWithinAt.congr (fun y hy => ?_) ?_).congr_deriv ?_
        · rw [glue_eq_glueL (e j hj.le)]; unfold glueL; exact if_pos hy
        · unfold glue; rw [if_neg (lt_irrefl _), e j hj.le]
        · unfold glue; rw [if_neg (lt_irrefl _), e (j + 1) hj]
      have b : HasDerivWithinAt (glue x f g j) (glue x f g (j + 1) x) (Ici x) x := by
        refine ((hg.der j hj x).hasDerivWithinAt.congr (fun y hy => ?_) ?_).congr_deriv ?_
        · unfold glue; exact if_neg (not_lt.2 hy)
        · unfold glue; exact if_neg (lt_irrefl _)
        · unfold glue; rw [if_neg (lt_irrefl _)]
      have := a.union b
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · refine ((hg.der j hj x).congr_of_eventuallyEq ?_).congr_deriv (by unfold glue; rw [if_neg (not_lt.2 h.le)])
      filter_upwards [Ioi_mem_nhds h] with y hy
      unfold glue; rw [if_neg (not_lt.2 (le_of_lt hy))]
  top := by
    rw [glue_eq_glueL (e n le_rfl)]
    exact hf.top.if_le hg.top continuous_id continuous_const fun x hx => by have : x = c := hx
                                                                            rw [this]; exact e n le_rfl

theorem rf_jet (hf : JetR n f) : JetR n (rf l f) where
  der j hj x := by
    have := ((hf.der j hj (2 * l - x)).comp x ((hasDerivAt_id x).const_sub (2 * l))).const_mul ((-1 : ℝ) ^ j)
    exact this.congr_deriv (by unfold rf; ring)
  top := (hf.top.comp (continuous_const.sub continuous_id)).const_mul _

/-- One-sided derivative of the last continuous derivative, with sizes. -/
structure RD (m : ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  d : ∀ x, HasDerivWithinAt (f m) (f (m + 1) x) (Ioi x) x
  meas : Measurable (f (m + 1))
  bd : ∀ R, ∃ M, ∀ x, |x| ≤ R → |f (m + 1) x| ≤ M
structure LD (m : ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  d : ∀ x, HasDerivWithinAt (f m) (f (m + 1) x) (Iio x) x
  meas : Measurable (f (m + 1))
  bd : ∀ R, ∃ M, ∀ x, |x| ≤ R → |f (m + 1) x| ≤ M

theorem JetR.rd {m : ℕ} (h : JetR (m + 1) f) : RD m f ∧ LD m f := by
  have b : ∀ R, ∃ M, ∀ x, |x| ≤ R → |f (m + 1) x| ≤ M := fun R => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn h.top.continuousOn
    exact ⟨M, fun x hx => hM x (abs_le.1 hx)⟩
  exact ⟨⟨fun x => (h.der m (by omega) x).hasDerivWithinAt, h.top.measurable, b⟩,
    ⟨fun x => (h.der m (by omega) x).hasDerivWithinAt, h.top.measurable, b⟩⟩

theorem glue_rd {m : ℕ} (hf : RD m f) (hg : RD m g) : RD m (glue c f g) where
  d x := by
    by_cases h : x < c
    · refine ((hf.d x).congr_of_eventuallyEq ?_ (by unfold glue; rw [if_pos h])).congr_deriv (by unfold glue; rw [if_pos h])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      unfold glue; rw [if_pos (mem_Iio.1 hy)]
    · refine ((hg.d x).congr (fun y hy => ?_) (by unfold glue; rw [if_neg h])).congr_deriv (by unfold glue; rw [if_neg h])
      unfold glue; rw [if_neg (not_lt.2 ((not_lt.1 h).trans (le_of_lt hy)))]
  meas := Measurable.ite measurableSet_Iio hf.meas hg.meas
  bd R := by
    obtain ⟨A, hA⟩ := hf.bd R
    obtain ⟨B, hB⟩ := hg.bd R
    refine ⟨max A B, fun x hx => ?_⟩
    unfold glue; split_ifs
    · exact (hA x hx).trans (le_max_left _ _)
    · exact (hB x hx).trans (le_max_right _ _)

theorem glueL_ld {m : ℕ} (hf : LD m f) (hg : LD m g) : LD m (glueL c f g) where
  d x := by
    by_cases h : x ≤ c
    · refine ((hf.d x).congr (fun y hy => ?_) (by unfold glueL; rw [if_pos h])).congr_deriv (by unfold glueL; rw [if_pos h])
      unfold glueL; rw [if_pos ((le_of_lt hy).trans h)]
    · refine ((hg.d x).congr_of_eventuallyEq ?_ (by unfold glueL; rw [if_neg h])).congr_deriv (by unfold glueL; rw [if_neg h])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (not_le.1 h))] with y hy
      unfold glueL; rw [if_neg (not_le.2 hy)]
  meas := Measurable.ite measurableSet_Iic hf.meas hg.meas
  bd R := by
    obtain ⟨A, hA⟩ := hf.bd R
    obtain ⟨B, hB⟩ := hg.bd R
    refine ⟨max A B, fun x hx => ?_⟩
    unfold glueL; split_ifs
    · exact (hA x hx).trans (le_max_left _ _)
    · exact (hB x hx).trans (le_max_right _ _)

theorem rf_rd {m : ℕ} (hf : LD m f) : RD m (rf l f) where
  d x := by
    have i : HasDerivWithinAt (fun y : ℝ => 2 * l - y) (-1) (Ioi x) x := ((hasDerivAt_id x).const_sub (2 * l)).hasDerivWithinAt
    have mt : MapsTo (fun y : ℝ => 2 * l - y) (Ioi x) (Iio (2 * l - x)) := fun y hy => by
      have : x < y := hy
      show 2 * l - y < 2 * l - x
      linarith
    have := ((hf.d (2 * l - x)).comp x i mt).const_mul ((-1 : ℝ) ^ m)
    exact this.congr_deriv (by unfold rf; ring)
  meas := (hf.meas.comp (measurable_const.sub measurable_id)).const_mul _
  bd R := by
    obtain ⟨A, hA⟩ := hf.bd (2 * |l| + R)
    refine ⟨A, fun x hx => ?_⟩
    unfold rf
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine hA _ ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_two]; linarith

end

/-! ### One element -/

/-- `j`-th derivative of `∑_{i<12} c i uⁱ`. -/
def ej (c : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range 12, c i * (i.descFactorial j : ℝ) * u ^ (i - j)

theorem ej_der (c : ℕ → ℝ) (j : ℕ) (u : ℝ) : HasDerivAt (ej c j) (ej c (j + 1) u) u := by
  unfold ej
  refine HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow (i - j) u).const_mul _).congr_deriv ?_
  rw [Nat.descFactorial_succ, show i - (j + 1) = i - j - 1 by omega]
  push_cast
  ring

/-- Monomial coefficients of the element: derivatives `a m` at `u = 0`, `b m` at `u = 1` (`m ≤ 4`), plus `u⁵(1-u)⁵(p + q u)`. -/
def ec (a b : ℕ → ℝ) (p q : ℝ) : ℕ → ℝ
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2 / 2
  | 3 => a 3 / 6
  | 4 => a 4 / 24
  | 5 => -126 * a 0 - 70 * a 1 - 35 * a 2 / 2 - 5 * a 3 / 2 - 5 * a 4 / 24 + 126 * b 0 - 56 * b 1 + 21 * b 2 / 2 - b 3 + b 4 / 24 + p
  | 6 => 420 * a 0 + 224 * a 1 + 105 * a 2 / 2 + 20 * a 3 / 3 + 5 * a 4 / 12 - 420 * b 0 + 196 * b 1 - 77 * b 2 / 2 + 23 * b 3 / 6 - b 4 / 6
      - 5 * p + q
  | 7 => -540 * a 0 - 280 * a 1 - 63 * a 2 - 15 * a 3 / 2 - 5 * a 4 / 12 + 540 * b 0 - 260 * b 1 + 53 * b 2 - 11 * b 3 / 2 + b 4 / 4
      + 10 * p - 5 * q
  | 8 => 315 * a 0 + 160 * a 1 + 35 * a 2 + 4 * a 3 + 5 * a 4 / 24 - 315 * b 0 + 155 * b 1 - 65 * b 2 / 2 + 7 * b 3 / 2 - b 4 / 6
      - 10 * p + 10 * q
  | 9 => -70 * a 0 - 35 * a 1 - 15 * a 2 / 2 - 5 * a 3 / 6 - a 4 / 24 + 70 * b 0 - 35 * b 1 + 15 * b 2 / 2 - 5 * b 3 / 6 + b 4 / 24
      + 5 * p - 10 * q
  | 10 => -p + 5 * q
  | 11 => -q
  | _ => 0

/-- Hermite function of the program (`hermite_exact`): order `m` at `u = 0`. -/
def HL (m : ℕ) (u : ℝ) : ℝ := u ^ m / (m.factorial : ℝ) * (1 - u) ^ 5 * ∑ k ∈ Finset.range (5 - m), ((4 + k).choose k : ℝ) * u ^ k

/-- The element in the form in which the program defines it. -/
theorem ej_zero_eq (a b : ℕ → ℝ) (p q u : ℝ) : ej (ec a b p q) 0 u =
    ∑ m ∈ Finset.range 5, (a m * HL m u + b m * ((-1) ^ m * HL m (1 - u))) + u ^ 5 * (1 - u) ^ 5 * (p + q * u) := by
  simp only [ej, ec, HL, Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial, Nat.factorial, Nat.choose]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

theorem ej_at0 (a b : ℕ → ℝ) (p q : ℝ) {m : ℕ} (hm : m ≤ 4) : ej (ec a b p q) m 0 = a m := by
  interval_cases m <;> simp [ej, ec, Finset.sum_range_succ, Nat.descFactorial] <;> ring

theorem ej_at1 (a b : ℕ → ℝ) (p q : ℝ) {m : ℕ} (hm : m ≤ 4) : ej (ec a b p q) m 1 = b m := by
  interval_cases m <;> simp [ej, ec, Finset.sum_range_succ, Nat.descFactorial] <;> ring

/-! ### The spline -/

section

variable (x : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (p q : ℕ → ℝ)

/-- Element `e` with its `y`-derivatives. -/
def el (e j : ℕ) (y : ℝ) : ℝ :=
  ej (ec (fun m => (x (e + 1) - x e) ^ m * v e m) (fun m => (x (e + 1) - x e) ^ m * v (e + 1) m) (p e) (q e)) j ((y - x e) / (x (e + 1) - x e))
    / (x (e + 1) - x e) ^ j

/-- Elements `0, …, n`; at a knot the right (`sp`), the left (`spL`) element. -/
def sp : ℕ → ℕ → ℝ → ℝ
  | 0 => el x v p q 0
  | n + 1 => glue (x (n + 1)) (sp n) (el x v p q (n + 1))
def spL : ℕ → ℕ → ℝ → ℝ
  | 0 => el x v p q 0
  | n + 1 => glueL (x (n + 1)) (spL n) (el x v p q (n + 1))

/-- **The curvature of the base**, `ℓ = x (n+1)`, reflected beyond `ℓ`. -/
def kB (n : ℕ) : ℕ → ℝ → ℝ := glue (x (n + 1)) (sp x v p q n) (rf (x (n + 1)) (spL x v p q n))

/-- **The angle**: `thB 0` vanishes at the tip, `thB (j+1) = kB j`. -/
def thB (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun y => ∫ t in (0 : ℝ)..y, kB x v p q n 0 t
  | j + 1 => kB x v p q n j

variable {x v p q} {n : ℕ}

theorem el_jet (e m : ℕ) : JetR m (el x v p q e) := by
  have d : ∀ j y, HasDerivAt (el x v p q e j) (el x v p q e (j + 1) y) y := fun j y => by
    unfold el
    exact (((ej_der _ j _).comp y (((hasDerivAt_id y).sub_const _).div_const _)).div_const _).congr_deriv (by
      simp only [id]
      generalize x (e + 1) - x e = h
      ring)
  exact ⟨fun j _ => d j, continuous_iff_continuousAt.2 fun y => (d m y).continuousAt⟩

theorem el_left {e m : ℕ} (h : x e < x (e + 1)) (hm : m ≤ 4) : el x v p q e m (x e) = v e m := by
  have : (x (e + 1) - x e) ^ m ≠ 0 := pow_ne_zero _ (sub_pos.2 h).ne'
  unfold el
  rw [sub_self, zero_div, ej_at0 _ _ _ _ hm, mul_div_cancel_left₀ _ this]

theorem el_right {e m : ℕ} (h : x e < x (e + 1)) (hm : m ≤ 4) : el x v p q e m (x (e + 1)) = v (e + 1) m := by
  have : (x (e + 1) - x e) ^ m ≠ 0 := pow_ne_zero _ (sub_pos.2 h).ne'
  unfold el
  rw [div_self (sub_pos.2 h).ne', ej_at1 _ _ _ _ hm, mul_div_cancel_left₀ _ this]

theorem sp_last (j : ℕ) {y : ℝ} (hy : x n ≤ y) : sp x v p q n j y = el x v p q n j y := by
  cases n with
  | zero => rfl
  | succ n => simp only [sp, glue, if_neg (not_lt.2 hy)]

theorem sp_end (hx : ∀ e ≤ n, x e < x (e + 1)) {m : ℕ} (hm : m ≤ 4) : sp x v p q n m (x (n + 1)) = v (n + 1) m := by
  rw [sp_last m (hx n le_rfl).le, el_right (hx n le_rfl) hm]

theorem sp_jet : ∀ n : ℕ, (∀ e ≤ n, x e < x (e + 1)) → JetR 4 (sp x v p q n)
  | 0, _ => el_jet 0 4
  | n + 1, hx => glue_jet (sp_jet n fun e he => hx e (by omega)) (el_jet _ 4) fun j hj => by
      rw [sp_end (fun e he => hx e (by omega)) hj, el_left (hx (n + 1) le_rfl) hj]

theorem sp_eq_spL : ∀ n : ℕ, (∀ e ≤ n, x e < x (e + 1)) → ∀ j ≤ 4, sp x v p q n j = spL x v p q n j
  | 0, _, _, _ => rfl
  | n + 1, hx, j, hj => by
      have ih := sp_eq_spL n (fun e he => hx e (by omega)) j hj
      have e : sp x v p q n j (x (n + 1)) = el x v p q (n + 1) j (x (n + 1)) := by
        rw [sp_end (fun e he => hx e (by omega)) hj, el_left (hx (n + 1) le_rfl) hj]
      simp only [sp, spL]
      rw [glue_eq_glueL e]
      funext y
      simp only [glueL, ih]

theorem spL_jet (hx : ∀ e ≤ n, x e < x (e + 1)) : JetR 4 (spL x v p q n) := JetR.congr' (sp_jet n hx) (sp_eq_spL n hx)

/-- Interpolation: the data are the derivatives at the knots. -/
theorem sp_node : ∀ n : ℕ, (∀ e ≤ n, x e < x (e + 1)) → ∀ i ≤ n + 1, ∀ m ≤ 4, sp x v p q n m (x i) = v i m
  | 0, hx, i, hi, m, hm => by
      interval_cases i
      · exact el_left (hx 0 le_rfl) hm
      · exact el_right (hx 0 le_rfl) hm
  | n + 1, hx, i, hi, m, hm => by
      rcases (show i ≤ n + 1 ∨ i = n + 2 by omega) with h | h
      · have e := sp_node n (fun e he => hx e (by omega)) i h m hm
        rcases h.lt_or_eq with h1 | h1
        · have mono : ∀ d, i + d ≤ n + 1 → x i ≤ x (i + d) := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ih => intro hd; exact (ih (by omega)).trans (hx (i + d) (by omega)).le
          have : x i < x (n + 1) := by
            have := mono (n - i) (by omega)
            rw [show i + (n - i) = n by omega] at this
            exact this.trans_lt (hx n (by omega))
          simp only [sp, glue, if_pos this]; exact e
        · subst h1
          simp only [sp, glue, if_neg (lt_irrefl _)]
          exact el_left (hx (n + 1) le_rfl) hm
      · subst h; exact sp_end hx hm

/-- **The reflected spline is `C⁴` on `ℝ`** if the first and third derivatives prescribed at `ℓ` are `0`. -/
theorem kB_jet (hx : ∀ e ≤ n, x e < x (e + 1)) (h1 : v (n + 1) 1 = 0) (h3 : v (n + 1) 3 = 0) : JetR 4 (kB x v p q n) :=
  glue_jet (sp_jet n hx) (rf_jet (spL_jet hx)) fun j hj => by
    have e : rf (x (n + 1)) (spL x v p q n) j (x (n + 1)) = (-1) ^ j * v (n + 1) j := by
      unfold rf; rw [show 2 * x (n + 1) - x (n + 1) = x (n + 1) by ring, ← sp_eq_spL n hx j hj, sp_end hx hj]
    rw [e, sp_end hx hj]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · ring
    · rw [h1]; ring
    · ring
    · rw [h3]; ring
    · ring

theorem kB_at_end (hx : ∀ e ≤ n, x e < x (e + 1)) (h1 : v (n + 1) 1 = 0) (h3 : v (n + 1) 3 = 0) :
    kB x v p q n 1 (x (n + 1)) = 0 ∧ kB x v p q n 3 (x (n + 1)) = 0 := by
  constructor <;> (unfold kB glue rf; rw [if_neg (lt_irrefl _), show 2 * x (n + 1) - x (n + 1) = x (n + 1) by ring,
    ← sp_eq_spL n hx _ (by norm_num), sp_end hx (by norm_num)])
  · rw [h1, mul_zero]
  · rw [h3, mul_zero]

theorem kB_node (hx : ∀ e ≤ n, x e < x (e + 1)) {i : ℕ} (hi : x i < x (n + 1)) (hi' : i ≤ n + 1) {m : ℕ} (hm : m ≤ 4) :
    kB x v p q n m (x i) = v i m := by
  unfold kB glue; rw [if_pos hi]; exact sp_node n hx i hi' m hm

theorem sp_rd : ∀ n : ℕ, RD 4 (sp x v p q n)
  | 0 => (JetR.rd (el_jet 0 5)).1
  | n + 1 => glue_rd (sp_rd n) (JetR.rd (el_jet _ 5)).1
theorem spL_ld : ∀ n : ℕ, LD 4 (spL x v p q n)
  | 0 => (JetR.rd (el_jet 0 5)).2
  | n + 1 => glueL_ld (spL_ld n) (JetR.rd (el_jet _ 5)).2
/-- `kB 5` is a right derivative of `kB 4`, measurable, bounded on bounded sets. -/
theorem kB_rd : RD 4 (kB x v p q n) := glue_rd (sp_rd n) (rf_rd (spL_ld n))

/-- **Reflection of the curvature.** -/
theorem kB_refl (hx : ∀ e ≤ n, x e < x (e + 1)) (y : ℝ) : kB x v p q n 0 (2 * x (n + 1) - y) = kB x v p q n 0 y := by
  have e := sp_eq_spL (p := p) (q := q) (v := v) n hx 0 (by norm_num)
  unfold kB glue rf
  rw [← e]
  rcases lt_trichotomy y (x (n + 1)) with h | h | h
  · rw [if_neg (by linarith), if_pos h, pow_zero, one_mul]; congr 1; ring
  · subst h; congr 2 <;> ring_nf
  · rw [if_pos (by linarith), if_neg (by linarith), pow_zero, one_mul]

theorem thB_jet (hx : ∀ e ≤ n, x e < x (e + 1)) (h1 : v (n + 1) 1 = 0) (h3 : v (n + 1) 3 = 0) : JetR 5 (thB x v p q n) where
  der j hj y := by
    have hk := kB_jet (p := p) (q := q) hx h1 h3
    cases j with
    | zero =>
      have c := hk.cont (j := 0) (by norm_num)
      exact integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
    | succ j => exact hk.der j (by omega) y
  top := (kB_jet hx h1 h3).top

/-- **Reflection of the angle.** -/
theorem thB_refl (hx : ∀ e ≤ n, x e < x (e + 1)) (h1 : v (n + 1) 1 = 0) (h3 : v (n + 1) 3 = 0) (y : ℝ) :
    thB x v p q n 0 (2 * x (n + 1) - y) = 2 * thB x v p q n 0 (x (n + 1)) - thB x v p q n 0 y := by
  have c := (kB_jet (p := p) (q := q) hx h1 h3).cont (j := 0) (by norm_num)
  set l := x (n + 1) with hl
  have e : ∫ t in l..2 * l - y, kB x v p q n 0 t = ∫ t in y..l, kB x v p q n 0 t := by
    have := intervalIntegral.integral_comp_sub_left (a := y) (b := l) (kB x v p q n 0) (2 * l)
    rw [show 2 * l - l = l by ring] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => kB_refl hx t
  have a := intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ := volume) 0 l) (c.intervalIntegrable l (2 * l - y))
  have b := intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ := volume) 0 y) (c.intervalIntegrable y l)
  show (∫ t in (0 : ℝ)..2 * l - y, _) = 2 * (∫ t in (0 : ℝ)..l, _) - ∫ t in (0 : ℝ)..y, _
  linarith

end

/-- info: 'CWFlow.Hairclip.P2K.thB_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thB_refl

end CWFlow.Hairclip.P2K
