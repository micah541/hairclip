import CWFlow.Hairclip.P1X.Level0

/-!
# P1X: the level-5 inequality (a barrier, no Grönwall factor)

`TAKEOVER/P1X/DESIGN.md` §4.  `Fj t j`, `j ≤ 5`, are the derivatives of `F`.  If `‖z‖ ≤ A` and `‖z⁽⁵⁾‖ ≥ Q`, where `Q > L⁵ A`,
`L² Q ≥ 2 ‖ρ'''‖` and `∑ c_j L^j ≤ L⁷/4`, then `d/dσ ‖z⁽⁵⁾‖² < 0`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

variable {k z : ℕ → ℝ → ℝ}

/-- The derivatives `F, F', …, F⁽⁵⁾`. -/
def Fj (t : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => Ff t x
  | 1, x => -(t 0 x * t 1 x ^ 2) - t 0 x ^ 2 * t 2 x - mm t * t 0 x + t 1 x * Sx t x
  | 2, x => -(4 * t 0 x * t 1 x * t 2 x) - t 0 x ^ 2 * t 3 x - 2 * mm t * t 1 x + t 2 x * Sx t x
  | 3, x => -(t 0 x ^ 2 * t 4 x) - 6 * t 0 x * t 1 x * t 3 x - 4 * t 0 x * t 2 x ^ 2 - 3 * t 1 x ^ 2 * t 2 x - 3 * mm t * t 2 x
      + t 3 x * Sx t x
  | 4, x => -(t 0 x ^ 2 * t 5 x) - 8 * t 0 x * t 1 x * t 4 x - 14 * t 0 x * t 2 x * t 3 x - 8 * t 1 x ^ 2 * t 3 x
      - 10 * t 1 x * t 2 x ^ 2 - 4 * mm t * t 3 x + t 4 x * Sx t x
  | 5, x => -(t 0 x ^ 2 * t 6 x) - 10 * t 0 x * t 1 x * t 5 x - 15 * t 1 x ^ 2 * t 4 x - 22 * t 0 x * t 2 x * t 4 x
      - 50 * t 1 x * t 2 x * t 3 x - 14 * t 0 x * t 3 x ^ 2 - 10 * t 2 x ^ 3 - 5 * mm t * t 4 x + t 5 x * Sx t x
  | _ + 6, _ => 0

theorem Fj_der (hk : SJ k) {j : ℕ} (hj : j < 5) (x : ℝ) : HasDerivAt (Fj k j) (Fj k (j + 1) x) x := by
  have t := fun i => hk i x
  have s := Sx_der hk x
  interval_cases j
  · exact ((((t 0).pow 2).mul (t 1)).neg.add ((t 0).mul s)).congr_deriv (by simp only [Fj, Nat.reduceAdd]; norm_num; ring)
  · exact (((((t 0).mul ((t 1).pow 2)).neg.sub (((t 0).pow 2).mul (t 2))).sub ((t 0).const_mul (mm k))).add ((t 1).mul s)).congr_deriv
      (by simp only [Fj, Nat.reduceAdd]; norm_num; ring)
  · exact ((((((t 0).const_mul 4).mul (t 1)).mul (t 2)).neg.sub (((t 0).pow 2).mul (t 3))).sub ((t 1).const_mul (2 * mm k))
      |>.add ((t 2).mul s)).congr_deriv (by simp only [Fj, Nat.reduceAdd]; norm_num; ring)
  · exact (((((((t 0).pow 2).mul (t 4)).neg.sub ((((t 0).const_mul 6).mul (t 1)).mul (t 3))).sub
      (((t 0).const_mul 4).mul ((t 2).pow 2))).sub ((((t 1).pow 2).const_mul 3).mul (t 2))).sub ((t 2).const_mul (3 * mm k))
      |>.add ((t 3).mul s)).congr_deriv (by simp only [Fj, Nat.reduceAdd]; norm_num; ring)
  · exact ((((((((t 0).pow 2).mul (t 5)).neg.sub ((((t 0).const_mul 8).mul (t 1)).mul (t 4))).sub
      ((((t 0).const_mul 14).mul (t 2)).mul (t 3))).sub ((((t 1).pow 2).const_mul 8).mul (t 3))).sub
      (((t 1).const_mul 10).mul ((t 2).pow 2))).sub ((t 3).const_mul (4 * mm k)) |>.add ((t 4).mul s)).congr_deriv
      (by simp only [Fj, Nat.reduceAdd]; norm_num; ring)

theorem Fj_cont (hk : SJ k) (j : ℕ) : Continuous (Fj k j) := by
  have c := hk.cont
  have s := Sx_cont hk
  match j with
  | 0 => unfold Fj Ff; fun_prop
  | 1 => unfold Fj; fun_prop
  | 2 => unfold Fj; fun_prop
  | 3 => unfold Fj; fun_prop
  | 4 => unfold Fj; fun_prop
  | 5 => unfold Fj; fun_prop
  | _ + 6 => unfold Fj; fun_prop

theorem Fj4_end (hE : KEnd k) : Fj k 4 0 = 0 ∧ Fj k 4 π = 0 := by
  have a := hE 0; have b := hE 1; have c := hE 2
  simp only [mul_zero, zero_add, Nat.reduceMul, Nat.reduceAdd] at a b c
  constructor
  · simp [Fj, a.1, b.1, c.1, Sx_zero]
  · simp [Fj, a.2, b.2, c.2, Sx_pi]

/-- The exact level-5 identity. `r 3, r 4, r 5` are the derivatives of the residual. -/
theorem level5_id {r : ℕ → ℝ → ℝ} (hk : SJ k) (hz : SJ z) (hkE : KEnd k) (hzE : PEnd z) (hr : ∀ j ∈ Icc 3 4, ∀ x, HasDerivAt (r j) (r (j + 1) x) x)
    (r5 : Continuous (r 5)) (h0 : r 4 0 = 0) (h1 : r 4 π = 0) :
    (I0 fun x => z 5 x * (-z 9 x + (Fj (tp k z) 5 x - Fj k 5 x) - r 5 x)) =
      -nm (z 7) ^ 2 + I0 fun x => z 7 x * ((Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) := by
  have cz := hz.cont
  have hT := tp_SJ hk hz
  have hTE := tp_end hkE hzE
  have cF := Fj_cont hk
  have cF' := Fj_cont hT
  have cr4 : Continuous (r 4) := continuous_iff_continuousAt.2 fun x => (hr 4 (by simp) x).continuousAt
  have cr3 : Continuous (r 3) := continuous_iff_continuousAt.2 fun x => (hr 3 (by simp) x).continuousAt
  have z6 := hzE 3
  simp only [Nat.reduceMul] at z6
  have a1 := ibp hz hz 5 8 (hzE.mul0 5 8 (by norm_num)).1 (hzE.mul0 5 8 (by norm_num)).2
  have a2 := ibp hz hz 6 7 (hzE.mul0 6 7 (by norm_num)).1 (hzE.mul0 6 7 (by norm_num)).2
  simp only [Nat.reduceAdd] at a1 a2
  have b1 : (I0 fun x => z 5 x * ((Fj (tp k z) 5 x - Fj k 5 x) - r 5 x)) =
      -I0 fun x => z 6 x * ((Fj (tp k z) 4 x - Fj k 4 x) - r 4 x) :=
    ibpf (f := z 5) (g := fun x => (Fj (tp k z) 4 x - Fj k 4 x) - r 4 x) (hz 5)
      (fun x => ((Fj_der hT (by norm_num) x).sub (Fj_der hk (by norm_num) x)).sub (hr 4 (by simp) x)) (cz 6) (by fun_prop)
      (by rw [(Fj4_end hTE).1, (Fj4_end hkE).1, h0]; ring) (by rw [(Fj4_end hTE).2, (Fj4_end hkE).2, h1]; ring)
  have b2 : (I0 fun x => z 6 x * ((Fj (tp k z) 4 x - Fj k 4 x) - r 4 x)) =
      -I0 fun x => z 7 x * ((Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) :=
    ibpf (f := z 6) (g := fun x => (Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) (hz 6)
      (fun x => ((Fj_der hT (by norm_num) x).sub (Fj_der hk (by norm_num) x)).sub (hr 3 (by simp) x)) (cz 7) (by fun_prop)
      (by rw [z6.1]; ring) (by rw [z6.2]; ring)
  have e : (I0 fun x => z 5 x * (-z 9 x + (Fj (tp k z) 5 x - Fj k 5 x) - r 5 x)) =
      -(I0 fun x => z 5 x * z 9 x) + I0 fun x => z 5 x * ((Fj (tp k z) 5 x - Fj k 5 x) - r 5 x) := by
    rw [← neg_one_mul, ← I0_mul, ← I0_add (by fun_prop) (by fun_prop)]
    exact I0_congr fun x => by ring
  have e2 : nm (z 7) ^ 2 = I0 fun x => z 7 x * z 7 x := by rw [nm_sq]; exact I0_congr fun x => by ring
  rw [e, b1, b2, a1, a2, e2]; ring

/-! ### The bound of `F⁽³⁾(θ_c + z) - F⁽³⁾(θ_c)` -/

theorem nm_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Icc 0 π, |f x| ≤ g x) : nm f ≤ nm g :=
  sqrt_le_sqrt (I0_mono (by fun_prop) (by fun_prop) fun x hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)

theorem nm_abs (f : ℝ → ℝ) : nm (fun x => |f x|) = nm f := by simp [nm, sq_abs]

/-- `|f| ≤ ∑ a_j |g_j| + b` gives the bound of the norms. -/
theorem nm_lin5 {f g1 g2 g3 g4 g5 : ℝ → ℝ} {a1 a2 a3 a4 a5 b : ℝ} (hf : Continuous f) (h1 : Continuous g1) (h2 : Continuous g2)
    (h3 : Continuous g3) (h4 : Continuous g4) (h5 : Continuous g5) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3) (p4 : 0 ≤ a4) (p5 : 0 ≤ a5)
    (pb : 0 ≤ b) (h : ∀ x ∈ Icc 0 π, |f x| ≤ a1 * |g1 x| + (a2 * |g2 x| + (a3 * |g3 x| + (a4 * |g4 x| + (a5 * |g5 x| + b))))) :
    nm f ≤ a1 * nm g1 + (a2 * nm g2 + (a3 * nm g3 + (a4 * nm g4 + (a5 * nm g5 + √π * b)))) := by
  refine (nm_mono hf (by fun_prop) h).trans ?_
  have s : ∀ {a : ℝ} {g : ℝ → ℝ}, 0 ≤ a → nm (fun x => a * |g x|) = a * nm g := fun {a g} ha => by
    rw [nm_smul, abs_of_nonneg ha, nm_abs]
  have c : nm (fun _ => b) = √π * b := by
    unfold nm; rw [I0_const, sqrt_mul pi_pos.le, sqrt_sq pb]
  refine (nm_add (by fun_prop) (by fun_prop)).trans (add_le_add (s p1).le ?_)
  refine (nm_add (by fun_prop) (by fun_prop)).trans (add_le_add (s p2).le ?_)
  refine (nm_add (by fun_prop) (by fun_prop)).trans (add_le_add (s p3).le ?_)
  refine (nm_add (by fun_prop) (by fun_prop)).trans (add_le_add (s p4).le ?_)
  exact (nm_add (by fun_prop) (by fun_prop)).trans (add_le_add (s p5).le c.le)

/-- `|S| ≤ π sup θ''²`. -/
theorem Sx_abs {t : ℕ → ℝ → ℝ} (ht : SJ t) {W x : ℝ} (h : ∀ y ∈ Icc 0 π, |t 1 y| ≤ W) (hx : x ∈ Icc 0 π) : |Sx t x| ≤ π * W ^ 2 := by
  have hp := pi_pos
  have c : Continuous fun y => t 1 y ^ 2 := (ht.cont 1).pow 2
  have h' : ∀ y ∈ Icc 0 π, t 1 y ^ 2 ≤ W ^ 2 := fun y hy => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h y hy) 2
  have a1 : (∫ y in (0 : ℝ)..x, t 1 y ^ 2) ≤ x * W ^ 2 := by
    have := integral_mono_on (μ := volume) hx.1 (c.intervalIntegrable 0 x) (intervalIntegrable_const (c := W ^ 2)) fun y hy => h' y ⟨hy.1, hy.2.trans hx.2⟩
    simpa using this
  have a0 : 0 ≤ ∫ y in (0 : ℝ)..x, t 1 y ^ 2 := integral_nonneg hx.1 fun _ _ => sq_nonneg _
  have m1 : mm t ≤ W ^ 2 := by
    unfold mm; rw [div_le_iff₀ hp]
    have := I0_mono c (continuous_const (y := W ^ 2)) h'
    rw [I0_const] at this; linarith
  have m0 : 0 ≤ mm t := div_nonneg (I0_nonneg fun _ _ => sq_nonneg _) hp.le
  have b1 : x * mm t ≤ x * W ^ 2 := mul_le_mul_of_nonneg_left m1 hx.1
  have b0 : 0 ≤ x * mm t := mul_nonneg hx.1 m0
  have b2 : x * W ^ 2 ≤ π * W ^ 2 := mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  unfold Sx
  rw [abs_le]; constructor <;> linarith

theorem mm_diff (hk : SJ k) (hz : SJ z) {e2 : ℝ} (h : ∀ y ∈ Icc 0 π, |tp k z 1 y + k 1 y| ≤ e2) :
    (I0 fun y => |tp k z 1 y ^ 2 - k 1 y ^ 2|) ≤ e2 * (√π * nm (z 2)) ∧ |mm (tp k z) - mm k| ≤ e2 * (√π * nm (z 2)) / π := by
  have c := (tp_SJ hk hz).cont 1
  have c' := hk.cont 1
  have cz := hz.cont 2
  have he := (abs_nonneg _).trans (h 0 ⟨le_rfl, pi_pos.le⟩)
  have a : (I0 fun y => |tp k z 1 y ^ 2 - k 1 y ^ 2|) ≤ e2 * (√π * nm (z 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (I0_abs_le cz) he)
    rw [← I0_mul]
    refine I0_mono (by fun_prop) (by fun_prop) fun y hy => ?_
    have e : tp k z 1 y ^ 2 - k 1 y ^ 2 = (tp k z 1 y + k 1 y) * z 2 y := by simp only [tp]; ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (h y hy) (abs_nonneg _)
  refine ⟨a, ?_⟩
  have e : mm (tp k z) - mm k = (I0 fun y => tp k z 1 y ^ 2 - k 1 y ^ 2) / π := by
    unfold mm; rw [I0_sub (by fun_prop) (by fun_prop), sub_div]
  rw [e, abs_div, abs_of_pos pi_pos]
  exact div_le_div_of_nonneg_right ((abs_integral_le_integral_abs pi_pos.le).trans a) pi_pos.le

theorem Sx_diff (hk : SJ k) (hz : SJ z) {e2 x : ℝ} (h : ∀ y ∈ Icc 0 π, |tp k z 1 y + k 1 y| ≤ e2) (hx : x ∈ Icc 0 π) :
    |Sx (tp k z) x - Sx k x| ≤ 2 * (e2 * (√π * nm (z 2))) := by
  have c : Continuous fun y => tp k z 1 y ^ 2 := ((tp_SJ hk hz).cont 1).pow 2
  have c' : Continuous fun y => k 1 y ^ 2 := (hk.cont 1).pow 2
  obtain ⟨a, b⟩ := mm_diff hk hz h
  have hb := mul_le_mul hx.2 b (abs_nonneg _) pi_pos.le
  rw [mul_div_cancel₀ _ pi_ne_zero] at hb
  have e : Sx (tp k z) x - Sx k x = (∫ y in (0 : ℝ)..x, (tp k z 1 y ^ 2 - k 1 y ^ 2)) - x * (mm (tp k z) - mm k) := by
    unfold Sx; rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (c'.intervalIntegrable _ _)]; ring
  have h1 : |∫ y in (0 : ℝ)..x, (tp k z 1 y ^ 2 - k 1 y ^ 2)| ≤ I0 fun y => |tp k z 1 y ^ 2 - k 1 y ^ 2| := by
    refine (abs_integral_le_integral_abs hx.1).trans ?_
    have cc : Continuous fun y => |tp k z 1 y ^ 2 - k 1 y ^ 2| := (c.sub c').abs
    unfold I0
    rw [← integral_add_adjacent_intervals (cc.intervalIntegrable 0 x) (cc.intervalIntegrable x π)]
    linarith [integral_nonneg (f := fun y => |tp k z 1 y ^ 2 - k 1 y ^ 2|) (μ := volume) hx.2 fun y _ => abs_nonneg _]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx.1]
  linarith

/-- The coefficients: `T j ≥ sup |k j|`, `V j ≥ sup |k j + z (j+1)|`. -/
def cc (T V : ℕ → ℝ) : ℕ → ℝ
  | 1 => (V 0 + T 0) * T 4 + 6 * (T 1 * T 3) + 4 * T 2 ^ 2
  | 2 => 6 * (V 0 * T 3) + 6 * ((V 1 + T 1) * T 2) + 2 * π * ((V 1 + T 1) * T 3)
  | 3 => 4 * (V 0 * (V 2 + T 2)) + 6 * V 1 ^ 2
  | 4 => 6 * (V 0 * V 1) + π * V 1 ^ 2
  | 5 => V 0 ^ 2
  | _ => 0

theorem cc_nonneg {T V : ℕ → ℝ} (t0 : 0 ≤ T 0) (t1 : 0 ≤ T 1) (t2 : 0 ≤ T 2) (t3 : 0 ≤ T 3) (t4 : 0 ≤ T 4) (v0 : 0 ≤ V 0) (v1 : 0 ≤ V 1)
    (v2 : 0 ≤ V 2) : ∀ j, 0 ≤ cc T V j
  | 0 => le_rfl
  | 1 => by simp only [cc]; positivity
  | 2 => by simp only [cc]; positivity
  | 3 => by simp only [cc]; positivity
  | 4 => by simp only [cc]; positivity
  | 5 => by simp only [cc]; positivity
  | _ + 6 => le_rfl

theorem F3_diff (hk : SJ k) (hz : SJ z) {T V : ℕ → ℝ} (hT : ∀ j < 5, ∀ x ∈ Icc 0 π, |k j x| ≤ T j)
    (hV : ∀ j < 4, ∀ x ∈ Icc 0 π, |tp k z j x| ≤ V j) :
    nm (fun x => Fj (tp k z) 3 x - Fj k 3 x) ≤ ∑ j ∈ Finset.Icc 1 5, cc T V j * nm (z j) := by
  have o : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have T0 : ∀ j < 5, 0 ≤ T j := fun j hj => (abs_nonneg _).trans (hT j hj 0 o)
  have V0 : ∀ j < 4, 0 ≤ V j := fun j hj => (abs_nonneg _).trans (hV j hj 0 o)
  have hK := tp_SJ hk hz
  have cz := hz.cont
  have ck := hk.cont
  have t0 := T0 0 (by norm_num); have t1 := T0 1 (by norm_num); have t2 := T0 2 (by norm_num); have t3 := T0 3 (by norm_num)
  have t4 := T0 4 (by norm_num); have v0 := V0 0 (by norm_num); have v1 := V0 1 (by norm_num); have v2 := V0 2 (by norm_num)
  have hp := pi_pos
  have he : ∀ y ∈ Icc 0 π, |tp k z 1 y + k 1 y| ≤ V 1 + T 1 := fun y hy =>
    (abs_add_le _ _).trans (add_le_add (hV 1 (by norm_num) y hy) (hT 1 (by norm_num) y hy))
  obtain ⟨-, hm⟩ := mm_diff hk hz he
  set Y2 := √π * nm (z 2) with hY2
  have Y20 : 0 ≤ Y2 := mul_nonneg (sqrt_nonneg _) (nm_nonneg _)
  have hM : |mm (tp k z)| ≤ V 1 ^ 2 := by
    have : 0 ≤ mm (tp k z) := div_nonneg (I0_nonneg fun _ _ => sq_nonneg _) hp.le
    rw [abs_of_nonneg this]; unfold mm; rw [div_le_iff₀ hp]
    have := I0_mono (f := fun y => tp k z 1 y ^ 2) ((hK.cont 1).pow 2) (continuous_const (y := V 1 ^ 2)) fun y hy => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV 1 (by norm_num) y hy) 2
    rw [I0_const] at this; linarith
  have cp := cc_nonneg (T := T) (V := V) t0 t1 t2 t3 t4 v0 v1 v2
  have key := nm_lin5 (f := fun x => Fj (tp k z) 3 x - Fj k 3 x) (g1 := z 1) (g2 := z 2) (g3 := z 3) (g4 := z 4) (g5 := z 5)
    (a1 := cc T V 1) (a2 := 6 * (V 0 * T 3) + 3 * ((V 1 + T 1) * T 2)) (a3 := cc T V 3) (a4 := cc T V 4) (a5 := cc T V 5)
    (b := 3 * T 2 * ((V 1 + T 1) * Y2 / π) + T 3 * (2 * ((V 1 + T 1) * Y2)))
    ((Fj_cont hK 3).sub (Fj_cont hk 3)) (cz 1) (cz 2) (cz 3) (cz 4) (cz 5) (cp 1) (by positivity)
    (cp 3) (cp 4) (cp 5) (by positivity) fun x hx => by
      have hS := Sx_abs hK (hV 1 (by norm_num)) hx
      have hD := Sx_diff hk hz he hx
      have k0 := hT 0 (by norm_num) x hx; have k1 := hT 1 (by norm_num) x hx; have k2 := hT 2 (by norm_num) x hx
      have k3 := hT 3 (by norm_num) x hx; have k4 := hT 4 (by norm_num) x hx
      have K0 := hV 0 (by norm_num) x hx; have K1 := hV 1 (by norm_num) x hx; have K2 := hV 2 (by norm_num) x hx
      have e : Fj (tp k z) 3 x - Fj k 3 x =
          -(tp k z 0 x ^ 2 * z 5 x + (tp k z 0 x + k 0 x) * k 4 x * z 1 x)
          - 6 * (tp k z 0 x * tp k z 1 x * z 4 x + tp k z 0 x * k 3 x * z 2 x + k 1 x * k 3 x * z 1 x)
          - 4 * (tp k z 0 x * (tp k z 2 x + k 2 x) * z 3 x + k 2 x ^ 2 * z 1 x)
          - 3 * (tp k z 1 x ^ 2 * z 3 x + (tp k z 1 x + k 1 x) * k 2 x * z 2 x)
          - 3 * (mm (tp k z) * z 3 x + k 2 x * (mm (tp k z) - mm k))
          + (Sx (tp k z) x * z 4 x + k 3 x * (Sx (tp k z) x - Sx k x)) := by
        generalize hs1 : Sx (tp k z) x = S1
        generalize hs2 : mm (tp k z) = M1
        simp only [Fj, hs1, hs2]
        simp only [tp, Nat.reduceAdd]; ring
      rw [e]
      have B : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun {a b A B} h1 h2 => by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      have P : ∀ {a A : ℝ}, |a| ≤ A → |a ^ 2| ≤ A ^ 2 := fun {a A} h => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have A2 : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B := fun {a b A B} h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
      have S2 : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a - b| ≤ A + B := fun {a b A B} h1 h2 => (abs_sub _ _).trans (add_le_add h1 h2)
      have C : ∀ {c a A : ℝ}, 0 ≤ c → |a| ≤ A → |c * a| ≤ c * A := fun {c a A} hc h => by
        rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left h hc
      have R : ∀ j, |z j x| ≤ |z j x| := fun j => le_rfl
      refine (A2 (S2 (S2 (S2 (S2 ((abs_neg _).le.trans (A2 (B (P K0) (R 5)) (B (B (A2 K0 k0) k4) (R 1))))
        (C (by norm_num) (A2 (A2 (B (B K0 K1) (R 4)) (B (B K0 k3) (R 2))) (B (B k1 k3) (R 1)))))
        (C (by norm_num) (A2 (B (B K0 (A2 K2 k2)) (R 3)) (B (P k2) (R 1)))))
        (C (by norm_num) (A2 (B (P K1) (R 3)) (B (B (A2 K1 k1) k2) (R 2)))))
        (C (by norm_num) (A2 (B hM (R 3)) (B k2 hm))))
        (A2 (B hS (R 4)) (B k3 hD))).trans (le_of_eq ?_)
      simp only [cc]; ring
  refine key.trans (le_of_eq ?_)
  have hs : ∑ j ∈ Finset.Icc 1 5, cc T V j * nm (z j) = cc T V 1 * nm (z 1) + cc T V 2 * nm (z 2) + cc T V 3 * nm (z 3)
      + cc T V 4 * nm (z 4) + cc T V 5 * nm (z 5) := by
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]; simp [Finset.sum_insert]; ring
  have hsq : √π * √π = π := mul_self_sqrt hp.le
  have hb : √π * (3 * T 2 * ((V 1 + T 1) * Y2 / π) + T 3 * (2 * ((V 1 + T 1) * Y2))) =
      (3 * ((V 1 + T 1) * T 2) + 2 * π * ((V 1 + T 1) * T 3)) * nm (z 2) := by
    rw [hY2]
    have h1 : √π * (3 * T 2 * ((V 1 + T 1) * (√π * nm (z 2)) / π) + T 3 * (2 * ((V 1 + T 1) * (√π * nm (z 2))))) =
        (√π * √π) / π * (3 * T 2 * ((V 1 + T 1) * nm (z 2))) + (√π * √π) * (T 3 * (2 * ((V 1 + T 1) * nm (z 2)))) := by ring
    rw [h1, hsq, div_self pi_ne_zero]; ring
  rw [hs, hb]; simp only [cc]; ring

/-- **Level 5.** Above `Q` the norm of the fifth derivative decreases. -/
theorem level5 {r : ℕ → ℝ → ℝ} {T V : ℕ → ℝ} {A L Q r3 : ℝ} (hk : SJ k) (hz : SJ z) (hkE : KEnd k) (hzE : PEnd z)
    (hr : ∀ j ∈ Icc 3 4, ∀ x, HasDerivAt (r j) (r (j + 1) x) x) (r5 : Continuous (r 5)) (h0 : r 4 0 = 0) (h1 : r 4 π = 0)
    (hT : ∀ j < 5, ∀ x ∈ Icc 0 π, |k j x| ≤ T j) (hV : ∀ j < 4, ∀ x ∈ Icc 0 π, |tp k z j x| ≤ V j) (hL : 0 < L)
    (hc : ∑ j ∈ Finset.Icc 1 5, cc T V j * L ^ j ≤ L ^ 7 / 4) (hA : nm (z 0) ≤ A) (hQ0 : 0 < Q) (hQ1 : L ^ 5 * A < Q)
    (hr3 : nm (r 3) ≤ r3) (hQ2 : 2 * r3 ≤ L ^ 2 * Q) (hQ : Q ≤ nm (z 5)) :
    (I0 fun x => z 5 x * (-z 9 x + (Fj (tp k z) 5 x - Fj k 5 x) - r 5 x)) < 0 := by
  have o : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have T0 : ∀ j < 5, 0 ≤ T j := fun j hj => (abs_nonneg _).trans (hT j hj 0 o)
  have V0 : ∀ j < 4, 0 ≤ V j := fun j hj => (abs_nonneg _).trans (hV j hj 0 o)
  rw [level5_id hk hz hkE hzE hr r5 h0 h1]
  set Y := nm (z 7) with hY
  have Y0 : 0 ≤ Y := nm_nonneg _
  -- interpolation between `z` and `z⁽⁷⁾`
  have hB : A < Y / L ^ 7 := by
    by_contra h
    have := interp hz hzE (n := 7) hL hA (by rw [← hY]; rw [not_lt, div_le_iff₀ (by positivity)] at h; linarith) 5 (by norm_num)
    linarith
  have hj : ∀ j ≤ 7, nm (z j) ≤ L ^ j * (Y / L ^ 7) := interp hz hzE hL (hA.trans hB.le) (by rw [mul_div_cancel₀ _ (by positivity)])
  have h5 : L ^ 2 * Q ≤ Y := by
    have h := hQ.trans (hj 5 (by norm_num))
    have : L ^ 2 * (L ^ 5 * (Y / L ^ 7)) = Y := by field_simp
    calc L ^ 2 * Q ≤ L ^ 2 * (L ^ 5 * (Y / L ^ 7)) := by gcongr
      _ = Y := this
  have hY1 : 0 < Y := lt_of_lt_of_le (by positivity) h5
  have cr3 : Continuous (r 3) := continuous_iff_continuousAt.2 fun x => (hr 3 (by simp) x).continuousAt
  have c3 := (Fj_cont (tp_SJ hk hz) 3).sub (Fj_cont hk 3)
  have hF : nm (fun x => Fj (tp k z) 3 x - Fj k 3 x) ≤ Y / 4 := by
    refine (F3_diff hk hz hT hV).trans ?_
    have t0 := T0 0 (by norm_num); have t1 := T0 1 (by norm_num); have t2 := T0 2 (by norm_num); have t3 := T0 3 (by norm_num)
    have t4 := T0 4 (by norm_num); have v0 := V0 0 (by norm_num); have v1 := V0 1 (by norm_num); have v2 := V0 2 (by norm_num)
    have hp := pi_pos
    calc _ ≤ ∑ j ∈ Finset.Icc 1 5, cc T V j * (L ^ j * (Y / L ^ 7)) := by
          refine Finset.sum_le_sum fun j hj' => ?_
          rw [Finset.mem_Icc] at hj'
          have h' : 0 ≤ cc T V j := cc_nonneg t0 t1 t2 t3 t4 v0 v1 v2 j
          exact mul_le_mul_of_nonneg_left (hj j (by omega)) h'
      _ = (∑ j ∈ Finset.Icc 1 5, cc T V j * L ^ j) * (Y / L ^ 7) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ L ^ 7 / 4 * (Y / L ^ 7) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Y / 4 := by field_simp
  have hI : (I0 fun x => z 7 x * ((Fj (tp k z) 3 x - Fj k 3 x) - r 3 x)) ≤ nm (z 7) * nm (fun x => (Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) :=
    cs' (hz.cont 7) (c3.sub cr3)
  have hn : nm (fun x => (Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) ≤ Y / 4 + r3 := by
    have h := nm_add c3 cr3.neg
    simp only [Pi.sub_apply, Pi.neg_apply, ← sub_eq_add_neg] at h
    refine h.trans (add_le_add hF ?_)
    exact (nm_neg (r 3)).le.trans hr3
  have h3 : Y * nm (fun x => (Fj (tp k z) 3 x - Fj k 3 x) - r 3 x) ≤ Y * (Y / 4 + r3) := mul_le_mul_of_nonneg_left hn Y0
  rw [← hY] at hI
  nlinarith

/-- info: 'CWFlow.Hairclip.P1X.level5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level5

end CWFlow.Hairclip.P1X
