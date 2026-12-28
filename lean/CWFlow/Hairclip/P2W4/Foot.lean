import CWFlow.Hairclip.P2W4.Tay

/-!
# P2W4 2: transfer from the printed polynomials to the exact foot point, and from `(t, K₀, K₁, U)`-boxes to the integrands of `Λ`

* `duF_near`: the frame derivatives at a perturbed point against those at the base value (clause `dq`);
* `TipCell.exact`: the exact foot point `x` of the base near the printed `X s`, with `|x - X s| ≤ sx`;
* `UJ`: the jets of `u` as functions of `t = tan d`, `K₀ = L κ`, `K₁ = L² κ′`, `U` (the function `ujet` of the programs); `UJ_near`: mean value theorem, one coordinate after another;
* `lamI_le`: the integrands of `Λ` from bounds of the jets of `w`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W4

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T P2W3
open CWFlow.Hairclip.P2 hiding sg_cont

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Frame derivatives -/

theorem inner_re (z n : ℂ) : ⟪z, n⟫ = z.re * n.re + z.im * n.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem nuT (S : Shrinker) (s : ℝ) : ⟪S.nu s, S.T s⟫ = 0 := by
  rw [inner_re, Shrinker.nu]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem nunu (S : Shrinker) (s : ℝ) : ⟪S.nu s, S.nu s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.norm_nu]; norm_num

theorem duF_10 (S : Shrinker) (s L t : ℝ) (z : ℂ) : duF S s L t z 1 0 = L⁻¹ * (t * (S.T s).re - (S.nu s).re) := by
  have e : ((1 : ℝ) : ℂ) + z * ((0 : ℝ) : ℂ) = 1 := by simp
  have h : ∀ n : ℂ, ⟪(1 : ℂ) / (L : ℂ), n⟫ = L⁻¹ * n.re := fun n => by
    rw [show (1 : ℂ) / (L : ℂ) = (L⁻¹) • (1 : ℂ) by rw [Complex.real_smul, Complex.ofReal_inv]; ring, real_inner_smul_left, inner_re]; simp
  rw [duF, e, h, h]; ring

theorem duF_01 (S : Shrinker) (s L t U : ℝ) : duF S s L t (pt S s U) 0 1 = L⁻¹ * (t * ⟪S.Γ s, S.T s⟫ - (⟪S.Γ s, S.nu s⟫ + U)) := by
  have e : ((0 : ℝ) : ℂ) + pt S s U * ((1 : ℝ) : ℂ) = S.Γ s + U • S.nu s := by simp [pt]
  have h : ∀ n : ℂ, ⟪(S.Γ s + U • S.nu s) / (L : ℂ), n⟫ = L⁻¹ * (⟪S.Γ s, n⟫ + U * ⟪S.nu s, n⟫) := fun n => by
    rw [show (S.Γ s + U • S.nu s) / (L : ℂ) = (L⁻¹) • (S.Γ s + U • S.nu s) by simp only [Complex.real_smul, Complex.ofReal_inv]; ring, real_inner_smul_left, inner_add_left,
      real_inner_smul_left]
  rw [duF, e, h, h, nuT, nunu]; ring

/-- **Clause `dq`**: values at the base point plus the change of the tangent and of the normal value. -/
theorem duF_near (S : Shrinker) {s L Lm t t' U v dt Du σ1 σ2 p0 p1 e0 e1 : ℝ} (L0 : 0 < Lm) (hL : Lm ≤ L) (ht : |t' - t| ≤ dt) (hv : |v| ≤ Du)
    (h1 : |(S.T s).re| ≤ σ1) (h2 : |⟪S.Γ s, S.T s⟫| ≤ σ2) (b0 : |duF S s L t (pt S s U) 1 0 - p0| ≤ e0) (b1 : |duF S s L t (pt S s U) 0 1 - p1| ≤ e1) :
    |duF S s L t' (pt S s (U + v)) 1 0 - p0| + |duF S s L t' (pt S s (U + v)) 0 1 - p1| ≤ e0 + e1 + (dt * σ1 + dt * σ2 + Du) / Lm := by
  have Lp := L0.trans_le hL
  have li : L⁻¹ ≤ Lm⁻¹ := inv_anti₀ L0 hL
  have d0 : 0 ≤ dt := (abs_nonneg _).trans ht
  have D0 : 0 ≤ Du := (abs_nonneg _).trans hv
  have s1 : 0 ≤ σ1 := (abs_nonneg _).trans h1
  have s2 : 0 ≤ σ2 := (abs_nonneg _).trans h2
  have a0 : |duF S s L t' (pt S s (U + v)) 1 0 - duF S s L t (pt S s U) 1 0| ≤ Lm⁻¹ * (dt * σ1) := by
    rw [duF_10, duF_10, show L⁻¹ * (t' * (S.T s).re - (S.nu s).re) - L⁻¹ * (t * (S.T s).re - (S.nu s).re) = L⁻¹ * ((t' - t) * (S.T s).re) by ring, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 Lp)]
    exact mul_le_mul li (mul_le_mul ht h1 (abs_nonneg _) d0) (by positivity) (inv_pos.2 L0).le
  have a1 : |duF S s L t' (pt S s (U + v)) 0 1 - duF S s L t (pt S s U) 0 1| ≤ Lm⁻¹ * (dt * σ2 + Du) := by
    rw [duF_01, duF_01, show L⁻¹ * (t' * ⟪S.Γ s, S.T s⟫ - (⟪S.Γ s, S.nu s⟫ + (U + v))) - L⁻¹ * (t * ⟪S.Γ s, S.T s⟫ - (⟪S.Γ s, S.nu s⟫ + U))
      = L⁻¹ * ((t' - t) * ⟪S.Γ s, S.T s⟫ - v) by ring, abs_mul, abs_of_pos (inv_pos.2 Lp)]
    refine mul_le_mul li ((abs_sub _ _).trans (add_le_add ?_ hv)) (abs_nonneg _) (inv_pos.2 L0).le
    rw [abs_mul]; exact mul_le_mul ht h2 (abs_nonneg _) d0
  have t0 := abs_sub_le (duF S s L t' (pt S s (U + v)) 1 0) (duF S s L t (pt S s U) 1 0) p0
  have t1 := abs_sub_le (duF S s L t' (pt S s (U + v)) 0 1) (duF S s L t (pt S s U) 0 1) p1
  have e : (dt * σ1 + dt * σ2 + Du) / Lm = Lm⁻¹ * (dt * σ1) + Lm⁻¹ * (dt * σ2 + Du) := by rw [div_eq_inv_mul]; ring
  rw [e]; linarith

/-! ### The exact foot point -/

section
variable {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r : ℝ → ℝ} {s0 s1 δ η : ℝ} {N : CellNum}

/-- The base has a foot point over `s` within `sx` of the printed one. -/
theorem _root_.CWFlow.Hairclip.P2W3.TipCell.exact (h : TipCell S b q₀ R r s0 s1 δ η N) (hb : BaseReg b) (hR : R < q₀ 1) {s : ℝ} (hs : s ∈ Icc s0 s1) {q : Fin 3 → ℝ}
    (hq : q ∈ Metric.closedBall q₀ R) {sx : ℝ} (hsx : N.ε * (q₀ 1 + R) ≤ N.mc * sx) (hw : N.xl ≤ N.X s - sx ∧ N.X s + sx ≤ N.xh) :
    ∃ x ∈ Icc N.xl N.xh, footF S b q s x = 0 ∧ |x - N.X s| ≤ sx ∧ |footV S b q s x - N.V s| ≤ N.ε' + N.ms * sx / (q₀ 1 - R) := by
  obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
  have qp : 0 < q 1 := by linarith
  have qi : 0 < (q 1)⁻¹ := inv_pos.2 qp
  have m0 := h.trig.1
  obtain ⟨e1, e2⟩ := h.res s hs q hq
  have ε0 : 0 ≤ N.ε := (abs_nonneg _).trans e1
  have sx0 : 0 ≤ sx := by
    have : 0 ≤ N.mc * sx := (mul_nonneg ε0 (by linarith)).trans hsx
    exact nonneg_of_mul_nonneg_right this m0
  have hX := (h.win s hs).2.2.2
  have slope : ∀ y ∈ Icc N.xl N.xh, ∀ z ∈ Icc N.xl N.xh, y ≤ z → (q 1)⁻¹ * N.mc * (z - y) ≤ footF S b q s z - footF S b q s y := fun y hy z hz hyz =>
    (convex_Icc N.xl N.xh).mul_sub_le_image_sub_of_le_deriv (f := footF S b q s) (C := (q 1)⁻¹ * N.mc) (fun z _ => (footF_der hb q s z).continuousAt.continuousWithinAt)
      (fun z _ => (footF_der hb q s z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(footF_der hb q s z).deriv]; exact mul_le_mul_of_nonneg_left (h.trig.2 s hs z (interior_subset hz)).1 qi.le) y hy z hz hyz
  have big : N.ε ≤ (q 1)⁻¹ * N.mc * sx := by
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ qp]
    exact (mul_le_mul_of_nonneg_left (by linarith) ε0).trans hsx
  have hl : N.X s - sx ∈ Icc N.xl N.xh := ⟨hw.1, by linarith [hX.2]⟩
  have hr : N.X s + sx ∈ Icc N.xl N.xh := ⟨by linarith [hX.1], hw.2⟩
  have f1 := slope _ hl _ hX (by linarith)
  have f2 := slope _ hX _ hr (by linarith)
  rw [sub_sub_cancel] at f1
  rw [add_sub_cancel_left] at f2
  obtain ⟨b1, b2⟩ := abs_le.1 e1
  have cF : ContinuousOn (footF S b q s) (Icc (N.X s - sx) (N.X s + sx)) := fun z _ => (footF_der hb q s z).continuousAt.continuousWithinAt
  obtain ⟨x, hx, fx⟩ := intermediate_value_Icc (by linarith) cF (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have dx : |x - N.X s| ≤ sx := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx' : x ∈ Icc N.xl N.xh := ⟨hw.1.trans hx.1, hx.2.trans hw.2⟩
  have ms0 : 0 ≤ N.ms := (abs_nonneg _).trans (h.trig.2 s hs _ hx').2
  refine ⟨x, hx', fx, dx, ?_⟩
  have v2 : |footV S b q s x - footV S b q s (N.X s)| ≤ (q 1)⁻¹ * N.ms * |x - N.X s| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := footV S b q s) (C := (q 1)⁻¹ * N.ms) (s := Icc N.xl N.xh)
      (fun z _ => (footV_der hb q s z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos qi]; exact mul_le_mul_of_nonneg_left (h.trig.2 s hs z hz).2 qi.le) (convex_Icc _ _) hX hx'
    simpa [Real.norm_eq_abs] using this
  have v3 : (q 1)⁻¹ * N.ms * |x - N.X s| ≤ N.ms * sx / (q₀ 1 - R) := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul (inv_anti₀ (by linarith) (by linarith)) (mul_le_mul_of_nonneg_left dx ms0) (by positivity) (inv_pos.2 (by linarith)).le
  linarith [abs_sub_le (footV S b q s x) (footV S b q s (N.X s)) (N.V s)]

/-- The angle jets between the exact and the printed foot point. -/
theorem _root_.CWFlow.Hairclip.P2W3.TipCell.jet_exact (h : TipCell S b q₀ R r s0 s1 δ η N) (hb : BaseReg b) {s : ℝ} (hs : s ∈ Icc s0 s1) {x sx : ℝ} (hx : x ∈ Icc N.xl N.xh)
    (hd : |x - N.X s| ≤ sx) : ∀ i ≤ 2, |b.ft i (N.X s) - b.ft i x| ≤ N.K i * sx := by
  intro i hi
  obtain ⟨j1, -⟩ := h.jet i hi
  rw [abs_sub_comm]
  exact (hb.ft_lip (j := i) (by omega) (fun z hz => (j1 z hz).1) hx (h.win s hs).2.2.2).trans (mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans (j1 x hx).1))
end

/-! ### The jets of `u` as functions of `(t, K₀, K₁, U)` -/

/-- `u, u′, u″, u‴` (`ujet` of the programs). -/
def UJ (S : Shrinker) (s : ℝ) (j : ℕ) (t K0 K1 U : ℝ) : ℝ :=
  match j with
  | 0 => U
  | 1 => J1 (S.k s) U t
  | 2 => J2 1 (S.k s) (S.m s) U t √(1 + t ^ 2) K0
  | _ => J3 1 (S.k s) (S.m s) (S.p s / 4) U t √(1 + t ^ 2) K0 K1

theorem uA_eq (S : Shrinker) {s L U : ℝ} {a : ℕ → ℝ} (hc : 0 < cos (a 0 - thS S s)) (j : ℕ) :
    uA S (1 / L) s U a j = UJ S s j (Real.tan (a 0 - thS S s)) (L * a 1) (L ^ 2 * a 2) U := by
  have e : (cos (a 0 - thS S s))⁻¹ = √(1 + Real.tan (a 0 - thS S s) ^ 2) := by rw [← Real.inv_sqrt_one_add_tan_sq hc, inv_inv]
  rcases j with _ | _ | _ | j
  · rfl
  · rfl
  · change J2 (1 / L) (S.k s) (S.m s) U (Real.tan (a 0 - thS S s)) (cos (a 0 - thS S s))⁻¹ (a 1) = J2 1 (S.k s) (S.m s) U (Real.tan (a 0 - thS S s)) √(1 + Real.tan (a 0 - thS S s) ^ 2) (L * a 1)
    rw [e]
    simp only [J2, JE1, J1, JD1, JM, div_one, one_div, div_inv_eq_mul]; ring
  · change J3 (1 / L) (S.k s) (S.m s) (S.p s / 4) U (Real.tan (a 0 - thS S s)) (cos (a 0 - thS S s))⁻¹ (a 1) (a 2)
      = J3 1 (S.k s) (S.m s) (S.p s / 4) U (Real.tan (a 0 - thS S s)) √(1 + Real.tan (a 0 - thS S s) ^ 2) (L * a 1) (L ^ 2 * a 2)
    rw [e]
    simp only [J3, JE2, J2, JE1, J1, JD2, JM1, JD1, JM, div_one, one_div, div_inv_eq_mul]; ring

theorem mv1 {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y G P : ℝ} (hxy : |y - x| ≤ P) (hG : ∀ z, |z - x| ≤ P → |deriv f z| ≤ G) : |f y - f x| ≤ G * P := by
  have P0 := (abs_nonneg _).trans hxy
  have hs : ∀ z ∈ Icc (x - P) (x + P), |z - x| ≤ P := fun z hz => abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hx : x ∈ Icc (x - P) (x + P) := ⟨by linarith, by linarith⟩
  have hy : y ∈ Icc (x - P) (x + P) := ⟨by linarith [(abs_le.1 hxy).1], by linarith [(abs_le.1 hxy).2]⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := G) (s := Icc (x - P) (x + P)) (fun z _ => hf z) (fun z hz => by rw [Real.norm_eq_abs]; exact hG z (hs z hz)) (convex_Icc _ _) hx hy
  simp only [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left hxy ((abs_nonneg _).trans (hG x (by simpa using P0))))

theorem UJ_diff (S : Shrinker) (s : ℝ) (j : ℕ) (t K0 K1 U : ℝ) : Differentiable ℝ (fun x => UJ S s j x K0 K1 U) ∧ Differentiable ℝ (fun x => UJ S s j t x K1 U) ∧
    Differentiable ℝ (fun x => UJ S s j t K0 x U) ∧ Differentiable ℝ (fun x => UJ S s j t K0 K1 x) := by
  have q : Differentiable ℝ fun x : ℝ => √(1 + x ^ 2) := Differentiable.sqrt (by fun_prop) fun x => by positivity
  rcases j with _ | _ | _ | j <;>
  · simp only [UJ, J3, JE2, J2, JE1, J1, JD2, JM1, JD1, JM, div_one]
    refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- Bounds of the partial derivatives of `UJ j` on the box of half widths `P` around `(t, K0, K1, U)`. -/
def BoxG (S : Shrinker) (s : ℝ) (j : ℕ) (P G : ℕ → ℝ) (t K0 K1 U : ℝ) : Prop :=
  ∀ t' K0' K1' U', |t' - t| ≤ P 0 → |K0' - K0| ≤ P 1 → |K1' - K1| ≤ P 2 → |U' - U| ≤ P 3 →
    |deriv (fun x => UJ S s j x K0' K1' U') t'| ≤ G 0 ∧ |deriv (fun x => UJ S s j t' x K1' U') K0'| ≤ G 1 ∧
    |deriv (fun x => UJ S s j t' K0' x U') K1'| ≤ G 2 ∧ |deriv (fun x => UJ S s j t' K0' K1' x) U'| ≤ G 3

/-- **Mean value theorem on the box.** -/
theorem UJ_near {S : Shrinker} {s : ℝ} {j : ℕ} {P G : ℕ → ℝ} {t K0 K1 U : ℝ} (h : BoxG S s j P G t K0 K1 U) {t' K0' K1' U' : ℝ} (h0 : |t' - t| ≤ P 0) (h1 : |K0' - K0| ≤ P 1)
    (h2 : |K1' - K1| ≤ P 2) (h3 : |U' - U| ≤ P 3) : |UJ S s j t' K0' K1' U' - UJ S s j t K0 K1 U| ≤ G 0 * P 0 + G 1 * P 1 + G 2 * P 2 + G 3 * P 3 := by
  have z : ∀ {x p : ℝ}, 0 ≤ p → |x - x| ≤ p := fun hp => by simpa using hp
  have p0 := (abs_nonneg _).trans h0
  have p1 := (abs_nonneg _).trans h1
  have p2 := (abs_nonneg _).trans h2
  have a0 := mv1 (UJ_diff S s j t' K0' K1' U').1 h0 fun x hx => (h x K0' K1' U' hx h1 h2 h3).1
  have a1 := mv1 (UJ_diff S s j t K0' K1' U').2.1 h1 fun x hx => (h t x K1' U' (z p0) hx h2 h3).2.1
  have a2 := mv1 (UJ_diff S s j t K0 K1' U').2.2.1 h2 fun x hx => (h t K0 x U' (z p0) (z p1) hx h3).2.2.1
  have a3 := mv1 (UJ_diff S s j t K0 K1 U').2.2.2 h3 fun x hx => (h t K0 K1 x (z p0) (z p1) (z p2) hx).2.2.2
  have t1 := abs_sub_le (UJ S s j t' K0' K1' U') (UJ S s j t K0' K1' U') (UJ S s j t K0 K1 U)
  have t2 := abs_sub_le (UJ S s j t K0' K1' U') (UJ S s j t K0 K1' U') (UJ S s j t K0 K1 U)
  have t3 := abs_sub_le (UJ S s j t K0 K1' U') (UJ S s j t K0 K1 U') (UJ S s j t K0 K1 U)
  linarith

/-! ### The integrands of `Λ` -/

/-- `lamI` with bounds of the jets of `w`. -/
def lamB (S : Shrinker) (s : ℝ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => rho s * (|S.chi s| * W 0) ^ 2
  | 1 => rho s * (|iteratedDeriv 2 S.chi s| * W 0 + 2 * |iteratedDeriv 1 S.chi s| * W 1 + |S.chi s| * W 2) ^ 2
  | 2 => wW s * (|zeta s| * W 1) ^ 2
  | _ => wW s * (|iteratedDeriv 2 zeta s| * W 1 + 2 * |iteratedDeriv 1 zeta s| * W 2 + |zeta s| * W 3) ^ 2

theorem lamI_le (S : Shrinker) (s : ℝ) {w W : ℕ → ℝ} (h : ∀ j ≤ 3, |w j| ≤ W j) (i : ℕ) : lamI S s w i ≤ lamB S s W i := by
  have sq : ∀ {x y ρ : ℝ}, 0 ≤ ρ → |x| ≤ y → ρ * x ^ 2 ≤ ρ * y ^ 2 := fun h0 hx => by
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have m1 : ∀ (c : ℝ) {j : ℕ}, j ≤ 3 → |c * w j| ≤ |c| * W j := fun c j hj => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
  have m3 : ∀ (a b c : ℝ) (j : ℕ), j + 2 ≤ 3 → |a * w j + 2 * b * w (j + 1) + c * w (j + 2)| ≤ |a| * W j + 2 * |b| * W (j + 1) + |c| * W (j + 2) := fun a b c j hj => by
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (m1 a (by omega)) ?_) (m1 c hj))
    have := m1 (2 * b) (j := j + 1) (by omega)
    rwa [abs_mul 2 b, abs_two] at this
  rcases i with _ | _ | _ | i
  · exact sq (rho_pos s).le (m1 _ (by omega))
  · exact sq (rho_pos s).le (m3 _ _ _ 0 (by omega))
  · exact sq (Step3.wW_pos s).le (m1 _ (by omega))
  · exact sq (Step3.wW_pos s).le (m3 _ _ _ 1 (by omega))

/-- info: 'CWFlow.Hairclip.P2W4.UJ_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms UJ_near

end CWFlow.Hairclip.P2W4
