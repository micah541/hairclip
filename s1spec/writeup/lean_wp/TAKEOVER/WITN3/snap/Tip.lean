import CWFlow.Hairclip.P2W3.Ray

/-!
# P2W3 4: the tip (C6 tip, frame, Lam) on cells

Cells `[t c, t (c+1)]`, `c ≤ n`, of the tip chart `[0, 60]`.  In every cell the foot point of the base over `σ` is given by a function `X` (a printed polynomial) with a residual
bound, and `V` is the value of the base there.  Proved: every admissible tuple over `σ` is within `Dx` of `X σ`, its normal value within `Du` of `V σ`, its angle jets within `D i`
of those of the base at `X σ`; `TipCertF` follows from ranges of explicit functions of `(σ, q)` and bounded perturbations, and the integrals from cell integrals and suprema.
Program: `TAKEOVER/WITN3/scripts/c6tipb.py`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W3

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T
open CWFlow.Hairclip.P2 hiding sg_cont

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Foot points -/

/-- Defect of the foot point equation and normal value of the base point `x` over `σ` in the frame `q`. -/
def footF (S : Shrinker) (b : Base) (q : Fin 3 → ℝ) (σ x : ℝ) : ℝ := ⟪zF q (b.gt x) - S.Γ σ, S.T σ⟫
def footV (S : Shrinker) (b : Base) (q : Fin 3 → ℝ) (σ x : ℝ) : ℝ := ⟪zF q (b.gt x) - S.Γ σ, S.nu σ⟫

theorem zF_smul (q : Fin 3 → ℝ) (g : ℂ) : zF q g = (q 1)⁻¹ • (g - ((q 0 : ℝ) : ℂ)) := by
  rw [zF, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem zF_sub (q : Fin 3 → ℝ) (g g' : ℂ) : zF q g - zF q g' = (q 1)⁻¹ • (g - g') := by
  rw [zF_smul, zF_smul, ← smul_sub, sub_sub_sub_cancel_right]

theorem zF_der {S : Shrinker} {b : Base} (hb : BaseReg b) (q : Fin 3 → ℝ) (σ x : ℝ) (n : ℂ) :
    HasDerivAt (fun x => ⟪zF q (b.gt x) - S.Γ σ, n⟫) ((q 1)⁻¹ * ⟪Complex.exp ((b.ft 0 x : ℂ) * Complex.I), n⟫) x := by
  have h1 : HasDerivAt (fun x => zF q (b.gt x) - S.Γ σ) ((q 1)⁻¹ • Complex.exp ((b.ft 0 x : ℂ) * Complex.I)) x := by
    simp only [zF_smul]
    exact (((hb.gt_der x).sub_const ((q 0 : ℝ) : ℂ)).const_smul ((q 1)⁻¹)).sub_const (S.Γ σ)
  refine (h1.inner ℝ (hasDerivAt_const x n)).congr_deriv ?_
  rw [inner_zero_right, zero_add, real_inner_smul_left]

theorem footF_der {S : Shrinker} {b : Base} (hb : BaseReg b) (q : Fin 3 → ℝ) (σ x : ℝ) : HasDerivAt (footF S b q σ) ((q 1)⁻¹ * cos (b.ft 0 x - thS S σ)) x := by
  have e := inner_T S 1 (b.ft 0 x) σ
  rw [Complex.ofReal_one, one_mul, one_mul] at e
  exact (zF_der hb q σ x (S.T σ)).congr_deriv (by rw [e])

theorem footV_der {S : Shrinker} {b : Base} (hb : BaseReg b) (q : Fin 3 → ℝ) (σ x : ℝ) : HasDerivAt (footV S b q σ) ((q 1)⁻¹ * sin (b.ft 0 x - thS S σ)) x := by
  have e := inner_nu S 1 (b.ft 0 x) σ
  rw [Complex.ofReal_one, one_mul, one_mul] at e
  exact (zF_der hb q σ x (S.nu σ)).congr_deriv (by rw [e])

/-- A point whose tangential part over `σ` vanishes is `Γ + U ν`. -/
theorem eq_of_foot (S : Shrinker) (σ : ℝ) {z : ℂ} (h : ⟪z - S.Γ σ, S.T σ⟫ = 0) : z = S.Γ σ + ((⟪z - S.Γ σ, S.nu σ⟫ : ℝ) : ℂ) * S.nu σ := by
  have hT := S.norm_T σ
  have hN : S.T σ * conj (S.T σ) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hT]; simp
  set y := z - S.Γ σ with hy
  have e : y = (y * conj (S.T σ)) * S.T σ := by rw [mul_assoc, mul_comm (conj _), hN, mul_one]
  have r0 : (y * conj (S.T σ)).re = 0 := by
    rw [Complex.inner] at h
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  have i0 : ⟪y, S.nu σ⟫ = (y * conj (S.T σ)).im := by
    rw [Complex.inner, Shrinker.nu]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  have e2 : y * conj (S.T σ) = ((⟪y, S.nu σ⟫ : ℝ) : ℂ) * Complex.I := by
    rw [i0]; apply Complex.ext <;> simp [r0]
  have h1 : z = S.Γ σ + y := by rw [hy]; ring
  have h2 : y = ((⟪y, S.nu σ⟫ : ℝ) : ℂ) * S.nu σ := by
    calc y = (y * conj (S.T σ)) * S.T σ := e
      _ = ((⟪y, S.nu σ⟫ : ℝ) : ℂ) * S.nu σ := by rw [e2, Shrinker.nu, mul_assoc]
  calc z = S.Γ σ + y := h1
    _ = _ := by rw [← h2]

/-! ### One cell -/

/-- Numbers and functions of a cell. -/
structure CellNum where
  X : ℝ → ℝ
  V : ℝ → ℝ
  w : ℝ
  xl : ℝ
  xh : ℝ
  dg : ℝ
  mc : ℝ
  ms : ℝ
  ε : ℝ
  ε' : ℝ
  ε0 : ℝ
  ε0' : ℝ
  Dx : ℝ
  Dx0 : ℝ
  Du : ℝ
  Du0 : ℝ
  K : ℕ → ℝ
  u : ℕ → ℝ
  D : ℕ → ℝ

/-- **C6 tip on the cell `[s0, s1]`**: geometry. -/
structure TipCell (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (r : ℝ → ℝ) (s0 s1 δ η : ℝ) (N : CellNum) : Prop where
  del : 0 < δ ∧ 2 * δ * (q₀ 1 + R) ≤ N.w
  win : ∀ s ∈ Icc s0 s1, 0 ≤ r s ∧ N.xl ≤ r s - N.w ∧ r s + N.w ≤ N.xh ∧ N.X s ∈ Icc N.xl N.xh
  xhB : 0 ≤ N.xh ∧ N.xh ≤ b.XB
  dgb : b.dg N.xh ≤ N.dg
  dist : ∀ s ∈ Icc s0 s1, ∀ q ∈ Metric.closedBall q₀ R, ‖zF q (b.gt (r s)) - S.Γ s‖ + N.dg / (q₀ 1 - R) ≤ δ
  angp : ∀ s ∈ Icc s0 s1, ∀ y, 0 ≤ y → |y - r s| ≤ N.w → |b.ft 0 y - thS S s| + b.U 0 y ≤ η
  angn : ∀ s ∈ Icc s0 s1, ∀ y, 0 < y → y ≤ N.w - r s → |-π - b.ft 0 y - thS S s| + b.U 0 y ≤ η
  eta : η ≤ 9 / 10
  ku : ∀ s ∈ Icc s0 s1, |S.k s| * (3 * δ) ≤ 1 / 2 ∧ (1 + |S.k s| * (3 * δ)) * Real.tan η ≤ 1
  trig : 0 < N.mc ∧ ∀ s ∈ Icc s0 s1, ∀ x ∈ Icc N.xl N.xh, N.mc ≤ cos (b.ft 0 x - thS S s) ∧ |sin (b.ft 0 x - thS S s)| ≤ N.ms
  res : ∀ s ∈ Icc s0 s1, ∀ q ∈ Metric.closedBall q₀ R, |footF S b q s (N.X s)| ≤ N.ε ∧ |footV S b q s (N.X s) - N.V s| ≤ N.ε'
  res0 : ∀ s ∈ Icc s0 s1, |footF S b q₀ s (N.X s)| ≤ N.ε0 ∧ |footV S b q₀ s (N.X s) - N.V s| ≤ N.ε0'
  hDx : N.dg + N.ε * (q₀ 1 + R) ≤ N.mc * N.Dx ∧ N.dg + N.ε0 * (q₀ 1 + R) ≤ N.mc * N.Dx0
  hDu : N.ε' + (N.dg + N.ms * N.Dx) / (q₀ 1 - R) ≤ N.Du ∧ N.ε0' + (N.dg + N.ms * N.Dx0) / (q₀ 1 - R) ≤ N.Du0
  jet : ∀ i ≤ 2, (∀ x ∈ Icc N.xl N.xh, |b.ft (i + 1) x| ≤ N.K i ∧ (0 ≤ x → b.U i x ≤ N.u i)) ∧ N.u i + N.K i * N.Dx ≤ N.D i

section
variable {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r : ℝ → ℝ} {s0 s1 δ η : ℝ} {N : CellNum}

/-- **Foot points over a cell**, for one frame `q` with residual bounds `ε, ε'`. -/
theorem TipCell.foot (h : TipCell S b q₀ R r s0 s1 δ η N) (hb : BaseReg b) (hR : R < q₀ 1) {s : ℝ} (hs : s ∈ Icc s0 s1) {q : Fin 3 → ℝ} (hq : q ∈ Metric.closedBall q₀ R)
    {x : ℝ} {g : ℂ} {a : ℕ → ℝ} (A : Adm b x g a) (hx : |x - r s| ≤ 2 * δ * q 1) (hf : ⟪zF q g - S.Γ s, S.T s⟫ = 0) {ε ε' Dx Du : ℝ}
    (e1 : |footF S b q s (N.X s)| ≤ ε) (e2 : |footV S b q s (N.X s) - N.V s| ≤ ε') (hDx : N.dg + ε * (q₀ 1 + R) ≤ N.mc * Dx)
    (hDu : ε' + (N.dg + N.ms * Dx) / (q₀ 1 - R) ≤ Du) :
    x ∈ Icc N.xl N.xh ∧ |x - N.X s| ≤ Dx ∧ |⟪zF q g - S.Γ s, S.nu s⟫ - N.V s| ≤ Du := by
  obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
  have qp : 0 < q 1 := by linarith
  have qi : 0 < (q 1)⁻¹ := inv_pos.2 qp
  obtain ⟨w0, w1, w2, w3⟩ := h.win s hs
  have hw : |x - r s| ≤ N.w := hx.trans ((mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.del.1])).trans h.del.2)
  have hx' : x ∈ Icc N.xl N.xh := ⟨by linarith [(abs_le.1 hw).1], by linarith [(abs_le.1 hw).2]⟩
  have m0 := h.trig.1
  have hd : b.dg x ≤ N.dg := (hb.dg_mono x N.xh A.x_nn hx'.2).trans h.dgb
  have nd : ∀ n : ℂ, ‖n‖ = 1 → |⟪zF q g - S.Γ s, n⟫ - ⟪zF q (b.gt x) - S.Γ s, n⟫| ≤ (q 1)⁻¹ * N.dg := fun n hn => by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, zF_sub, real_inner_smul_left, abs_mul, abs_of_pos qi]
    refine mul_le_mul_of_nonneg_left ?_ qi.le
    have := abs_real_inner_le_norm (g - b.gt x) n
    rw [hn, mul_one] at this
    exact this.trans (A.pos.trans hd)
  have f1 := nd _ (S.norm_T s)
  rw [hf, zero_sub, abs_neg] at f1
  -- tangential part: `x` near `X s`
  have key : N.mc * |x - N.X s| ≤ q 1 * |footF S b q s x - footF S b q s (N.X s)| := by
    have mono : ∀ y ∈ Icc N.xl N.xh, ∀ z ∈ Icc N.xl N.xh, y ≤ z → N.mc * (z - y) ≤ q 1 * (footF S b q s z - footF S b q s y) := fun y hy z hz hyz => by
      have := (convex_Icc N.xl N.xh).mul_sub_le_image_sub_of_le_deriv (f := footF S b q s) (C := (q 1)⁻¹ * N.mc) (fun z _ => (footF_der hb q s z).continuousAt.continuousWithinAt)
        (fun z _ => (footF_der hb q s z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(footF_der hb q s z).deriv]; exact mul_le_mul_of_nonneg_left (h.trig.2 s hs z (interior_subset hz)).1 qi.le) y hy z hz hyz
      have := mul_le_mul_of_nonneg_left this qp.le
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ qp.ne', one_mul] at this
    rcases le_total x (N.X s) with hc | hc
    · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hc), abs_sub_comm]
      exact (mono x hx' _ w3 hc).trans (mul_le_mul_of_nonneg_left (le_abs_self _) qp.le)
    · rw [abs_of_nonneg (sub_nonneg.2 hc)]
      exact (mono _ w3 x hx' hc).trans (mul_le_mul_of_nonneg_left (le_abs_self _) qp.le)
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans e1
  have dx : |x - N.X s| ≤ Dx := by
    refine le_of_mul_le_mul_left (key.trans (le_trans ?_ hDx)) m0
    have t : |footF S b q s x - footF S b q s (N.X s)| ≤ (q 1)⁻¹ * N.dg + ε := (abs_sub _ _).trans (add_le_add f1 e1)
    refine (mul_le_mul_of_nonneg_left t qp.le).trans ?_
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ qp.ne', one_mul, mul_comm (q 1) ε]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) ε0)
  refine ⟨hx', dx, ?_⟩
  -- normal part
  have v1 := nd _ (S.norm_nu s)
  have ms0 : 0 ≤ N.ms := (abs_nonneg _).trans (h.trig.2 s hs _ hx').2
  have dg0 : 0 ≤ N.dg := (hb.dg_nn x).trans hd
  have v2 : |footV S b q s x - footV S b q s (N.X s)| ≤ (q 1)⁻¹ * N.ms * |x - N.X s| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := footV S b q s) (C := (q 1)⁻¹ * N.ms) (s := Icc N.xl N.xh)
      (fun z _ => (footV_der hb q s z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos qi]; exact mul_le_mul_of_nonneg_left (h.trig.2 s hs z hz).2 qi.le) (convex_Icc _ _) w3 hx'
    simpa [Real.norm_eq_abs] using this
  have v3 : (q 1)⁻¹ * (N.dg + N.ms * Dx) ≤ (N.dg + N.ms * Dx) / (q₀ 1 - R) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (add_nonneg dg0 (mul_nonneg ms0 ((abs_nonneg _).trans dx)))
  have v4 : (q 1)⁻¹ * N.ms * |x - N.X s| ≤ (q 1)⁻¹ * N.ms * Dx := mul_le_mul_of_nonneg_left dx (mul_nonneg qi.le ms0)
  have t1 := abs_sub_le ⟪zF q g - S.Γ s, S.nu s⟫ (footV S b q s x) (N.V s)
  have t2 := abs_sub_le (footV S b q s x) (footV S b q s (N.X s)) (N.V s)
  have v1' : |⟪zF q g - S.Γ s, S.nu s⟫ - footV S b q s x| ≤ (q 1)⁻¹ * N.dg := v1
  nlinarith

/-- The angle jets. -/
theorem TipCell.jets (h : TipCell S b q₀ R r s0 s1 δ η N) (hb : BaseReg b) {s : ℝ} (hs : s ∈ Icc s0 s1) {x : ℝ} {g : ℂ} {a : ℕ → ℝ} (A : Adm b x g a) (hx : x ∈ Icc N.xl N.xh)
    (hd : |x - N.X s| ≤ N.Dx) : ∀ i ≤ 2, |a i - b.ft i (N.X s)| ≤ N.D i := by
  intro i hi
  obtain ⟨j1, j2⟩ := h.jet i hi
  have l := (hb.ft_lip (j := i) (by omega) (fun z hz => (j1 z hz).1) hx (h.win s hs).2.2.2).trans (mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans (j1 x hx).1))
  have := abs_sub_le (a i) (b.ft i x) (b.ft i (N.X s))
  linarith [A.jet i (by omega), (j1 x hx).2 A.x_nn]
end

/-! ### All cells -/

/-- Tables of the tip on common knots. -/
structure TipTab where
  t : ℕ → ℝ
  n : ℕ
  kE : ℕ
  kI : ℕ
  m : ℕ → ℝ
  c0 : ℕ → ℕ → ℝ
  c1 : ℕ → ℕ → ℝ
  cw : ℕ → ℕ → ℝ
  δ : ℕ → ℝ
  η : ℕ → ℝ
  e : ℕ → ℝ
  we : ℕ → ℝ
  M : ℕ → ℕ → ℝ
  N : ℕ → CellNum

/-- The polynomial of cell `c`. -/
def pc (m : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (c : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range 8, a c k * (x - m c) ^ k

/-- Value on cell `c` at `s`: normal value `U`, frame `q`, perturbation `p` of the angle jets. -/
def pt (S : Shrinker) (s U : ℝ) : ℂ := S.Γ s + ((U : ℝ) : ℂ) * S.nu s

/-- **C6 tip on cells.** -/
structure TipD (S : Shrinker) (D : SlowData) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ → ℝ) (T : TipTab) : Prop where
  Rq : 0 < R ∧ R < q₀ 1
  det : A.det ≠ 0
  alp : |q₀ 2| + R ≤ alpha1
  chi : 0 ≤ S.xChi1 ∧ S.xChi1 ≤ 60
  kn : T.t 0 = 0 ∧ T.t (T.n + 1) = 60 ∧ T.kE ≤ T.n ∧ T.t T.kE = S.xChi1 ∧ T.kI ≤ T.n ∧ T.t T.kI = xIR0
  smono : ∀ i < T.n + 1, T.t i < T.t (i + 1)
  cell : ∀ c ≤ T.n, TipCell S b q₀ R r (T.t c) (T.t (c + 1)) (T.δ c) (T.η c) (T.N c)
  dq : ∀ c ≤ T.kE, ∀ s ∈ Icc (T.t c) (T.t (c + 1)), s ≤ S.xChi1 → ∀ q ∈ Metric.closedBall q₀ R, ∀ p v : ℝ, |p| ≤ (T.N c).D 0 → |v| ≤ (T.N c).Du →
    |duF S s (q 1) (Real.tan (b.ft 0 ((T.N c).X s) + p - thS S s)) (pt S s ((T.N c).V s + v)) 1 0 - pc T.m T.c0 c s|
      + |duF S s (q 1) (Real.tan (b.ft 0 ((T.N c).X s) + p - thS S s)) (pt S s ((T.N c).V s + v)) 0 1 - pc T.m T.c1 c s| ≤ T.e c
  w0 : ∀ c ≤ T.kE, ∀ s ∈ Icc (T.t c) (T.t (c + 1)), s ≤ S.xChi1 → |(T.N c).V s - q₀ 2 * D.psi3 s - q₀ 2 ^ 2 * D.h2 s - pc T.m T.cw c s| + (T.N c).Du0 ≤ T.we c
  lamv : ∀ c ≤ T.n, ∀ i < 4, (i < 2 → c < T.kE) → (2 ≤ i → T.kI ≤ c) → ∀ s ∈ Icc (T.t c) (T.t (c + 1)), ∀ q ∈ Metric.closedBall q₀ R, ∀ (p : ℕ → ℝ) (v : ℝ),
    (∀ j ≤ 2, |p j| ≤ (T.N c).D j) → |v| ≤ (T.N c).Du →
    lamI S s (wJ D (q 2) s (uA S (1 / q 1) s ((T.N c).V s + v) (fun j => b.ft j ((T.N c).X s) + p j))) i ≤ T.M i c
  -- integrals
  frame : ∃ (I0 r0 I1 r1 I2 r2 Iw rw mF : Fin 3 → ℕ → ℝ) (mh : ℕ → ℝ),
    (∀ i, ∀ c < T.kE, |(∫ s in T.t c..T.t (c + 1), FA S D A i s * pc T.m T.c0 c s) - I0 i c| ≤ r0 i c ∧
      |(∫ s in T.t c..T.t (c + 1), FA S D A i s * pc T.m T.c1 c s) - I1 i c| ≤ r1 i c ∧
      |(∫ s in T.t c..T.t (c + 1), FA S D A i s * (-D.psi3 s - 2 * q₀ 2 * D.h2 s)) - I2 i c| ≤ r2 i c ∧
      |(∫ s in T.t c..T.t (c + 1), FA S D A i s * pc T.m T.cw c s) - Iw i c| ≤ rw i c ∧
      ∀ s ∈ Icc (T.t c) (T.t (c + 1)), |FA S D A i s| ≤ mF i c ∧ |D.h2 s| ≤ mh c) ∧
    (∀ c < T.kE, 0 ≤ T.e c ∧ 0 ≤ T.we c) ∧
    (∀ i, |(if i = 0 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I0 i c| + (∑ c ∈ Finset.range T.kE, r0 i c)
      + (|(if i = 1 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I1 i c| + ∑ c ∈ Finset.range T.kE, r1 i c)
      + (|(if i = 2 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I2 i c| + ∑ c ∈ Finset.range T.kE, r2 i c)
      + ∑ c ∈ Finset.range T.kE, mF i c * (T.e c + 2 * R * mh c) * (T.t (c + 1) - T.t c) ≤ 1 / 2) ∧
    ∀ i, |∑ c ∈ Finset.range T.kE, Iw i c| + (∑ c ∈ Finset.range T.kE, rw i c) + ∑ c ∈ Finset.range T.kE, mF i c * T.we c * (T.t (c + 1) - T.t c) ≤ R / 2
  lam : (∑ c ∈ Finset.range T.kE, T.M 0 c * (T.t (c + 1) - T.t c)) + epsE * (∑ c ∈ Finset.range T.kE, T.M 1 c * (T.t (c + 1) - T.t c))
    + muL * ((∑ c ∈ Finset.Ico T.kI (T.n + 1), T.M 2 c * (T.t (c + 1) - T.t c)) + epsI * ∑ c ∈ Finset.Ico T.kI (T.n + 1), T.M 3 c * (T.t (c + 1) - T.t c)) ≤ sqrtLam1 ^ 2

/-! ### Integrals over the cells -/

theorem sum_cells {t : ℕ → ℝ} {N p k : ℕ} (hpk : p ≤ k) (hk : k ≤ N) {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) {g : ℕ → ℝ → ℝ} (ht : ∀ i < N, t i ≤ t (i + 1))
    (hg : ∀ c, p ≤ c → c < k → ∀ s ∈ Ioo (t c) (t (c + 1)), f s = g c s) :
    ∫ s in t p..t k, f s = ∑ c ∈ Finset.Ico p k, ∫ s in t c..t (c + 1), g c s := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hpk fun k _ => hf _ _]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 hc
  exact intervalIntegral.integral_congr_Ioo_of_le (ht c (by omega)) fun s hs => hg c c1 c2 s hs

theorem cells_abs {t : ℕ → ℝ} {N k : ℕ} (hk : k ≤ N) {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) {g : ℕ → ℝ → ℝ} (ht : ∀ i < N, t i ≤ t (i + 1))
    (hg : ∀ c < k, ∀ s ∈ Ioo (t c) (t (c + 1)), f s = g c s) {I r : ℕ → ℝ} (hI : ∀ c < k, |(∫ s in t c..t (c + 1), g c s) - I c| ≤ r c) (z : ℝ) :
    |z - ∫ s in t 0..t k, f s| ≤ |z - ∑ c ∈ Finset.range k, I c| + ∑ c ∈ Finset.range k, r c := by
  rw [sum_cells (Nat.zero_le k) hk hf ht fun c _ h2 => hg c h2, ← Finset.range_eq_Ico]
  have h1 : |(∑ c ∈ Finset.range k, ∫ s in t c..t (c + 1), g c s) - ∑ c ∈ Finset.range k, I c| ≤ ∑ c ∈ Finset.range k, r c := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => hI c (Finset.mem_range.1 hc))
  have h2 := abs_sub_le z (∑ c ∈ Finset.range k, I c) (∑ c ∈ Finset.range k, ∫ s in t c..t (c + 1), g c s)
  rw [abs_sub_comm (∑ c ∈ Finset.range k, I c)] at h2
  linarith

theorem cells_sup {t : ℕ → ℝ} {N p k : ℕ} (hpk : p ≤ k) (hk : k ≤ N) {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (ht : ∀ i < N, t i ≤ t (i + 1)) {v : ℕ → ℝ}
    (hg : ∀ c, p ≤ c → c < k → ∀ s ∈ Ioo (t c) (t (c + 1)), f s ≤ v c) : ∫ s in t p..t k, f s ≤ ∑ c ∈ Finset.Ico p k, v c * (t (c + 1) - t c) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hpk fun k _ => hf _ _]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 hc
  exact cell_sup (ht c (by omega)) (hf _ _) (hg c c1 c2)

section
variable {S : Shrinker} {D : SlowData} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ → ℝ} {T : TipTab}

theorem TipD.mono (h : TipD S D b q₀ R A r T) : ∀ i < T.n + 1, T.t i ≤ T.t (i + 1) := fun i hi => (h.smono i hi).le

/-- The pieces on the open cells. -/
theorem TipD.piece (h : TipD S D b q₀ R A r T) {f : ℕ → ℝ → ℝ} {c : ℕ} (hc : c ≤ T.n) {s : ℝ} (hs : s ∈ Ioo (T.t c) (T.t (c + 1))) : pw T.t f T.n s = f c s :=
  pw_eq hc (fun j hj => h.mono j (by omega)) (Or.inr hs.1.le) (Or.inr hs.2)

theorem TipD.frameF (h : TipD S D b q₀ R A r T) (cF : ∀ i, Continuous (FA S D A i)) :
    FrameNumF S D A (q₀ 2) R (pol8 T.t T.m T.c0 T.n) (pol8 T.t T.m T.c1 T.n) (stp T.t T.e T.n) (pol8 T.t T.m T.cw T.n) (stp T.t T.we T.n) := by
  obtain ⟨I0, r0, I1, r1, I2, r2, Iw, rw', mF, mh, hc, he, hs, hw⟩ := h.frame
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := h.kn
  have hN : T.kE ≤ T.n + 1 := by omega
  have c2 : Continuous fun s => -D.psi3 s - 2 * q₀ 2 * D.h2 s := (D.psi3_contDiff.continuous.neg).sub (continuous_const.mul D.h2_contDiff.continuous)
  have ip : ∀ (a : ℕ → ℕ → ℝ) (i : Fin 3) (x y : ℝ), IntervalIntegrable (fun s => FA S D A i s * pol8 T.t T.m a T.n s) volume x y := fun a i x y =>
    (pol8_ii _ _ _ _ x y).continuousOn_mul (cF i).continuousOn
  have pp : ∀ (a : ℕ → ℕ → ℝ) (i : Fin 3), ∀ c < T.kE, ∀ s ∈ Ioo (T.t c) (T.t (c + 1)), FA S D A i s * pol8 T.t T.m a T.n s = FA S D A i s * pc T.m a c s := fun a i c hc s hs => by
    rw [pol8, h.piece (by omega) hs, pc]
  have hF0 : ∀ i, ∀ c < T.kE, 0 ≤ mF i c := fun i c hk => (abs_nonneg _).trans ((hc i c hk).2.2.2.2 _ (left_mem_Icc.2 (h.mono c (by omega)))).1
  refine ⟨h.Rq.1, h.det, fun i => ?_, fun i => ?_⟩
  · have a0 := cells_abs hN (ip T.c0 i) h.mono (pp T.c0 i) (fun c hk => (hc i c hk).1) (if i = 0 then 1 else 0)
    have a1 := cells_abs hN (ip T.c1 i) h.mono (pp T.c1 i) (fun c hk => (hc i c hk).2.1) (if i = 1 then 1 else 0)
    have a2 := cells_abs (f := fun s => FA S D A i s * (-D.psi3 s - 2 * q₀ 2 * D.h2 s)) hN (fun x y => ((cF i).mul c2).intervalIntegrable x y) h.mono (g := fun _ s => FA S D A i s * (-D.psi3 s - 2 * q₀ 2 * D.h2 s))
      (fun c _ s _ => rfl) (fun c hk => (hc i c hk).2.2.1) (if i = 2 then 1 else 0)
    have a3 := cells_sup (f := fun s => |FA S D A i s| * (stp T.t T.e T.n s + 2 * R * |D.h2 s|)) (v := fun c => mF i c * (T.e c + 2 * R * mh c)) (Nat.zero_le T.kE) hN
      (fun x y => ((stp_ii _ _ _ x y).add ((continuous_const.mul D.h2_contDiff.continuous.abs).intervalIntegrable x y)).continuousOn_mul (cF i).abs.continuousOn) h.mono
      (fun c _ hk s hs => by
        have b := (hc i c hk).2.2.2.2 s (Ioo_subset_Icc_self hs)
        have R0 := h.Rq.1.le
        show |FA S D A i s| * (stp T.t T.e T.n s + 2 * R * |D.h2 s|) ≤ _
        rw [stp, h.piece (by omega) hs]
        exact mul_le_mul b.1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left b.2 (by positivity))) (add_nonneg (he c hk).1 (by positivity)) (hF0 i c hk))
    rw [← Finset.range_eq_Ico] at a3
    have e := (add_le_add (add_le_add (add_le_add a0 a1) a2) a3).trans (hs i)
    rwa [k0, k3] at e
  · have a0 := cells_abs hN (ip T.cw i) h.mono (pp T.cw i) (fun c hk => (hc i c hk).2.2.2.1) 0
    rw [zero_sub, abs_neg, zero_sub, abs_neg] at a0
    have a3 := cells_sup (f := fun s => |FA S D A i s| * stp T.t T.we T.n s) (v := fun c => mF i c * T.we c) (Nat.zero_le T.kE) hN
      (fun x y => (stp_ii _ _ _ x y).continuousOn_mul (cF i).abs.continuousOn) h.mono
      (fun c _ hk s hs => by
        show |FA S D A i s| * stp T.t T.we T.n s ≤ _
        rw [stp, h.piece (by omega) hs]
        exact mul_le_mul_of_nonneg_right ((hc i c hk).2.2.2.2 s (Ioo_subset_Icc_self hs)).1 (he c hk).2)
    rw [← Finset.range_eq_Ico] at a3
    have e := (add_le_add a0 a3).trans (hw i)
    rwa [k0, k3] at e

/-- The cell of `σ`. -/
theorem TipD.at (h : TipD S D b q₀ R A r T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 60) : ∃ c ≤ T.n, s ∈ Icc (T.t c) (T.t (c + 1)) ∧ (∀ v, stp T.t v T.n s = v c) ∧
    (∀ a, pol8 T.t T.m a T.n s = pc T.m a c s) ∧ (s ≤ S.xChi1 → c ≤ T.kE) ∧ (s < S.xChi1 → c < T.kE) ∧ (xIR0 ≤ s → T.kI ≤ c) := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := h.kn
  obtain ⟨c, hc, hx, hv, hm⟩ := stp_cell T.t T.n (x := s) (by rw [k0]; exact hs.1) (by rw [k1]; exact hs.2)
  have hl : c = T.n ∨ s < T.t (c + 1) := by
    by_contra hn
    push Not at hn
    have := hm (c + 1) (by omega) hn.2
    omega
  refine ⟨c, hc, hx, hv, fun a => ?_, fun he => ?_, fun he => ?_, fun he => hm _ k4 (by rw [k5]; exact he)⟩
  · rw [pol8, pw_eq hc (fun j hj => h.mono j (by omega)) (Or.inr hx.1) hl, pc]
  · by_contra hn
    have h1 := h.smono T.kE (by omega)
    have h2 := knots_mono h.mono (T.kE + 1) c (by omega) (by omega)
    rw [k3] at h1
    linarith [hx.1]
  · by_contra hn
    have h2 := knots_mono h.mono T.kE c (by omega) (by omega)
    rw [k3] at h2
    linarith [hx.1]

theorem cont_FA {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Continuous (FA S D A i) := by
  have cr : Continuous rho := EI.continuous_rho
  have cchi : Continuous S.chi := (EI.contDiff_chi S).continuous
  have cp : Continuous S.p := continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_p S x).continuousAt
  have cν : Continuous S.nu := continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_nu S x).continuousAt
  have cψ2 : Continuous (psi2 S) := by unfold psi2; fun_prop
  have cf1 : Continuous (f1 S) := cchi.mul cp
  have cf2 : Continuous (f2 S) := cchi.mul cψ2
  unfold FA; fun_prop

/-- **C6 tip.** -/
theorem TipD.tip (h : TipD S D b q₀ R A r T) (hb : BaseReg b) (hf3 : Continuous D.f3) :
    TipCertF S D b q₀ R A r (stp T.t T.δ T.n) (stp T.t T.η T.n) (pol8 T.t T.m T.c0 T.n) (pol8 T.t T.m T.c1 T.n) (stp T.t T.e T.n) (pol8 T.t T.m T.cw T.n) (stp T.t T.we T.n)
      (uTab T.t T.M T.n).f := by
  obtain ⟨R0, hR⟩ := h.Rq
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := h.kn
  have qb : ∀ q ∈ Metric.closedBall q₀ R, q₀ 1 - R ≤ q 1 ∧ q 1 ≤ q₀ 1 + R := fun q hq => by
    obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
    exact ⟨by linarith, by linarith⟩
  have x0 : (0 : ℝ) ≤ xIR0 := by norm_num [xIR0]
  have x60 : (xOR1 : ℝ) = 60 := rfl
  have in60 : ∀ s ∈ Icc 0 S.xChi1, s ∈ Icc (0 : ℝ) 60 := fun s hs => ⟨hs.1, hs.2.trans h.chi.2⟩
  have ww : ∀ c ≤ T.n, ∀ q ∈ Metric.closedBall q₀ R, 2 * T.δ c * q 1 ≤ (T.N c).w := fun c hc q hq =>
    (mul_le_mul_of_nonneg_left (qb q hq).2 (by linarith [(h.cell c hc).del.1])).trans (h.cell c hc).del.2
  -- the integrands of `Lam`
  have lamC : ∀ c ≤ T.n, ∀ i < 4, (i < 2 → c < T.kE) → (2 ≤ i → T.kI ≤ c) → ∀ s ∈ Icc (T.t c) (T.t (c + 1)), ∀ q ∈ Metric.closedBall q₀ R, ∀ x g a,
      TipAdm S b r (stp T.t T.δ T.n) q s x g a → stp T.t T.δ T.n s = T.δ c →
      lamI S s (wJ D (q 2) s (uA S (1 / q 1) s ⟪zF q g - S.Γ s, S.nu s⟫ a)) i ≤ T.M i c := by
    intro c hc i hi i1 i2 s hs q hq x g a P e
    have C := h.cell c hc
    have win := P.win
    rw [e] at win
    obtain ⟨hx, d1, d2⟩ := C.foot hb hR hs hq P.adm win P.foot (C.res s hs q hq).1 (C.res s hs q hq).2 C.hDx.1 C.hDu.1
    have := h.lamv c hc i hi i1 i2 s hs q hq (fun j => a j - b.ft j ((T.N c).X s)) (⟪zF q g - S.Γ s, S.nu s⟫ - (T.N c).V s) (C.jets hb hs P.adm hx d1) d2
    rwa [show (T.N c).V s + (⟪zF q g - S.Γ s, S.nu s⟫ - (T.N c).V s) = ⟪zF q g - S.Γ s, S.nu s⟫ by ring,
      show (fun j => b.ft j ((T.N c).X s) + (a j - b.ft j ((T.N c).X s))) = a from funext fun j => by ring] at this
  refine ⟨h.frameF (cont_FA hf3 A), h.chi, fun q hq => by linarith [(qb q hq).1], fun s hs => ?_, fun s hs => ?_, fun s hs q hq g hg => ?_, fun s hs q hq x a₀ hx ha => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs q hq x g a P => ?_, fun s hs x g a P => ?_, fun q hq => ?_, fun i hi s hs q hq x g a P => ?_,
    fun i i2 i4 s hs q hq x g a P => ?_, ?_⟩
  · obtain ⟨c, hc, hx, hv, -⟩ := h.at hs
    have C := h.cell c hc
    obtain ⟨w0, -, w2, -⟩ := C.win s hx
    refine ⟨w0, fun q hq => ?_⟩
    rw [hv]
    linarith [ww c hc q hq, C.xhB.2]
  · obtain ⟨c, hc, hx, hv, -⟩ := h.at hs
    rw [hv]; exact (h.cell c hc).del.1
  · obtain ⟨c, hc, hx, hv, -⟩ := h.at hs
    have C := h.cell c hc
    have q1 := (qb q hq).1
    have qp : 0 < q 1 := by linarith
    obtain ⟨w0, -, w2, -⟩ := C.win s hx
    have wn : 0 ≤ (T.N c).w := le_trans (by have := C.del.1; positivity) (ww c hc q hq)
    have d := (hg.trans (hb.dg_mono _ _ w0 (by linarith))).trans C.dgb
    rw [hv]
    refine le_trans ?_ (C.dist s hx q hq)
    have e : zF q g - S.Γ s = (zF q (b.gt (r s)) - S.Γ s) + (q 1)⁻¹ • (g - b.gt (r s)) := by rw [← zF_sub]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 qp), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (by linarith) q1) d (norm_nonneg _) (inv_pos.2 (by linarith)).le
  · obtain ⟨c, hc, hs', hv, -⟩ := h.at hs
    have C := h.cell c hc
    rw [hv] at hx
    rw [hv]
    have hw := hx.trans (ww c hc q hq)
    split_ifs with h0
    · rw [abs_of_nonneg h0] at ha
      linarith [C.angp s hs' x h0 hw, abs_sub_le a₀ (b.ft 0 x) (thS S s)]
    · have hn := not_le.1 h0
      rw [abs_of_neg hn] at ha
      have := C.angn s hs' (-x) (by linarith) (by linarith [(abs_le.1 hw).1])
      have t := abs_sub_le (-π - a₀ - thS S s) (-π - b.ft 0 (-x) - thS S s) 0
      rw [sub_zero, sub_zero, show -π - a₀ - thS S s - (-π - b.ft 0 (-x) - thS S s) = -(a₀ - b.ft 0 (-x)) by ring, abs_neg] at t
      linarith
  · obtain ⟨c, hc, hs', hv, -⟩ := h.at hs
    rw [hv]; exact (h.cell c hc).eta
  · obtain ⟨c, hc, hs', hv, -⟩ := h.at hs
    rw [hv]; exact ((h.cell c hc).ku s hs').1
  · obtain ⟨c, hc, hs', hv, -⟩ := h.at hs
    rw [hv, hv]; exact ((h.cell c hc).ku s hs').2
  · obtain ⟨c, hc, hs', hv, hp, hE, -⟩ := h.at (in60 s hs)
    have C := h.cell c hc
    have win := P.win
    rw [hv] at win
    obtain ⟨hx, d1, d2⟩ := C.foot hb hR hs' hq P.adm win P.foot (C.res s hs' q hq).1 (C.res s hs' q hq).2 C.hDx.1 C.hDu.1
    have := h.dq c (hE hs.2) s hs' hs.2 q hq (a 0 - b.ft 0 ((T.N c).X s)) (⟪zF q g - S.Γ s, S.nu s⟫ - (T.N c).V s) (C.jets hb hs' P.adm hx d1 0 (by norm_num)) d2
    rw [show (T.N c).V s + (⟪zF q g - S.Γ s, S.nu s⟫ - (T.N c).V s) = ⟪zF q g - S.Γ s, S.nu s⟫ by ring, pt, ← eq_of_foot S s P.foot,
      show b.ft 0 ((T.N c).X s) + (a 0 - b.ft 0 ((T.N c).X s)) = a 0 by ring] at this
    rw [hv, hp, hp]; exact this
  · obtain ⟨c, hc, hs', hv, hp, hE, -⟩ := h.at (in60 s hs)
    have C := h.cell c hc
    have q0m : q₀ ∈ Metric.closedBall q₀ R := Metric.mem_closedBall_self R0.le
    have win := P.win
    rw [hv] at win
    obtain ⟨hx, d1, d2⟩ := C.foot hb hR hs' q0m P.adm win P.foot (C.res0 s hs').1 (C.res0 s hs').2 C.hDx.2 C.hDu.2
    have := h.w0 c (hE hs.2) s hs' hs.2
    rw [hv, hp]
    have t := abs_add_le (⟪zF q₀ g - S.Γ s, S.nu s⟫ - (T.N c).V s) ((T.N c).V s - q₀ 2 * D.psi3 s - q₀ 2 ^ 2 * D.h2 s - pc T.m T.cw c s)
    rw [show ⟪zF q₀ g - S.Γ s, S.nu s⟫ - (T.N c).V s + ((T.N c).V s - q₀ 2 * D.psi3 s - q₀ 2 ^ 2 * D.h2 s - pc T.m T.cw c s)
      = ⟪zF q₀ g - S.Γ s, S.nu s⟫ - q₀ 2 * D.psi3 s - q₀ 2 ^ 2 * D.h2 s - pc T.m T.cw c s by ring] at t
    linarith
  · have := abs_sub_abs_le_abs_sub (q 2) (q₀ 2)
    linarith [mem_ball hq 2, h.alp]
  · obtain ⟨c, hc, hs', hv, -, -, hE, -⟩ := h.at (in60 s ⟨hs.1.le, hs.2.le⟩)
    rw [uTab_f _ _ _ (by omega), hv]
    exact lamC c hc i (by omega) (fun _ => hE hs.2) (fun h2 => absurd h2 (by omega)) s hs' q hq x g a P (hv _)
  · obtain ⟨c, hc, hs', hv, -, -, -, hI⟩ := h.at (s := s) ⟨x0.trans hs.1.le, hs.2.le⟩
    rw [uTab_f _ _ _ i4, hv]
    exact lamC c hc i i4 (fun h2 => absurd h2 (by omega)) (fun _ => hI hs.1.le) s hs' q hq x g a P (hv _)
  · have S1 : ∀ j < 4, ∀ p k, p ≤ k → k ≤ T.n + 1 → ∫ s in T.t p..T.t k, (uTab T.t T.M T.n).f j s ≤ ∑ c ∈ Finset.Ico p k, T.M j c * (T.t (c + 1) - T.t c) := fun j hj p k hpk hk => by
      rw [uTab_f _ _ _ hj]
      exact cells_sup hpk hk (fun x y => stp_ii _ _ _ x y) h.mono fun c _ c2 s hs => le_of_eq (h.piece (by omega) hs)
    have b0 := S1 0 (by norm_num) 0 T.kE (Nat.zero_le _) (by omega)
    have b1 := S1 1 (by norm_num) 0 T.kE (Nat.zero_le _) (by omega)
    have b2 := S1 2 (by norm_num) T.kI (T.n + 1) (by omega) le_rfl
    have b3 := S1 3 (by norm_num) T.kI (T.n + 1) (by omega) le_rfl
    rw [k0, k3, ← Finset.range_eq_Ico] at b0 b1
    rw [k5, k1, ← x60] at b2 b3
    refine le_trans ?_ h.lam
    have e1 : (0 : ℝ) ≤ epsE := by norm_num [epsE]
    have e2 : (0 : ℝ) ≤ muL := by norm_num [muL]
    have e3 : (0 : ℝ) ≤ epsI := by norm_num [epsI]
    exact add_le_add (add_le_add b0 (mul_le_mul_of_nonneg_left b1 e1)) (mul_le_mul_of_nonneg_left (add_le_add b2 (mul_le_mul_of_nonneg_left b3 e3)) e2)

/-- info: 'CWFlow.Hairclip.P2W3.TipD.tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TipD.tip
end

end CWFlow.Hairclip.P2W3
