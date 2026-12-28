import CWFlow.Hairclip.P2W3.Cyl

/-!
# P2W3 3: the ray (C6 ray) on cells

`BaseReg`: facts of the base arc (theorems for `bFin`).  `RayD`: cells `[xl i, xh i]` of the arclength with values `Y i` of the coordinate along the ray; on every cell the
integrands are bounded for the base point plus perturbations `p` of its angle jets in a box, at the coordinate of that base point.  Proved: foot points (every admissible tuple
with the same coordinate comes from a base point of the same cell plus such a perturbation), the integrals of the step functions, all windows of (H3), `RayCertF`.
Program: `TAKEOVER/WITN3/scripts/c6rayb.py`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W3

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T
open CWFlow.Hairclip.P2 hiding sg_cont

/-! ### The base arc -/

structure BaseReg (b : Base) : Prop where
  ft_der : ∀ j ≤ 3, ∀ x, HasDerivAt (b.ft j) (b.ft (j + 1) x) x
  gt_der : ∀ x, HasDerivAt b.gt (Complex.exp ((b.ft 0 x : ℂ) * Complex.I)) x
  dg_mono : ∀ x y, 0 ≤ x → x ≤ y → b.dg x ≤ b.dg y
  dg_nn : ∀ x, 0 ≤ b.dg x

theorem dgF_nn (x : ℝ) : 0 ≤ dgF x := mul_nonneg (by norm_num [nF]) (Real.sqrt_nonneg _)

theorem Wg_pos (a : ℕ) (x : ℝ) : 0 < Wg rW a x := mul_pos (wa_pos x) (pow_pos (sg_pos x) a)

theorem dgF_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : dgF x ≤ dgF y := by
  have c : Continuous fun s => (Wg rW 0 s)⁻¹ := by
    refine Continuous.inv₀ ?_ fun s => (Wg_pos 0 s).ne'
    exact wa_cont.mul (P2.sg_cont.pow 0)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num [nF])
  exact intervalIntegral.integral_mono_interval le_rfl hx hxy (Eventually.of_forall fun s => (inv_pos.2 (Wg_pos 0 s)).le) (c.intervalIntegrable _ _)

theorem baseReg {D : ℕ → SlabData} (F : SlabData.Fixed (D 180) 1) (U : ℕ → ℝ → ℝ) : BaseReg (bFin D U dgF) := by
  have c0 : Continuous ((D 180).th 1 0) := F.jet.cont (by norm_num)
  have cE : Continuous fun y : ℝ => Complex.exp ((((D 180).th 1 0 y - π / 2 : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (c0.sub continuous_const)).mul continuous_const)
  refine ⟨fun j hj x => ?_, fun x => ?_, fun x y => dgF_mono, dgF_nn⟩
  · show HasDerivAt (fun x => (D 180).th 1 j x - if j = 0 then π / 2 else 0) ((D 180).th 1 (j + 1) x - if j + 1 = 0 then π / 2 else 0) x
    exact ((F.jet.der j (by omega) x).sub_const _).congr_deriv (by simp)
  · show HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, Complex.exp ((((D 180).th 1 0 y - π / 2 : ℝ) : ℂ) * Complex.I))
      (Complex.exp ((((D 180).th 1 0 x - if (0 : ℕ) = 0 then π / 2 else 0 : ℝ) : ℂ) * Complex.I)) x
    rw [if_pos rfl]
    exact intervalIntegral.integral_hasDerivAt_right (cE.intervalIntegrable _ _) cE.stronglyMeasurable.stronglyMeasurableAtFilter cE.continuousAt

/-- Mean value bound for the jets of the base. -/
theorem BaseReg.ft_lip {b : Base} (h : BaseReg b) {j : ℕ} (hj : j ≤ 3) {p q K x y : ℝ} (hK : ∀ z ∈ Icc p q, |b.ft (j + 1) z| ≤ K) (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
    |b.ft j x - b.ft j y| ≤ K * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := b.ft j) (f' := b.ft (j + 1)) (C := K) (s := Icc p q)
    (fun z _ => (h.ft_der j hj z).hasDerivWithinAt) (fun z hz => hK z hz) (convex_Icc p q) hy hx
  simpa [Real.norm_eq_abs] using this

/-! ### Integrals of step functions in `s = ln y` -/

theorem stp_nn {t v : ℕ → ℝ} {n : ℕ} (hv : ∀ i ≤ n, 0 ≤ v i) (x : ℝ) : 0 ≤ stp t v n x := by
  induction n with
  | zero => exact hv 0 le_rfl
  | succ n ih =>
    simp only [stp, pw]
    split_ifs
    · exact hv _ le_rfl
    · exact ih fun i hi => hv i (by omega)

theorem stp_log_int {Y v : ℕ → ℝ} {n p k : ℕ} (Y0 : ∀ i ≤ n + 1, 0 < Y i) (mono : ∀ i < n + 1, Y i ≤ Y (i + 1)) (hv : ∀ i ≤ n, 0 ≤ v i) (hpk : p ≤ k) (hk : k ≤ n + 1)
    {A B : ℝ} (hA : Y p ≤ A) (hAB : A ≤ B) (hB : B ≤ Y k) :
    ∫ s in Real.log A..Real.log B, stp (fun i => Real.log (Y i)) v n s ≤ ∑ m ∈ Finset.Ico p k, v m * ((Y (m + 1) - Y m) / Y m) := by
  have A0 : 0 < A := (Y0 p (by omega)).trans_le hA
  have lm : ∀ i < n + 1, Real.log (Y i) ≤ Real.log (Y (i + 1)) := fun i hi => Real.log_le_log (Y0 i (by omega)) (mono i hi)
  have ii := stp_ii (fun i => Real.log (Y i)) v n
  refine (intervalIntegral.integral_mono_interval (Real.log_le_log (Y0 p (by omega)) hA) (Real.log_le_log A0 hAB) (Real.log_le_log (A0.trans_le hAB) hB)
    (Eventually.of_forall fun s => stp_nn hv s) (ii _ _)).trans ?_
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun i => Real.log (Y i)) hpk fun k _ => ii _ _]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨m1, m2⟩ := Finset.mem_Ico.1 hm
  have Ym := Y0 m (by omega)
  refine (cell_sup (V := v m) (lm m (by omega)) (ii _ _) fun s hs => le_of_eq ?_).trans (mul_le_mul_of_nonneg_left ?_ (hv m (by omega)))
  · exact pw_eq (f := fun i _ => v i) (i := m) (by omega) (fun j hj => lm j (by omega)) (Or.inr hs.1.le) (Or.inr hs.2)
  · rw [← Real.log_div (Y0 (m + 1) (by omega)).ne' Ym.ne', sub_div, div_self Ym.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (Y0 (m + 1) (by omega)) Ym)

/-! ### The certificate -/

/-- The integrand at the base point `x` with perturbed jets, frame `q`. -/
def rayV (S : Shrinker) (b : Base) (β : ℝ) (q : Fin 3 → ℝ) (x : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  rayZ (q 2) (S.rayY (zF q (b.gt x))) (HjA (fun i => b.ft i x + p i) (1 / q 1) β) j

/-- **C6 ray on cells** `i ≤ n`. -/
structure RayD (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (R r60 δ60 β X0 XL X1 : ℝ) (n : ℕ) (Y : ℕ → ℝ) (mr : ℕ → ℕ → ℝ) (xl xh dx : ℕ → ℝ) (K u d : ℕ → ℕ → ℝ)
    (Xa Xb ψ mc dgm : ℝ) : Prop where
  dir : S.rayDir = Complex.exp ((β : ℂ) * Complex.I)
  q1 : 0 ≤ R ∧ R < q₀ 1
  ord : 0 ≤ Xa ∧ Xa ≤ X0 ∧ X0 ≤ XL ∧ XL ≤ X1 ∧ X1 ≤ Xb ∧ X1 ≤ b.XB
  psi : ∀ x ∈ Icc Xa Xb, |b.ft 0 x - β| ≤ ψ ∧ |b.ft 0 x - β| + b.U 0 x ≤ ψ
  hmc : 0 < mc ∧ mc ≤ 1 - ψ ^ 2 / 2
  y0 : yB S b q₀ X0 + b.dg X0 + R ≤ 14 * (q₀ 1 - R)
  yL : 14 * (q₀ 1 + R) ≤ yB S b q₀ XL - b.dg XL - R
  y1 : 700 * (q₀ 1 + R) ≤ yB S b q₀ X1 - b.dg X1 - R
  tipL : 0 ≤ δ60 ∧ XL + 2 * δ60 * (q₀ 1 + R) ≤ r60
  hdgm : b.dg Xb ≤ dgm
  -- the cells
  Y0 : 0 < Y 0 ∧ Y 0 ≤ 14 ∧ 700 ≤ Y (n + 1)
  Ym : ∀ i < n + 1, Y i ≤ Y (i + 1)
  xr : ∀ i ≤ n, Xa ≤ xl i ∧ xl i ≤ xh i ∧ xh i ≤ Xb
  lo : ∀ i ≤ n, yB S b q₀ (xl i) + dgm + R < Y i * (q₀ 1 - R)
  hi : ∀ i ≤ n, Y (i + 1) * (q₀ 1 + R) < yB S b q₀ (xh i) - dgm - R
  hdx : ∀ i ≤ n, b.dg (xh i) ≤ mc * dx i
  hK : ∀ i ≤ n, ∀ x ∈ Icc (xl i) (xh i), ∀ j ≤ 3, |b.ft (j + 1) x| ≤ K i j
  hu : ∀ i ≤ n, ∀ x ∈ Icc (xl i) (xh i), ∀ j ≤ 2, b.U j x ≤ u i j
  hd : ∀ i ≤ n, (∀ j ≤ 2, u i j + K i j * dx i ≤ d i j) ∧ K i 3 * dx i ≤ d i 3
  val : ∀ i ≤ n, ∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc (xl i) (xh i), S.rayY (zF q (b.gt x)) ∈ Icc (Y i) (Y (i + 1)) → ∀ p : ℕ → ℝ, (∀ j ≤ 3, |p j| ≤ d i j) →
    ∀ j ≤ 3, 28 / Y i * rayV S b β q x p j ^ 2 ≤ mr j i
  mrn : ∀ j ≤ 3, ∀ i ≤ n, 0 ≤ mr j i
  -- sums of numbers
  h2 : ∃ p k, p ≤ k ∧ k ≤ n + 1 ∧ Y p ≤ 14 ∧ 60 ≤ Y k ∧ ∀ j < 3, ∑ m ∈ Finset.Ico p k, mr j m * ((Y (m + 1) - Y m) / Y m) ≤ H2thr j
  h2f : ∃ p k, p ≤ k ∧ k ≤ n + 1 ∧ Y p ≤ 60 ∧ 700 ≤ Y k ∧ ∀ j < 3, ∑ m ∈ Finset.Ico p k, mr j m * ((Y (m + 1) - Y m) / Y m) ≤ H2fthr j
  h3 : ∃ i0 i1, i0 < i1 ∧ i1 ≤ n + 1 ∧ Y i0 ≤ yWin0 ∧ yWin1 ≤ Y i1 ∧ ∀ i, i0 ≤ i → i < i1 → ∃ k, i < k ∧ k ≤ n + 1 ∧ 3 / 2 * Y (i + 1) < Y k ∧
    (∀ j < 3, ∑ m ∈ Finset.Ico i k, mr j m * ((Y (m + 1) - Y m) / Y m) ≤ H3thr j) ∧
    ∃ C s : ℝ, 0 ≤ C ∧ 0 ≤ s ∧ ∑ m ∈ Finset.Ico i k, mr 3 m * ((Y (m + 1) - Y m) / Y m) ≤ s ^ 2 ∧ (s + C * nF 3) ^ 2 ≤ H3thr 3 ∧
      ∀ m, i ≤ m → m < k → 28 * Y (m + 1) ^ 4 * mc⁻¹ ^ 10 * (q₀ 1 + R) ^ 5 ≤ C ^ 2 * (wA rW (xh m) * sg (xl m) ^ 3)

section
variable {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R r60 δ60 β X0 XL X1 : ℝ} {n : ℕ} {Y : ℕ → ℝ} {mr : ℕ → ℕ → ℝ} {xl xh dx : ℕ → ℝ} {K u d : ℕ → ℕ → ℝ} {Xa Xb ψ mc dgm : ℝ}

theorem yB_eq (S : Shrinker) (b : Base) {q : Fin 3 → ℝ} (h : 0 < q 1) (g : ℂ) : S.rayY (zF q g) * q 1 = (conj S.rayDir * (g - ((q 0 : ℝ) : ℂ))).re := by
  unfold Shrinker.rayY zF
  rw [← mul_div_assoc, Complex.div_ofReal_re, div_mul_cancel₀ _ h.ne']

theorem yB_der (hb : BaseReg b) (hβ : S.rayDir = Complex.exp ((β : ℂ) * Complex.I)) (q : Fin 3 → ℝ) (x : ℝ) : HasDerivAt (yB S b q) (cos (b.ft 0 x - β)) x := by
  have h1 := ((hb.gt_der x).sub_const ((q 0 : ℝ) : ℂ)).const_mul (conj S.rayDir)
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1)
  refine h2.congr_deriv ?_
  change (conj S.rayDir * Complex.exp ((b.ft 0 x : ℂ) * Complex.I)).re = _
  rw [hβ, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show (β : ℂ) * -Complex.I + (b.ft 0 x : ℂ) * Complex.I = ((b.ft 0 x - β : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The coordinate of the base increases at a rate `≥ mc`. -/
theorem yB_mono (hb : BaseReg b) (hβ : S.rayDir = Complex.exp ((β : ℂ) * Complex.I)) (q : Fin 3 → ℝ) {p r c x y : ℝ} (hc : ∀ z ∈ Icc p r, c ≤ cos (b.ft 0 z - β))
    (hx : x ∈ Icc p r) (hy : y ∈ Icc p r) (hxy : x ≤ y) : c * (y - x) ≤ yB S b q y - yB S b q x := by
  refine (convex_Icc p r).mul_sub_le_image_sub_of_le_deriv (fun z _ => (yB_der hb hβ q z).continuousAt.continuousWithinAt)
    (fun z _ => (yB_der hb hβ q z).differentiableAt.differentiableWithinAt) (fun z hz => ?_) x hx y hy hxy
  rw [(yB_der hb hβ q z).deriv]; exact hc z (interior_subset hz)

theorem cos_low {ψ mc t : ℝ} (hm : mc ≤ 1 - ψ ^ 2 / 2) (h : |t| ≤ ψ) : mc ≤ cos t := by
  have := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 : t ^ 2 ≤ ψ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

theorem RayD.Ypos (h : RayD S b q₀ R r60 δ60 β X0 XL X1 n Y mr xl xh dx K u d Xa Xb ψ mc dgm) {i : ℕ} (hi : i ≤ n + 1) : 0 < Y i :=
  h.Y0.1.trans_le (knots_mono h.Ym 0 i (Nat.zero_le _) hi)

/-- **Foot points.** An admissible tuple whose coordinate lies in cell `i`: `x` lies in `[xl i, xh i]`, and a base point of this interval with the same coordinate is within `dx i`. -/
theorem RayD.foot (h : RayD S b q₀ R r60 δ60 β X0 XL X1 n Y mr xl xh dx K u d Xa Xb ψ mc dgm) (hb : BaseReg b) {i : ℕ} (hi : i ≤ n) {q : Fin 3 → ℝ} (hq : q ∈ Metric.closedBall q₀ R)
    {x : ℝ} {g : ℂ} {a : ℕ → ℝ} (hx : x ∈ Icc X0 X1) (A : Adm b x g a) (hy : S.rayY (zF q g) ∈ Icc (Y i) (Y (i + 1))) :
    x ∈ Icc (xl i) (xh i) ∧ ∃ z ∈ Icc (xl i) (xh i), S.rayY (zF q (b.gt z)) = S.rayY (zF q g) ∧ |x - z| ≤ dx i := by
  obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
  obtain ⟨R0, hR⟩ := h.q1
  have qp : 0 < q 1 := by linarith
  obtain ⟨o0, o1, -, -, o4, -⟩ := h.ord
  obtain ⟨c1, c2, c3⟩ := h.xr i hi
  have hc : ∀ z ∈ Icc Xa Xb, mc ≤ cos (b.ft 0 z - β) := fun z hz => cos_low h.hmc.2 (h.psi z hz).1
  have hx' : x ∈ Icc Xa Xb := ⟨o1.trans hx.1, hx.2.trans o4⟩
  have m1 : xl i ∈ Icc Xa Xb := ⟨c1, c2.trans c3⟩
  have m2 : xh i ∈ Icc Xa Xb := ⟨c1.trans c2, c3⟩
  -- shift of the frame centre
  have hs : ∀ z, |yB S b q z - yB S b q₀ z| ≤ R := fun z => by
    have := rayY_lin S (g := b.gt z) (g0 := b.gt z) (d := 0) hq qp (by simp)
    rwa [yB_eq S b qp, zero_add] at this
  -- the coordinate of the tuple against the base
  have hg : |S.rayY (zF q g) * q 1 - yB S b q x| ≤ b.dg x := by
    rw [yB_eq S b qp, yB, ← Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, S.norm_rayDir, one_mul]; exact A.pos
  have hdg : b.dg x ≤ dgm := (hb.dg_mono x Xb (o0.trans hx'.1) hx'.2).trans h.hdgm
  have Yi := h.Ypos (i := i) (by omega)
  have Yi1 := h.Ypos (i := i + 1) (by omega)
  have e1 : Y i * (q₀ 1 - R) ≤ S.rayY (zF q g) * q 1 := mul_le_mul hy.1 (by linarith) (by linarith) (Yi.le.trans hy.1)
  have e2 : S.rayY (zF q g) * q 1 ≤ Y (i + 1) * (q₀ 1 + R) := mul_le_mul hy.2 (by linarith) qp.le Yi1.le
  have l1 := h.lo i hi
  have l2 := h.hi i hi
  have s1 := abs_le.1 (hs (xl i))
  have s2 := abs_le.1 (hs (xh i))
  have g1 := abs_le.1 hg
  have m0 := h.hmc.1
  have hx1 : xl i ≤ x := by
    by_contra hn
    have := yB_mono (S := S) hb h.dir q hc hx' m1 (not_le.1 hn).le
    nlinarith [mul_pos m0 (sub_pos.2 (not_le.1 hn))]
  have hx2 : x ≤ xh i := by
    by_contra hn
    have := yB_mono (S := S) hb h.dir q hc m2 hx' (not_le.1 hn).le
    nlinarith [mul_pos m0 (sub_pos.2 (not_le.1 hn))]
  refine ⟨⟨hx1, hx2⟩, ?_⟩
  have dn := hb.dg_nn x
  have cY : ContinuousOn (yB S b q) (Icc (xl i) (xh i)) := fun z _ => (yB_der hb h.dir q z).continuousAt.continuousWithinAt
  obtain ⟨z, hz, ez⟩ := intermediate_value_Icc c2 cY (show S.rayY (zF q g) * q 1 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  refine ⟨z, hz, mul_right_cancel₀ qp.ne' (by rw [yB_eq S b qp]; exact ez), ?_⟩
  have hz' : z ∈ Icc Xa Xb := ⟨c1.trans hz.1, hz.2.trans c3⟩
  have fin : mc * |x - z| ≤ mc * dx i := by
    refine le_trans ?_ ((hb.dg_mono x (xh i) (o0.trans hx'.1) hx2).trans (h.hdx i hi))
    rw [← ez] at hg
    rcases le_total x z with hxz | hxz
    · rw [abs_of_nonpos (sub_nonpos.2 hxz)]
      have := yB_mono (S := S) hb h.dir q hc hx' hz' hxz
      linarith [(abs_le.1 hg).2]
    · rw [abs_of_nonneg (sub_nonneg.2 hxz)]
      have := yB_mono (S := S) hb h.dir q hc hz' hx' hxz
      linarith [(abs_le.1 hg).1]
  exact le_of_mul_le_mul_left fin m0

/-- The integrand of an admissible tuple. -/
theorem RayD.bound (h : RayD S b q₀ R r60 δ60 β X0 XL X1 n Y mr xl xh dx K u d Xa Xb ψ mc dgm) (hb : BaseReg b) {i : ℕ} (hi : i ≤ n) {q : Fin 3 → ℝ} (hq : q ∈ Metric.closedBall q₀ R)
    {x : ℝ} {g : ℂ} {a : ℕ → ℝ} (hx : x ∈ Icc X0 X1) (A : Adm b x g a) (a3 : a 3 = b.ft 3 x) {y : ℝ} (hy : y ∈ Icc (Y i) (Y (i + 1))) (e : S.rayY (zF q g) = y) :
    ∀ j ≤ 3, 28 / y * rayZ (q 2) y (HjA a (1 / q 1) β) j ^ 2 ≤ mr j i := by
  subst e
  obtain ⟨hx', z, hz, ez, hd⟩ := h.foot hb hi hq hx A hy
  intro j hj
  have hp : ∀ j ≤ 3, |a j - b.ft j z| ≤ d i j := fun j hj => by
    have l := (hb.ft_lip hj (fun w hw => h.hK i hi w hw j hj) hx' hz).trans (mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans (h.hK i hi x hx' j hj)))
    rcases Nat.lt_or_eq_of_le hj with h3 | rfl
    · have t := abs_sub_le (a j) (b.ft j x) (b.ft j z)
      linarith [A.jet j hj, h.hu i hi x hx' j (by omega), (h.hd i hi).1 j (by omega)]
    · rw [a3]; exact l.trans (h.hd i hi).2
  have := h.val i hi q hq z hz (by rw [ez]; exact hy) (fun j => a j - b.ft j z) hp j hj
  have e : rayV S b β q z (fun j => a j - b.ft j z) j = rayZ (q 2) (S.rayY (zF q g)) (HjA a (1 / q 1) β) j := by
    unfold rayV; rw [ez, show (fun i => b.ft i z + (a i - b.ft i z)) = a from funext fun i => by ring]
  rw [e] at this
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (h.Ypos (by omega)) hy.1) (sq_nonneg _)).trans this

theorem rayZ_congr {α y r β : ℝ} {a c : ℕ → ℝ} (h : ∀ i ≤ 2, a i = c i) {j : ℕ} (hj : j ≤ 2) : rayZ α y (HjA a r β) j = rayZ α y (HjA c r β) j := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  interval_cases j <;> simp only [rayZ, HjA, Hj, Hpoly, Kj, h0, h1, h2]

/-- The cell of `s = ln y`. -/
theorem RayD.cell (h : RayD S b q₀ R r60 δ60 β X0 XL X1 n Y mr xl xh dx K u d Xa Xb ψ mc dgm) {s : ℝ} (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    ∃ i ≤ n, Real.exp s ∈ Icc (Y i) (Y (i + 1)) ∧ ∀ v, stp (fun i => Real.log (Y i)) v n s = v i := by
  obtain ⟨y0, y1, y2⟩ := h.Y0
  obtain ⟨i, hi, hx, e, -⟩ := stp_cell (fun i => Real.log (Y i)) n (x := s) ((Real.log_le_log y0 y1).trans hs.1.le) (hs.2.le.trans (Real.log_le_log (by norm_num) y2))
  exact ⟨i, hi, ⟨(Real.log_le_iff_le_exp (h.Ypos (by omega))).1 hx.1, (Real.le_log_iff_exp_le (h.Ypos (by omega))).1 hx.2⟩, e⟩

/-- A cell between two given knots. -/
theorem cell_between {t : ℕ → ℝ} {i k : ℕ} (hik : i < k) {x : ℝ} (h0 : t i ≤ x) (h1 : x ≤ t k) : ∃ m, i ≤ m ∧ m < k ∧ x ∈ Icc (t m) (t (m + 1)) := by
  obtain ⟨m, hm, hx, -, -⟩ := stp_cell (fun j => t (i + j)) (k - i - 1) (x := x) h0 (by show x ≤ t (i + (k - i - 1 + 1)); rwa [show i + (k - i - 1 + 1) = k by omega])
  exact ⟨i + m, by omega, by omega, hx⟩

/-- **C6 ray.** -/
theorem RayD.ray (h : RayD S b q₀ R r60 δ60 β X0 XL X1 n Y mr xl xh dx K u d Xa Xb ψ mc dgm) (hb : BaseReg b) {r δ : ℝ → ℝ} (hr : r 60 = r60) (hδ : δ 60 = δ60) :
    RayCertF S b q₀ R r δ β X0 XL X1 (uTab (fun i => Real.log (Y i)) mr n).f (Wg rW 3) (nF 3) := by
  obtain ⟨R0, hR⟩ := h.q1
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := h.ord
  have Yp : ∀ i ≤ n + 1, 0 < Y i := fun i hi => h.Ypos hi
  have X00 : 0 ≤ X0 := o0.trans o1
  have cpos : ∀ x ∈ Icc X0 X1, ∀ a₀ : ℝ, |a₀ - b.ft 0 x| ≤ b.U 0 x → mc ≤ cos (a₀ - β) := fun x hx a₀ ha =>
    cos_low h.hmc.2 ((abs_sub_le a₀ (b.ft 0 x) β).trans (by linarith [(h.psi x ⟨o1.trans hx.1, hx.2.trans o4⟩).2]))
  have qb : ∀ q ∈ Metric.closedBall q₀ R, 0 < q 1 ∧ q 1 ≤ q₀ 1 + R := fun q hq => by
    obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
    exact ⟨by linarith, by linarith⟩
  have M3 : ∀ s ∈ Ioo (Real.log 14) (Real.log 700), ∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc X0 X1, ∀ g a, Adm b x g a → a 3 = b.ft 3 x →
      S.rayY (zF q g) = Real.exp s → ∀ j ≤ 3, 28 / Real.exp s * rayZ (q 2) (Real.exp s) (HjA a (1 / q 1) β) j ^ 2 ≤ stp (fun i => Real.log (Y i)) (mr j) n s := by
    intro s hs q hq x hx g a A a3 e j hj
    obtain ⟨i, hi, hy, ev⟩ := h.cell hs
    rw [ev]
    exact h.bound hb hi hq hx A a3 hy e j hj
  have II : ∀ j ≤ 3, ∀ {p k : ℕ} {A B : ℝ}, p ≤ k → k ≤ n + 1 → Y p ≤ A → A ≤ B → B ≤ Y k →
      ∫ s in Real.log A..Real.log B, (uTab (fun i => Real.log (Y i)) mr n).f j s ≤ ∑ m ∈ Finset.Ico p k, mr j m * ((Y (m + 1) - Y m) / Y m) :=
    fun j hj p k A B hpk hk hA hAB hB => by
      rw [uTab_f _ _ _ (by omega)]
      exact stp_log_int Yp h.Ym (h.mrn j hj) hpk hk hA hAB hB
  have WW : ∀ yw ∈ Icc yWin0 yWin1, ∃ i k, i < k ∧ k ≤ n + 1 ∧ Y i ≤ yw ∧ 3 / 2 * yw ≤ Y k ∧
      (∀ j < 3, ∑ m ∈ Finset.Ico i k, mr j m * ((Y (m + 1) - Y m) / Y m) ≤ H3thr j) ∧
      ∃ C s : ℝ, 0 ≤ C ∧ 0 ≤ s ∧ ∑ m ∈ Finset.Ico i k, mr 3 m * ((Y (m + 1) - Y m) / Y m) ≤ s ^ 2 ∧ (s + C * nF 3) ^ 2 ≤ H3thr 3 ∧
        ∀ m, i ≤ m → m < k → 28 * Y (m + 1) ^ 4 * mc⁻¹ ^ 10 * (q₀ 1 + R) ^ 5 ≤ C ^ 2 * (wA rW (xh m) * sg (xl m) ^ 3) := fun yw hy => by
    obtain ⟨i0, i1, hii, -, l0, l1, hw⟩ := h.h3
    obtain ⟨i, hi0, hi1, hx⟩ := cell_between hii (l0.trans hy.1) (hy.2.trans l1)
    obtain ⟨k, a1, a2, a3, a4⟩ := hw i hi0 hi1
    exact ⟨i, k, a1, a2, hx.1, by linarith [hx.2], a4⟩
  have yp : ∀ yw ∈ Icc yWin0 yWin1, 0 < yw := fun yw hy => lt_of_lt_of_le (by norm_num [yWin0]) hy.1
  refine ⟨h.dir, ⟨X00, o2, o3, o5⟩, fun x hx a₀ ha => h.hmc.1.trans_le (cpos x hx a₀ ha), fun q hq g hg => ?_, fun q hq g hg => ?_, fun q hq => ?_, fun q hq g hg => ?_,
    fun j hj s hs q hq x hx g a A e => ?_, fun s hs q hq x hx g a A a3 e => ?_, fun j hj => ?_, fun j hj => ?_, fun yw hy j hj => ?_, fun yw hy => ?_⟩
  · exact rayY_le S hR (by norm_num) h.y0 q hq g hg
  · exact rayY_ge S hR (by norm_num) h.yL q hq g hg
  · rw [hr, hδ]
    have := mul_le_mul_of_nonneg_left (qb q hq).2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.tipL.1)
    linarith [h.tipL.2]
  · exact rayY_ge S hR (by norm_num) h.y1 q hq g hg
  · rw [uTab_f _ _ _ (by omega)]
    have A' : Adm b x g (fun i => if i = 3 then b.ft 3 x else a i) := ⟨A.x_nn, A.x_le, fun i hi => by
      by_cases h3 : i = 3
      · subst h3; simpa using (abs_nonneg _).trans (A.jet 3 le_rfl)
      · simpa [h3] using A.jet i hi, A.pos⟩
    have := M3 s hs q hq x hx g _ A' (by simp) e j (by omega)
    rwa [rayZ_congr (c := a) (fun i hi => by simp [show i ≠ 3 by omega]) hj] at this
  · rw [uTab_f _ _ _ (by norm_num)]
    exact M3 s hs q hq x hx g a A a3 e 3 le_rfl
  · obtain ⟨p, k, a1, a2, a3, a4, a5⟩ := h.h2
    exact (II j (by omega) a1 a2 a3 (by norm_num) a4).trans (a5 j hj)
  · obtain ⟨p, k, a1, a2, a3, a4, a5⟩ := h.h2f
    exact (II j (by omega) a1 a2 a3 (by norm_num) a4).trans (a5 j hj)
  · obtain ⟨i, k, a1, a2, a3, a4, a5, -⟩ := WW yw hy
    exact (II j (by omega) a1.le a2 a3 (by linarith [yp yw hy]) a4).trans (a5 j hj)
  · obtain ⟨i, k, a1, a2, a3, a4, -, C, s, C0, s0, e1, e2, e3⟩ := WW yw hy
    refine ⟨C, C0, fun q hq x hx g a A hyr => ?_, ?_⟩
    · obtain ⟨m, m1, m2, hm⟩ := cell_between a1 (a3.trans hyr.1) (hyr.2.trans a4)
      have hf := (h.foot hb (i := m) (by omega) hq hx A hm).1
      have y0 : 0 ≤ S.rayY (zF q g) := (yp yw hy).le.trans hyr.1
      have cm := cpos x hx (a 0) (A.jet 0 (by norm_num))
      have m0 := h.hmc.1
      obtain ⟨q0, q1⟩ := qb q hq
      have xl0 : 0 ≤ xl m := o0.trans (h.xr m (by omega)).1
      refine le_trans ?_ ((e3 m m1 m2).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)))
      · have i1 : (cos (a 0 - β))⁻¹ ≤ mc⁻¹ := inv_anti₀ m0 cm
        have i0 : 0 ≤ (cos (a 0 - β))⁻¹ := (inv_pos.2 (m0.trans_le cm)).le
        have := hm.2
        gcongr
      · show _ ≤ wA rW x * sg x ^ 3
        exact mul_le_mul (wa_le (xl0.trans hf.1) hf.2) (pow_le_pow_left₀ (sg_pos _).le (sg_le xl0 hf.1) 3) (pow_nonneg (sg_pos _).le 3) (wa_pos _).le
    · have hs := (II 3 le_rfl a1.le a2 a3 (by linarith [yp yw hy]) a4).trans e1
      have hs' := Real.sqrt_le_sqrt hs
      rw [Real.sqrt_sq s0] at hs'
      have n0 : 0 ≤ nF 3 := by norm_num [nF]
      refine le_trans (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg C0 n0)) (add_le_add_left hs' _) 2) e2

/-- info: 'CWFlow.Hairclip.P2W3.RayD.ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RayD.ray

end

end CWFlow.Hairclip.P2W3
