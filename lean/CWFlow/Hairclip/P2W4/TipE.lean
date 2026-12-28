import CWFlow.Hairclip.P2W4.Foot

/-!
# P2W4 3: `TipE → TipD`

`TipE` = `P2W3.TipD` with the clauses `dq`, `w0`, `lamv`, the residuals `res`, `res0` and the integrals stated by what the program `c6tip3.py` evaluates: truncated series on the cells
(`TaySup`, `TayInt`), values at the EXACT foot point of the base, and boxes for `(t, K₀, K₁, U)`.  No perturbation `p, v` occurs in a clause.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W4

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T P2W3
open CWFlow.Hairclip.P2 hiding sg_cont

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- `P2W3.TipCell` with the residuals from series at `m`. -/
structure TipCellE (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (r : ℝ → ℝ) (s0 s1 m δ η : ℝ) (N : CellNum) : Prop where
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
  res : ∀ q ∈ Metric.closedBall q₀ R, TaySup (fun s => footF S b q s (N.X s)) s0 s1 m N.ε ∧ TaySup (fun s => footV S b q s (N.X s) - N.V s) s0 s1 m N.ε'
  res0 : TaySup (fun s => footF S b q₀ s (N.X s)) s0 s1 m N.ε0 ∧ TaySup (fun s => footV S b q₀ s (N.X s) - N.V s) s0 s1 m N.ε0'
  hDx : N.dg + N.ε * (q₀ 1 + R) ≤ N.mc * N.Dx ∧ N.dg + N.ε0 * (q₀ 1 + R) ≤ N.mc * N.Dx0
  hDu : N.ε' + (N.dg + N.ms * N.Dx) / (q₀ 1 - R) ≤ N.Du ∧ N.ε0' + (N.dg + N.ms * N.Dx0) / (q₀ 1 - R) ≤ N.Du0
  jet : ∀ i ≤ 2, (∀ x ∈ Icc N.xl N.xh, |b.ft (i + 1) x| ≤ N.K i ∧ (0 ≤ x → b.U i x ≤ N.u i)) ∧ N.u i + N.K i * N.Dx ≤ N.D i

/-- Additional numbers of the cells. -/
structure TipNum where
  e0 : ℕ → ℝ
  e1 : ℕ → ℝ
  ta : ℕ → ℝ
  dt : ℕ → ℝ
  σ1 : ℕ → ℝ
  σ2 : ℕ → ℝ
  ew : ℕ → ℝ
  sx : ℕ → ℝ
  tb : ℕ → ℝ
  dd : ℕ → ℕ → ℝ
  P : ℕ → ℕ → ℝ
  W0 : ℕ → ℕ → ℝ
  G : ℕ → ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ

/-- The numbers for the frame derivatives and for `w` on the cell `c`. -/
structure RowE (S : Shrinker) (D : SlowData) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (T : TipTab) (Z : TipNum) (c : ℕ) : Prop where
  tan : (∀ s ∈ Icc (T.t c) (T.t (c + 1)), |Real.tan (b.ft 0 ((T.N c).X s) - thS S s)| ≤ Z.ta c) ∧ Z.ta c ≤ 3 / 2 ∧ (T.N c).D 0 ≤ 1 / 1000 ∧
    (1 + (Z.ta c + 2 * (T.N c).D 0) ^ 2) * (T.N c).D 0 * (1001 / 1000) ≤ Z.dt c
  s12 : ∀ s ∈ Icc (T.t c) (T.t (c + 1)), |(S.T s).re| ≤ Z.σ1 c ∧ |⟪S.Γ s, S.T s⟫| ≤ Z.σ2 c
  d0 : ∀ q ∈ Metric.closedBall q₀ R, TaySup (fun s => duF S s (q 1) (Real.tan (b.ft 0 ((T.N c).X s) - thS S s)) (pt S s ((T.N c).V s)) 1 0 - pc T.m T.c0 c s) (T.t c) (T.t (c + 1)) (T.m c) (Z.e0 c)
  d1 : ∀ q ∈ Metric.closedBall q₀ R, TaySup (fun s => duF S s (q 1) (Real.tan (b.ft 0 ((T.N c).X s) - thS S s)) (pt S s ((T.N c).V s)) 0 1 - pc T.m T.c1 c s) (T.t c) (T.t (c + 1)) (T.m c) (Z.e1 c)
  e : Z.e0 c + Z.e1 c + (Z.dt c * Z.σ1 c + Z.dt c * Z.σ2 c + (T.N c).Du) / (q₀ 1 - R) ≤ T.e c
  w0 : TaySup (fun s => (T.N c).V s - q₀ 2 * D.psi3 s - q₀ 2 ^ 2 * D.h2 s - pc T.m T.cw c s) (T.t c) (T.t (c + 1)) (T.m c) (Z.ew c) ∧ Z.ew c + (T.N c).Du0 ≤ T.we c

/-- The numbers for the integrands of `Λ` on the cell `c`; `x` is the exact foot point of the base in the frame `q`. -/
structure LamE (S : Shrinker) (D : SlowData) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (T : TipTab) (Z : TipNum) (c : ℕ) : Prop where
  sx : (T.N c).ε * (q₀ 1 + R) ≤ (T.N c).mc * Z.sx c ∧ ∀ s ∈ Icc (T.t c) (T.t (c + 1)), (T.N c).xl ≤ (T.N c).X s - Z.sx c ∧ (T.N c).X s + Z.sx c ≤ (T.N c).xh
  dd : ∀ j ≤ 2, (T.N c).D j + (T.N c).K j * Z.sx c ≤ Z.dd c j
  P0 : Z.tb c ≤ 3 / 2 ∧ Z.dd c 0 ≤ 1 / 1000 ∧ (1 + (Z.tb c + 2 * Z.dd c 0) ^ 2) * Z.dd c 0 * (1001 / 1000) ≤ Z.P c 0
  P1 : Z.dd c 1 * (q₀ 1 + R) ≤ Z.P c 1
  P2 : Z.dd c 2 * (q₀ 1 + R) ^ 2 ≤ Z.P c 2
  P3 : (T.N c).Du + ((T.N c).ε' + (T.N c).ms * Z.sx c / (q₀ 1 - R)) ≤ Z.P c 3
  foot : ∀ s ∈ Icc (T.t c) (T.t (c + 1)), ∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc (T.N c).xl (T.N c).xh, footF S b q s x = 0 → |x - (T.N c).X s| ≤ Z.sx c →
    |Real.tan (b.ft 0 x - thS S s)| ≤ Z.tb c ∧ ∀ j ≤ 3,
      |wJ D (q 2) s (fun j => UJ S s j (Real.tan (b.ft 0 x - thS S s)) (q 1 * b.ft 1 x) (q 1 ^ 2 * b.ft 2 x) (footV S b q s x)) j| ≤ Z.W0 c j ∧
      BoxG S s j (Z.P c) (Z.G c j) (Real.tan (b.ft 0 x - thS S s)) (q 1 * b.ft 1 x) (q 1 ^ 2 * b.ft 2 x) (footV S b q s x)
  W : ∀ j ≤ 3, Z.W0 c j + (Z.G c j 0 * Z.P c 0 + Z.G c j 1 * Z.P c 1 + Z.G c j 2 * Z.P c 2 + Z.G c j 3 * Z.P c 3) ≤ Z.W c j
  M : ∀ i < 4, (i < 2 → c < T.kE) → (2 ≤ i → T.kI ≤ c) → ∀ s ∈ Icc (T.t c) (T.t (c + 1)), lamB S s (Z.W c) i ≤ T.M i c

/-- **C6 tip on cells, as evaluated.** -/
structure TipE (S : Shrinker) (D : SlowData) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ → ℝ) (T : TipTab) : Prop where
  Rq : 0 < R ∧ R < q₀ 1
  det : A.det ≠ 0
  alp : |q₀ 2| + R ≤ alpha1
  chi : 0 ≤ S.xChi1 ∧ S.xChi1 ≤ 60
  kn : T.t 0 = 0 ∧ T.t (T.n + 1) = 60 ∧ T.kE ≤ T.n ∧ T.t T.kE = S.xChi1 ∧ T.kI ≤ T.n ∧ T.t T.kI = xIR0
  smono : ∀ i < T.n + 1, T.t i < T.t (i + 1)
  mid : ∀ c ≤ T.n, T.m c ∈ Icc (T.t c) (T.t (c + 1))
  cell : ∀ c ≤ T.n, TipCellE S b q₀ R r (T.t c) (T.t (c + 1)) (T.m c) (T.δ c) (T.η c) (T.N c)
  row : ∃ Z : TipNum, (∀ c ≤ T.kE, RowE S D b q₀ R T Z c) ∧ ∀ c ≤ T.n, LamE S D b q₀ R T Z c
  frame : ∃ (I0 r0 I1 r1 I2 r2 Iw rw mF : Fin 3 → ℕ → ℝ) (mh : ℕ → ℝ),
    (∀ i, ∀ c < T.kE, TayInt (fun s => FA S D A i s * pc T.m T.c0 c s) (T.t c) (T.t (c + 1)) (T.m c) (I0 i c) (r0 i c) ∧
      TayInt (fun s => FA S D A i s * pc T.m T.c1 c s) (T.t c) (T.t (c + 1)) (T.m c) (I1 i c) (r1 i c) ∧
      TayInt (fun s => FA S D A i s * (-D.psi3 s - 2 * q₀ 2 * D.h2 s)) (T.t c) (T.t (c + 1)) (T.m c) (I2 i c) (r2 i c) ∧
      TayInt (fun s => FA S D A i s * pc T.m T.cw c s) (T.t c) (T.t (c + 1)) (T.m c) (Iw i c) (rw i c) ∧
      ∀ s ∈ Icc (T.t c) (T.t (c + 1)), |FA S D A i s| ≤ mF i c ∧ |D.h2 s| ≤ mh c) ∧
    (∀ c < T.kE, 0 ≤ T.e c ∧ 0 ≤ T.we c) ∧
    (∀ i, |(if i = 0 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I0 i c| + (∑ c ∈ Finset.range T.kE, r0 i c)
      + (|(if i = 1 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I1 i c| + ∑ c ∈ Finset.range T.kE, r1 i c)
      + (|(if i = 2 then 1 else 0) - ∑ c ∈ Finset.range T.kE, I2 i c| + ∑ c ∈ Finset.range T.kE, r2 i c)
      + ∑ c ∈ Finset.range T.kE, mF i c * (T.e c + 2 * R * mh c) * (T.t (c + 1) - T.t c) ≤ 1 / 2) ∧
    ∀ i, |∑ c ∈ Finset.range T.kE, Iw i c| + (∑ c ∈ Finset.range T.kE, rw i c) + ∑ c ∈ Finset.range T.kE, mF i c * T.we c * (T.t (c + 1) - T.t c) ≤ R / 2
  lam : (∑ c ∈ Finset.range T.kE, T.M 0 c * (T.t (c + 1) - T.t c)) + epsE * (∑ c ∈ Finset.range T.kE, T.M 1 c * (T.t (c + 1) - T.t c))
    + muL * ((∑ c ∈ Finset.Ico T.kI (T.n + 1), T.M 2 c * (T.t (c + 1) - T.t c)) + epsI * ∑ c ∈ Finset.Ico T.kI (T.n + 1), T.M 3 c * (T.t (c + 1) - T.t c)) ≤ sqrtLam1 ^ 2

theorem TipCellE.toD {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r : ℝ → ℝ} {s0 s1 m δ η : ℝ} {N : CellNum} (hm : m ∈ Icc s0 s1)
    (h : TipCellE S b q₀ R r s0 s1 m δ η N) : TipCell S b q₀ R r s0 s1 δ η N where
  del := h.del
  win := h.win
  xhB := h.xhB
  dgb := h.dgb
  dist := h.dist
  angp := h.angp
  angn := h.angn
  eta := h.eta
  ku := h.ku
  trig := h.trig
  res s hs q hq := ⟨(h.res q hq).1.bound hm s hs, (h.res q hq).2.bound hm s hs⟩
  res0 s hs := ⟨h.res0.1.bound hm s hs, h.res0.2.bound hm s hs⟩
  hDx := h.hDx
  hDu := h.hDu
  jet := h.jet

theorem pc_cont (m : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (c : ℕ) : Continuous (pc m a c) := by unfold pc; fun_prop

section
variable {S : Shrinker} {D : SlowData} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ → ℝ} {T : TipTab} {Z : TipNum}

/-- The clause `lamv` of `TipD`. -/
theorem LamE.lamv {c : ℕ} {δ η : ℝ} (h : LamE S D b q₀ R T Z c) (C : TipCell S b q₀ R r (T.t c) (T.t (c + 1)) δ η (T.N c)) (hb : BaseReg b) (hR : R < q₀ 1) :
    ∀ i < 4, (i < 2 → c < T.kE) → (2 ≤ i → T.kI ≤ c) → ∀ s ∈ Icc (T.t c) (T.t (c + 1)), ∀ q ∈ Metric.closedBall q₀ R, ∀ (p : ℕ → ℝ) (v : ℝ),
    (∀ j ≤ 2, |p j| ≤ (T.N c).D j) → |v| ≤ (T.N c).Du →
    lamI S s (wJ D (q 2) s (uA S (1 / q 1) s ((T.N c).V s + v) (fun j => b.ft j ((T.N c).X s) + p j))) i ≤ T.M i c := by
  intro i hi i1 i2 s hs q hq p v hp hv
  obtain ⟨a1, a2⟩ := abs_le.1 (mem_ball hq 1)
  have qp : 0 < q 1 := by linarith
  have qL : q 1 ≤ q₀ 1 + R := by linarith
  obtain ⟨x, hx, fx, dx, vx⟩ := C.exact hb hR hs hq h.sx.1 (h.sx.2 s hs)
  obtain ⟨htb, hj⟩ := h.foot s hs q hq x hx fx dx
  have cpos : 0 < cos (b.ft 0 x - thS S s) := C.trig.1.trans_le (C.trig.2 s hs x hx).1
  -- the perturbation seen from the exact foot point
  have hp' : ∀ j ≤ 2, |b.ft j ((T.N c).X s) + p j - b.ft j x| ≤ Z.dd c j := fun j hj => by
    have h1 := C.jet_exact hb hs hx dx j hj
    have := abs_add_le (b.ft j ((T.N c).X s) - b.ft j x) (p j)
    rw [show b.ft j ((T.N c).X s) - b.ft j x + p j = b.ft j ((T.N c).X s) + p j - b.ft j x by ring] at this
    linarith [h.dd j hj, hp j hj]
  have hv' : |(T.N c).V s + v - footV S b q s x| ≤ Z.P c 3 := by
    have := abs_add_le (-(footV S b q s x - (T.N c).V s)) v
    rw [abs_neg, show -(footV S b q s x - (T.N c).V s) + v = (T.N c).V s + v - footV S b q s x by ring] at this
    linarith [h.P3]
  obtain ⟨c1, ht⟩ := tan_diff (p := b.ft 0 ((T.N c).X s) + p 0 - b.ft 0 x) cpos htb h.P0.1 (hp' 0 (by omega)) h.P0.2.1
  rw [show b.ft 0 x - thS S s + (b.ft 0 ((T.N c).X s) + p 0 - b.ft 0 x) = b.ft 0 ((T.N c).X s) + p 0 - thS S s by ring] at c1 ht
  have ht' := ht.trans h.P0.2.2
  have hK0 : |q 1 * (b.ft 1 ((T.N c).X s) + p 1) - q 1 * b.ft 1 x| ≤ Z.P c 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos qp, mul_comm]
    have := hp' 1 (by omega)
    exact (mul_le_mul this qL qp.le ((abs_nonneg _).trans this)).trans h.P1
  have hK1 : |q 1 ^ 2 * (b.ft 2 ((T.N c).X s) + p 2) - q 1 ^ 2 * b.ft 2 x| ≤ Z.P c 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos qp 2), mul_comm]
    have := hp' 2 le_rfl
    exact (mul_le_mul this (pow_le_pow_left₀ qp.le qL 2) (pow_pos qp 2).le ((abs_nonneg _).trans this)).trans h.P2
  refine (lamI_le S s (W := Z.W c) (fun j hj3 => ?_) i).trans (h.M i hi i1 i2 s hs)
  obtain ⟨w0, bx⟩ := hj j hj3
  have near := UJ_near bx ht' hK0 hK1 hv'
  have e := uA_eq S (s := s) (L := q 1) (U := (T.N c).V s + v) (a := fun j => b.ft j ((T.N c).X s) + p j) c1 j
  refine le_trans ?_ (h.W j hj3)
  refine le_trans ?_ (add_le_add w0 near)
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  simp only [wJ]
  rw [e]; ring

/-- **`TipE → TipD`.** -/
theorem TipE.toD (h : TipE S D b q₀ R A r T) (hb : BaseReg b) (hf3 : Continuous D.f3) : TipD S D b q₀ R A r T := by
  obtain ⟨Z, hZ, hL⟩ := h.row
  have C : ∀ c ≤ T.n, TipCell S b q₀ R r (T.t c) (T.t (c + 1)) (T.δ c) (T.η c) (T.N c) := fun c hc => (h.cell c hc).toD (h.mid c hc)
  have kE := h.kn.2.2.1
  refine { Rq := h.Rq, det := h.det, alp := h.alp, chi := h.chi, kn := h.kn, smono := h.smono, cell := C, dq := ?_, w0 := ?_, lamv := ?_, frame := ?_, lam := h.lam }
  · intro c hc s hs _ q hq p v hp hv
    have H := hZ c hc
    have Cc := C c (by omega)
    obtain ⟨a1, -⟩ := abs_le.1 (mem_ball hq 1)
    have hm := h.mid c (by omega)
    obtain ⟨t1, t2, t3, t4⟩ := H.tan
    have cpos := Cc.trig.1.trans_le (Cc.trig.2 s hs _ (Cc.win s hs).2.2.2).1
    have ht := (tan_diff cpos (t1 s hs) t2 hp t3).2.trans t4
    rw [show b.ft 0 ((T.N c).X s) - thS S s + p = b.ft 0 ((T.N c).X s) + p - thS S s by ring] at ht
    exact (duF_near S (by linarith [h.Rq.2] : 0 < q₀ 1 - R) (by linarith) ht hv (H.s12 s hs).1 (H.s12 s hs).2 ((H.d0 q hq).bound hm s hs) ((H.d1 q hq).bound hm s hs)).trans H.e
  · intro c hc s hs _
    have H := (hZ c hc).w0
    linarith [H.1.bound (h.mid c (by omega)) s hs]
  · exact fun c hc => (hL c hc).lamv (C c hc) hb h.Rq.2
  · obtain ⟨I0, r0, I1, r1, I2, r2, Iw, rw', mF, mh, hi, rest⟩ := h.frame
    refine ⟨I0, r0, I1, r1, I2, r2, Iw, rw', mF, mh, fun i c hc => ?_, rest⟩
    obtain ⟨i0, i1, i2, iw, hs⟩ := hi i c hc
    have hm := h.mid c (by omega)
    have cF := cont_FA (S := S) hf3 A i
    have c2 : Continuous fun s => -D.psi3 s - 2 * q₀ 2 * D.h2 s := (D.psi3_contDiff.continuous.neg).sub (continuous_const.mul D.h2_contDiff.continuous)
    exact ⟨i0.bound hm ((cF.mul (pc_cont _ _ _)).intervalIntegrable _ _), i1.bound hm ((cF.mul (pc_cont _ _ _)).intervalIntegrable _ _), i2.bound hm ((cF.mul c2).intervalIntegrable _ _),
      iw.bound hm ((cF.mul (pc_cont _ _ _)).intervalIntegrable _ _), hs⟩
end

/-- info: 'CWFlow.Hairclip.P2W4.TipE.toD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TipE.toD

end CWFlow.Hairclip.P2W4
