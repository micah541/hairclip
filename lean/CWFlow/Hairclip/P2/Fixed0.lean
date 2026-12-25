import CWFlow.Hairclip.P2.ZoneBound
import CWFlow.Hairclip.P2.Level0

/-!
# P2: the closed level-0 inequality at one time (unit P2L1, KC9)

All constants are parameters: `C0` is the list of certified numbers of the base, the weight and the cut-off (and of the a priori sizes of `u`),
`Zone0` their meaning, `Small0` the a priori sizes, `Arith0` the final arithmetic.  Result (`level0_closed`):
`½ (d/dτ) ∫ w ζ² u² ≤ -(a/2) N₀² - (β/2) B² + Φ`, `N₀ = ‖ζu‖_w`, `B = ‖(ζu)″‖_w`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- The numbers of level 0. -/
structure C0 where
  /-- commutator coefficients -/
  A1 : ℝ
  A3 : ℝ
  A4 : ℝ
  /-- `∫_zone w h_m²` -/
  H0 : ℝ
  H1 : ℝ
  H2 : ℝ
  /-- `‖k‖` in the zone, `‖k‴/√w‖` inside and in the zone -/
  kz : ℝ
  K3 : ℝ
  K3z : ℝ
  /-- feedback defect -/
  e1 : ℝ
  e2 : ℝ
  /-- Young parameters -/
  s : ℝ
  s5 : ℝ
  /-- `‖x k‖_w`, `|(1 + xφ) z² + 2 x z z₁|`, `‖k‖_w`, `sup |k|`, `|φ z + 2 z₁|`, `|z₁|`, `w″/(2w)` -/
  gk : ℝ
  Cx : ℝ
  kw : ℝ
  km : ℝ
  q : ℝ
  d1 : ℝ
  κ : ℝ
  /-- residual -/
  s1 : ℝ
  s2 : ℝ
  /-- sizes of `u`: `N₀`, `sup |u′|`, `sup |R + S|`, `‖ζ k S‖_w` -/
  Nb : ℝ
  m : ℝ
  rm : ℝ
  f : ℝ
  /-- constants of the certificate and of the scale law -/
  r0 : ℝ
  th0 : ℝ
  K : ℝ
  K' : ℝ
  /-- `Λ² ≤ L0 N₀² + L1 N₁² + δ` -/
  L0 : ℝ
  L1 : ℝ
  δ : ℝ

namespace C0
variable (C : C0)
def KK : ℝ := C.K * C.K' / (C.K' - C.K)
def G0 : ℝ := C.A1 * C.s / 4 + C.A3 / 2 + C.A4 + C.kz * C.K3z / C.s5
def G1 : ℝ := C.A1 + C.A3 / 2
def G2 : ℝ := C.A1 / (4 * C.s)
def F0 : ℝ := C.K' * C.gk * C.Cx * C.Nb / 2
def cn : ℝ := C.km * C.m + C.m ^ 2 / 3
def F1 : ℝ := C.cn * (1 + C.q / 2) + C.rm / 2
/-- coefficient of `N₀²` -/
def P : ℝ := C.KK * (2 * C.e1 ^ 2) + 2 * C.G0 + C.kz * (2 * C.K3 + C.K3z * C.s5) + 3 * C.F0 + C.cn * C.q / 2 + C.rm / 2
/-- coefficient of `N₁²` -/
def R : ℝ := 2 * C.G1 + 3 * C.F1
/-- coefficient of `B²` -/
def Q : ℝ := 2 * C.G2
/-- coefficient of `Λ²` -/
def L : ℝ := C.KK * (2 * C.e2 ^ 2) + 2 * C.H0 * (C.G0 + C.F0) + 2 * C.H1 * (C.G1 + C.F1) + 2 * C.H2 * C.G2
def t2 : ℝ := C.s2 + C.f + C.d1 * C.s1
end C0

/-- Signs of the parameters. -/
structure C0.Pos (C : C0) : Prop where
  A1 : 0 ≤ C.A1
  A3 : 0 ≤ C.A3
  A4 : 0 ≤ C.A4
  H0 : 0 ≤ C.H0
  H1 : 0 ≤ C.H1
  H2 : 0 ≤ C.H2
  kz : 0 ≤ C.kz
  K3 : 0 ≤ C.K3
  K3z : 0 ≤ C.K3z
  e1 : 0 ≤ C.e1
  s : 0 < C.s
  s5 : 0 < C.s5
  gk : 0 ≤ C.gk
  Cx : 0 ≤ C.Cx
  q : 0 ≤ C.q
  km : 0 ≤ C.km
  m : 0 ≤ C.m
  rm : 0 ≤ C.rm
  K0 : 0 ≤ C.K
  hK : C.K < C.K'
  Nb : 0 ≤ C.Nb

/-- **Certificate of the zone**: only the base, the weight and the cut-off occur. -/
structure Zone0 (C : C0) (X x1 l : ℝ) (r ph ph1 z z1 z2 : ℝ → ℝ) (k hh : ℕ → ℝ → ℝ) : Prop where
  com : ComCoef X x1 ph ph1 z z1 z2 k C.A1 C.A3 C.A4
  kz : wl2 (wA r) x1 X (k 0) ≤ C.kz
  K3 : wl2 (fun x => (wA r x)⁻¹) 0 x1 (k 3) ≤ C.K3
  K3z : wl2 (fun x => (wA r x)⁻¹) x1 X (k 3) ≤ C.K3z
  hc : ∀ m ≤ 2, ContinuousOn (hh m) (Icc x1 X)
  H0 : ∫ x in x1..X, wA r x * hh 0 x ^ 2 ≤ C.H0
  H1 : ∫ x in x1..X, wA r x * hh 1 x ^ 2 ≤ C.H1
  H2 : ∫ x in x1..X, wA r x * hh 2 x ^ 2 ≤ C.H2
  e1 : ∫ x in x1..X, (wA r x * z x * (1 - z x) * (x * k 0 x)) ^ 2 / wA r (2 * l - x) ≤ C.e1 ^ 2
  e2 : ∫ x in x1..X, |wA r x * z x * (1 - z x) * (x * k 0 x)| * hh 0 x ≤ C.e2
  gk : wl2 (wA r) 0 X (fun x => x * k 0 x) ≤ C.gk
  Cx : ∀ x ∈ Icc 0 X, |(1 + x * ph x) * z x ^ 2 + 2 * x * z x * z1 x| ≤ C.Cx
  kw : wl2 (wA r) 0 X (k 0) ≤ C.kw
  km : ∀ x ∈ Icc 0 X, |k 0 x| ≤ C.km
  q : ∀ x ∈ Icc 0 X, |ph x * z x + 2 * z1 x| ≤ C.q
  d1 : ∀ x ∈ Icc 0 X, |z1 x| ≤ C.d1
  κ : ∀ x ∈ Ioo 0 X, (ph1 x + ph x ^ 2) / 2 ≤ C.κ

/-- The a priori sizes of `u`. -/
structure Small0 (C : C0) (X : ℝ) (r z z1 z2 : ℝ → ℝ) (k u : ℕ → ℝ → ℝ) : Prop where
  Nb : wl2 (wA r) 0 X (zjet z z1 z2 u 0) ≤ C.Nb
  m : ∀ x ∈ Icc 0 X, |u 1 x| ≤ C.m
  rm : ∀ x ∈ Icc 0 X, |Rf k u x + Sf u x| ≤ C.rm
  f : wl2 (wA r) 0 X (fun x => z x * (k 0 x * Sf u x)) ≤ C.f

/-- The final arithmetic; `y₀, y₁, q₁ > 0` are free. -/
structure Arith0 (C : C0) (a β Φ y0 y1 q1 : ℝ) : Prop where
  y0p : 0 < y0
  y1p : 0 < y1
  q1p : 0 < q1
  RL : 0 ≤ C.R + C.L * C.L1 + y1
  hP : C.P + C.L * C.L0 + y0 + (C.R + C.L * C.L1 + y1) * (C.κ + 1 / (2 * q1)) ≤ C.r0 - a / 2
  hQ : C.Q + (C.R + C.L * C.L1 + y1) * (q1 / 2) ≤ C.th0 - β / 2
  hΦ : C.s1 ^ 2 / (4 * y1) + C.t2 ^ 2 / (4 * y0) + C.L * C.δ ≤ Φ

theorem C0.Pos.KK {C : C0} (h : C.Pos) : 0 ≤ C.KK :=
  div_nonneg (mul_nonneg h.K0 (h.K0.trans h.hK.le)) (sub_nonneg.2 h.hK.le)
theorem C0.Pos.G0 {C : C0} (h : C.Pos) : 0 ≤ C.G0 := by
  obtain ⟨a, b, c, _, _, _, d, _, e, _, s, s5, _⟩ := h
  unfold C0.G0; positivity
theorem C0.Pos.G1 {C : C0} (h : C.Pos) : 0 ≤ C.G1 := by have := h.A1; have := h.A3; unfold C0.G1; positivity
theorem C0.Pos.G2 {C : C0} (h : C.Pos) : 0 ≤ C.G2 := by have := h.A1; have := h.s; unfold C0.G2; positivity
theorem C0.Pos.F0 {C : C0} (h : C.Pos) : 0 ≤ C.F0 := by
  have := h.K0.trans h.hK.le; have := h.gk; have := h.Cx; have := h.Nb; unfold C0.F0; positivity
theorem C0.Pos.cn {C : C0} (h : C.Pos) : 0 ≤ C.cn := by have := h.km; have := h.m; unfold C0.cn; positivity
theorem C0.Pos.F1 {C : C0} (h : C.Pos) : 0 ≤ C.F1 := by have := h.cn; have := h.q; have := h.rm; unfold C0.F1; positivity
theorem C0.Pos.L {C : C0} (h : C.Pos) : 0 ≤ C.L := by
  have := h.KK; have := h.G0; have := h.G1; have := h.G2; have := h.F0; have := h.F1; have := h.H0; have := h.H1; have := h.H2
  unfold C0.L; positivity

/-- Interpolation: `‖v′‖² ≤ ‖v‖ ‖v″‖ + κ ‖v‖²`, `κ ≥ w″/(2w)`; `v(X) = 0`, `v(0) = 0`. -/
theorem interp1 {X κ : ℝ} {r ph ph1 : ℝ → ℝ} {v : ℕ → ℝ → ℝ} (hX : 0 ≤ X) (hw : LogWgt X r ph ph1) (hv : Jet 2 X v) (v00 : v 0 0 = 0)
    (vX : v 0 X = 0) (hκ : ∀ x ∈ Ioo 0 X, (ph1 x + ph x ^ 2) / 2 ≤ κ) :
    wl2 (wA r) 0 X (v 1) ^ 2 ≤ wl2 (wA r) 0 X (v 0) * wl2 (wA r) 0 X (v 2) + κ * wl2 (wA r) 0 X (v 0) ^ 2 := by
  have W := hw.wgt
  have w0 := W.cont
  have w1 := W.cont1
  have u0 := hv.cont (j := 0) (by norm_num)
  have u1 := hv.cont (j := 1) (by norm_num)
  have u2 := hv.cont (j := 2) le_rfl
  have wn : ∀ x ∈ Icc 0 X, 0 ≤ wA r x := fun x _ => sq_nonneg _
  have i2 : IntegrableOn (fun x => wA2 r ph ph1 x * v 0 x ^ 2) (Icc 0 X) := W.int2.mul_continuousOn (u0.pow 2) isCompact_Icc
  have ic : IntegrableOn (fun x => wA r x * v 1 x ^ 2 + wA r x * v 0 x * v 2 x) (Icc 0 X) :=
    (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have key := flux_int hX (F := fun x => wA r x * v 0 x * v 1 x - 1 / 2 * (wA1 r ph x * v 0 x ^ 2))
    (f := fun x => wA r x * v 1 x ^ 2 + wA r x * v 0 x * v 2 x - 1 / 2 * (wA2 r ph ph1 x * v 0 x ^ 2)) (by fun_prop)
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have a0 := (W.der1 x hx').hasDerivWithinAt (s := Ioi x)
      have a1 := W.der2 x hx
      have b0 := (hv.der 0 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      have b1 := (hv.der 1 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
      refine (((a0.mul b0).mul b1).sub ((a1.mul (b0.pow 2)).const_mul (1 / 2))).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply, zero_add, Nat.reduceAdd]; push_cast; ring)
    (ic.sub (i2.const_mul _)) (by simp [v00, vX])
  have j1 : IntervalIntegrable (fun x => wA r x * v 1 x ^ 2) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have j0 : IntervalIntegrable (fun x => wA r x * v 0 x ^ 2) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have j2 : IntervalIntegrable (fun x => wA r x * v 2 x ^ 2) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have j3 : IntervalIntegrable (fun x => wA r x * |v 0 x * v 2 x|) volume 0 X := ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have cs := integral_W_abs_mul_le_of_ii hX wn j0 j2 j3
  have j4 : IntervalIntegrable (fun x => wA r x * v 1 x ^ 2 + wA r x * v 0 x * v 2 x - 1 / 2 * (wA2 r ph ph1 x * v 0 x ^ 2)) volume 0 X :=
    ii_of hX (ic.sub (i2.const_mul _))
  rw [wl2_sq hX wn, wl2_sq hX wn]
  have m : (∫ x in (0 : ℝ)..X, wA r x * v 1 x ^ 2) ≤ ∫ x in (0 : ℝ)..X,
      ((wA r x * v 1 x ^ 2 + wA r x * v 0 x * v 2 x - 1 / 2 * (wA2 r ph ph1 x * v 0 x ^ 2)) + wA r x * |v 0 x * v 2 x|
        + κ * (wA r x * v 0 x ^ 2)) := by
    refine integral_mono_on_of_le_Ioo hX j1 ((j4.add j3).add (j0.const_mul κ)) fun x hx => ?_
    have w := sq_nonneg (r x)
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (v 0 x * v 2 x)) w
    have h2 := mul_le_mul_of_nonneg_right (hκ x hx) (mul_nonneg w (sq_nonneg (v 0 x)))
    simp only [wA, wA2] at *
    linarith
  rw [intervalIntegral.integral_add (j4.add j3) (j0.const_mul κ), intervalIntegral.integral_add j4 j3, key, intervalIntegral.integral_const_mul] at m
  linarith

/-- The residual term, with the weight inside. -/
theorem residual_bound {X s1 s2 d1 : ℝ} {r ph z z1 z2 S : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hX : 0 ≤ X) (rc : ContinuousOn r (Icc 0 X))
    (pc : ContinuousOn ph (Icc 0 X)) (zc : ContinuousOn z (Icc 0 X)) (z1c : ContinuousOn z1 (Icc 0 X)) (hu : Jet 1 X u)
    (hS : ContinuousOn S (Icc 0 X)) (h1 : wl2 (wA r) 0 X S ≤ s1) (h2 : wl2 (wA r) 0 X (fun x => ph x * S x) ≤ s2)
    (hz : ∀ x ∈ Icc 0 X, |z x| ≤ 1) (hd : ∀ x ∈ Icc 0 X, |z1 x| ≤ d1) :
    |∫ x in (0 : ℝ)..X, S x * ((wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) * u 0 x + wA r x * z x ^ 2 * u 1 x)| ≤
      s1 * wl2 (wA r) 0 X (zjet z z1 z2 u 1) + (s2 + d1 * s1) * wl2 (wA r) 0 X (zjet z z1 z2 u 0) := by
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have wn : ∀ x ∈ Icc 0 X, 0 ≤ wA r x := fun x _ => sq_nonneg _
  have wc : ContinuousOn (wA r) (Icc 0 X) := rc.pow 2
  have v0 : ContinuousOn (zjet z z1 z2 u 0) (Icc 0 X) := zc.mul u0
  have v1 : ContinuousOn (zjet z z1 z2 u 1) (Icc 0 X) := (z1c.mul u0).add (zc.mul u1)
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc hX
  have cs : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → ContinuousOn g (Icc 0 X) →
      ∫ x in (0 : ℝ)..X, wA r x * |f x * g x| ≤ wl2 (wA r) 0 X f * wl2 (wA r) 0 X g := fun hf hg =>
    integral_W_abs_mul_le_of_ii hX wn (ii (by fun_prop)) (ii (by fun_prop)) (ii (by fun_prop))
  have a1 := cs hS v1
  have a2 : ∫ x in (0 : ℝ)..X, wA r x * |(ph x * S x) * zjet z z1 z2 u 0 x| ≤
      wl2 (wA r) 0 X (fun x => ph x * S x) * wl2 (wA r) 0 X (zjet z z1 z2 u 0) := cs (f := fun x => ph x * S x) (by fun_prop) v0
  have a3 := cs hS v0
  have d0 : 0 ≤ d1 := (abs_nonneg _).trans (hd 0 ⟨le_rfl, hX⟩)
  refine (abs_integral_le_integral_abs hX).trans ?_
  have m := intervalIntegral.integral_mono_on hX
    (f := fun x => |S x * ((wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) * u 0 x + wA r x * z x ^ 2 * u 1 x)|)
    (g := fun x => wA r x * |S x * zjet z z1 z2 u 1 x| + wA r x * |(ph x * S x) * zjet z z1 z2 u 0 x| + d1 * (wA r x * |S x * zjet z z1 z2 u 0 x|))
    (ii (by unfold wA1; fun_prop)) (((ii (by fun_prop)).add (ii (by fun_prop))).add ((ii (by fun_prop)).const_mul _)) fun x hx => by
      have w := wn x hx
      have e : S x * ((wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) * u 0 x + wA r x * z x ^ 2 * u 1 x) =
          wA r x * (z x * (S x * zjet z z1 z2 u 1 x) + z x * ((ph x * S x) * zjet z z1 z2 u 0 x) + z1 x * (S x * zjet z z1 z2 u 0 x)) := by
        simp only [zjet, wA, wA1]; ring
      rw [e, abs_mul, abs_of_nonneg w]
      have b1 := mul_le_mul_of_nonneg_right (hz x hx) (abs_nonneg (S x * zjet z z1 z2 u 1 x))
      have b2 := mul_le_mul_of_nonneg_right (hz x hx) (abs_nonneg ((ph x * S x) * zjet z z1 z2 u 0 x))
      have b3 := mul_le_mul_of_nonneg_right (hd x hx) (abs_nonneg (S x * zjet z z1 z2 u 0 x))
      rw [← abs_mul] at b1 b2 b3
      have b4 := abs_add_le (z x * (S x * zjet z z1 z2 u 1 x) + z x * ((ph x * S x) * zjet z z1 z2 u 0 x)) (z1 x * (S x * zjet z z1 z2 u 0 x))
      have b5 := abs_add_le (z x * (S x * zjet z z1 z2 u 1 x)) (z x * ((ph x * S x) * zjet z z1 z2 u 0 x))
      have b6 := mul_le_mul_of_nonneg_left (b4.trans (by linarith : _ ≤ |S x * zjet z z1 z2 u 1 x|
        + |(ph x * S x) * zjet z z1 z2 u 0 x| + d1 * |S x * zjet z z1 z2 u 0 x|)) w
      refine b6.trans (le_of_eq ?_)
      ring
  rw [intervalIntegral.integral_add ((ii (by fun_prop)).add (ii (by fun_prop))) ((ii (by fun_prop)).const_mul _),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul] at m
  have n0 : 0 ≤ wl2 (wA r) 0 X (zjet z z1 z2 u 0) := wl2_nonneg _ _ _ _
  have n1 : 0 ≤ wl2 (wA r) 0 X (zjet z z1 z2 u 1) := wl2_nonneg _ _ _ _
  have c1 := mul_le_mul_of_nonneg_right h1 n1
  have c2 := mul_le_mul_of_nonneg_right h2 n0
  have c3 := mul_le_mul_of_nonneg_left (a3.trans (mul_le_mul_of_nonneg_right h1 n0)) d0
  linarith

/-- The arithmetic of the summary. -/
theorem arith0 {C : C0} (hC : C.Pos) {a β Φ y0 y1 q1 : ℝ} (h : Arith0 C a β Φ y0 y1 q1) {N N1 B Λ E : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B)
    (i1 : N1 ^ 2 ≤ N * B + C.κ * N ^ 2) (hΛ : Λ ^ 2 ≤ C.L0 * N ^ 2 + C.L1 * N1 ^ 2 + C.δ)
    (hE : E ≤ -C.th0 * B ^ 2 - C.r0 * N ^ 2 + C.P * N ^ 2 + C.R * N1 ^ 2 + C.Q * B ^ 2 + C.L * Λ ^ 2 + C.t2 * N + C.s1 * N1) :
    E ≤ -(a / 2) * N ^ 2 - β / 2 * B ^ 2 + Φ := by
  obtain ⟨y0p, y1p, q1p, hR, hP, hQ, hΦ⟩ := h
  have a1 := mul_le_mul_of_nonneg_left hΛ hC.L
  have a2 : C.s1 * N1 ≤ y1 * N1 ^ 2 + C.s1 ^ 2 / (4 * y1) := by
    have : 0 ≤ (2 * y1 * N1 - C.s1) ^ 2 / (4 * y1) := by positivity
    have e : (2 * y1 * N1 - C.s1) ^ 2 / (4 * y1) = y1 * N1 ^ 2 + C.s1 ^ 2 / (4 * y1) - C.s1 * N1 := by field_simp; ring
    linarith
  have a3 : C.t2 * N ≤ y0 * N ^ 2 + C.t2 ^ 2 / (4 * y0) := by
    have : 0 ≤ (2 * y0 * N - C.t2) ^ 2 / (4 * y0) := by positivity
    have e : (2 * y0 * N - C.t2) ^ 2 / (4 * y0) = y0 * N ^ 2 + C.t2 ^ 2 / (4 * y0) - C.t2 * N := by field_simp; ring
    linarith
  have a4 : N * B ≤ 1 / (2 * q1) * N ^ 2 + q1 / 2 * B ^ 2 := by
    have : 0 ≤ (N - q1 * B) ^ 2 / (2 * q1) := by positivity
    have e : (N - q1 * B) ^ 2 / (2 * q1) = 1 / (2 * q1) * N ^ 2 + q1 / 2 * B ^ 2 - N * B := by field_simp; ring
    linarith
  have a5 := mul_le_mul_of_nonneg_left (i1.trans (add_le_add_left a4 _)) hR
  have a6 := mul_le_mul_of_nonneg_right hP (sq_nonneg N)
  have a7 := mul_le_mul_of_nonneg_right hQ (sq_nonneg B)
  linarith

theorem fb_pair {C : C0} {X x1 l : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ} {k u hh : ℕ → ℝ → ℝ} (hz : Cut X x1 l (wA r) z z1 z2)
    (hw : LogWgt X r ph ph1) (hk : Jet 3 X k) (hu : Jet 2 X u) (hZ : Zone0 C X x1 l r ph ph1 z z1 z2 k hh)  :
    |∫ x in (0 : ℝ)..X, (wA r x * z x ^ 2 + x * (wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x))) * u 0 x ^ 2| ≤
      C.Cx * wl2 (wA r) 0 X (u 0) ^ 2 := by
  have X0 := hz.X0
  have wn := hz.w0
  have wc := hz.wc
  have zc := hz.zc
  have z1c := hz.z1c
  have rc := hw.rc
  have pc := hw.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc X0
  rw [wl2_sq X0 wn, ← intervalIntegral.integral_const_mul]
  refine (abs_integral_le_integral_abs X0).trans ?_
  refine intervalIntegral.integral_mono_on X0 (ii (by unfold wA1; fun_prop)) (ii (by fun_prop)) fun x hx => ?_
  have e : (wA r x * z x ^ 2 + x * (wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x))) * u 0 x ^ 2 =
      ((1 + x * ph x) * z x ^ 2 + 2 * x * z x * z1 x) * (wA r x * u 0 x ^ 2) := by simp only [wA, wA1]; ring
  have h3 : 0 ≤ wA r x * u 0 x ^ 2 := mul_nonneg (wn x hx) (sq_nonneg _)
  rw [e, abs_mul, abs_of_nonneg h3]
  exact mul_le_mul_of_nonneg_right (hZ.Cx x hx) h3

theorem fb_term {C : C0} (hC : C.Pos) {X x1 l Λ : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ} {k u hh : ℕ → ℝ → ℝ} (hz : Cut X x1 l (wA r) z z1 z2)
    (hw : LogWgt X r ph ph1) (hk : Jet 3 X k) (hu : Jet 2 X u) (hZ : Zone0 C X x1 l r ph ph1 z z1 z2 k hh) (hS : Small0 C X r z z1 z2 k u)
    (f0 : wl2 (wA r) 0 X (u 0) ^ 2 ≤ 3 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + 2 * C.H0 * Λ ^ 2) :
    C.K' * gf (fun x => wA r x * z x ^ 2) k u X / 2 *
      (∫ x in (0 : ℝ)..X, (wA r x * z x ^ 2 + x * (wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x))) * u 0 x ^ 2) ≤
      C.F0 * (3 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + 2 * C.H0 * Λ ^ 2) := by
  have X0 := hz.X0
  have wn := hz.w0
  have wc := hz.wc
  have zc := hz.zc
  have z1c := hz.z1c
  have rc := hw.rc
  have pc := hw.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have hv := zjet_jet hz.dz hz.dz1 hz.cz2 hu
  have v0 := hv.cont (j := 0) (by norm_num)
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc X0
  set v := zjet z z1 z2 u with hvd
  set N := wl2 (wA r) 0 X (v 0) with hNd
  have N0 : 0 ≤ N := wl2_nonneg _ _ _ _
  have g4 := fb_pair hz hw hk hu hZ
  have K'0 : 0 ≤ C.K' := hC.K0.trans hC.hK.le
  have g3 : |gf (fun x => wA r x * z x ^ 2) k u X| ≤ C.gk * N := by
    have cs := integral_W_abs_mul_le_of_ii X0 wn (f := fun x => x * k 0 x) (g := v 0) (ii (by fun_prop)) (ii (by fun_prop)) (ii (by fun_prop))
    refine (abs_integral_le_integral_abs X0).trans (le_trans ?_ (cs.trans (mul_le_mul_of_nonneg_right hZ.gk N0)))
    refine intervalIntegral.integral_mono_on X0 (ii (by fun_prop)) (ii (by fun_prop)) fun x hx => ?_
    have h3 := hz.z0 x hx
    have h4 := hz.zle x hx
    have e : wA r x * z x ^ 2 * (x * k 0 x) * u 0 x = wA r x * (z x * (x * k 0 x * v 0 x)) := by simp only [hvd, zjet]; ring
    rw [e, abs_mul, abs_of_nonneg (wn x hx), abs_mul (z x), abs_of_nonneg h3]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h4) (wn x hx)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg K'0, abs_two]
  have h3 : |gf (fun x => wA r x * z x ^ 2) k u X| ≤ C.gk * C.Nb := g3.trans (mul_le_mul_of_nonneg_left hS.Nb hC.gk)
  have h4 := g4.trans (mul_le_mul_of_nonneg_left f0 hC.Cx)
  have h5 : C.K' * |gf (fun x => wA r x * z x ^ 2) k u X| / 2 ≤ C.K' * (C.gk * C.Nb) / 2 := by
    have := mul_le_mul_of_nonneg_left h3 K'0; linarith
  have h6 : 0 ≤ C.K' * (C.gk * C.Nb) / 2 := by have := hC.gk; have := hC.Nb; positivity
  refine (mul_le_mul h5 h4 (abs_nonneg _) h6).trans (le_of_eq ?_)
  unfold C0.F0; ring

theorem nl_term {C : C0} (hC : C.Pos) {X x1 l Λ : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ} {k u hh : ℕ → ℝ → ℝ} (hz : Cut X x1 l (wA r) z z1 z2)
    (hw : LogWgt X r ph ph1) (hk : Jet 3 X k) (hu : Jet 2 X u) (hZ : Zone0 C X x1 l r ph ph1 z z1 z2 k hh) (hS : Small0 C X r z z1 z2 k u)
    (f1 : wl2 (wA r) 0 X (u 1) ^ 2 ≤ 3 * wl2 (wA r) 0 X (zjet z z1 z2 u 1) ^ 2 + 2 * C.H1 * Λ ^ 2) :
    (∫ x in (0 : ℝ)..X, NLint (fun x => wA r x * z x ^ 2) (fun x => wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) k u x) ≤
      C.F1 * (3 * wl2 (wA r) 0 X (zjet z z1 z2 u 1) ^ 2 + 2 * C.H1 * Λ ^ 2) + (C.cn * C.q / 2 + C.rm / 2) * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2
        + C.f * wl2 (wA r) 0 X (zjet z z1 z2 u 0) := by
  have X0 := hz.X0
  have wn := hz.w0
  have wc := hz.wc
  have zc := hz.zc
  have z1c := hz.z1c
  have rc := hw.rc
  have pc := hw.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have hv := zjet_jet hz.dz hz.dz1 hz.cz2 hu
  have v0 := hv.cont (j := 0) (by norm_num)
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc X0
  set v := zjet z z1 z2 u with hvd
  set N := wl2 (wA r) 0 X (v 0) with hNd
  have N0 : 0 ≤ N := wl2_nonneg _ _ _ _
  set N1 := wl2 (wA r) 0 X (v 1) with hN1d
  have hcut := cut_wgt hw.wgt hz.dz hz.dz1 hz.cz2
  have hWP : WPair X C.q (fun x => wA r x * z x ^ 2) (fun x => wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) (wA r) := by
    refine ⟨hC.q, fun x hx => mul_nonneg (wn x hx) (sq_nonneg _), fun x hx => ?_, fun x hx => ?_, wc⟩
    · have h3 := hz.z0 x hx
      have h4 := hz.zle x hx
      exact mul_le_of_le_one_right (wn x hx) (by nlinarith)
    · have e : wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x) = (ph x * z x + 2 * z1 x) * (wA r x * z x) := by simp only [wA, wA1]; ring
      have h3 : (ph x * z x + 2 * z1 x) ^ 2 ≤ C.q ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ.q x hx) 2
      rw [e, mul_pow]
      refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans (le_of_eq (by ring))
  have sfc := Sf_cont X0 (hu.cont (j := 2) le_rfl)
  have p3 : |∫ x in (0 : ℝ)..X, wA r x * z x ^ 2 * Sf u x * u 0 x * k 0 x| ≤ C.f * N := by
    have cs := integral_W_abs_mul_le_of_ii X0 wn (f := fun x => z x * (k 0 x * Sf u x)) (g := v 0) (ii (by fun_prop)) (ii (by fun_prop)) (ii (by fun_prop))
    refine (abs_integral_le_integral_abs X0).trans (le_trans ?_ (cs.trans (mul_le_mul_of_nonneg_right hS.f N0)))
    refine intervalIntegral.integral_mono_on X0 (ii (by fun_prop)) (ii (by fun_prop)) fun x hx => le_of_eq ?_
    have e : wA r x * z x ^ 2 * Sf u x * u 0 x * k 0 x = wA r x * (z x * (k 0 x * Sf u x) * v 0 x) := by simp only [hvd, zjet]; ring
    show |wA r x * z x ^ 2 * Sf u x * u 0 x * k 0 x| = _
    rw [e, abs_mul, abs_of_nonneg (wn x hx)]
  have nl := nonlin_bound X0 hcut hWP hk hu hS.m hZ.km hS.rm p3
  have eW : wl2 (fun x => wA r x * z x ^ 2) 0 X (u 0) = N := by
    rw [hNd]; unfold wl2; congr 1
    exact intervalIntegral.integral_congr fun x _ => by simp only [hvd, zjet]; ring
  rw [eW] at nl
  set U1 := wl2 (wA r) 0 X (u 1) with hU1
  have U10 : 0 ≤ U1 := wl2_nonneg _ _ _ _
  have cn0 := hC.cn
  have n1 : (C.km * C.m + C.m ^ 2 / 3) * U1 * (C.q * N + U1) + C.rm * (N * U1) + C.f * N ≤
      C.F1 * (3 * N1 ^ 2 + 2 * C.H1 * Λ ^ 2) + (C.cn * C.q / 2 + C.rm / 2) * N ^ 2 + C.f * N := by
    have y : N * U1 ≤ N ^ 2 / 2 + U1 ^ 2 / 2 := by nlinarith [sq_nonneg (N - U1)]
    have h3 := mul_le_mul_of_nonneg_left y (mul_nonneg cn0 hC.q)
    have h4 := mul_le_mul_of_nonneg_left y hC.rm
    have h6 := mul_le_mul_of_nonneg_left f1 hC.F1
    have e3 : C.F1 * U1 ^ 2 = C.cn * U1 ^ 2 + C.cn * C.q * (U1 ^ 2 / 2) + C.rm * (U1 ^ 2 / 2) := by unfold C0.F1; ring
    have e4 : C.km * C.m + C.m ^ 2 / 3 = C.cn := rfl
    rw [e4]
    linarith
  exact (le_abs_self _).trans (nl.trans n1)

/-- **The closed level-0 inequality** at one time. -/
theorem level0_closed {C : C0} (hC : C.Pos) {a β Φ y0 y1 q1 : ℝ} (hA : Arith0 C a β Φ y0 y1 q1) {X x1 l l' c Λ : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ}
    {k u hh : ℕ → ℝ → ℝ} {th : ℝ → ℝ} {M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {ρ uτ : ℝ → ℝ} (hz : Cut X x1 l (wA r) z z1 z2)
    (hw : LogWgt X r ph ph1) (hk : Jet 3 X k) (hu : Jet 4 X u) (h0 : u 0 0 = 0) (h2 : u 2 0 = 0)
    (hD : ∀ x ∈ Icc 0 X, z x * z1 x ≠ 0 → Qf k x + x * (l' - c * l + Qf k l) / l ≤ x * Qf k l / l)
    (hR : RicCert X r ph ph1 k c C.r0 C.K th M dM) (hth : ∀ x ∈ Icc 0 X, C.th0 ≤ th x) (hρ : ContinuousOn ρ (Icc 0 X))
    (hr1 : wl2 (wA r) 0 X (fun x => ∫ y in (0 : ℝ)..x, ρ y) ≤ C.s1)
    (hr2 : wl2 (wA r) 0 X (fun x => ph x * ∫ y in (0 : ℝ)..x, ρ y) ≤ C.s2)
    (hE : ∀ x ∈ Icc 0 X, uτ x = Lop k u c x - C.K' * gf (fun x => wA r x * z x ^ 2) k u X * x * (k 0 x + u 1 x) + Nop k u x - ρ x)
    (hZ : Zone0 C X x1 l r ph ph1 z z1 z2 k hh) (hS : Small0 C X r z z1 z2 k u) (Λ0 : 0 ≤ Λ)
    (hp : ∀ m ≤ 2, ∀ x ∈ Icc x1 X, |u m x| ≤ |u m (2 * l - x)| + hh m x * Λ)
    (hΛ : Λ ^ 2 ≤ C.L0 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + C.L1 * wl2 (wA r) 0 X (zjet z z1 z2 u 1) ^ 2 + C.δ) :
    (∫ x in (0 : ℝ)..X, wA r x * z x ^ 2 * u 0 x * uτ x)
        + 1 / 2 * (∫ x in (0 : ℝ)..X, wA r x * (-(2 * z x * z1 x) * (x * l' / l)) * u 0 x ^ 2) ≤
      -(a / 2) * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 - β / 2 * wl2 (wA r) 0 X (zjet z z1 z2 u 2) ^ 2 + Φ := by
  have X0 := hz.X0
  have wn := hz.w0
  have wc := hz.wc
  have zc := hz.zc
  have z1c := hz.z1c
  have rc := hw.rc
  have pc := hw.cont
  have hu2 : Jet 2 X u := hu.two (by norm_num)
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) (by norm_num)
  have k0 := hk.cont (j := 0) (by norm_num)
  have hv := zjet_jet hz.dz hz.dz1 hz.cz2 hu2
  have v0 := hv.cont (j := 0) (by norm_num)
  have v1 := hv.cont (j := 1) (by norm_num)
  have v2 := hv.cont (j := 2) le_rfl
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc X0
  have base := level0_ineq X0 hw hk hu h0 h2 hz.dz hz.dz1 hz.cz2 hz.zX hz.z1X hz.neg hz.l0 hD hR hC.hK hρ hE
  have hcom := com_bound hz hw hk hu2 (s := C.s) (s5 := C.s5) hC.s hC.s5 hZ.com hZ.kz hZ.K3 hZ.K3z
  set v := zjet z z1 z2 u with hvd
  set N := wl2 (wA r) 0 X (v 0) with hNd
  set N1 := wl2 (wA r) 0 X (v 1) with hN1d
  set B := wl2 (wA r) 0 X (v 2) with hBd
  have N0 : 0 ≤ N := wl2_nonneg _ _ _ _
  have N10 : 0 ≤ N1 := wl2_nonneg _ _ _ _
  have B0 : 0 ≤ B := wl2_nonneg _ _ _ _
  have e0 : ∀ x ∈ Icc 0 x1, v 0 x = u 0 x := fun x hx => by simp [hvd, zjet, hz.one x hx]
  have e1 : ∀ x ∈ Icc 0 x1, v 1 x = u 1 x := fun x hx => by simp [hvd, zjet, hz.one x hx, hz.one1 x hx]
  have e2 : ∀ x ∈ Icc 0 x1, v 2 x = u 2 x := fun x hx => by simp [hvd, zjet, hz.one x hx, hz.one1 x hx, hz.one2 x hx]
  have wz := wc.mono hz.sub2
  have ih : ∀ m ≤ 2, IntervalIntegrable (fun x => wA r x * hh m x ^ 2) volume x1 X := fun m hm => by
    have := hZ.hc m hm
    exact ContinuousOn.intervalIntegrable_of_Icc hz.xX (by fun_prop)
  have g0 := zone_norm hz u0 v0 e0 (hp 0 (by norm_num)) (ih 0 (by norm_num)) hZ.H0
  have g1 := zone_norm hz u1 v1 e1 (hp 1 (by norm_num)) (ih 1 (by norm_num)) hZ.H1
  have g2 := zone_norm hz u2 v2 e2 (hp 2 le_rfl) (ih 2 le_rfl) hZ.H2
  have f0 := full_norm hz u0 v0 e0 g0
  have f1 := full_norm hz u1 v1 e1 g1
  rw [← hNd] at g0 f0
  rw [← hN1d] at g1 f1
  rw [← hBd] at g2
  set Z0 := ∫ x in x1..X, wA r x * u 0 x ^ 2
  set Z1 := ∫ x in x1..X, wA r x * u 1 x ^ 2
  set Z2 := ∫ x in x1..X, wA r x * u 2 x ^ 2
  -- certificate terms
  have c1 : C.th0 * B ^ 2 ≤ ∫ x in (0 : ℝ)..X, th x * (wA r x * v 2 x ^ 2) := by
    rw [hBd, wl2_sq X0 wn, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on X0 (ii (by fun_prop)) (ii_of X0 (hR.th_int.mul_continuousOn (by fun_prop) isCompact_Icc)) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (hth x hx) (mul_nonneg (wn x hx) (sq_nonneg _))
  have c2 : (∫ x in (0 : ℝ)..X, wA r x * v 0 x ^ 2) = N ^ 2 := (wl2_sq X0 wn _).symm
  -- feedback defect
  have hzone : ContinuousOn (fun x => |wA r x * z x * (1 - z x) * (x * k 0 x)| * hh 0 x) (Icc x1 X) := by
    have := hZ.hc 0 (by norm_num); have := zc.mono hz.sub2; have := k0.mono hz.sub2; fun_prop
  have d := defect_zone hz (v := v 0) k0 u0 v0 e0 Λ0 hC.e1 (hp 0 (by norm_num)) hZ.e1 (hzone.intervalIntegrable_of_Icc hz.xX) hZ.e2
  rw [← hNd] at d
  have d2 : (gf (wA r) k v X - gf (fun x => wA r x * z x ^ 2) k u X) ^ 2 ≤ 2 * C.e1 ^ 2 * N ^ 2 + 2 * C.e2 ^ 2 * Λ ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) d 2).trans ?_
    nlinarith [sq_nonneg (C.e1 * N - C.e2 * Λ)]
  have d3 := mul_le_mul_of_nonneg_left d2 hC.KK
  have g5 := fb_term hC hz hw hk hu2 hZ hS f0
  have nl' := nl_term hC hz hw hk hu2 hZ hS f1
  -- the residual
  have hSc := prim_cont X0 hρ
  have rs := (le_abs_self _).trans (residual_bound (z2 := z2) X0 rc pc zc z1c ⟨fun j hj => hu.der j (by omega), u1⟩ hSc hr1 hr2
    (fun x hx => by rw [abs_of_nonneg (hz.z0 x hx)]; exact hz.zle x hx) hZ.d1)
  rw [← hvd, ← hNd, ← hN1d] at rs
  -- interpolation and arithmetic
  have i1 := interp1 X0 hw hv (by simp [hvd, zjet, h0]) (by simp [hvd, zjet, hz.zX]) hZ.κ
  refine arith0 hC hA N0 B0 i1 hΛ (base.trans ?_)
  have sp := hC.s
  have s5p := hC.s5
  have hc0 := mul_le_mul_of_nonneg_left g0 hC.G0
  have hc1 := mul_le_mul_of_nonneg_left g1 hC.G1
  have hc2 := mul_le_mul_of_nonneg_left g2 hC.G2
  have ecom : C.A1 * Z1 + C.A1 / 4 * (C.s * Z0 + Z2 / C.s) + C.A3 / 2 * (Z0 + Z1) + C.A4 * Z0
      + C.kz * (2 * C.K3 * N ^ 2 + C.K3z * (C.s5 * N ^ 2 + Z0 / C.s5)) =
      C.G0 * Z0 + C.G1 * Z1 + C.G2 * Z2 + C.kz * (2 * C.K3 + C.K3z * C.s5) * N ^ 2 := by
    unfold C0.G0 C0.G1 C0.G2; field_simp; ring
  rw [ecom] at hcom
  rw [c2]
  have eP : C.P * N ^ 2 + C.R * N1 ^ 2 + C.Q * B ^ 2 + C.L * Λ ^ 2 =
      C.KK * (2 * C.e1 ^ 2 * N ^ 2 + 2 * C.e2 ^ 2 * Λ ^ 2) + C.G0 * (2 * N ^ 2 + 2 * C.H0 * Λ ^ 2) + C.G1 * (2 * N1 ^ 2 + 2 * C.H1 * Λ ^ 2)
        + C.G2 * (2 * B ^ 2 + 2 * C.H2 * Λ ^ 2) + C.kz * (2 * C.K3 + C.K3z * C.s5) * N ^ 2 + C.F0 * (3 * N ^ 2 + 2 * C.H0 * Λ ^ 2)
        + C.F1 * (3 * N1 ^ 2 + 2 * C.H1 * Λ ^ 2) + (C.cn * C.q / 2 + C.rm / 2) * N ^ 2 := by
    unfold C0.P C0.R C0.Q C0.L; ring
  have et : C.t2 * N = (C.s2 + C.d1 * C.s1) * N + C.f * N := by unfold C0.t2; ring
  have eKK : C.K * C.K' / (C.K' - C.K) = C.KK := rfl
  rw [eKK] at *
  linarith

/-- info: 'CWFlow.Hairclip.P2.level0_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level0_closed

end CWFlow.Hairclip.P2
