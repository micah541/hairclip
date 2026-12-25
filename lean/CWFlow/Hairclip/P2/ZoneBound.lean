import CWFlow.Hairclip.P2.Zone

/-!
# P2: the cost of the cut-off zone at level 0 (unit P2L1, KC9)

`Cut`: the cut-off `z` (`= 1` on `[0, x₁]`, `z = z′ = 0` at `X`) and the reflection point `l`, `[x₁, X] ↦ [2l - X, 2l - x₁] ⊆ [0, x₁]`.  All norms
in the zone are bounded by norms of `z u` over `[0, x₁]` and a defect `h(x) Λ`; `Λ` will be a multiple of `|ℓ - ℓ̃| + |E - Ẽ|`.
No integration by parts is used beyond `form_cut_point`; the coefficients of the commutator are certificate fields.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- The cut-off with its first two derivatives. -/
structure Cut (X x1 l : ℝ) (w z z1 z2 : ℝ → ℝ) : Prop where
  l0 : 0 < l
  lx : l ≤ x1
  xX : x1 ≤ X
  Xl : X ≤ 2 * l
  dz : ∀ x ∈ Icc 0 X, HasDerivAt z (z1 x) x
  dz1 : ∀ x ∈ Icc 0 X, HasDerivAt z1 (z2 x) x
  cz2 : ContinuousOn z2 (Icc 0 X)
  zX : z X = 0
  z1X : z1 X = 0
  neg : ∀ x ∈ Icc 0 X, z x * z1 x ≤ 0
  one : ∀ x ∈ Icc 0 x1, z x = 1
  one1 : ∀ x ∈ Icc 0 x1, z1 x = 0
  one2 : ∀ x ∈ Icc 0 x1, z2 x = 0
  z0 : ∀ x ∈ Icc 0 X, 0 ≤ z x
  zle : ∀ x ∈ Icc 0 X, z x ≤ 1
  wc : ContinuousOn w (Icc 0 X)
  wpos : ∀ x ∈ Icc 0 X, 0 < w x
  wr : ∀ x ∈ Icc x1 X, w x ≤ w (2 * l - x)

section

variable {X x1 l Λ : ℝ} {w z z1 z2 : ℝ → ℝ}

theorem Cut.x10 (h : Cut X x1 l w z z1 z2) : 0 ≤ x1 := h.l0.le.trans h.lx
theorem Cut.X0 (h : Cut X x1 l w z z1 z2) : 0 ≤ X := h.x10.trans h.xX
theorem Cut.zc (h : Cut X x1 l w z z1 z2) : ContinuousOn z (Icc 0 X) := fun x hx => (h.dz x hx).continuousAt.continuousWithinAt
theorem Cut.z1c (h : Cut X x1 l w z z1 z2) : ContinuousOn z1 (Icc 0 X) := fun x hx => (h.dz1 x hx).continuousAt.continuousWithinAt
theorem Cut.w0 (h : Cut X x1 l w z z1 z2) : ∀ x ∈ Icc 0 X, 0 ≤ w x := fun x hx => (h.wpos x hx).le

theorem Cut.sub1 (h : Cut X x1 l w z z1 z2) : Icc 0 x1 ⊆ Icc 0 X := Icc_subset_Icc_right h.xX
theorem Cut.sub2 (h : Cut X x1 l w z z1 z2) : Icc x1 X ⊆ Icc 0 X := Icc_subset_Icc_left h.x10
theorem Cut.refl_mem (h : Cut X x1 l w z z1 z2) {x : ℝ} (hx : x ∈ Icc x1 X) : 2 * l - x ∈ Icc 0 x1 :=
  ⟨by linarith [hx.2, h.Xl], by linarith [hx.1, h.lx]⟩

/-- The zone in reflected coordinates. -/
theorem refl_int (h : Cut X x1 l w z z1 z2) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 X)) (F0 : ∀ x ∈ Icc 0 X, 0 ≤ F x) :
    ∫ x in x1..X, F (2 * l - x) ≤ ∫ x in (0 : ℝ)..x1, F x := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => F x) (2 * l)]
  refine intervalIntegral.integral_mono_interval (by linarith [h.Xl]) (by linarith [h.xX]) (by linarith [h.lx]) ?_
    ((hF.mono h.sub1).intervalIntegrable_of_Icc h.x10)
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => F0 x (h.sub1 (Ioc_subset_Icc_self hx)))

theorem refl_cont (h : Cut X x1 l w z z1 z2) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 X)) :
    ContinuousOn (fun x => F (2 * l - x)) (Icc x1 X) :=
  hF.comp (by fun_prop) fun _ hx => h.sub1 (h.refl_mem hx)

/-- Restriction of the norm of `v` to `[0, x₁]`. -/
theorem in_le (h : Cut X x1 l w z z1 z2) {u v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 X)) (e : ∀ x ∈ Icc 0 x1, v x = u x) :
    ∫ x in (0 : ℝ)..x1, w x * u x ^ 2 ≤ wl2 w 0 X v ^ 2 := by
  have wc := h.wc
  have e1 : ∫ x in (0 : ℝ)..x1, w x * u x ^ 2 = ∫ x in (0 : ℝ)..x1, w x * v x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le h.x10] at hx; simp only [e x hx]
  rw [wl2_sq h.X0 h.w0, e1]
  refine intervalIntegral.integral_mono_interval le_rfl h.x10 h.xX ?_ (ContinuousOn.intervalIntegrable_of_Icc h.X0 (by fun_prop))
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => mul_nonneg (h.w0 x (Ioc_subset_Icc_self hx)) (sq_nonneg _))

/-- `‖u(2l - ·)‖` over the zone, weight at the reflected point. -/
theorem refl_le (h : Cut X x1 l w z z1 z2) {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 X)) (hv : ContinuousOn v (Icc 0 X))
    (e : ∀ x ∈ Icc 0 x1, v x = u x) : ∫ x in x1..X, w (2 * l - x) * u (2 * l - x) ^ 2 ≤ wl2 w 0 X v ^ 2 :=
  (refl_int h (F := fun x => w x * u x ^ 2) (h.wc.mul (hu.pow 2)) fun x hx => mul_nonneg (h.w0 x hx) (sq_nonneg _)).trans (in_le h hv e)

/-- **Zone norm.** -/
theorem zone_norm (h : Cut X x1 l w z z1 z2) {u v hh : ℝ → ℝ} {H : ℝ} (hu : ContinuousOn u (Icc 0 X)) (hv : ContinuousOn v (Icc 0 X))
    (e : ∀ x ∈ Icc 0 x1, v x = u x) (hp : ∀ x ∈ Icc x1 X, |u x| ≤ |u (2 * l - x)| + hh x * Λ)
    (hi : IntervalIntegrable (fun x => w x * hh x ^ 2) volume x1 X) (hH : ∫ x in x1..X, w x * hh x ^ 2 ≤ H) :
    ∫ x in x1..X, w x * u x ^ 2 ≤ 2 * wl2 w 0 X v ^ 2 + 2 * H * Λ ^ 2 := by
  have wc := h.wc
  have c1 : ContinuousOn (fun x => w (2 * l - x) * u (2 * l - x) ^ 2) (Icc x1 X) := refl_cont h (F := fun x => w x * u x ^ 2) (by fun_prop)
  have i1 := c1.intervalIntegrable_of_Icc (μ := volume) h.xX
  have i0 : IntervalIntegrable (fun x => w x * u x ^ 2) volume x1 X :=
    ((by fun_prop : ContinuousOn (fun x => w x * u x ^ 2) (Icc 0 X)).mono h.sub2).intervalIntegrable_of_Icc h.xX
  have m := intervalIntegral.integral_mono_on h.xX i0 ((i1.const_mul 2).add (hi.const_mul (2 * Λ ^ 2))) fun x hx => by
    have w0 := h.w0 x (h.sub2 hx)
    have a1 : u x ^ 2 ≤ (|u (2 * l - x)| + hh x * Λ) ^ 2 := by
      rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2
    have a2 : (|u (2 * l - x)| + hh x * Λ) ^ 2 ≤ 2 * u (2 * l - x) ^ 2 + 2 * (hh x ^ 2 * Λ ^ 2) := by
      nlinarith [sq_nonneg (|u (2 * l - x)| - hh x * Λ), sq_abs (u (2 * l - x))]
    have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) w0
    have a4 := mul_le_mul_of_nonneg_right (h.wr x hx) (sq_nonneg (u (2 * l - x)))
    show w x * u x ^ 2 ≤ 2 * (w (2 * l - x) * u (2 * l - x) ^ 2) + 2 * Λ ^ 2 * (w x * hh x ^ 2)
    linarith
  rw [intervalIntegral.integral_add (i1.const_mul 2) (hi.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at m
  have := refl_le h hu hv e
  have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 2 * Λ ^ 2)
  linarith

/-- Norm over all of `[0, X]`. -/
theorem full_norm (h : Cut X x1 l w z z1 z2) {u v : ℝ → ℝ} {G : ℝ} (hu : ContinuousOn u (Icc 0 X)) (hv : ContinuousOn v (Icc 0 X))
    (e : ∀ x ∈ Icc 0 x1, v x = u x) (hG : ∫ x in x1..X, w x * u x ^ 2 ≤ 2 * wl2 w 0 X v ^ 2 + G) :
    wl2 w 0 X u ^ 2 ≤ 3 * wl2 w 0 X v ^ 2 + G := by
  have wc := h.wc
  have c : ContinuousOn (fun x => w x * u x ^ 2) (Icc 0 X) := by fun_prop
  rw [wl2_sq h.X0 h.w0 u, ← intervalIntegral.integral_add_adjacent_intervals ((c.mono h.sub1).intervalIntegrable_of_Icc h.x10)
    ((c.mono h.sub2).intervalIntegrable_of_Icc h.xX)]
  have := in_le h hv e
  linarith

/-- **The feedback defect** `e = g_w(z u) - g_{w z²}(u)`, with the weight at the reflected point: `|e| ≤ e₁ ‖z u‖_w + e₂ Λ`. -/
theorem defect_zone (h : Cut X x1 l w z z1 z2) {k u : ℕ → ℝ → ℝ} {v hh : ℝ → ℝ} {e1 e2 : ℝ} (hk : ContinuousOn (k 0) (Icc 0 X))
    (hu : ContinuousOn (u 0) (Icc 0 X)) (hv : ContinuousOn v (Icc 0 X)) (e : ∀ x ∈ Icc 0 x1, v x = u 0 x) (hΛ : 0 ≤ Λ) (he1 : 0 ≤ e1)
    (hp : ∀ x ∈ Icc x1 X, |u 0 x| ≤ |u 0 (2 * l - x)| + hh x * Λ)
    (E1 : ∫ x in x1..X, (w x * z x * (1 - z x) * (x * k 0 x)) ^ 2 / w (2 * l - x) ≤ e1 ^ 2)
    (hi : IntervalIntegrable (fun x => |w x * z x * (1 - z x) * (x * k 0 x)| * hh x) volume x1 X)
    (E2 : ∫ x in x1..X, |w x * z x * (1 - z x) * (x * k 0 x)| * hh x ≤ e2) :
    |gf w k (zjet z z1 z2 u) X - gf (fun x => w x * z x ^ 2) k u X| ≤ e1 * wl2 w 0 X v + e2 * Λ := by
  have wc := h.wc
  have zc := h.zc
  set f : ℝ → ℝ := fun x => w x * z x * (1 - z x) * (x * k 0 x) with hf
  have fc : ContinuousOn f (Icc 0 X) := by fun_prop
  have fz := fc.mono h.sub2
  have wy : ContinuousOn (fun x => w (2 * l - x)) (Icc x1 X) := refl_cont h wc
  have uy : ContinuousOn (fun x => u 0 (2 * l - x)) (Icc x1 X) := refl_cont h hu
  have wyp : ∀ x ∈ Icc x1 X, 0 < w (2 * l - x) := fun x hx => h.wpos _ (h.sub1 (h.refl_mem hx))
  have sy : ContinuousOn (fun x => √(w (2 * l - x))) (Icc x1 X) := wy.sqrt
  have syp : ∀ x ∈ Icc x1 X, √(w (2 * l - x)) ≠ 0 := fun x hx => (Real.sqrt_pos.2 (wyp x hx)).ne'
  have q : ContinuousOn (fun x => |f x| / √(w (2 * l - x))) (Icc x1 X) := fz.abs.div sy syp
  have e0 : gf w k (zjet z z1 z2 u) X - gf (fun x => w x * z x ^ 2) k u X = ∫ x in x1..X, f x * u 0 x := by
    unfold gf zjet
    rw [← intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc h.X0 (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc h.X0 (by fun_prop))]
    have c : ContinuousOn (fun x => f x * u 0 x) (Icc 0 X) := by fun_prop
    have s := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((c.mono h.sub1).intervalIntegrable_of_Icc h.x10)
      ((c.mono h.sub2).intervalIntegrable_of_Icc h.xX)
    have s0 : ∫ x in (0 : ℝ)..x1, f x * u 0 x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
        rw [uIcc_of_le h.x10] at hx; simp [hf, h.one x hx])]
      simp
    rw [s0, zero_add] at s
    rw [s]
    exact intervalIntegral.integral_congr fun x _ => by simp only [hf]; ring
  rw [e0]
  have cB : ContinuousOn (fun x => √(w (2 * l - x)) * u 0 (2 * l - x)) (Icc x1 X) := sy.mul uy
  have E2' : ∫ x in x1..X, |f x| * hh x ≤ e2 := E2
  have hi' : IntervalIntegrable (fun x => |f x| * hh x) volume x1 X := hi
  have cs := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => |f x| / √(w (2 * l - x)))
    (g := fun x => √(w (2 * l - x)) * u 0 (2 * l - x)) h.xX (fun _ _ => zero_le_one) (ContinuousOn.intervalIntegrable_of_Icc h.xX (continuousOn_const.mul (q.pow 2)))
    (ContinuousOn.intervalIntegrable_of_Icc h.xX (continuousOn_const.mul (cB.pow 2)))
    (ContinuousOn.intervalIntegrable_of_Icc h.xX (continuousOn_const.mul (q.mul cB).abs))
  have n1 : wl2 (fun _ => (1 : ℝ)) x1 X (fun x => |f x| / √(w (2 * l - x))) ≤ e1 := by
    refine wl2_le_of_sq_le he1 (le_trans (le_of_eq ?_) E1)
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.xX] at hx
    simp only [one_mul, div_pow, sq_abs, Real.sq_sqrt (wyp x hx).le, hf]
  have n2 : wl2 (fun _ => (1 : ℝ)) x1 X (fun x => √(w (2 * l - x)) * u 0 (2 * l - x)) ≤ wl2 w 0 X v := by
    refine wl2_le_of_sq_le (wl2_nonneg _ _ _ _) (le_trans (le_of_eq ?_) (refl_le h hu hv e))
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.xX] at hx
    simp only [one_mul, mul_pow, Real.sq_sqrt (wyp x hx).le]
  have i1 : IntervalIntegrable (fun x => 1 * |(|f x| / √(w (2 * l - x))) * (√(w (2 * l - x)) * u 0 (2 * l - x))|) volume x1 X :=
    ContinuousOn.intervalIntegrable_of_Icc h.xX (continuousOn_const.mul (q.mul cB).abs)
  have uz := hu.mono h.sub2
  have m := intervalIntegral.integral_mono_on h.xX (f := fun x => |f x * u 0 x|) (ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop))
    (i1.add (hi'.const_mul Λ)) fun x hx => by
      have a := mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg (f x))
      have b : |(|f x| / √(w (2 * l - x))) * (√(w (2 * l - x)) * u 0 (2 * l - x))| = |f x| * |u 0 (2 * l - x)| := by
        rw [← mul_assoc, div_mul_cancel₀ _ (syp x hx), abs_mul, abs_abs]
      show |f x * u 0 x| ≤ 1 * |(|f x| / √(w (2 * l - x))) * (√(w (2 * l - x)) * u 0 (2 * l - x))| + Λ * (|f x| * hh x)
      rw [b, abs_mul]
      linarith
  rw [intervalIntegral.integral_add i1 (hi'.const_mul Λ), intervalIntegral.integral_const_mul Λ] at m
  have p1 := mul_le_mul n1 n2 (wl2_nonneg _ _ _ _) he1
  have p2 := mul_le_mul_of_nonneg_left E2' hΛ
  refine (abs_integral_le_integral_abs h.xX).trans (m.trans ?_)
  have p3 := cs.trans p1
  linarith

/-- The coefficients of the commutator in the zone, as multiples of `w` (`w′ = φ w`, `w″ = (φ₁ + φ²) w`): certificate fields. -/
structure ComCoef (X x1 : ℝ) (ph ph1 z z1 z2 : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (A1 A3 A4 : ℝ) : Prop where
  a1 : ∀ x ∈ Icc x1 X, |4 * z1 x * (z1 x + ph x * z x)| ≤ A1
  a3 : ∀ x ∈ Icc x1 X, |4 * z1 x * z2 x + 2 * ph x * (z x * z2 x + 2 * z1 x ^ 2) + 2 * ((ph1 x + ph x ^ 2) * (z x * z1 x))| ≤ A3
  a4 : ∀ x ∈ Icc x1 X, |z2 x ^ 2 + (ph1 x + ph x ^ 2) * (z x * z2 x) + 2 * ph x * z1 x * z2 x - k 0 x ^ 2 * z1 x ^ 2
      - z x * z1 x * (ph x * k 0 x ^ 2 + 2 * k 0 x * k 1 x)| ≤ A4

/-- **The commutator integral.** `G m = ∫_zone w (u^{(m)})²`; `s, s₅ > 0` are free Young parameters. -/
theorem com_bound {r ph ph1 : ℝ → ℝ} (h : Cut X x1 l (wA r) z z1 z2) (hw : LogWgt X r ph ph1) {k u : ℕ → ℝ → ℝ} (hk : Jet 3 X k)
    (hu : Jet 2 X u) {A1 A3 A4 kz K3 K3z s s5 : ℝ} (hs : 0 < s) (hs5 : 0 < s5) (hA : ComCoef X x1 ph ph1 z z1 z2 k A1 A3 A4)
    (hkz : wl2 (wA r) x1 X (k 0) ≤ kz) (hK3 : wl2 (fun x => (wA r x)⁻¹) 0 x1 (k 3) ≤ K3)
    (hK3z : wl2 (fun x => (wA r x)⁻¹) x1 X (k 3) ≤ K3z) :
    (∫ x in (0 : ℝ)..X, Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k (zjet z z1 z2 u)) x) ≤
      A1 * (∫ x in x1..X, wA r x * u 1 x ^ 2)
        + A1 / 4 * (s * (∫ x in x1..X, wA r x * u 0 x ^ 2) + (∫ x in x1..X, wA r x * u 2 x ^ 2) / s)
        + A3 / 2 * ((∫ x in x1..X, wA r x * u 0 x ^ 2) + ∫ x in x1..X, wA r x * u 1 x ^ 2)
        + A4 * (∫ x in x1..X, wA r x * u 0 x ^ 2)
        + kz * (2 * K3 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2
          + K3z * (s5 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + (∫ x in x1..X, wA r x * u 0 x ^ 2) / s5)) := by
  have X0 := h.X0
  have wc := h.wc
  have zc := h.zc
  have z1c := h.z1c
  have z2c := h.cz2
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  have k0 := hk.cont (j := 0) (by norm_num)
  have k1 := hk.cont (j := 1) (by norm_num)
  have k3 := hk.cont (j := 3) le_rfl
  have hv := zjet_jet h.dz h.dz1 h.cz2 hu
  have v0 := hv.cont (j := 0) (by norm_num)
  have Vu := Vf_cont X0 hk u0
  have Vv := Vf_cont X0 hk v0
  have rc := hw.rc
  have pc := hw.cont
  have wic : ContinuousOn (fun x => (wA r x)⁻¹) (Icc 0 X) := wc.inv₀ fun x hx => (h.wpos x hx).ne'
  set v := zjet z z1 z2 u with hvd
  set N0 := wl2 (wA r) 0 X (v 0) with hN0
  have N0p : 0 ≤ N0 := wl2_nonneg _ _ _ _
  have wz := wc.mono h.sub2
  have u0z := u0.mono h.sub2
  have u1z := u1.mono h.sub2
  have u2z := u2.mono h.sub2
  have k0z := k0.mono h.sub2
  have v0z := v0.mono h.sub2
  have j0 : IntervalIntegrable (fun x => wA r x * u 0 x ^ 2) volume x1 X := ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop)
  have j1 : IntervalIntegrable (fun x => wA r x * u 1 x ^ 2) volume x1 X := ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop)
  have j2 : IntervalIntegrable (fun x => wA r x * u 2 x ^ 2) volume x1 X := ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop)
  set G0 := ∫ x in x1..X, wA r x * u 0 x ^ 2 with hG0
  set G1 := ∫ x in x1..X, wA r x * u 1 x ^ 2
  set G2 := ∫ x in x1..X, wA r x * u 2 x ^ 2
  have wzp : ∀ x ∈ Icc x1 X, 0 ≤ wA r x := fun x hx => h.w0 x (h.sub2 hx)
  have G0e : wl2 (wA r) x1 X (u 0) ^ 2 = G0 := wl2_sq h.xX wzp _
  have G0p : 0 ≤ wl2 (wA r) x1 X (u 0) := wl2_nonneg _ _ _ _
  have kzp : 0 ≤ kz := (wl2_nonneg _ _ _ _).trans hkz
  have K3p : 0 ≤ K3 := (wl2_nonneg _ _ _ _).trans hK3
  have K3zp : 0 ≤ K3z := (wl2_nonneg _ _ _ _).trans hK3z
  -- the nonlocal difference
  set Mb := K3 * N0 + K3z * wl2 (wA r) x1 X (u 0) with hMb
  have Mp : 0 ≤ Mb := by positivity
  have csq : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a ≤ b → Icc a b ⊆ Icc 0 X → ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
      ∫ x in a..b, |f x * g x| ≤ wl2 (fun x => (wA r x)⁻¹) a b f * wl2 (wA r) a b g := by
    intro a b f g hab hsub hf hg
    have s1 : ContinuousOn (fun x => √(wA r x)) (Icc a b) := (wc.mono hsub).sqrt
    have s0 : ∀ x ∈ Icc a b, √(wA r x) ≠ 0 := fun x hx => (Real.sqrt_pos.2 (h.wpos x (hsub hx))).ne'
    have q1 : ContinuousOn (fun x => f x / √(wA r x)) (Icc a b) := hf.div s1 s0
    have cs := integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) (f := fun x => f x / √(wA r x)) (g := fun x => √(wA r x) * g x) hab
      (fun _ _ => zero_le_one) (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
    have e1 : wl2 (fun _ => (1 : ℝ)) a b (fun x => f x / √(wA r x)) = wl2 (fun x => (wA r x)⁻¹) a b f := by
      unfold wl2; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      simp only [one_mul, div_pow, Real.sq_sqrt (h.w0 x (hsub hx))]; ring
    have e2 : wl2 (fun _ => (1 : ℝ)) a b (fun x => √(wA r x) * g x) = wl2 (wA r) a b g := by
      unfold wl2; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      simp only [one_mul, mul_pow, Real.sq_sqrt (h.w0 x (hsub hx))]
    rw [e1, e2] at cs
    refine le_trans (le_of_eq ?_) cs
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    show |f x * g x| = 1 * |f x / √(wA r x) * (√(wA r x) * g x)|
    rw [← mul_assoc, div_mul_cancel₀ _ (s0 x hx), one_mul]
  have hD : ∀ x ∈ Icc x1 X, |z x * Vf k u x - Vf k v x| ≤ Mb := by
    intro x hx
    have x0 : 0 ≤ x := h.x10.trans hx.1
    have xX := (h.sub2 hx).2
    have hsx : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right xX
    have c1 : ContinuousOn (fun y => k 3 y * u 0 y) (Icc 0 x) := (k3.mul u0).mono hsx
    have c2 : ContinuousOn (fun y => k 3 y * v 0 y) (Icc 0 x) := (k3.mul v0).mono hsx
    have e1 : z x * Vf k u x - Vf k v x = ∫ y in (0 : ℝ)..x, k 3 y * ((z x - z y) * u 0 y) := by
      unfold Vf
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((c1.intervalIntegrable_of_Icc x0).const_mul _)
        (c2.intervalIntegrable_of_Icc x0)]
      exact intervalIntegral.integral_congr fun y _ => by simp only [hvd, zjet]; ring
    have c3 : ContinuousOn (fun y => |k 3 y * u 0 y|) (Icc 0 X) := (k3.mul u0).abs
    rw [e1]
    have b1 : |∫ y in (0 : ℝ)..x, k 3 y * ((z x - z y) * u 0 y)| ≤ ∫ y in (0 : ℝ)..X, |k 3 y * u 0 y| := by
      refine (abs_integral_le_integral_abs x0).trans ?_
      have c4 : ContinuousOn (fun y => |k 3 y * ((z x - z y) * u 0 y)|) (Icc 0 x) :=
        ((k3.mul ((continuousOn_const.sub zc).mul u0)).abs).mono hsx
      refine (intervalIntegral.integral_mono_on x0 (c4.intervalIntegrable_of_Icc x0) ((c3.mono hsx).intervalIntegrable_of_Icc x0)
        fun y hy => ?_).trans (intervalIntegral.integral_mono_interval le_rfl x0 xX
          (Eventually.of_forall fun y => abs_nonneg _) (c3.intervalIntegrable_of_Icc X0))
      have p : |z x - z y| ≤ 1 := by
        have a := h.z0 x (h.sub2 hx); have b := h.zle x (h.sub2 hx); have c := h.z0 y (hsx hy); have d := h.zle y (hsx hy)
        rw [abs_le]; constructor <;> linarith
      rw [show k 3 y * ((z x - z y) * u 0 y) = (z x - z y) * (k 3 y * u 0 y) by ring, abs_mul (z x - z y)]
      exact mul_le_of_le_one_left (abs_nonneg _) p
    refine b1.trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals ((c3.mono h.sub1).intervalIntegrable_of_Icc h.x10)
      ((c3.mono h.sub2).intervalIntegrable_of_Icc h.xX)]
    refine add_le_add ((csq h.x10 h.sub1 (k3.mono h.sub1) (u0.mono h.sub1)).trans ?_)
      ((csq h.xX h.sub2 (k3.mono h.sub2) u0z).trans (mul_le_mul_of_nonneg_right hK3z G0p))
    refine mul_le_mul hK3 (wl2_le_of_sq_le N0p (in_le h v0 fun x hx => ?_)) (wl2_nonneg _ _ _ _) K3p
    simp [hvd, zjet, h.one x hx]
  -- `Com` vanishes on `[0, x₁]`
  have hzero : ∀ x ∈ Icc 0 x1, Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v) x = 0 := by
    intro x hx
    have e : Vf k v x = Vf k u x := by
      unfold Vf
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.1] at hy
      simp [hvd, zjet, h.one y ⟨hy.1, hy.2.trans hx.2⟩]
    simp only [Com, e, h.one x hx, h.one1 x hx, h.one2 x hx]
    ring
  set C := Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v) with hC
  -- pointwise bound in the zone
  set B : ℝ → ℝ := fun x => A1 * (wA r x * u 1 x ^ 2) + A1 / 4 * (s * (wA r x * u 0 x ^ 2) + wA r x * u 2 x ^ 2 / s)
    + A3 / 2 * (wA r x * u 0 x ^ 2 + wA r x * u 1 x ^ 2) + A4 * (wA r x * u 0 x ^ 2) + 2 * Mb * (wA r x * |k 0 x * v 0 x|) with hB
  have hpt : ∀ x ∈ Icc x1 X, C x ≤ B x := by
    intro x hx
    have w0 := wzp x hx
    have hz0 := h.z0 x (h.sub2 hx)
    have hz1 := h.zle x (h.sub2 hx)
    have b1 : wA r x * (4 * z1 x * (z1 x + ph x * z x) * u 1 x ^ 2) ≤ wA r x * (A1 * u 1 x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hA.a1 x hx)) (sq_nonneg _)) w0
    have ab := abs_mul_abs_le_young (u 0 x) (u 2 x) hs
    have A1p : 0 ≤ A1 := (abs_nonneg _).trans (hA.a1 x hx)
    have A3p : 0 ≤ A3 := (abs_nonneg _).trans (hA.a3 x hx)
    have b2 : wA r x * (-(1 / 2) * (4 * z1 x * (z1 x + ph x * z x)) * (u 0 x * u 2 x)) ≤
        wA r x * (A1 / 2 * (s / 2 * u 0 x ^ 2 + 1 / (2 * s) * u 2 x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) w0
      rw [abs_mul, abs_mul, abs_mul (u 0 x)]
      refine mul_le_mul ?_ ab (by positivity) (by positivity)
      have : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [this]; linarith [hA.a1 x hx]
    have b3 : wA r x * ((4 * z1 x * z2 x + 2 * ph x * (z x * z2 x + 2 * z1 x ^ 2) + 2 * ((ph1 x + ph x ^ 2) * (z x * z1 x))) * (u 0 x * u 1 x)) ≤
        wA r x * (A3 * (1 / 2 * u 0 x ^ 2 + 1 / 2 * u 1 x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) w0
      rw [abs_mul, abs_mul (u 0 x)]
      refine mul_le_mul (hA.a3 x hx) ?_ (by positivity) A3p
      have := abs_mul_abs_le_young (u 0 x) (u 1 x) one_pos
      linarith
    have b4 : wA r x * ((z2 x ^ 2 + (ph1 x + ph x ^ 2) * (z x * z2 x) + 2 * ph x * z1 x * z2 x - k 0 x ^ 2 * z1 x ^ 2
        - z x * z1 x * (ph x * k 0 x ^ 2 + 2 * k 0 x * k 1 x)) * u 0 x ^ 2) ≤ wA r x * (A4 * u 0 x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hA.a4 x hx)) (sq_nonneg _)) w0
    have b5 : wA r x * (2 * (k 0 x * v 0 x) * (z x * Vf k u x - Vf k v x)) ≤ wA r x * (2 * |k 0 x * v 0 x| * Mb) := by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) w0
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hD x hx) (by positivity)
    have e : C x = wA r x * (4 * z1 x * (z1 x + ph x * z x) * u 1 x ^ 2)
        + wA r x * (-(1 / 2) * (4 * z1 x * (z1 x + ph x * z x)) * (u 0 x * u 2 x))
        + wA r x * ((4 * z1 x * z2 x + 2 * ph x * (z x * z2 x + 2 * z1 x ^ 2) + 2 * ((ph1 x + ph x ^ 2) * (z x * z1 x))) * (u 0 x * u 1 x))
        + wA r x * ((z2 x ^ 2 + (ph1 x + ph x ^ 2) * (z x * z2 x) + 2 * ph x * z1 x * z2 x - k 0 x ^ 2 * z1 x ^ 2
          - z x * z1 x * (ph x * k 0 x ^ 2 + 2 * k 0 x * k 1 x)) * u 0 x ^ 2)
        + wA r x * (2 * (k 0 x * v 0 x) * (z x * Vf k u x - Vf k v x)) := by
      simp only [hC, Com, wA, wA1, wA2, hvd, zjet]; ring
    have e' : B x = wA r x * (A1 * u 1 x ^ 2) + wA r x * (A1 / 2 * (s / 2 * u 0 x ^ 2 + 1 / (2 * s) * u 2 x ^ 2))
        + wA r x * (A3 * (1 / 2 * u 0 x ^ 2 + 1 / 2 * u 1 x ^ 2)) + wA r x * (A4 * u 0 x ^ 2) + wA r x * (2 * |k 0 x * v 0 x| * Mb) := by
      simp only [hB]; field_simp; ring
    rw [e, e']; linarith
  have i5 : IntervalIntegrable (fun x => wA r x * |k 0 x * v 0 x|) volume x1 X := ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop)
  have iB : IntervalIntegrable B volume x1 X :=
    ((((j1.const_mul A1).add (((j0.const_mul s).add (j2.div_const s)).const_mul (A1 / 4))).add ((j0.add j1).const_mul (A3 / 2))).add
      (j0.const_mul A4)).add (i5.const_mul (2 * Mb))
  have IB : (∫ x in x1..X, B x) = A1 * G1 + A1 / 4 * (s * G0 + G2 / s) + A3 / 2 * (G0 + G1) + A4 * G0
      + 2 * Mb * ∫ x in x1..X, wA r x * |k 0 x * v 0 x| := by
    simp only [hB]
    rw [intervalIntegral.integral_add ((((j1.const_mul A1).add (((j0.const_mul s).add (j2.div_const s)).const_mul (A1 / 4))).add
        ((j0.add j1).const_mul (A3 / 2))).add (j0.const_mul A4)) (i5.const_mul (2 * Mb)),
      intervalIntegral.integral_add (((j1.const_mul A1).add (((j0.const_mul s).add (j2.div_const s)).const_mul (A1 / 4))).add
        ((j0.add j1).const_mul (A3 / 2))) (j0.const_mul A4),
      intervalIntegral.integral_add ((j1.const_mul A1).add (((j0.const_mul s).add (j2.div_const s)).const_mul (A1 / 4)))
        ((j0.add j1).const_mul (A3 / 2)),
      intervalIntegral.integral_add (j1.const_mul A1) (((j0.const_mul s).add (j2.div_const s)).const_mul (A1 / 4)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (j0.const_mul s) (j2.div_const s), intervalIntegral.integral_add j0 j1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  -- the integral of `Com`
  have iC : IntervalIntegrable C volume 0 X := by
    have hW := cut_wgt hw.wgt h.dz h.dz1 h.cz2
    have hpt := fun x => form_cut_point (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v) 0 x
    have iA := ii_of X0 (Fint_int (c := 0) X0 hW hk hu Vu)
    have iB' := ii_of X0 (Fint_int (c := 0) X0 hw.wgt hk hv Vv)
    have q := Qf_cont X0 hk
    have iT : IntervalIntegrable (fun x => wA r x * (z x * z1 x) * (0 * x - Qf k x) * u 0 x ^ 2) volume 0 X :=
      ContinuousOn.intervalIntegrable_of_Icc X0 (by fun_prop)
    refine ((iA.sub iB').sub iT).congr fun x _ => ?_
    have h3 := hpt x
    simp only [h3, ← hvd, hC]
    ring
  have i1 := ii_mono le_rfl h.x10 h.xX iC
  have i2 := ii_mono h.x10 h.xX le_rfl iC
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_congr (a := 0) (b := x1) (g := fun _ => (0 : ℝ))
    (fun x hx => by rw [uIcc_of_le h.x10] at hx; exact hzero x hx), intervalIntegral.integral_zero, zero_add]
  refine (intervalIntegral.integral_mono_on h.xX i2 iB hpt).trans ?_
  rw [IB]
  have cs := integral_W_abs_mul_le_of_ii h.xX wzp (f := k 0) (g := v 0) (ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc h.xX (by fun_prop)) i5
  have cs2 : (∫ x in x1..X, wA r x * |k 0 x * v 0 x|) ≤ kz * N0 :=
    cs.trans (mul_le_mul hkz (wl2_mono_interval h.x10 h.xX le_rfl h.w0 (ContinuousOn.intervalIntegrable_of_Icc X0 (by fun_prop)))
      (wl2_nonneg _ _ _ _) kzp)
  have c3 := mul_le_mul_of_nonneg_left cs2 (by positivity : 0 ≤ 2 * Mb)
  have y := mul_le_young N0 (wl2 (wA r) x1 X (u 0)) hs5
  rw [G0e] at y
  have y2 := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 2 * (kz * K3z))
  have e : 2 * Mb * (kz * N0) = kz * (2 * K3 * N0 ^ 2) + 2 * (kz * K3z) * (N0 * wl2 (wA r) x1 X (u 0)) := by rw [hMb]; ring
  have e2 : 2 * (kz * K3z) * (s5 / 2 * N0 ^ 2 + 1 / (2 * s5) * G0) = kz * (K3z * (s5 * N0 ^ 2 + G0 / s5)) := by field_simp
  rw [e] at c3
  rw [e2] at y2
  linarith

end

/-- info: 'CWFlow.Hairclip.P2.zone_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone_norm
/-- info: 'CWFlow.Hairclip.P2.defect_zone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms defect_zone
/-- info: 'CWFlow.Hairclip.P2.com_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms com_bound

end CWFlow.Hairclip.P2
