import CWFlow.Hairclip.P2.Sup

/-!
# P2: weighted norms on the window `[0, X_B]`, `X_B ≤ 1.02 ℓ̃` (unit P2L1)

There the cut-off is `1`.  `window_norms`: `∫₀^{X_B} w sg^a (u^{(a)})² ≤` the squares of `N₀, A₁, A₂, A₃, N₄` (`a = 0, …, 4`; `A₁, A₂, A₃` are the
interpolated numbers, `w = r²`, `sg = 1 + x²/64`).  `window_n3`: the interpolated third derivative directly from `N₀`, `N₄`, without weight on
a sub-interval.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {r ph ph1 : ℝ → ℝ} {l XB : ℝ} {u : ℕ → ℝ → ℝ}

theorem win_sub {Y : ℝ} (hX : 0 ≤ XB) (hXY : XB ≤ Y) {P Q f : ℝ → ℝ} (P0 : ∀ x ∈ Icc 0 Y, 0 ≤ P x) (Pc : ContinuousOn P (Icc 0 Y))
    (fc : ContinuousOn f (Icc 0 Y)) (e : ∀ x ∈ Icc 0 XB, Q x = P x) : ∫ x in (0 : ℝ)..XB, Q x * f x ^ 2 ≤ ∫ x in (0 : ℝ)..Y, P x * f x ^ 2 := by
  have c := Pc.mul (fc.pow 2)
  have e1 : ∫ x in (0 : ℝ)..XB, Q x * f x ^ 2 = ∫ x in (0 : ℝ)..XB, P x * f x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by rw [uIcc_of_le hX] at hx; simp only [e x hx]
  rw [e1]
  refine intervalIntegral.integral_mono_interval le_rfl hX hXY ?_ (c.intervalIntegrable_of_Icc (hX.trans hXY))
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => mul_nonneg (P0 x (Ioc_subset_Icc_self hx)) (sq_nonneg _))

/-- The numbers `n_a²`. -/
def nsq (Y0 A1 A2 A3 Z0 : ℝ) : ℕ → ℝ
  | 0 => Y0
  | 1 => A1 ^ 2
  | 2 => A2 ^ 2
  | 3 => A3 ^ 2
  | _ => Z0

/-- **All five weighted norms on the window.** -/
theorem window_norms (hW : WgtOK r ph ph1) (hl : 0 < l) (hX : 0 ≤ XB) (hXl : XB ≤ 51 / 50 * l) (hu : Jet 4 (19 / 10 * l) u) {Y0 A1 A2 A3 Z0 : ℝ}
    (a1 : 0 ≤ A1) (a2 : 0 ≤ A2) (a3 : 0 ≤ A3) (i0 : EN r 0 l u ≤ Y0) (im : Mid r l u A1 A2 A3) (i4 : E4 r l u ≤ Z0) :
    ∀ a ≤ 4, ∫ x in (0 : ℝ)..XB, wA r x * sg x ^ a * u a x ^ 2 ≤ nsq Y0 A1 A2 A3 Z0 a := by
  have Yn : 0 ≤ 19 / 10 * l := by positivity
  have hXY : XB ≤ 19 / 10 * l := by linarith
  have wc : ContinuousOn (wA r) (Icc 0 (19 / 10 * l)) := (hW.log _).wgt.cont
  have wn : ∀ x, 0 ≤ wA r x := fun x => sq_nonneg _
  have sc := sg_cont
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have z1 : ∀ x ∈ Icc 0 XB, cz l x = 1 := fun x hx => cz_one hl (hx.2.trans hXl)
  have pc : ∀ a e, ContinuousOn (pn r l a e) (Icc 0 (19 / 10 * l)) := fun a e => wc.mul ((sc.pow a).mul (zc.pow e)).continuousOn
  have p0 : ∀ a e x, 0 ≤ pn r l a e x := fun a e x => mul_nonneg (wn x) (mul_nonneg (pow_nonneg (sg_pos x).le _) (pow_nonneg (cz_nonneg l x) _))
  have mid : ∀ (a e : ℕ) (A : ℝ), a ≤ 4 → 0 ≤ A → wl2 (pn r l a e) 0 (19 / 10 * l) (u a) ≤ A → ∫ x in (0 : ℝ)..XB, wA r x * sg x ^ a * u a x ^ 2 ≤ A ^ 2 :=
    fun a e A ha hA h => (win_sub hX hXY (fun x _ => p0 a e x) (pc a e) (hu.cont ha) fun x hx => by unfold pn; rw [z1 x hx, one_pow]; ring).trans
      ((wl2_le_iff_sq_le Yn (fun x _ => p0 a e x) hA).1 h)
  intro a ha
  interval_cases a
  · have h : ∫ x in (0 : ℝ)..(19 / 10 * l), wA r x * (cz l x * u 0 x) ^ 2 ≤ Y0 := by
      have := wl2_sq Yn (fun x _ => wn x) (vOf l u 0)
      unfold EN at i0
      rw [this] at i0
      exact i0
    refine le_trans ?_ h
    have h2 := win_sub (Q := fun x => wA r x * sg x ^ 0) (P := fun x => wA r x * cz l x ^ 2) (f := u 0) hX hXY
      (fun x _ => mul_nonneg (wn x) (sq_nonneg _)) (wc.mul (zc.pow 2).continuousOn) (hu.cont (by norm_num)) fun x hx => by simp [z1 x hx]
    refine h2.trans (le_of_eq (intervalIntegral.integral_congr fun x _ => ?_))
    show wA r x * cz l x ^ 2 * u 0 x ^ 2 = wA r x * (cz l x * u 0 x) ^ 2
    ring
  · exact mid 1 4 A1 (by norm_num) a1 im.1
  · exact mid 2 6 A2 (by norm_num) a2 im.2.1
  · exact mid 3 7 A3 (by norm_num) a3 im.2.2
  · refine le_trans ?_ i4
    refine win_sub hX hXY (fun x _ => ?_) (wc.mul ((sc.pow 4).mul (zc.pow 8)).continuousOn) (hu.cont (by norm_num)) fun x hx => ?_
    · exact mul_nonneg (wn x) (mul_nonneg (pow_nonneg (sg_pos x).le _) (pow_nonneg (cz_nonneg l x) _))
    · unfold om; rw [z1 x hx, one_pow]; ring

/-- **The third derivative on a window from `N₀` and `N₄` alone**: `∫_p^q (u‴)² ≤ (A₃/m)²` when `m² ≤ w sg³` on `[p, q] ⊆ [0, 1.02 ℓ̃]`;
`A₁, A₂, A₃` as in `sup_bounds` (strict chain of the two-step interpolation). -/
theorem window_n3 (hW : WgtOK r ph ph1) (hl : 0 < l) {s1 s2 s3 κ1 κ2 κ3 : ℝ} (h : WtN s1 s2 s3 κ1 κ2 κ3 ph l) (t1 : 0 ≤ s1) (t2 : 0 ≤ s2)
    (t3 : 0 ≤ s3) (k1 : 0 ≤ κ1) (k2 : 0 ≤ κ2) (k3 : 0 ≤ κ3) (hu : Jet 4 (19 / 10 * l) u) (u00 : u 0 0 = 0) (u20 : u 2 0 = 0)
    {A0 A1 A2 A3 A4 : ℝ} (a0 : 0 < A0) (a1 : 0 < A1) (a2 : 0 < A2) (a3 : 0 < A3) (a4 : 0 < A4)
    (S1 : A0 * A2 + s1 * A0 * A1 < A1 ^ 2) (S2 : A1 * A3 + s2 * A1 * A2 < A2 ^ 2) (S3 : A2 * A4 + s3 * A2 * A3 < A3 ^ 2)
    (i0 : EN r 0 l u ≤ A0 ^ 2) (i4 : E4 r l u ≤ A4 ^ 2) {p q m : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 51 / 50 * l) (hm : 0 < m)
    (hw : ∀ x ∈ Icc p q, m ^ 2 ≤ wA r x * sg x ^ 3) : ∫ x in p..q, u 3 x ^ 2 ≤ (A3 / m) ^ 2 := by
  have im := (sup_bounds hW hl h t1 t2 t3 k1 k2 k3 hu u00 u20 a0 a1 a2 a3 a4 S1 S2 S3 i0 i4 (left_mem_Icc.2 (by positivity : 0 ≤ 19 / 10 * l))).2.2.2
  have h3 := window_norms hW hl (hp.trans hpq) hq hu a1.le a2.le a3.le i0 im i4 3 (by norm_num)
  have wc : ContinuousOn (wA r) (Icc 0 q) := (hW.log _).wgt.cont
  have uc : ContinuousOn (u 3) (Icc 0 q) := (hu.cont (by norm_num)).mono (Icc_subset_Icc_right (by linarith))
  have sc := sg_cont
  have hs : Icc p q ⊆ Icc 0 q := Icc_subset_Icc_left hp
  have c := (wc.mul (sc.pow 3).continuousOn).mul (uc.pow 2)
  have h4 : ∫ x in p..q, wA r x * sg x ^ 3 * u 3 x ^ 2 ≤ ∫ x in (0 : ℝ)..q, wA r x * sg x ^ 3 * u 3 x ^ 2 := by
    refine intervalIntegral.integral_mono_interval hp hpq le_rfl ?_ (c.intervalIntegrable_of_Icc (hp.trans hpq))
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sg_pos x).le _)) (sq_nonneg _))
  have h5 : ∫ x in p..q, m ^ 2 * u 3 x ^ 2 ≤ ∫ x in p..q, wA r x * sg x ^ 3 * u 3 x ^ 2 :=
    intervalIntegral.integral_mono_on hpq (((uc.mono hs).pow 2).const_mul _ |>.intervalIntegrable_of_Icc hpq) ((c.mono hs).intervalIntegrable_of_Icc hpq)
      fun x hx => mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h5
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h6 : nsq (A0 ^ 2) A1 A2 A3 (A4 ^ 2) 3 = A3 ^ 2 := rfl
  linarith

/-- info: 'CWFlow.Hairclip.P2.window_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_norms

/-- info: 'CWFlow.Hairclip.P2.window_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_n3

end CWFlow.Hairclip.P2
