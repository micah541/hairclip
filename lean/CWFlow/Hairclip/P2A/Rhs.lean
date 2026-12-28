import CWFlow.Hairclip.P2.Flow
import CWFlow.Hairclip.P2.Clock
import CWFlow.Hairclip.P2K.Plug

/-!
# P2A 2: the feedback law as a right side of the scale–clock system, and the flow with the orientation of the base

`feed`: `G(τ, t, λ) = c̃(τ) + K′ g`, `g` the feedback integral of the angle error of the flow at time `t` in the scale `λ`.
`clockRHS_feed`: continuity, bounds and the Lipschitz property that `P2.clock_slabs` needs, for every base slab.
`feed_cont`: `G` along a continuous path. `flowSlab_neg`: the base angle is `0` at the tip and decreases to `-π`; the flow angle with that sign is `-scJ`.
`wgtOK`: the weight of `P2K` satisfies `P2.WgtOK`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology Interval

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Curve CWFlow.Hairclip Step3

/-! ### The weight -/

theorem wgtOK : P2.WgtOK P2K.rW P2K.phW P2K.ph1W where
  log := P2K.logWgt
  pos := P2K.rW_pos
  anti := P2K.wA_anti
  even := by rw [P2K.phW_lt (by norm_num), P2K.Hw_nodes.1, neg_zero]
  meas1 X := (P2K.ph1W_int X).aestronglyMeasurable
  bdd1 X := by
    have hh : ∀ a x : ℝ, |P2K.hg1 a x| ≤ 1 := fun a x => by unfold P2K.hg1; split_ifs <;> simp
    refine ⟨2, fun x hx => ?_⟩
    unfold P2K.ph1W
    split_ifs with hx16
    · unfold P2K.Hw1
      have h2 := abs_le.1 (hh 2 x); have h4 := abs_le.1 (hh 4 x); have h6 := abs_le.1 (hh 6 x)
      have h8 := abs_le.1 (hh 8 x); have h10 := abs_le.1 (hh 10 x); have h13 := abs_le.1 (hh 13 x)
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h4.1, h4.2, h6.1, h6.2, h8.1, h8.2, h10.1, h10.2, h13.1, h13.2]
    · have h16 : 16 ≤ x := not_lt.1 hx16
      have h0 : 0 < x ^ 2 := by positivity
      rw [abs_of_nonneg (by positivity), div_le_iff₀ h0]; nlinarith

/-! ### The orientation -/

theorem jetR_neg {n : ℕ} {f : ℕ → ℝ → ℝ} (h : P2.JetR n f) : P2.JetR n fun j x => -f j x :=
  ⟨fun j hj x => (h.der j hj x).neg, h.top.neg⟩

theorem flowSlab_neg {a b E : ℝ} {θ θT : ℝ → ℕ → ℝ → ℝ} {cf lf : ℝ → ℝ} (h : P2.FlowSlab a b θ θT cf lf E) :
    P2.FlowSlab a b (fun τ j x => -θ τ j x) (fun τ j x => -θT τ j x) cf lf (-E) where
  jet τ hτ := jetR_neg (h.jet τ hτ)
  jetT τ hτ := jetR_neg (h.jetT τ hτ)
  eqT τ hτ x := by rw [P2.angRHS_neg, h.eqT τ hτ]
  cont j hj := (h.cont j hj).neg
  contT j hj := (h.contT j hj).neg
  der j hj τ hτ x := (h.der j hj τ hτ x).neg
  lc := h.lc
  par0 τ hτ := by simp only [h.par0 τ hτ, neg_zero]
  par2 τ hτ := by simp only [h.par2 τ hτ, neg_zero]
  par4 τ hτ := by simp only [h.par4 τ hτ, neg_zero]
  parT0 τ hτ := by simp only [h.parT0 τ hτ, neg_zero]
  parT2 τ hτ := by simp only [h.parT2 τ hτ, neg_zero]
  refl τ hτ x := by simp only [h.refl τ hτ x]; ring

/-! ### The feedback -/

/-- The flow angle with the orientation of the base. -/
def fth (γ : ℝ × ℝ → ℂ) (t l : ℝ) (j : ℕ) (x : ℝ) : ℝ := -P2.scJ γ π t l j x

def feed (K' : ℝ) (r : ℝ → ℝ) (l c : ℝ → ℝ) (th : ℝ → ℕ → ℝ → ℝ) (γ : ℝ × ℝ → ℂ) (τ t lam : ℝ) : ℝ :=
  c τ + K' * P2.gOf r (l τ) (P2.kOf (th τ)) (P2.uOf (fth γ t lam) (th τ))

section
variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ)
variable {a b X K' : ℝ} {r ph ph1 : ℝ → ℝ} (hW : P2.WgtOK r ph ph1) {th thT : ℝ → ℕ → ℝ → ℝ} {l lT c lam0 lamT the theT : ℝ → ℝ}
  (B : P2.BaseSlab a b X th thT l lT c lam0 lamT the theT)

/-- The factor of `u` in the feedback integral. -/
def fF (r l : ℝ → ℝ) (th : ℝ → ℕ → ℝ → ℝ) (τ x : ℝ) : ℝ := P2.wA r x * P2.cz (l τ) x ^ 2 * (x * th τ 1 x)

include hW B in
theorem fF_cont : ContinuousOn (fun q : ℝ × ℝ => fF r l th q.1 q.2) (Icc a b ×ˢ Icc 0 X) := by
  have w : ContinuousOn (P2.wA r) (Icc 0 X) := (hW.log X).rc.pow 2
  have w' : ContinuousOn (fun q : ℝ × ℝ => P2.wA r q.2) (Icc a b ×ˢ Icc 0 X) := w.comp continuousOn_snd fun q hq => hq.2
  have z := (P2.cz_joint (B := Icc 0 X) B.lc B.lpos).1
  exact (w'.mul (z.pow 2)).mul (continuousOn_snd.mul (B.cont 1 (by norm_num)))

include B in
theorem feed_eq {τ : ℝ} (hτ : τ ∈ Icc a b) (t lam : ℝ) :
    feed K' r l c th γ τ t lam = c τ + K' * ∫ x in (0 : ℝ)..X, fF r l th τ x * (-P2.ang γ π (t, lam * x) - th τ 0 x) := by
  have hl := B.lpos τ hτ
  unfold feed P2.gOf P2.gf
  rw [← P2K.int_cut (Xf := X) (by positivity) (B.lX τ hτ) fun x hx _ => by simp only [P2.cz_zero hl hx.le]; ring]
  congr 2
  refine intervalIntegral.integral_congr fun x _ => ?_
  show P2.wA r x * P2.cz (l τ) x ^ 2 * (x * th τ 1 x) * (-(lam ^ 0 * P2.ang γ π (t, lam * x)) - th τ 0 x) = _
  rw [pow_zero, one_mul]; rfl

include h hW B in
/-- `G` along a continuous path of clocks and scales. -/
theorem feed_cont (hX : 0 ≤ X) {a' b' : ℝ} (hs : Icc a' b' ⊆ Icc a b) {tc lam : ℝ → ℝ} (ct : ContinuousOn tc (Icc a' b')) (cl : ContinuousOn lam (Icc a' b'))
    (mem : ∀ τ ∈ Icc a' b', tc τ ∈ I) : ContinuousOn (fun τ => feed K' r l c th γ τ (tc τ) (lam τ)) (Icc a' b') := by
  have m1 : Icc a' b' ×ˢ Icc 0 X ⊆ Icc a b ×ˢ Icc 0 X := prod_mono hs le_rfl
  have ct' : ContinuousOn (fun q : ℝ × ℝ => tc q.1) (Icc a' b' ×ˢ Icc 0 X) := ct.comp continuousOn_fst fun q hq => hq.1
  have cl' : ContinuousOn (fun q : ℝ × ℝ => lam q.1) (Icc a' b' ×ˢ Icc 0 X) := cl.comp continuousOn_fst fun q hq => hq.1
  have ca : ContinuousOn (fun q : ℝ × ℝ => P2.ang γ π (tc q.1, lam q.1 * q.2)) (Icc a' b' ×ˢ Icc 0 X) :=
    (P2.ang_smooth h π).continuousOn.comp (ct'.prodMk (cl'.mul continuousOn_snd)) fun q hq => ⟨mem _ hq.1, trivial⟩
  have key := P2.param_cont hX (F := fun τ x => fF r l th τ x * (-P2.ang γ π (tc τ, lam τ * x) - th τ 0 x))
    (((fF_cont hW B).mono m1).mul (ca.neg.sub ((B.cont 0 (by norm_num)).mono m1)))
  exact ((B.cc.mono hs).add (continuousOn_const.mul key)).congr fun τ hτ => feed_eq B (hs hτ) _ _

include h hW B in
theorem clockRHS_feed (hX : 0 ≤ X) {T t0 : ℝ} (hI : Ico t0 T ⊆ I) : P2.ClockRHS (feed K' r l c th γ) T t0 a b := by
  have cont : ∀ t, t0 ≤ t → t < T → ∀ lam, 0 < lam → ContinuousOn (fun τ => feed K' r l c th γ τ t lam) (Icc a b) := fun t h1 h2 lam _ =>
    feed_cont h hW B hX le_rfl continuousOn_const continuousOn_const fun _ _ => hI ⟨h1, h2⟩
  have lip : ∀ T' < T, ∀ m > 0, ∀ M, ∃ L, ∀ τ ∈ Icc a b, ∀ t ∈ Icc t0 T', ∀ l1 ∈ Icc m M, ∀ t' ∈ Icc t0 T', ∀ l' ∈ Icc m M,
      |feed K' r l c th γ τ t l1 - feed K' r l c th γ τ t' l'| ≤ L * (|t - t'| + |l1 - l'|) := by
    intro T' hT' m hm M
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (fF_cont hW B)
    have sub : Icc t0 T' ×ˢ Icc 0 (M * X) ⊆ I ×ˢ (univ : Set ℝ) := fun q hq => ⟨hI ⟨hq.1.1, hq.1.2.trans_lt hT'⟩, trivial⟩
    obtain ⟨Λ, hΛ⟩ := (((P2.ang_smooth h π).mono sub).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith one_ne_zero
      ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
    refine ⟨|K'| * (|C| * (Λ * (1 + X)) * X), fun τ hτ t ht l1 hl1 t' ht' l' hl' => ?_⟩
    have sl := P2.slice (fF_cont hW B) hτ
    have s0 := P2.slice (F := fun τ x => th τ 0 x) (B.cont 0 (by norm_num)) hτ
    have ac : ∀ {t lam : ℝ}, t ∈ Icc t0 T' → ContinuousOn (fun x => P2.ang γ π (t, lam * x)) (Icc 0 X) := fun {t lam} ht =>
      (P2.ang_smooth h π).continuousOn.comp (f := fun x : ℝ => (t, lam * x)) (by fun_prop) fun x _ => ⟨hI ⟨ht.1, ht.2.trans_lt hT'⟩, trivial⟩
    have ii : ∀ {t lam : ℝ}, t ∈ Icc t0 T' → IntervalIntegrable (fun x => fF r l th τ x * (-P2.ang γ π (t, lam * x) - th τ 0 x)) volume 0 X := fun ht =>
      (sl.mul ((ac ht).neg.sub s0)).intervalIntegrable_of_Icc hX
    rw [feed_eq B hτ, feed_eq B hτ, add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub (ii ht) (ii ht'), abs_mul, mul_assoc |K'|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have bd : ∀ x ∈ Ι (0 : ℝ) X, ‖fF r l th τ x * (-P2.ang γ π (t, l1 * x) - th τ 0 x) - fF r l th τ x * (-P2.ang γ π (t', l' * x) - th τ 0 x)‖ ≤
        |C| * (Λ * (1 + X)) * (|t - t'| + |l1 - l'|) := by
      intro x hx
      rw [uIoc_of_le hX] at hx
      have hx' := Ioc_subset_Icc_self hx
      have pt : ∀ {t lam : ℝ}, t ∈ Icc t0 T' → lam ∈ Icc m M → (t, lam * x) ∈ Icc t0 T' ×ˢ Icc 0 (M * X) := fun ht hl =>
        ⟨ht, mul_nonneg (hm.le.trans hl.1) hx'.1, mul_le_mul hl.2 hx'.2 hx'.1 (hm.le.trans (hl.1.trans hl.2))⟩
      have e1 := hΛ.dist_le_mul _ (pt ht' hl') _ (pt ht hl1)
      have e2 : dist (t', l' * x) (t, l1 * x) ≤ (1 + X) * (|t - t'| + |l1 - l'|) := by
        rw [Prod.dist_eq]
        have a1 := abs_nonneg (t - t')
        have a2 := abs_nonneg (l1 - l')
        refine max_le ?_ ?_
        · show dist t' t ≤ _
          rw [Real.dist_eq, abs_sub_comm]
          have := mul_nonneg hX (add_nonneg a1 a2)
          linarith
        · show dist (l' * x) (l1 * x) ≤ _
          rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hx'.1, abs_sub_comm]
          have b1 := mul_le_mul_of_nonneg_left hx'.2 a2
          have b2 := mul_nonneg hX a1
          linarith
      rw [Real.dist_eq] at e1
      have c1 : |fF r l th τ x| ≤ |C| := (hC (τ, x) ⟨hτ, hx'⟩).trans (le_abs_self _)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc |C|]
      refine mul_le_mul c1 ?_ (abs_nonneg _) (abs_nonneg _)
      rw [show -P2.ang γ π (t, l1 * x) - th τ 0 x - (-P2.ang γ π (t', l' * x) - th τ 0 x) = P2.ang γ π (t', l' * x) - P2.ang γ π (t, l1 * x) by ring, mul_assoc]
      exact e1.trans (mul_le_mul_of_nonneg_left e2 Λ.2)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const bd).trans_eq ?_
    rw [sub_zero, abs_of_nonneg hX]; ring
  refine ⟨cont, fun T' hT' m hm M => ?_, lip⟩
  by_cases h1 : t0 ≤ T'
  swap
  · exact ⟨0, fun τ _ t ht => absurd (ht.1.trans ht.2) h1⟩
  by_cases h2 : m ≤ M
  swap
  · exact ⟨0, fun τ _ t _ lam hl => absurd (hl.1.trans hl.2) h2⟩
  obtain ⟨L, hL⟩ := lip T' hT' m hm M
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont t0 le_rfl (h1.trans_lt hT') m hm)
  refine ⟨C + |L| * ((T' - t0) + (M - m)), fun τ hτ t ht lam hl => ?_⟩
  have a1 := hL τ hτ t ht lam hl t0 ⟨le_rfl, h1⟩ m ⟨le_rfl, h2⟩
  have a2 := hC τ hτ
  rw [Real.norm_eq_abs] at a2
  have a3 : |t - t0| + |lam - m| ≤ (T' - t0) + (M - m) := by
    rw [abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_nonneg (sub_nonneg.2 hl.1)]; linarith [ht.2, hl.2]
  have a4 : L * (|t - t0| + |lam - m|) ≤ |L| * ((T' - t0) + (M - m)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans (mul_le_mul_of_nonneg_left a3 (abs_nonneg _))
  have a5 := abs_sub_abs_le_abs_sub (feed K' r l c th γ τ t lam) (feed K' r l c th γ τ t0 m)
  linarith

end

/-- info: 'CWFlow.Hairclip.P2A.clockRHS_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clockRHS_feed
/-- info: 'CWFlow.Hairclip.P2A.wgtOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wgtOK

end CWFlow.Hairclip.P2A
