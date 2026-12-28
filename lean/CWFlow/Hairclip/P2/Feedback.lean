import CWFlow.Hairclip.P2.Flow
import CWFlow.Hairclip.P2.Clock

/-!
# P2: the feedback as a right side of the scale–clock system; bending energy (unit P2L1)

`Grhs`: `c̃(τ) + K′ g` with the error formed from the flow at time `t` in the scale `λ`.  `grhs_path`: continuous along paths.  `grhs_clock`:
the hypotheses `ClockRHS`.  `energy_le`: bound of the bending energy by a bound of `∂_x θ` on half of the curve.
-/

open Set Real MeasureTheory intervalIntegral Filter Function
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Curve CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- Right side of `λ′ = -λ G`. -/
def Grhs (r : ℝ → ℝ) (K' : ℝ) (γ : ℝ × ℝ → ℂ) (p : ℝ) (th : ℝ → ℕ → ℝ → ℝ) (l c : ℝ → ℝ) (τ t lam : ℝ) : ℝ :=
  c τ + K' * gOf r (l τ) (kOf (th τ)) (uOf (scJ γ p t lam) (th τ))

theorem gOf_ext {r ph ph1 : ℝ → ℝ} (hW : WgtOK r ph ph1) {l X : ℝ} (hl : 0 < l) (hX : 19 / 10 * l ≤ X) {k u : ℕ → ℝ → ℝ}
    (hk : ContinuousOn (k 0) (Icc 0 X)) (hu : ContinuousOn (u 0) (Icc 0 X)) :
    gOf r l k u = ∫ x in (0 : ℝ)..X, wA r x * cz l x ^ 2 * (x * k 0 x) * u 0 x := by
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log _).wgt.cont
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  unfold gOf gf
  exact (int_ext (f := fun x => wA r x * cz l x ^ 2 * (x * k 0 x) * u 0 x) (by positivity) hX (by fun_prop)
    (fun x hx => by simp only [cz_zero hl hx.1]; ring)).symm

section
variable {r ph ph1 : ℝ → ℝ} (hW : WgtOK r ph ph1) {a b X K' p : ℝ} {th thT : ℝ → ℕ → ℝ → ℝ} {l lT c lamb lamT the theT : ℝ → ℝ}
  (hB : BaseSlab a b X th thT l lT c lamb lamT the theT) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ)
include hW hB h

theorem grhs_eq {τ t lam : ℝ} (hτ : τ ∈ Icc a b) (ht : t ∈ I) :
    Grhs r K' γ p th l c τ t lam = c τ + K' * ∫ x in (0 : ℝ)..X, wA r x * cz (l τ) x ^ 2 * (x * th τ 1 x) * (ang γ p (t, lam * x) - th τ 0 x) := by
  have c0 : Continuous (scJ γ p t lam 0) := continuous_iff_continuousAt.2 fun x => (scJ_der h t lam ht 0 x).continuousAt
  unfold Grhs
  rw [gOf_ext hW (hB.lpos τ hτ) (hB.lX τ hτ) (k := kOf (th τ)) (u := uOf (scJ γ p t lam) (th τ)) ((hB.jet τ hτ).cont (by norm_num))
    (c0.continuousOn.sub ((hB.jet τ hτ).cont (by norm_num)))]
  simp only [kOf, uOf, scJ, angJ, pow_zero, one_mul, zero_add]

theorem coef_joint : ContinuousOn (fun q : ℝ × ℝ => wA r q.2 * cz (l q.1) q.2 ^ 2 * (q.2 * th q.1 1 q.2)) (Icc a b ×ˢ Icc 0 X) :=
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log _).wgt.cont
  ((wc.comp continuousOn_snd fun _ hq => hq.2).mul ((cz_joint hB.lc hB.lpos).1.pow 2)).mul (continuousOn_snd.mul (hB.cont 1 (by norm_num)))

/-- `G` is continuous along continuous paths `(t, λ)`. -/
theorem grhs_path {tc lam : ℝ → ℝ} (ct : ContinuousOn tc (Icc a b)) (cl : ContinuousOn lam (Icc a b)) (mem : ∀ τ ∈ Icc a b, tc τ ∈ I) :
    ContinuousOn (fun τ => Grhs r K' γ p th l c τ (tc τ) (lam τ)) (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab)]; exact continuousOn_empty _
  have X0 : 0 ≤ X := (mul_nonneg (by norm_num) (hB.lpos a ⟨le_rfl, hab⟩).le).trans (hB.lX a ⟨le_rfl, hab⟩)
  refine ContinuousOn.congr ?_ fun τ hτ => grhs_eq hW hB h hτ (mem τ hτ)
  refine hB.cc.add (continuousOn_const.mul (param_cont (F := fun τ x => wA r x * cz (l τ) x ^ 2 * (x * th τ 1 x) * (ang γ p (tc τ, lam τ * x) - th τ 0 x)) X0 ?_))
  refine (coef_joint hW hB h).mul (ContinuousOn.sub ?_ (hB.cont 0 (by norm_num)))
  refine (ang_smooth h p).continuousOn.comp ((ct.comp continuousOn_fst fun q hq => hq.1).prodMk ((cl.comp continuousOn_fst fun q hq => hq.1).mul continuousOn_snd))
    fun q hq => ⟨mem _ hq.1, trivial⟩

/-- **The hypotheses of the scale–clock system.** -/
theorem grhs_clock {T t0 : ℝ} (hI : ∀ t, t0 ≤ t → t < T → t ∈ I) : ClockRHS (Grhs r K' γ p th l c) T t0 a b := by
  have hc : ∀ t, t0 ≤ t → t < T → ∀ l', ContinuousOn (fun τ => Grhs r K' γ p th l c τ t l') (Icc a b) := fun t h1 h2 l' =>
    grhs_path hW hB h (tc := fun _ => t) (lam := fun _ => l') continuousOn_const continuousOn_const fun _ _ => hI t h1 h2
  have hL : ∀ T' < T, ∀ m > 0, ∀ M, ∃ L, ∀ τ ∈ Icc a b, ∀ t ∈ Icc t0 T', ∀ l' ∈ Icc m M, ∀ t' ∈ Icc t0 T', ∀ l'' ∈ Icc m M,
      |Grhs r K' γ p th l c τ t l' - Grhs r K' γ p th l c τ t' l''| ≤ L * (|t - t'| + |l' - l''|) := by
    intro T' hT' m hm M
    rcases lt_or_ge b a with hab | hab
    · exact ⟨0, fun τ hτ => absurd (hτ.1.trans hτ.2) (not_le.2 hab)⟩
    have X0 : 0 ≤ X := (mul_nonneg (by norm_num) (hB.lpos a ⟨le_rfl, hab⟩).le).trans (hB.lX a ⟨le_rfl, hab⟩)
    have hU := isOpen_U h.isOpen
    have hsub : Icc t0 T' ×ˢ Icc 0 (M * X) ⊆ I ×ˢ (univ : Set ℝ) := fun q hq => ⟨hI _ hq.1.1 (hq.1.2.trans_lt hT'), trivial⟩
    have hsm := ang_smooth h p
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ((hsm.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
    obtain ⟨B, hB'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (coef_joint hW hB h)
    refine ⟨|K'| * (|B| * (|C| * (1 + X)) * X), fun τ hτ t ht l' hl' t' ht' l'' hl'' => ?_⟩
    have tI := hI t ht.1 (ht.2.trans_lt hT')
    have tI' := hI t' ht'.1 (ht'.2.trans_lt hT')
    set s := |t - t'| + |l' - l''| with hs
    have s1 : |t - t'| ≤ s := by have := abs_nonneg (l' - l''); linarith
    have s2 : |l' - l''| ≤ s := by have := abs_nonneg (t - t'); linarith
    have s0 : 0 ≤ s := by positivity
    have mX : ∀ x ∈ Icc 0 X, ∀ y ∈ Icc m M, y * x ∈ Icc 0 (M * X) := fun x hx y hy =>
      ⟨mul_nonneg (hm.le.trans hy.1) hx.1, mul_le_mul hy.2 hx.2 hx.1 (hm.le.trans (hy.1.trans hy.2))⟩
    have ad : ∀ x ∈ Icc 0 X, |ang γ p (t, l' * x) - ang γ p (t', l'' * x)| ≤ |C| * (1 + X) * s := fun x hx => by
      have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ang γ p) (s := Icc t0 T' ×ˢ Icc 0 (M * X)) (C := |C|)
        (fun q hq => hsm.differentiableAt' hU (hsub hq)) (fun q hq => (hC q hq).trans (le_abs_self C)) ((convex_Icc _ _).prod (convex_Icc _ _))
        (x := (t', l'' * x)) (y := (t, l' * x)) ⟨ht', mX x hx l'' hl''⟩ ⟨ht, mX x hx l' hl'⟩
      rw [Real.norm_eq_abs] at key
      refine key.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
      rw [Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hx.1]
      have q1 : |l' - l''| * x ≤ s * X := mul_le_mul s2 hx.2 hx.1 s0
      have q2 : 0 ≤ s * X := mul_nonneg s0 X0
      have q3 : 0 ≤ |l' - l''| * x := mul_nonneg (abs_nonneg _) hx.1
      exact max_le (by linarith) (by linarith)
    have c1 := (hB.jet τ hτ).cont (j := 1) (by norm_num)
    have c0 := (hB.jet τ hτ).cont (j := 0) (by norm_num)
    have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log _).wgt.cont
    have zc : Continuous (cz (l τ)) := continuous_iff_continuousAt.2 fun x => (cz_der (l τ) x).continuousAt
    have ac : ∀ t ∈ I, ∀ y : ℝ, Continuous fun x => ang γ p (t, y * x) := fun t ht y =>
      (slice_cont (ang_smooth h p) ht).comp (continuous_const.mul continuous_id)
    have ii : ∀ t ∈ I, ∀ y : ℝ, IntervalIntegrable (fun x => wA r x * cz (l τ) x ^ 2 * (x * th τ 1 x) * (ang γ p (t, y * x) - th τ 0 x)) volume 0 X :=
      fun t ht y => (((wc.mul (zc.pow 2).continuousOn).mul (continuousOn_id.mul c1)).mul ((ac t ht y).continuousOn.sub c0)).intervalIntegrable_of_Icc X0
    rw [grhs_eq hW hB h hτ tI, grhs_eq hW hB h hτ tI', add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub (ii t tI l') (ii t' tI' l''), abs_mul]
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X) (C := |B| * (|C| * (1 + X) * s))
      (f := fun x => wA r x * cz (l τ) x ^ 2 * (x * th τ 1 x) * (ang γ p (t, l' * x) - th τ 0 x) - wA r x * cz (l τ) x ^ 2 * (x * th τ 1 x) * (ang γ p (t', l'' * x) - th τ 0 x))
      fun x hx => by
        rw [uIoc_of_le X0] at hx
        have hx' := Ioc_subset_Icc_self hx
        rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul]
        exact mul_le_mul ((hB' (τ, x) ⟨hτ, hx'⟩).trans (le_abs_self B)) (ad x hx') (norm_nonneg _) (abs_nonneg B)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg X0] at key
    refine (mul_le_mul_of_nonneg_left key (abs_nonneg K')).trans (le_of_eq (by ring))
  refine ⟨fun t h1 h2 l' _ => hc t h1 h2 l', fun T' hT' m hm M => ?_, hL⟩
  obtain ⟨L, hL⟩ := hL T' hT' m hm M
  by_cases h0 : t0 < T
  · obtain ⟨B, hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc t0 le_rfl h0 m)
    refine ⟨B + |L| * ((T' - t0) + (M - m)), fun τ hτ t ht l' hl' => ?_⟩
    have h1 := hL τ hτ t ht l' hl' t0 ⟨le_rfl, ht.1.trans ht.2⟩ m ⟨le_rfl, hl'.1.trans hl'.2⟩
    have h2 := hB' τ hτ
    rw [Real.norm_eq_abs] at h2
    have h3 : |t - t0| + |l' - m| ≤ (T' - t0) + (M - m) := by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_nonneg (sub_nonneg.2 hl'.1)]; linarith [ht.2, hl'.2]
    have h4 := mul_le_mul (le_abs_self L) h3 (by positivity) (abs_nonneg L)
    have h5 := abs_sub_abs_le_abs_sub (Grhs r K' γ p th l c τ t l') (Grhs r K' γ p th l c τ t0 m)
    linarith
  · exact ⟨0, fun τ _ t ht => absurd ((ht.1.trans ht.2).trans_lt hT') h0⟩

end

/-! ### Bending energy and length -/

section
variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {p : ℝ} (hs : U1.SymAbout I γ p)
include h

theorem Len_nonneg {t : ℝ} (ht : t ∈ I) {θ : ℝ} (hθ : θ ∈ Icc p (p + 2 * π)) : aLen γ p (t, θ) ∈ Icc 0 (Len γ p t) := by
  have m := (len_mono h p ht).monotone
  have h1 := m hθ.1
  have h2 := m hθ.2
  simp only [show aLen γ p (t, p) = 0 from primP_self p _ t] at h1
  exact ⟨h1, h2⟩

theorem Len_eq_int (t : ℝ) : Len γ p t = ∫ θ in p..p + 2 * π, cSpd γ (t, θ) := rfl

include hs

theorem kap_refl {t : ℝ} (ht : t ∈ I) (s : ℝ) : angJ γ p t 1 (Len γ p t - s) = angJ γ p t 1 s := by
  have h1 : HasDerivAt (fun y => angJ γ p t 0 (Len γ p t - y)) (-angJ γ p t 1 (Len γ p t - s)) s :=
    (HasDerivAt.comp s (angJ_deriv h p ht 0 (Len γ p t - s)) ((hasDerivAt_id s).const_sub _)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => angJ γ p t 0 (Len γ p t - y)) (-angJ γ p t 1 s) s := by
    rw [show (fun y => angJ γ p t 0 (Len γ p t - y)) = fun y => Tot γ p t - angJ γ p t 0 y from funext fun y => ang_refl h hs ht y]
    exact (angJ_deriv h p ht 0 s).const_sub _
  linarith [h1.unique h2]

/-- Arclength from the tip to the opposite axis point is half of the length. -/
theorem half_len {t : ℝ} (ht : t ∈ I) : aLen γ p (t, p + π) = Len γ p t / 2 ∧ aLen γ p (t, p - π) = -(Len γ p t / 2) := by
  have odd : aLen γ p (t, p - π) = -aLen γ p (t, p + π) := by
    show ∫ u in p..p - π, cSpd γ (t, u) = -∫ u in p..p + π, cSpd γ (t, u)
    have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := -π) (fun u => cSpd γ (t, u)) p
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := π) (fun u => cSpd γ (t, u)) p
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun u => cSpd γ (t, p + u))
    simp only [add_zero, neg_zero] at h1 h2 h3
    rw [sub_eq_add_neg, ← h1, ← h2, intervalIntegral.integral_symm, ← h3]
    exact congrArg Neg.neg (intervalIntegral.integral_congr fun u _ => spd_sym h hs ht u)
  have per := len_per h (p := p) ht (p - π)
  rw [show p - π + 2 * π = p + π by ring, odd] at per
  constructor <;> linarith

/-- **Bending energy** from `|∂_x θ| ≤ K` on `[0, L/(2λ)]`. -/
theorem energy_le {t lam K : ℝ} (ht : t ∈ I) (hl : 0 < lam) (hK : ∀ x ∈ Icc 0 (Len γ p t / (2 * lam)), |scJ γ p t lam 1 x| ≤ K) :
    bendingEnergy (fun θ => γ (t, θ)) ≤ (K / lam) ^ 2 * Len γ p t := by
  have pi := Real.pi_pos
  have half : ∀ s ∈ Icc 0 (Len γ p t / 2), |angJ γ p t 1 s| ≤ K / lam := fun s hs' => by
    have := hK (s / lam) ⟨div_nonneg hs'.1 hl.le, by rw [div_le_div_iff₀ hl (by positivity)]; nlinarith [hs'.2]⟩
    unfold scJ at this
    rw [pow_one, mul_div_cancel₀ _ hl.ne', abs_mul, abs_of_pos hl] at this
    rw [le_div_iff₀ hl]; linarith
  have all : ∀ s ∈ Icc 0 (Len γ p t), |angJ γ p t 1 s| ≤ K / lam := fun s hs' => by
    rcases le_total s (Len γ p t / 2) with h1 | h1
    · exact half s ⟨hs'.1, h1⟩
    · rw [← kap_refl h hs ht]; exact half _ ⟨by linarith [hs'.2], by linarith⟩
  have kb : ∀ θ ∈ Icc p (p + 2 * π), cKap γ (t, θ) ^ 2 ≤ (K / lam) ^ 2 := fun θ hθ => by
    have e : angJ γ p t 1 (aLen γ p (t, θ)) = cKap γ (t, θ) := by
      show cKap γ (t, aInv γ p (t, aLen γ p (t, θ))) = _
      rw [inv_len h p ht]
    have := all _ (Len_nonneg h ht hθ)
    rw [e] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have kc := slice_cont (kap_cd h) ht
  have sc := slice_cont (spd_cd h) ht
  have per : Periodic (fun θ => cKap γ (t, θ) ^ 2 * cSpd γ (t, θ)) (2 * π) := fun θ => by simp only [kap_per h, spd_per h]
  have e : bendingEnergy (fun θ => γ (t, θ)) = ∫ θ in p..p + 2 * π, cKap γ (t, θ) ^ 2 * cSpd γ (t, θ) := by
    have := per.intervalIntegral_add_eq 0 p
    rw [zero_add] at this
    exact this
  rw [e, Len_eq_int h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith) (((kc.pow 2).mul sc).intervalIntegrable _ _) ((sc.const_mul _).intervalIntegrable _ _)
    fun θ hθ => mul_le_mul_of_nonneg_right (kb θ hθ) (norm_nonneg _)

end

/-- info: 'CWFlow.Hairclip.P2.grhs_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grhs_clock

/-- info: 'CWFlow.Hairclip.P2.energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_le

end CWFlow.Hairclip.P2
