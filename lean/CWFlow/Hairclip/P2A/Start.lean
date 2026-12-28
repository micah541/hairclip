import CWFlow.Hairclip.P2A.BaseCert
import CWFlow.Hairclip.P2A.Gauge
import CWFlow.Hairclip.P2A.Rhs

/-!
# P2A 4: the start (C7 for the flow of `Cert4P2`)

`start_norms`: at `t_s`, in the scale `λ̃(0)`, `N₀² ≤ 1e-28`, `N₄² ≤ 1e-16`, half length within `W ℓ̃`, half turning `π`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit Step3 Cert4Split P2K

theorem wl2_pert {W f g m : ℝ → ℝ} {X K : ℝ} (hX : 0 ≤ X) (Wc : ContinuousOn W (Icc 0 X)) (W0 : ∀ x ∈ Icc 0 X, 0 ≤ W x) (fc : ContinuousOn f (Icc 0 X))
    (gc : ContinuousOn g (Icc 0 X)) (mc : ContinuousOn m (Icc 0 X)) (hK : 0 ≤ K) (h : ∀ x ∈ Icc 0 X, |f x - g x| ≤ K * |m x|) :
    wl2 W 0 X f ≤ wl2 W 0 X g + K * wl2 W 0 X m := by
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc hX
  have e : f = fun x => g x + (f x - g x) := funext fun x => by ring
  have dc := fc.sub gc
  have h1 := wl2_add_le (W := W) (f := g) (g := fun x => f x - g x) hX W0 (ii (Wc.mul (gc.pow 2))) (ii (Wc.mul (dc.pow 2))) (ii ((Wc.mul gc).mul dc))
  rw [← e] at h1
  exact h1.trans (add_le_add le_rfl (wl2_le_mul_of_abs_le hX W0 hK h (ii (Wc.mul (dc.pow 2))) (ii (Wc.mul (mc.pow 2)))))

/-- Jets of `A x + t(π + A x)`. -/
theorem iter_lin {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (A : ℝ) (j : ℕ) : iteratedDeriv j (fun x => A * x + t (π + A * x)) =
    fun x => (if j = 0 then A * x else if j = 1 then A else 0) + A ^ j * iteratedDeriv j t (π + A * x) := by
  induction j with
  | zero => funext x; simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have d1 : HasDerivAt (fun x => π + A * x) A x := (((hasDerivAt_id x).const_mul A).const_add π).congr_deriv (by ring)
    have d2 : HasDerivAt (iteratedDeriv j t) (iteratedDeriv (j + 1) t (π + A * x)) (π + A * x) := by
      rw [iteratedDeriv_succ]; exact ((ht.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) _).hasDerivAt
    have d3 := (HasDerivAt.comp x d2 d1).const_mul (A ^ j)
    have d4 : HasDerivAt (fun x => if j = 0 then A * x else if j = 1 then A else 0) (if j + 1 = 0 then A * x else if j + 1 = 1 then A else 0) x := by
      rcases j with _ | _ | j
      · simpa using (hasDerivAt_id x).const_mul A
      · simpa using hasDerivAt_const x A
      · simpa using hasDerivAt_const x (0 : ℝ)
    exact ((d4.add d3).congr_deriv (by ring)).deriv

theorem thbar_smooth : ContDiff ℝ ∞ thbar96 := C1.contDiff_sinSum _

theorem ctr_cont (a : ℝ) (j : ℕ) : Continuous (ctr a j) := by
  have h := thbar_smooth.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  unfold ctr
  refine ((Continuous.add ?_ (continuous_const.mul (h.comp (by fun_prop))))).neg
  split_ifs <;> fun_prop

theorem fth_cont {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {ts : ℝ} (ht : ts ∈ I) (lam : ℝ) (j : ℕ) : Continuous (fth γ ts lam j) :=
  (continuous_iff_continuousAt.2 fun x => (P2.scJ_der h ts lam ht j x).continuousAt).neg

section
variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {ts L : ℝ} {th a : ℝ → ℝ} (ht : ts ∈ I)
  (G : P1Gauge (fun θ => γ (ts, θ)) L th a) (E : End96 L th)
include h ht G E

/-- The flow angle at the start against the centre of the P1 enclosure. -/
theorem fth_ctr (lam : ℝ) (j : Fin 5) (x : ℝ) : |fth γ ts lam j x - ctr (2 * π * lam / L) j x| ≤ |2 * π * lam / L| ^ (j : ℕ) * (e96 j : ℝ) := by
  have h1 := E.ball j (π + 2 * π * lam / L * x)
  have h2 : iteratedDeriv (j : ℕ) (fun β => th β - thbar96 β) (π + 2 * π * lam / L * x) = _ :=
    iteratedDeriv_sub ((G.th_smooth.of_le (by exact_mod_cast le_top)).contDiffAt) ((thbar_smooth.of_le (by exact_mod_cast le_top)).contDiffAt)
  rw [h2] at h1
  unfold fth ctr
  rw [gauge_scJ h G ht, iter_lin G.th_smooth]
  rw [show ∀ p q r : ℝ, -(p + q) - -(p + r) = -(q - r) from fun p q r => by ring, ← mul_sub, abs_neg, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem start_norms {lam l X : ℝ} {bt : ℕ → ℝ → ℝ} (hl0 : 0 < lam) (hl : 0 < l) (hX : 19 / 10 * l ≤ X) (hb : P2.Jet 5 X bt) (C : SwitchCert lam l bt) :
    P2.EN rW 0 l (P2.uOf (fth γ ts lam) bt) ≤ 1e-28 ∧ P2.E4 rW l (P2.uOf (fth γ ts lam) bt) ≤ 1e-16 ∧
      |P2.Len γ π ts / (2 * lam) - l| ≤ nW * l ∧ P2.Tot γ π ts / 2 = π := by
  have Y0 : 0 ≤ 19 / 10 * l := by positivity
  have hs : Icc 0 (19 / 10 * l) ⊆ Icc 0 X := Icc_subset_Icc_right hX
  have hA : 0 < 2 * π * lam / L := div_pos (by positivity) G.L_pos
  have wc : ContinuousOn (P2.wA rW) (Icc 0 (19 / 10 * l)) := (wgtOK.log _).wgt.cont
  have wn : ∀ x, 0 ≤ P2.wA rW x := fun x => sq_nonneg _
  have zc : Continuous (P2.cz l) := continuous_iff_continuousAt.2 fun x => (P2.cz_der l x).continuousAt
  have b0 := (hb.cont (j := 0) (by norm_num)).mono hs
  have b4 := (hb.cont (j := 4) (by norm_num)).mono hs
  have f0 := (fth_cont h ht lam 0).continuousOn (s := Icc 0 (19 / 10 * l))
  have f4 := (fth_cont h ht lam 4).continuousOn (s := Icc 0 (19 / 10 * l))
  have c0 := (ctr_cont (2 * π * lam / L) 0).continuousOn (s := Icc 0 (19 / 10 * l))
  have c4 := (ctr_cont (2 * π * lam / L) 4).continuousOn (s := Icc 0 (19 / 10 * l))
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, b, h1, h2, h3⟩ := C.n0 L E.len
    have p := wl2_pert (W := P2.wA rW) (f := fun x => P2.cz l x * (fth γ ts lam 0 x - bt 0 x)) (g := fun x => P2.cz l x * (ctr (2 * π * lam / L) 0 x - bt 0 x))
      (m := P2.cz l) (K := (e96 0 : ℝ)) Y0 wc (fun x _ => wn x) (zc.continuousOn.mul (f0.sub b0)) (zc.continuousOn.mul (c0.sub b0)) zc.continuousOn
      (by unfold e96; norm_num) fun x _ => by
        have := fth_ctr h ht G E lam 0 x
        rw [show ((0 : Fin 5) : ℕ) = 0 from rfl, pow_zero, one_mul] at this
        rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, mul_comm |P2.cz l x|]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have q := (p.trans (add_le_add h2 h3)).trans h1
    calc P2.EN rW 0 l (P2.uOf (fth γ ts lam) bt) ≤ (1e-14 : ℝ) ^ 2 := pow_le_pow_left₀ (wl2_nonneg _ _ _ _) q 2
      _ = 1e-28 := by norm_num
  · obtain ⟨c, b, h1, h2, h3⟩ := C.n4 L E.len
    have oc : ContinuousOn (P2.om rW l) (Icc 0 (19 / 10 * l)) := wc.mul ((P2.sg_cont.pow 4).mul (zc.pow 8)).continuousOn
    have onn : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ P2.om rW l x := fun x _ => mul_nonneg (wn x) (mul_nonneg (pow_nonneg (P2.sg_pos x).le _) (pow_nonneg (P2.cz_nonneg l x) _))
    have p := wl2_pert (W := P2.om rW l) (f := fun x => fth γ ts lam 4 x - bt 4 x) (g := fun x => ctr (2 * π * lam / L) 4 x - bt 4 x)
      (m := fun _ => 1) (K := (2 * π * lam / L) ^ 4 * (e96 4 : ℝ)) Y0 oc onn (f4.sub b4) (c4.sub b4) continuousOn_const
      (mul_nonneg (by positivity) (by unfold e96; simp; norm_num)) fun x _ => by
        have := fth_ctr h ht G E lam 4 x
        rw [show ((4 : Fin 5) : ℕ) = 4 from rfl, abs_of_pos hA] at this
        rw [sub_sub_sub_cancel_right, abs_one, mul_one]; exact this
    have q := (p.trans (add_le_add h2 h3)).trans h1
    have e := wl2_sq Y0 onn (fun x => fth γ ts lam 4 x - bt 4 x)
    calc P2.E4 rW l (P2.uOf (fth γ ts lam) bt) = wl2 (P2.om rW l) 0 (19 / 10 * l) (fun x => fth γ ts lam 4 x - bt 4 x) ^ 2 := e.symm
      _ ≤ (1e-8 : ℝ) ^ 2 := pow_le_pow_left₀ (wl2_nonneg _ _ _ _) q 2
      _ = 1e-16 := by norm_num
  · rw [show P2.Len γ π ts = L from gauge_full h G ht]; exact C.len L E.len
  · rw [show P2.Tot γ π ts = 2 * π from gauge_tot h G ht]; ring

end

/-- info: 'CWFlow.Hairclip.P2A.start_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start_norms

end CWFlow.Hairclip.P2A
