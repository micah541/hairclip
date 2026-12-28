import CWFlow.Hairclip.P2.Sup

/-!
# P2: from the box to the a priori sizes (unit P2L1; the step "Box ⟹ `At0`, `At4`" of the first-touch argument)

`SupCert` is a finite list of statements about the base, the weight, the cut-off and three explicit majorants `U 1, U 2, U 3` at one time.
No solution `u` occurs in it.  `boot`: if `N₀ ≤ A₀`, `N₄ ≤ A₄`, `|ℓ - ℓ̃| ≤ W ℓ̃`, `|θ_e - θ̃_e| ≤ d_e` then
`|u′| ≤ U 1`, `|u″| ≤ U 2`, `ζ⁴ |u‴| ≤ U 3` on `[0, 1.9 ℓ̃]`, the zone data `Far0` hold and `|ℓ - ℓ̃| < W/2 ℓ̃`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- Numbers of the bootstrap. -/
structure Maj where
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  κ1 : ℝ
  κ2 : ℝ
  κ3 : ℝ
  A0 : ℝ
  A1 : ℝ
  A2 : ℝ
  A3 : ℝ
  A4 : ℝ
  W : ℝ
  de : ℝ
  μb : ℝ
  Λb : ℝ
  κm : ℝ
  Gm : ℝ
  q1 : ℝ
  q2 : ℝ

/-- Number inequalities of the chain. -/
structure Maj.OK (J : Maj) : Prop where
  s1 : 0 ≤ J.s1
  s2 : 0 ≤ J.s2
  s3 : 0 ≤ J.s3
  κ1 : 0 ≤ J.κ1
  κ2 : 0 ≤ J.κ2
  κ3 : 0 ≤ J.κ3
  A0 : 0 < J.A0
  A1 : 0 < J.A1
  A2 : 0 < J.A2
  A3 : 0 < J.A3
  A4 : 0 < J.A4
  S1 : J.A0 * J.A2 + J.s1 * J.A0 * J.A1 < J.A1 ^ 2
  S2 : J.A1 * J.A3 + J.s2 * J.A1 * J.A2 < J.A2 ^ 2
  S3 : J.A2 * J.A4 + J.s3 * J.A2 * J.A3 < J.A3 ^ 2
  W0 : 0 < J.W
  W1 : J.W ≤ 1 / 100
  μ0 : 0 ≤ J.μb
  κ0 : 0 < J.κm

/-- **Certificate of the majorants** at one time. `k_m = th (m+1)`. -/
structure SupCert (J : Maj) (r ph : ℝ → ℝ) (th : ℕ → ℝ → ℝ) (l : ℝ) (ks : ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  wt : WtN J.s1 J.s2 J.s3 J.κ1 J.κ2 J.κ3 ph l
  U0 : ∀ a x, 0 ≤ U a x
  c1 : ∀ x ∈ Icc 0 (51 / 50 * l), J.κ1 * J.A1 ^ 2 + 2 * (J.A1 * J.A2) ≤ wA r x * sg x ^ 1 * √(sg x) * U 1 x ^ 2
  c2 : ∀ x ∈ Icc 0 (51 / 50 * l), J.κ2 * J.A2 ^ 2 + 2 * (J.A2 * J.A3) ≤ wA r x * sg x ^ 2 * √(sg x) * U 2 x ^ 2
  c3 : ∀ x ∈ Icc 0 (19 / 10 * l), J.κ3 * J.A3 ^ 2 + 2 * (J.A3 * J.A4) ≤ wA r x * sg x ^ 3 * √(sg x) * U 3 x ^ 2
  μ : 2 / l * J.A0 ^ 2 + 2 * (J.A0 * J.A1) ≤ wA r l * J.μb ^ 2
  Λ : LamD (wA r l) J.μb J.de ≤ J.Λb
  z1 : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), U 1 (2 * l - x) + hhOf (wA r l) J.κm ks 1 x * J.Λb ≤ U 1 x
  z2 : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), U 2 (2 * l - x) + hhOf (wA r l) J.κm ks 2 x * J.Λb ≤ U 2 x
  hκ : ∀ y, |y - l| ≤ J.W * l → J.κm + U 1 y ≤ |th 1 y|
  hks : ∀ m ≤ 2, ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), ∀ y, |y - (2 * l - x)| ≤ 2 * (J.W * l) → |th (m + 1) y| + U (m + 1) y ≤ ks m x
  pos : J.de + J.μb < J.κm * (J.W / 2 * l)

theorem abs_le_of_mul_sq {q M a b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h1 : q * a ^ 2 ≤ M) (h2 : M ≤ q * b ^ 2) : |a| ≤ b := by
  have h : a ^ 2 ≤ b ^ 2 := le_of_mul_le_mul_left (h1.trans h2) hq
  exact abs_le_of_sq_le_sq h hb

/-- **Box ⟹ sizes.** -/
theorem boot {J : Maj} (hJ : J.OK) {r ph ph1 : ℝ → ℝ} (hW : WgtOK r ph ph1) {θ th : ℕ → ℝ → ℝ} {l lf X E Eb : ℝ} {ks U : ℕ → ℝ → ℝ} (hl : 0 < l)
    (hX : 19 / 10 * l ≤ X) (hX2 : X ≤ 2 * l) (hC : SupCert J r ph th l ks U) (hθ : JetR 6 θ) (hb : Jet 5 X th)
    (rf : ∀ x, θ 0 (2 * lf - x) = 2 * E - θ 0 x) (rb : ∀ x ∈ Icc (2 * l - X) X, th 0 (2 * l - x) = 2 * Eb - th 0 x)
    (p0 : θ 0 0 = 0) (p2 : θ 2 0 = 0) (q0 : th 0 0 = 0) (q2 : th 2 0 = 0)
    (i0 : EN r 0 l (uOf θ th) ≤ J.A0 ^ 2) (i4 : E4 r l (uOf θ th) ≤ J.A4 ^ 2) (hlf : |lf - l| ≤ J.W * l) (hde : |E - Eb| ≤ J.de) :
    (∀ x ∈ Icc 0 (19 / 10 * l), |uOf θ th 1 x| ≤ U 1 x ∧ |uOf θ th 2 x| ≤ U 2 x ∧ cz l x ^ 4 * |uOf θ th 3 x| ≤ U 3 x) ∧
      Far0 θ l lf J.κm ks ∧ |lf - l| < J.W / 2 * l ∧ Mid r l (uOf θ th) J.A1 J.A2 J.A3 := by
  have Y0 : 0 ≤ 19 / 10 * l := by positivity
  have wp : ∀ x, 0 < wA r x := fun x => by have := hW.pos x; unfold wA; positivity
  have ju : Jet 5 (19 / 10 * l) (uOf θ th) := Jet.sub' hθ hb (by norm_num) hX
  have sb := fun x hx => sup_bounds (x := x) hW hl hC.wt hJ.s1 hJ.s2 hJ.s3 hJ.κ1 hJ.κ2 hJ.κ3 (u := uOf θ th)
    ⟨fun j hj => ju.der j (by omega), ju.cont (by norm_num)⟩ (by simp [uOf, p0, q0]) (by simp [uOf, p2, q2]) hJ.A0 hJ.A1 hJ.A2 hJ.A3 hJ.A4
    hJ.S1 hJ.S2 hJ.S3 i0 i4 hx
  have qp : ∀ a x, 0 < wA r x * sg x ^ a * √(sg x) := fun a x => mul_pos (mul_pos (wp x) (pow_pos (sg_pos x) _)) (Real.sqrt_pos.2 (sg_pos x))
  -- the core
  have core : ∀ x ∈ Icc 0 (51 / 50 * l), |uOf θ th 1 x| ≤ U 1 x ∧ |uOf θ th 2 x| ≤ U 2 x := fun x hx => by
    obtain ⟨h1, h2, -, -⟩ := sb x ⟨hx.1, hx.2.trans (by linarith)⟩
    simp only [Qn, cz_one hl hx.2, one_pow, mul_one] at h1 h2
    exact ⟨abs_le_of_mul_sq (qp 1 x) (hC.U0 1 x) h1 (hC.c1 x hx), abs_le_of_mul_sq (qp 2 x) (hC.U0 2 x) h2 (hC.c2 x hx)⟩
  have b3 : ∀ x ∈ Icc 0 (19 / 10 * l), cz l x ^ 4 * |uOf θ th 3 x| ≤ U 3 x := fun x hx => by
    obtain ⟨-, -, h3, -⟩ := sb x hx
    have := abs_le_of_mul_sq (a := cz l x ^ 4 * uOf θ th 3 x) (qp 3 x) (hC.U0 3 x) (le_trans (le_of_eq (by unfold Qn; ring)) h3) (hC.c3 x hx)
    rwa [abs_mul, abs_of_nonneg (pow_nonneg (cz_nonneg l x) 4)] at this
  -- the value at the far tip
  have hμ : |uOf θ th 0 l| ≤ J.μb := by
    have s3 : Icc 0 l ⊆ Icc 0 (19 / 10 * l) := Icc_subset_Icc_right (by linarith)
    have hw := hW.log (19 / 10 * l)
    have wc := hw.wgt.cont
    have ev := end_value hl (wc.mono s3) (fun x _ => (wp x).le) (fun x hx => hW.anti (show (0 : ℝ) ≤ x by linarith [hx.1]) hl.le hx.2)
      (fun x hx => ju.der 0 (by norm_num) x (s3 hx)) ((ju.cont (j := 1) (by norm_num)).mono s3)
    have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
    have sc := sg_cont
    have uc : ∀ j ≤ 5, ContinuousOn (uOf θ th j) (Icc 0 (19 / 10 * l)) := fun j hj => ju.cont hj
    have ii : ∀ {f : ℝ → ℝ} {b : ℝ}, 0 ≤ b → ContinuousOn f (Icc 0 b) → IntervalIntegrable f volume 0 b := fun h0 h => h.intervalIntegrable_of_Icc h0
    have n0 : wl2 (wA r) 0 l (uOf θ th 0) ≤ J.A0 := by
      refine wl2_le_of_sq_le hJ.A0.le (le_trans ?_ i0)
      unfold EN
      rw [wl2_sq Y0 (fun x _ => (wp x).le)]
      have u0 := uc 0 (by norm_num)
      have cv : ContinuousOn (fun x => wA r x * vOf l (uOf θ th) 0 x ^ 2) (Icc 0 (19 / 10 * l)) := by
        show ContinuousOn (fun x => wA r x * (cz l x * uOf θ th 0 x) ^ 2) _
        fun_prop
      refine le_trans (intervalIntegral.integral_mono_on hl.le (ii hl.le ((wc.mul (u0.pow 2)).mono s3)) (ii hl.le (cv.mono s3)) fun x hx => ?_)
        (intervalIntegral.integral_mono_interval le_rfl hl.le (by linarith) (Eventually.of_forall fun x => mul_nonneg (wp x).le (sq_nonneg _)) (ii Y0 cv))
      have : vOf l (uOf θ th) 0 x = uOf θ th 0 x := by simp [vOf, zjet, cz_one hl (hx.2.trans (by linarith) : x ≤ 51 / 50 * l)]
      rw [this]
    have n1 : wl2 (wA r) 0 l (uOf θ th 1) ≤ J.A1 := by
      refine le_trans ?_ (sb 0 ⟨le_rfl, Y0⟩).2.2.2.1
      refine wl2_le_of_sq_le (wl2_nonneg _ _ _ _) ?_
      have pnn : ∀ x, 0 ≤ pn r l 1 4 x := fun x => mul_nonneg (wp x).le (mul_nonneg (pow_nonneg (sg_pos x).le _) (pow_nonneg (cz_nonneg l x) _))
      rw [wl2_sq Y0 (fun x _ => pnn x)]
      have u1 := uc 1 (by norm_num)
      have cv : ContinuousOn (fun x => pn r l 1 4 x * uOf θ th 1 x ^ 2) (Icc 0 (19 / 10 * l)) := by unfold pn; fun_prop
      refine le_trans (intervalIntegral.integral_mono_on hl.le (ii hl.le ((wc.mul (u1.pow 2)).mono s3)) (ii hl.le (cv.mono s3)) fun x hx => ?_)
        (intervalIntegral.integral_mono_interval le_rfl hl.le (by linarith) (Eventually.of_forall fun x => mul_nonneg (pnn x) (sq_nonneg _)) (ii Y0 cv))
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : pn r l 1 4 x = wA r x * sg x := by simp [pn, cz_one hl (hx.2.trans (by linarith) : x ≤ 51 / 50 * l)]
      rw [e]
      exact le_mul_of_one_le_right (wp x).le (by unfold sg; have := sq_nonneg x; linarith)
    have a0 := wl2_nonneg (wA r) 0 l (uOf θ th 0)
    have a1 := wl2_nonneg (wA r) 0 l (uOf θ th 1)
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 n0 2) (by positivity : 0 ≤ 2 / l)
    have h2 := mul_le_mul n0 n1 a1 hJ.A0.le
    exact abs_le_of_mul_sq (wp l) hJ.μ0 (ev.trans (by linarith)) hC.μ
  have W0 := hJ.W0
  have W1 : J.W * l ≤ 1 / 100 * l := mul_le_mul_of_nonneg_right hJ.W1 hl.le
  have hF : Far0 θ l lf J.κm ks := by
    refine ⟨hJ.κ0, fun y hy => ?_, fun m hm x hx y hy => ?_⟩
    · have hy' := hy.trans hlf
      have ha := abs_le.1 hy'
      have h1 := hC.hκ y hy'
      have h2 := (core y ⟨by linarith, by linarith⟩).1
      have h3 : |th 1 y| ≤ |θ 1 y| + |uOf θ th 1 y| := by
        have e : th 1 y = θ 1 y - uOf θ th 1 y := by unfold uOf; ring
        rw [e]; exact abs_sub _ _
      linarith
    · have hy' := hy.trans (mul_le_mul_of_nonneg_left hlf (by norm_num : (0 : ℝ) ≤ 2))
      have ha := abs_le.1 hy'
      have hyI : y ∈ Icc 0 (51 / 50 * l) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hC.hks m hm x hx y hy'
      have h2 : |uOf θ th (m + 1) y| ≤ U (m + 1) y := by
        interval_cases m
        · exact (core y hyI).1
        · exact (core y hyI).2
        · have := b3 y ⟨hyI.1, hyI.2.trans (by linarith)⟩
          rwa [cz_one hl hyI.2, one_pow, one_mul] at this
      have h3 : |θ (m + 1) y| ≤ |th (m + 1) y| + |uOf θ th (m + 1) y| := by
        have e : θ (m + 1) y = th (m + 1) y + uOf θ th (m + 1) y := by unfold uOf; ring
        rw [e]; exact abs_add_le _ _
      linarith
  have hb0 : th 0 l = Eb := by have := rb l ⟨by linarith, by linarith⟩; rw [show 2 * l - l = l by ring] at this; linarith
  have tp : J.κm * |lf - l| ≤ |E - Eb| + |θ 0 l - th 0 l| := by
    rw [hb0]; exact tip_pos (g := fun _ _ => Eb) hθ rf rfl (by norm_num) hF.hκ
  have hΛ : LamD (wA r l) |uOf θ th 0 l| |E - Eb| ≤ J.Λb := by
    refine le_trans ?_ hC.Λ
    unfold LamD
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have zd := zone_data hl hX hX2 hθ hb rf rb hF (hW.pos l)
  have hh0 : ∀ m ≤ 2, ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), 0 ≤ hhOf (wA r l) J.κm ks m x := fun m hm x hx => by
    have ks0 : 0 ≤ ks m x := (abs_nonneg _).trans (hF.hks m hm x hx (2 * l - x) (by simp))
    have := hJ.κ0
    unfold hhOf
    split_ifs <;> positivity
  refine ⟨fun x hx => ⟨?_, ?_, b3 x hx⟩, hF, ?_, (sb 0 ⟨le_rfl, Y0⟩).2.2.2⟩
  · rcases le_total x (51 / 50 * l) with h | h
    · exact (core x ⟨hx.1, h⟩).1
    · have hx' : x ∈ Icc (51 / 50 * l) (19 / 10 * l) := ⟨h, hx.2⟩
      have c := (core (2 * l - x) ⟨by linarith [hx.2], by linarith⟩).1
      have := mul_le_mul_of_nonneg_left hΛ (hh0 1 (by norm_num) x hx')
      linarith [zd 1 (by norm_num) x hx', hC.z1 x hx']
  · rcases le_total x (51 / 50 * l) with h | h
    · exact (core x ⟨hx.1, h⟩).2
    · have hx' : x ∈ Icc (51 / 50 * l) (19 / 10 * l) := ⟨h, hx.2⟩
      have c := (core (2 * l - x) ⟨by linarith [hx.2], by linarith⟩).2
      have := mul_le_mul_of_nonneg_left hΛ (hh0 2 le_rfl x hx')
      linarith [zd 2 le_rfl x hx', hC.z2 x hx']
  · have h1 : J.κm * |lf - l| < J.κm * (J.W / 2 * l) := by
      refine lt_of_le_of_lt (tp.trans ?_) hC.pos
      have : |θ 0 l - th 0 l| = |uOf θ th 0 l| := rfl
      linarith
    exact lt_of_mul_lt_mul_left h1 hJ.κ0.le

/-- info: 'CWFlow.Hairclip.P2.boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boot

end CWFlow.Hairclip.P2
