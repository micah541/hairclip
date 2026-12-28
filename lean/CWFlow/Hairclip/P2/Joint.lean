import CWFlow.Hairclip.P2.Slab4
import CWFlow.Hairclip.P2.Sup

/-!
# P2: the joints of the slabs (unit P2L1)

At a joint the base changes from `(θ̃, ℓ)` to `(θ̃′, ℓ′)` with `|ℓ′ - ℓ| ≤ ε ℓ`; the cut-off changes with it. On the cut-off zone the error is not
controlled by the energies (they carry `ζ`), so it is bounded there through the exact reflection of the flow: `θ_m(x) = e - θ_m(2ℓ_f - x)`.
`joint_jump`: one level.  `jump0`, `jump4`: `N₀²` and `N₄²`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

theorem joint_jump {P q q' θ th th' : ℝ → ℝ} {X a0 y1 κ m2 e R A K Ke d : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a0) (haX : a0 ≤ X) (hy : y1 ≤ X)
    (P0 : ∀ x ∈ Icc 0 X, 0 ≤ P x) (Pc : ContinuousOn P (Icc 0 X)) (qc : ContinuousOn q (Icc 0 X)) (qc' : ContinuousOn q' (Icc 0 X))
    (θc : Continuous θ) (tc : ContinuousOn th (Icc 0 X)) (tc' : ContinuousOn th' (Icc 0 X)) (κ0 : 0 ≤ κ) (R0 : 0 ≤ R)
    (hq : ∀ x ∈ Icc 0 X, |q' x - q x| ≤ κ) (hq0 : ∀ x ∈ Icc 0 a0, q' x = q x) (hq1 : ∀ x ∈ Icc 0 y1, q x = 1) (rf : ∀ x, θ x = e - θ (m2 - x))
    (hm : ∀ x ∈ Icc a0 X, m2 - x ∈ Icc 0 y1) (hP : ∀ x ∈ Icc a0 X, P x ≤ R ^ 2 * P (m2 - x)) (hA : wl2 P 0 X (fun x => q x * (θ x - th x)) ≤ A)
    (hK : wl2 P 0 X th ≤ K) (hKe : wl2 P 0 X (fun _ => e) ≤ Ke) (hd : wl2 P 0 X (fun x => q' x * (th x - th' x)) ≤ d) :
    wl2 P 0 X (fun x => q' x * (θ x - th' x)) ≤ wl2 P 0 X (fun x => q x * (θ x - th x)) + (d + κ * (Ke + R * (A + K) + K)) := by
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc hX
  have θc' := θc.continuousOn (s := Icc 0 X)
  have s1 : Icc a0 X ⊆ Icc 0 X := Icc_subset_Icc_left ha
  have ia : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume a0 X := fun h => (h.mono s1).intervalIntegrable_of_Icc haX
  have Pa : ∀ x ∈ Icc a0 X, 0 ≤ P x := fun x hx => P0 x (s1 hx)
  have y0 : 0 ≤ y1 := (hm X ⟨haX, le_rfl⟩).1.trans (hm X ⟨haX, le_rfl⟩).2
  have s2 : Icc 0 y1 ⊆ Icc 0 X := Icc_subset_Icc_right hy
  have iy : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 y1 := fun h => (h.mono s2).intervalIntegrable_of_Icc y0
  have Py : ∀ x ∈ Icc 0 y1, 0 ≤ P x := fun x hx => P0 x (s2 hx)
  have mono : ∀ {f : ℝ → ℝ} {B : ℝ}, ContinuousOn f (Icc 0 X) → wl2 P 0 X f ≤ B → wl2 P a0 X f ≤ B := fun hf h =>
    (wl2_mono_interval ha haX le_rfl P0 (ii (Pc.mul (hf.pow 2)))).trans h
  -- the core
  have n1 : wl2 P 0 y1 θ ≤ A + K := by
    have c1 : ContinuousOn (fun x => θ x - th x) (Icc 0 X) := θc'.sub tc
    have h1 := wl2_add_le (f := fun x => θ x - th x) (g := th) y0 Py (iy (Pc.mul (c1.pow 2))) (iy (Pc.mul (tc.pow 2))) (iy ((Pc.mul c1).mul tc))
    have e1 : (fun x => θ x - th x + th x) = θ := by funext x; ring
    rw [e1] at h1
    refine h1.trans (add_le_add ?_ ((wl2_mono_interval le_rfl y0 hy P0 (ii (Pc.mul (tc.pow 2)))).trans hK))
    refine le_trans (le_of_eq ?_) ((wl2_mono_interval le_rfl y0 hy P0 (ii (Pc.mul ((qc.mul c1).pow 2)))).trans hA)
    unfold wl2
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le y0] at hx
    simp only [Pi.mul_apply, hq1 x hx, one_mul]
  have AK : 0 ≤ A + K := (wl2_nonneg _ _ _ _).trans n1
  -- the zone by reflection
  have n2 : wl2 P a0 X (fun x => θ (m2 - x)) ≤ R * (A + K) := by
    have cr : ContinuousOn (fun x => θ (m2 - x)) (Icc 0 X) := (θc.comp (continuous_const.sub continuous_id)).continuousOn
    refine wl2_le_of_sq_le (mul_nonneg R0 AK) ?_
    have mp : MapsTo (fun x => m2 - x) (Icc a0 X) (Icc 0 X) := fun x hx => s2 (hm x hx)
    have cP : ContinuousOn (fun x => P (m2 - x)) (Icc a0 X) := Pc.comp (by fun_prop) mp
    have h1 : ∫ x in a0..X, P x * θ (m2 - x) ^ 2 ≤ ∫ x in a0..X, R ^ 2 * (P (m2 - x) * θ (m2 - x) ^ 2) :=
      intervalIntegral.integral_mono_on haX (ia (Pc.mul (cr.pow 2))) (((cP.mul ((cr.mono s1).pow 2)).const_mul _).intervalIntegrable_of_Icc haX)
        fun x hx => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hP x hx) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun y => P y * θ y ^ 2) m2] at h1
    have h2 : ∫ y in (m2 - X)..(m2 - a0), P y * θ y ^ 2 ≤ ∫ y in (0 : ℝ)..y1, P y * θ y ^ 2 := by
      refine intervalIntegral.integral_mono_interval (hm X ⟨haX, le_rfl⟩).1 (by linarith) (hm a0 ⟨le_rfl, haX⟩).2 ?_ (iy (Pc.mul (θc'.pow 2)))
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => mul_nonneg (Py x (Ioc_subset_Icc_self hx)) (sq_nonneg _))
    have h3 := (wl2_le_iff_sq_le y0 Py AK).1 n1
    calc _ ≤ _ := h1
      _ ≤ R ^ 2 * (A + K) ^ 2 := mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
      _ = _ := by ring
  have n3 : wl2 P a0 X (fun x => θ x - th x) ≤ Ke + R * (A + K) + K := by
    have c1 : ContinuousOn (fun x => -1 * θ (m2 - x)) (Icc 0 X) := (θc.comp (continuous_const.sub continuous_id)).continuousOn.const_mul (-1)
    have c0 : ContinuousOn (fun _ : ℝ => e) (Icc 0 X) := continuousOn_const
    have c2 : ContinuousOn (fun x => -1 * th x) (Icc 0 X) := tc.const_mul (-1)
    have h1 := wl2_add_le (f := fun _ => e) (g := fun x => -1 * θ (m2 - x)) haX Pa (ia (Pc.mul (c0.pow 2))) (ia (Pc.mul (c1.pow 2))) (ia ((Pc.mul c0).mul c1))
    have h2 := wl2_add_le (f := fun x => e + -1 * θ (m2 - x)) (g := fun x => -1 * th x) haX Pa (ia (Pc.mul ((c0.add c1).pow 2))) (ia (Pc.mul (c2.pow 2)))
      (ia ((Pc.mul (c0.add c1)).mul c2))
    have e1 : (fun x => e + -1 * θ (m2 - x) + -1 * th x) = fun x => θ x - th x := by funext x; rw [rf x]; ring
    rw [e1, wl2_const_mul] at h2
    rw [wl2_const_mul] at h1
    simp only [abs_neg, abs_one, one_mul] at h1 h2
    linarith [mono c0 hKe, mono tc hK]
  have n4 : wl2 P 0 X (fun x => (q' x - q x) * (θ x - th x)) ≤ κ * (Ke + R * (A + K) + K) := by
    have c1 : ContinuousOn (fun x => θ x - th x) (Icc 0 X) := θc'.sub tc
    have cd : ContinuousOn (fun x => (q' x - q x) * (θ x - th x)) (Icc 0 X) := (qc'.sub qc).mul c1
    have z : wl2 P 0 X (fun x => (q' x - q x) * (θ x - th x)) = wl2 P a0 X (fun x => (q' x - q x) * (θ x - th x)) := by
      unfold wl2
      have h0 : ∫ x in (0 : ℝ)..a0, P x * ((q' x - q x) * (θ x - th x)) ^ 2 = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [uIcc_of_le ha] at hx; simp only [hq0 x hx]; ring]
        simp
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (((Pc.mul (cd.pow 2)).mono (Icc_subset_Icc_right haX)).intervalIntegrable_of_Icc ha) (ia (Pc.mul (cd.pow 2)))
      dsimp only [Pi.mul_apply, Pi.pow_apply] at h1
      rw [← h1, h0, zero_add]
    rw [z]
    refine (wl2_le_mul_of_abs_le (g := fun x => θ x - th x) haX Pa κ0 (fun x hx => ?_) (ia (Pc.mul (cd.pow 2))) (ia (Pc.mul (c1.pow 2)))).trans
      (mul_le_mul_of_nonneg_left n3 κ0)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hq x (s1 hx)) (abs_nonneg _)
  have c1 : ContinuousOn (fun x => θ x - th x) (Icc 0 X) := θc'.sub tc
  have b1 := qc.mul c1
  have b2 : ContinuousOn (fun x => q' x * (th x - th' x)) (Icc 0 X) := qc'.mul (tc.sub tc')
  have b3 : ContinuousOn (fun x => (q' x - q x) * (θ x - th x)) (Icc 0 X) := (qc'.sub qc).mul c1
  have h1 := wl2_add_le (f := fun x => q' x * (th x - th' x)) (g := fun x => (q' x - q x) * (θ x - th x)) hX P0 (ii (Pc.mul (b2.pow 2)))
    (ii (Pc.mul (b3.pow 2))) (ii ((Pc.mul b2).mul b3))
  have h2 := wl2_add_le (f := fun x => q x * (θ x - th x)) (g := fun x => q' x * (th x - th' x) + (q' x - q x) * (θ x - th x)) hX P0
    (ii (Pc.mul (b1.pow 2))) (ii (Pc.mul ((b2.add b3).pow 2))) (ii ((Pc.mul b1).mul (b2.add b3)))
  have e1 : (fun x => q x * (θ x - th x) + (q' x * (th x - th' x) + (q' x - q x) * (θ x - th x))) = fun x => q' x * (θ x - th' x) := by funext x; ring
  rw [e1] at h2
  linarith

/-- The cut-off depends on `ℓ` in a Lipschitz way. -/
theorem zP_lip (x y : ℝ) : |zP x - zP y| ≤ 15 / 7 * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := zP) (f' := zP1) (s := univ) (C := 15 / 7) (x := y) (y := x)
    (fun z _ => (zP_der z).hasDerivWithinAt) (fun z _ => ?_) convex_univ trivial trivial
  · simpa [Real.norm_eq_abs] using h
  · have a := LemmaO.sstep1_nonneg ((z - 51 / 50) / (22 / 25))
    have b := LemmaO.sstep1_le ((z - 51 / 50) / (22 / 25))
    unfold LemmaO.S1 at b
    unfold zP1
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num)]
    linarith

theorem cz_diff {l l' ε x : ℝ} (hl : 0 < l) (hl' : 0 < l') (e0 : 0 ≤ ε) (h : |l' - l| ≤ ε * l) (hx0 : 0 ≤ x) (hx : x ≤ 2 * l') :
    |cz l' x - cz l x| ≤ 5 * ε := by
  refine (zP_lip _ _).trans ?_
  have e : x / l' - x / l = -(x / l' * ((l' - l) / l)) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hx0 hl'.le), abs_div, abs_of_pos hl]
  have h1 : x / l' ≤ 2 := (div_le_iff₀ hl').2 hx
  have h2 : |l' - l| / l ≤ ε := (div_le_iff₀ hl).2 h
  have := mul_le_mul h1 h2 (by positivity) (by norm_num)
  linarith

theorem cz_diff4 {l l' ε x : ℝ} (hl : 0 < l) (hl' : 0 < l') (e0 : 0 ≤ ε) (h : |l' - l| ≤ ε * l) (hx0 : 0 ≤ x) (hx : x ≤ 2 * l') :
    |cz l' x ^ 4 - cz l x ^ 4| ≤ 20 * ε := by
  have h1 := cz_diff hl hl' e0 h hx0 hx
  have a0 := cz_nonneg l' x
  have a1 := cz_le_one l' x
  have b0 := cz_nonneg l x
  have b1 := cz_le_one l x
  have e : cz l' x ^ 4 - cz l x ^ 4 = (cz l' x - cz l x) * (cz l' x ^ 3 + cz l' x ^ 2 * cz l x + cz l' x * cz l x ^ 2 + cz l x ^ 3) := by ring
  have s0 : 0 ≤ cz l' x ^ 3 + cz l' x ^ 2 * cz l x + cz l' x * cz l x ^ 2 + cz l x ^ 3 := by positivity
  have s4 : cz l' x ^ 3 + cz l' x ^ 2 * cz l x + cz l' x * cz l x ^ 2 + cz l x ^ 3 ≤ 4 := by
    have p : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun h1 h2 h3 h4 => mul_le_one₀ h2 h3 h4
    have c1 := pow_le_one₀ (n := 3) a0 a1
    have c2 := pow_le_one₀ (n := 3) b0 b1
    have c3 := p (pow_nonneg a0 2) (pow_le_one₀ a0 a1) b0 b1
    have c4 := p a0 a1 (pow_nonneg b0 2) (pow_le_one₀ b0 b1)
    linarith
  rw [e, abs_mul, abs_of_nonneg s0]
  have := mul_le_mul h1 s4 s0 (by positivity : (0 : ℝ) ≤ 5 * ε)
  linarith

/-- **Joint** of two slabs at one time: lengths equal up to `ε`, close angles; norms on `[0, X]`, `X = 1.9 max(ℓ, ℓ′)`, without cut-off
(`K0`, `K4` may be very generous: they are multiplied by `20 ε 2²⁰`). `D0`, `D4` are the resulting jumps of `N₀`, `N₄`. -/
structure JointCert (r : ℝ → ℝ) (th th' : ℕ → ℝ → ℝ) (l0 l' W ε A0 A4 E d0' d4' K0' K4' Ke' D0' D4' : ℝ) : Prop where
  e0 : 0 ≤ ε
  e1 : ε ≤ W / 8
  l : |l' - l0| ≤ ε * l0
  d0 : wl2 (wA r) 0 (19 / 10 * max l0 l') (fun x => th 0 x - th' 0 x) ≤ d0'
  d4 : wl2 (fun x => wA r x * (sg x ^ 4 * cz l' x ^ 8)) 0 (19 / 10 * max l0 l') (fun x => th 4 x - th' 4 x) ≤ d4'
  K0 : wl2 (wA r) 0 (19 / 10 * max l0 l') (th 0) ≤ K0'
  K4 : wl2 (fun x => wA r x * sg x ^ 4) 0 (19 / 10 * max l0 l') (th 4) ≤ K4'
  Ke : wl2 (wA r) 0 (19 / 10 * max l0 l') (fun _ => 2 * E) ≤ Ke'
  D0 : d0' + 5 * ε * (Ke' + 1 * (A0 + K0') + K0') ≤ D0'
  D4 : d4' + 20 * ε * (0 + 2 ^ 20 * (A4 + K4') + K4') ≤ D4'

theorem sq_step {N N' D A : ℝ} (h0 : 0 ≤ N) (h0' : 0 ≤ N') (hD : 0 ≤ D) (h : N' ≤ N + D) (hA : N ≤ A) : N' ^ 2 ≤ N ^ 2 + (2 * A * D + D ^ 2) := by
  have a := pow_le_pow_left₀ h0' h 2
  have b := mul_le_mul_of_nonneg_right hA hD
  linarith

section
variable {r ph ph1 : ℝ → ℝ} {X X' l l' lf W ε A0 A4 E d0 d4 K0 K4 Ke D0 D4 : ℝ} {θ th th' : ℕ → ℝ → ℝ}

/-- **The jumps of `N₀²`, `N₄²`.** -/
theorem jumps (hW : WgtOK r ph ph1) (hl : 0 < l) (hl' : 0 < l') (h1 : 19 / 10 * max l l' ≤ X) (h1' : 19 / 10 * max l l' ≤ X') (hθ : JetR 6 θ)
    (hb : Jet 5 X th) (hb' : Jet 5 X' th') (rf : ∀ x, θ 0 (2 * lf - x) = 2 * E - θ 0 x) (hW1 : W ≤ 1 / 100) (hlf : |lf - l| ≤ W / 2 * l)
    (hJ : JointCert r th th' l l' W ε A0 A4 E d0 d4 K0 K4 Ke D0 D4) (a0 : 0 ≤ A0) (a4 : 0 ≤ A4) (i0 : EN r 0 l (uOf θ th) ≤ A0 ^ 2)
    (i4 : E4 r l (uOf θ th) ≤ A4 ^ 2) (j0 : 0 ≤ D0) (j4 : 0 ≤ D4) :
    EN r 0 l' (uOf θ th') ≤ EN r 0 l (uOf θ th) + (2 * A0 * D0 + D0 ^ 2) ∧
      E4 r l' (uOf θ th') ≤ E4 r l (uOf θ th) + (2 * A4 * D4 + D4 ^ 2) := by
  set Y := 19 / 10 * max l l' with hY
  have m1 : l ≤ max l l' := le_max_left _ _
  have m2 : l' ≤ max l l' := le_max_right _ _
  have hYl : 19 / 10 * l ≤ Y := by linarith
  have hYl' : 19 / 10 * l' ≤ Y := by linarith
  have Y0 : 0 ≤ Y := le_trans (by positivity) hYl
  have ee := hJ.e0
  have e1 := hJ.e1
  have hll := abs_le.1 hJ.l
  have el : ε * l ≤ 1 / 800 * l := mul_le_mul_of_nonneg_right (by linarith) hl.le
  have Wl : W / 2 * l ≤ 1 / 200 * l := mul_le_mul_of_nonneg_right (by linarith) hl.le
  have hYu : Y ≤ 191 / 100 * l := by
    have : max l l' ≤ 801 / 800 * l := max_le (by linarith) (by linarith [hll.2])
    linarith
  have hY2 : ∀ x ∈ Icc 0 Y, x ≤ 2 * l' := fun x hx => by linarith [hx.2, hll.1]
  have hf := abs_le.1 hlf
  set a := 101 / 100 * l with ha
  have ha0 : 0 ≤ a := by positivity
  have haY : a ≤ Y := by linarith
  have hyY : 51 / 50 * l ≤ Y := by linarith
  have hm : ∀ x ∈ Icc a Y, 2 * lf - x ∈ Icc 0 (51 / 50 * l) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have wc : ContinuousOn (wA r) (Icc 0 Y) := (hW.log Y).wgt.cont
  have wn : ∀ x, 0 ≤ wA r x := fun x => sq_nonneg _
  have sc := sg_cont
  have zc : ∀ l, Continuous (cz l) := fun l => continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have z1 := zc l
  have z2 := zc l'
  have tb : ∀ j ≤ 5, ContinuousOn (th j) (Icc 0 Y) := fun j hj => (hb.cont hj).mono (Icc_subset_Icc_right h1)
  have tb' : ∀ j ≤ 5, ContinuousOn (th' j) (Icc 0 Y) := fun j hj => (hb'.cont hj).mono (Icc_subset_Icc_right h1')
  have tθ : ∀ j ≤ 6, Continuous (θ j) := fun j hj => hθ.cont hj
  have q0 : ∀ x ∈ Icc 0 a, cz l' x = cz l x := fun x hx => by
    rw [cz_one hl (by linarith [hx.2]), cz_one hl' (by linarith [hx.2, hll.1])]
  -- decreasing weight at the reflected point
  have wr : ∀ x ∈ Icc a Y, wA r x ≤ wA r (2 * lf - x) := fun x hx => hW.anti (hm x hx).1 (show (0 : ℝ) ≤ x by linarith [hx.1]) (by linarith [hx.1])
  have sr : ∀ x ∈ Icc a Y, sg x ≤ 1024 * sg (2 * lf - x) := fun x hx => by
    have h4 : (0 : ℝ) ≤ x := by linarith [hx.1]
    have h5 : x ≤ 32 * (2 * lf - x) := by linarith [hx.2]
    have h7 := pow_le_pow_left₀ h4 h5 2
    unfold sg; linarith
  constructor
  · have eN : ∀ {l0 : ℝ} {g : ℕ → ℝ → ℝ} {Z : ℝ}, 0 < l0 → 19 / 10 * l0 ≤ Y → Y ≤ Z → Jet 5 Z g →
        EN r 0 l0 (uOf θ g) = wl2 (wA r) 0 Y (fun x => cz l0 x * (θ 0 x - g 0 x)) ^ 2 := fun {l0 g Z} h0 h2 h3 hg => by
      rw [EN_ext hW h0 h2 (Jet.sub' hθ ⟨fun j hj => hg.der j (by omega), hg.cont (by norm_num)⟩ (by norm_num : 2 ≤ 6) h3) (by norm_num), wl2_sq Y0 fun x _ => wn x]
      rfl
    rw [eN hl hYl h1 hb] at i0 ⊢
    rw [eN hl' hYl' h1' hb']
    have hA := (abs_le_of_sq_le_sq' i0 a0).2
    have hd : wl2 (wA r) 0 Y (fun x => cz l' x * (th 0 x - th' 0 x)) ≤ d0 := by
      have c := (tb 0 (by norm_num)).sub (tb' 0 (by norm_num))
      refine le_trans (wl2_le_of_abs_le Y0 (fun x _ => wn x) (fun x _ => ?_) ((wc.mul ((z2.continuousOn.mul c).pow 2)).intervalIntegrable_of_Icc Y0)
        ((wc.mul (c.pow 2)).intervalIntegrable_of_Icc Y0)) hJ.d0
      rw [abs_mul, abs_of_nonneg (cz_nonneg l' x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (cz_le_one l' x)
    have key := joint_jump (P := wA r) (q := cz l) (q' := cz l') (θ := θ 0) (th := th 0) (th' := th' 0) (a0 := a) (y1 := 51 / 50 * l) (κ := 5 * ε) (m2 := 2 * lf)
      (e := 2 * E) (R := 1) Y0 ha0 haY hyY (fun x _ => wn x) wc z1.continuousOn z2.continuousOn (tθ 0 (by norm_num)) (tb 0 (by norm_num)) (tb' 0 (by norm_num))
      (by positivity) zero_le_one (fun x hx => cz_diff hl hl' ee hJ.l hx.1 (hY2 x hx)) q0 (fun x hx => cz_one hl hx.2) (fun x => by linarith [rf x]) hm
      (fun x hx => by rw [one_pow, one_mul]; exact wr x hx) hA hJ.K0 hJ.Ke hd
    exact sq_step (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) j0 (key.trans (add_le_add le_rfl hJ.D0)) hA
  · have Pn : ∀ x, 0 ≤ wA r x * sg x ^ 4 := fun x => mul_nonneg (wn x) (pow_nonneg (sg_pos x).le _)
    have Pc : ContinuousOn (fun x => wA r x * sg x ^ 4) (Icc 0 Y) := wc.mul (sc.pow 4).continuousOn
    have eN : ∀ {l0 : ℝ} {g : ℕ → ℝ → ℝ}, 0 < l0 → 19 / 10 * l0 ≤ Y → ContinuousOn (g 4) (Icc 0 Y) →
        E4 r l0 (uOf θ g) = wl2 (fun x => wA r x * sg x ^ 4) 0 Y (fun x => cz l0 x ^ 4 * (θ 4 x - g 4 x)) ^ 2 := fun {l0 g} h0 h2 hg => by
      have z0 := zc l0
      have t4 := tθ 4 (by norm_num)
      rw [wl2_sq Y0 fun x _ => Pn x, int_ext (X := 19 / 10 * l0) (by positivity) h2 (by fun_prop) fun x hx => by rw [cz_zero h0 hx.1]; ring]
      unfold E4
      exact intervalIntegral.integral_congr fun x _ => by simp only [om, uOf]; ring
    rw [eN hl hYl (tb 4 (by norm_num))] at i4 ⊢
    rw [eN hl' hYl' (tb' 4 (by norm_num))]
    have hA := (abs_le_of_sq_le_sq' i4 a4).2
    have hd : wl2 (fun x => wA r x * sg x ^ 4) 0 Y (fun x => cz l' x ^ 4 * (th 4 x - th' 4 x)) ≤ d4 := by
      refine le_trans (le_of_eq ?_) hJ.d4
      unfold wl2; congr 1
      exact intervalIntegral.integral_congr fun x _ => by ring
    have r4 : ∀ x, HasDerivAt (θ 0) (θ 1 x) x := fun x => hθ.der 0 (by norm_num) x
    have rf4 : ∀ x, θ 4 x = 0 - θ 4 (2 * lf - x) := by
      have st : ∀ (j : ℕ) (_ : j < 6) (s e : ℝ), (∀ x, θ j (2 * lf - x) = e - s * θ j x) → ∀ x, θ (j + 1) (2 * lf - x) = 0 - -s * θ (j + 1) x := by
        intro j hj s e h x
        have d1 : HasDerivAt (fun x => θ j (2 * lf - x)) (-θ (j + 1) (2 * lf - x)) x := by
          have := HasDerivAt.comp x (hθ.der j hj (2 * lf - x)) ((hasDerivAt_id x).const_sub (2 * lf))
          exact this.congr_deriv (by ring)
        have d2 : HasDerivAt (fun x => θ j (2 * lf - x)) (-(s * θ (j + 1) x)) x := by
          rw [funext h]; exact ((hθ.der j hj x).const_mul s).const_sub e
        linarith [d1.unique d2]
      have s1 := st 0 (by norm_num) 1 (2 * E) fun x => by rw [rf x]; ring
      have s2 := st 1 (by norm_num) _ _ s1
      have s3 := st 2 (by norm_num) _ _ s2
      have s4 := st 3 (by norm_num) _ _ s3
      intro x; linarith [s4 x]
    have key := joint_jump (P := fun x => wA r x * sg x ^ 4) (q := fun x => cz l x ^ 4) (q' := fun x => cz l' x ^ 4) (θ := θ 4) (th := th 4) (th' := th' 4)
      (a0 := a) (y1 := 51 / 50 * l) (κ := 20 * ε) (m2 := 2 * lf) (e := 0) (R := 2 ^ 20) (Ke := 0) Y0 ha0 haY hyY (fun x _ => Pn x) Pc
      (z1.pow 4).continuousOn (z2.pow 4).continuousOn (tθ 4 (by norm_num)) (tb 4 (by norm_num)) (tb' 4 (by norm_num)) (by positivity) (by positivity)
      (fun x hx => cz_diff4 hl hl' ee hJ.l hx.1 (hY2 x hx)) (fun x hx => by rw [q0 x hx]) (fun x hx => by rw [cz_one hl hx.2, one_pow]) rf4 hm
      (fun x hx => by
        have a1 := pow_le_pow_left₀ (sg_pos x).le (sr x hx) 4
        have a2 := mul_le_mul (wr x hx) a1 (pow_nonneg (sg_pos x).le _) (wn _)
        refine a2.trans (le_of_eq ?_); ring) hA hJ.K4 (by simp [wl2]) hd
    exact sq_step (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) j4 (key.trans (add_le_add le_rfl hJ.D4)) hA

end

/-- info: 'CWFlow.Hairclip.P2.jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jumps

end CWFlow.Hairclip.P2
