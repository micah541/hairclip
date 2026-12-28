import CWFlow.Hairclip.P2.Boot

/-!
# P2: `At0` and `At4` from certificates and majorants (unit P2L1)
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- **Certificate of level 0** at one time: base, weight, cut-off, majorants. `T U x = ∫₀ˣ U 2²`. -/
structure Cert0 (C : C0) (J : Maj) (r ph ph1 : ℝ → ℝ) (th thT : ℕ → ℝ → ℝ) (l lT c t p : ℝ) (ks : ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  ric : ∃ (tR : ℝ → ℝ) (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ), RicCert (19 / 10 * l) r ph ph1 (kOf th) c C.r0 C.K tR M dM ∧
    ∀ x ∈ Icc 0 (19 / 10 * l), C.th0 ≤ tR x
  zone : Zone0 C (19 / 10 * l) (51 / 50 * l) l r ph ph1 (cz l) (cz1 l) (cz2 l) (kOf th) (hhOf (wA r l) J.κm ks)
  lam : LamNum C l (wA r l) J.de t p
  s1 : wl2 (wA r) 0 (19 / 10 * l) (fun x => ∫ y in (0 : ℝ)..x, rhoOf th thT c y) ≤ C.s1
  s2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => ph x * ∫ y in (0 : ℝ)..x, rhoOf th thT c y) ≤ C.s2
  hD : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), Qf (kOf th) x + x * (lT - c * l + Qf (kOf th) l) / l ≤ x * Qf (kOf th) l / l
  Nb : J.A0 ≤ C.Nb
  m : ∀ x ∈ Icc 0 (19 / 10 * l), U 1 x ≤ C.m
  iU : IntervalIntegrable (fun y => 2 * |th 2 y| * U 2 y + U 2 y ^ 2) volume 0 (19 / 10 * l)
  iU2 : IntervalIntegrable (fun y => U 2 y ^ 2) volume 0 (19 / 10 * l)
  rm : ∫ y in (0 : ℝ)..(19 / 10 * l), (2 * |th 2 y| * U 2 y + U 2 y ^ 2) ≤ C.rm
  f : wl2 (wA r) 0 (19 / 10 * l) (fun x => th 1 x * ∫ y in (0 : ℝ)..x, U 2 y ^ 2) ≤ C.f

/-- **Certificate of level 4** at one time. -/
structure Cert4 (C : C0) (D : C4) (J : Maj) (r ph ph1 : ℝ → ℝ) (th thT : ℕ → ℝ → ℝ) (l lT c : ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  wt : Wt4 D ph ph1 l
  kk2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * th 3 x) ≤ D.kk2
  gx : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * (x * th 5 x + 4 * th 4 x)) ≤ D.gx
  R2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * rho2Of th thT c x) ≤ D.R2
  Gm : C.K' * C.gk * J.A0 ≤ J.Gm
  g4 : ∀ x ∈ Icc 0 (19 / 10 * l), sg x * (|th 1 x| + U 1 x) ^ 2 ≤ D.g4
  g3 : ∀ x ∈ Icc 0 (19 / 10 * l), sg x * √(sg x) * ((4 * |th 1 x| + 6 * U 1 x) * (|th 2 x| + U 2 x)) ≤ D.g3
  g2 : ∀ x ∈ Icc 0 (19 / 10 * l), sg x ^ 2 * (|2 * th 2 x ^ 2 + 4 * th 1 x * th 3 x| + 4 * |th 2 x| * U 2 x + 2 * U 2 x ^ 2 + 6 * U 1 x * |th 3 x|) ≤ D.g2
  g1 : ∀ x ∈ Icc 0 (19 / 10 * l), sg x ^ 2 * (|4 * th 2 x * th 3 x + 2 * th 1 x * th 4 x| + 2 * |th 2 x| * U 3 x + 2 * U 2 x * |th 3 x|
    + 2 * U 2 x * U 3 x + U 1 x * |th 4 x|) ≤ D.g1
  a2 : ∀ x ∈ Icc 0 (19 / 10 * l), sg x ^ 2 * √(sg x) * (2 * (|th 2 x| + U 2 x) * (|th 3 x| + U 3 x)) ≤ D.a2
  q1 : wl2 (wA r) 0 (19 / 10 * l) (fun x => 2 * th 2 x / wA r x) ≤ J.q1
  iq : IntervalIntegrable (fun y => U 2 y ^ 2 / wA r y) volume 0 (19 / 10 * l)
  q2 : ∫ y in (0 : ℝ)..(19 / 10 * l), U 2 y ^ 2 / wA r y ≤ J.q2 ^ 2
  q0 : 0 ≤ J.q2
  qJ : J.q1 + J.q2 ≤ D.qJ
  damp : ∀ x ∈ Icc 0 (19 / 10 * l), 7 / 2 * (th 2 x ^ 2 + 2 * |th 2 x| * U 2 x + U 2 x ^ 2 - c + J.Gm) * sg x ^ 2
    - 1 / 2 * (Qf (kOf th) x - c * x) * (ph x * sg x + 4 * (x / 32)) * sg x + 1 / 2 * (C.rm + J.Gm * x) * |ph x * sg x + 4 * (x / 32)| * sg x
      ≤ -D.m * sg x ^ 2 + D.n
  cut : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), Qf (kOf th) x - c * x + (C.rm + J.Gm * x) + x * lT / l ≤ 0

/-! ### Real algebra -/

theorem sz_g3 {a b u1 u2 U1 U2 : ℝ} (h1 : |u1| ≤ U1) (h2 : |u2| ≤ U2) :
    |2 * a * (b + u2) - 6 * (a + u1) * (b + u2)| ≤ (4 * |a| + 6 * U1) * (|b| + U2) := by
  have e : 2 * a * (b + u2) - 6 * (a + u1) * (b + u2) = -((4 * a + 6 * u1) * (b + u2)) := by ring
  rw [e, abs_neg, abs_mul]
  have a1 : |4 * a + 6 * u1| ≤ 4 * |a| + 6 * U1 := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos (by norm_num : (0:ℝ) < 6)]; linarith)
  exact mul_le_mul a1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) ((abs_nonneg _).trans a1)

theorem sz_g2 {a b c u1 u2 U1 U2 : ℝ} (h1 : |u1| ≤ U1) (h2 : |u2| ≤ U2) :
    |2 * (b + u2 + b) * b + 2 * a * c - 6 * (a + u1) * c - 2 * ((b + u2) ^ 2 + (b + u2) * b + b ^ 2)| ≤
      |2 * b ^ 2 + 4 * a * c| + 4 * |b| * U2 + 2 * U2 ^ 2 + 6 * U1 * |c| := by
  have e : 2 * (b + u2 + b) * b + 2 * a * c - 6 * (a + u1) * c - 2 * ((b + u2) ^ 2 + (b + u2) * b + b ^ 2) =
      -((2 * b ^ 2 + 4 * a * c) + 4 * (b * u2) + 2 * u2 ^ 2 + 6 * (u1 * c)) := by ring
  rw [e, abs_neg]
  have p1 : |4 * (b * u2)| ≤ 4 * |b| * U2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by norm_num)
  have p2 : |2 * u2 ^ 2| ≤ 2 * U2 ^ 2 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs u2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 2) (by norm_num)
  have p3 : |6 * (u1 * c)| ≤ 6 * U1 * |c| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by norm_num)
  linarith [abs_add_le (2 * b ^ 2 + 4 * a * c + 4 * (b * u2) + 2 * u2 ^ 2) (6 * (u1 * c)),
    abs_add_le (2 * b ^ 2 + 4 * a * c + 4 * (b * u2)) (2 * u2 ^ 2), abs_add_le (2 * b ^ 2 + 4 * a * c) (4 * (b * u2))]

theorem sz_g1 {a b c d z u1 u2 u3 U1 U2 U3 : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (h1 : |u1| ≤ U1) (h2 : |u2| ≤ U2) (h3 : z * |u3| ≤ U3) :
    z * |2 * (b + u2) * (c + u3) + (-(a + u1 + a) * d - 6 * b * c)| ≤
      |4 * b * c + 2 * a * d| + 2 * |b| * U3 + 2 * U2 * |c| + 2 * U2 * U3 + U1 * |d| := by
  have e : z * |2 * (b + u2) * (c + u3) + (-(a + u1 + a) * d - 6 * b * c)| =
      |-(z * (4 * b * c + 2 * a * d)) + 2 * (b * (z * u3)) + z * (2 * (u2 * c)) + 2 * (u2 * (z * u3)) - z * (u1 * d)| := by
    rw [← abs_of_nonneg z0, ← abs_mul, abs_of_nonneg z0]; congr 1; ring
  have h3' : |z * u3| ≤ U3 := by rwa [abs_mul, abs_of_nonneg z0]
  have Z : ∀ y : ℝ, |z * y| ≤ |y| := fun y => by rw [abs_mul, abs_of_nonneg z0]; exact mul_le_of_le_one_left (abs_nonneg _) z1
  have p1 := Z (4 * b * c + 2 * a * d)
  have p2 : |2 * (b * (z * u3))| ≤ 2 * |b| * U3 := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3' (abs_nonneg _)) (by norm_num)
  have p3 : |z * (2 * (u2 * c))| ≤ 2 * U2 * |c| := by
    refine (Z _).trans ?_
    rw [abs_mul, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by norm_num)
  have p4 : |2 * (u2 * (z * u3))| ≤ 2 * U2 * U3 := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3' (abs_nonneg _) ((abs_nonneg _).trans h2)) (by norm_num)
  have p5 : |z * (u1 * d)| ≤ U1 * |d| := (Z _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  rw [e]
  have q1 := abs_neg (z * (4 * b * c + 2 * a * d))
  refine (abs_sub _ _).trans ?_
  linarith [abs_add_le (-(z * (4 * b * c + 2 * a * d)) + 2 * (b * (z * u3)) + z * (2 * (u2 * c))) (2 * (u2 * (z * u3))),
    abs_add_le (-(z * (4 * b * c + 2 * a * d)) + 2 * (b * (z * u3))) (z * (2 * (u2 * c))),
    abs_add_le (-(z * (4 * b * c + 2 * a * d))) (2 * (b * (z * u3)))]

theorem sz_a2 {b c z u2 u3 U2 U3 : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (h2 : |u2| ≤ U2) (h3 : z * |u3| ≤ U3) :
    z * |2 * (b + u2) * (c + u3)| ≤ 2 * (|b| + U2) * (|c| + U3) := by
  have h4 : |b + u2| ≤ |b| + U2 := (abs_add_le _ _).trans (by linarith)
  have h5 : z * |c + u3| ≤ |c| + U3 := by
    have := mul_le_mul_of_nonneg_left (abs_add_le c u3) z0
    have := mul_le_of_le_one_left (abs_nonneg c) z1
    linarith
  rw [abs_mul, abs_mul, abs_two]
  have := mul_le_mul h4 h5 (mul_nonneg z0 (abs_nonneg _)) ((abs_nonneg _).trans h4)
  linarith

theorem sq_pert {b u U : ℝ} (h : |u| ≤ U) : |(b + u) ^ 2 - b ^ 2| ≤ 2 * |b| * U + U ^ 2 := by
  have e : (b + u) ^ 2 - b ^ 2 = 2 * (b * u) + u ^ 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by norm_num)
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- `|∫₀ˣ (θ″² - θ̃″²)| ≤ rm`. -/
theorem Jf_maj {X M x : ℝ} {θ th : ℕ → ℝ → ℝ} {U : ℝ → ℝ} (t2 : ContinuousOn (θ 2) (Icc 0 X)) (b2 : ContinuousOn (th 2) (Icc 0 X))
    (U0 : ∀ x, 0 ≤ U x) (hu : ∀ x ∈ Icc 0 X, |uOf θ th 2 x| ≤ U x) (iU : IntervalIntegrable (fun y => 2 * |th 2 y| * U y + U y ^ 2) volume 0 X)
    (hM : ∫ y in (0 : ℝ)..X, (2 * |th 2 y| * U y + U y ^ 2) ≤ M) (hx : x ∈ Icc 0 X) : |Jf θ th x| ≤ M := by
  have hs : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 x := fun h => (h.mono hs).intervalIntegrable_of_Icc hx.1
  have e : Jf θ th x = ∫ y in (0 : ℝ)..x, (θ 2 y ^ 2 - th 2 y ^ 2) := (intervalIntegral.integral_sub (ii (t2.pow 2)) (ii (b2.pow 2))).symm
  rw [e]
  refine (abs_integral_le_integral_abs hx.1).trans (le_trans ?_ hM)
  refine le_trans (intervalIntegral.integral_mono_on hx.1 (ii ((t2.pow 2).sub (b2.pow 2)).abs) (iU.mono_set ?_) fun y hy => ?_)
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Eventually.of_forall fun y => ?_) iU)
  · rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]; exact hs
  · have := sq_pert (b := th 2 y) (hu y (hs hy))
    have e2 : th 2 y + uOf θ th 2 y = θ 2 y := by unfold uOf; ring
    rwa [e2] at this
  · have := U0 y; show 0 ≤ 2 * |th 2 y| * U y + U y ^ 2; positivity

section
variable {C : C0} {D : C4} {J : Maj} {r ph ph1 : ℝ → ℝ} {θ th thT : ℕ → ℝ → ℝ} {l lf X E Eb lT c cf t p : ℝ} {ks U : ℕ → ℝ → ℝ}

/-- `At0` from the certificate and the majorants. -/
theorem at0_of (hC0 : 0 ≤ C.f) (hc : Cert0 C J r ph ph1 th thT l lT c t p ks U) (hl : 0 < l) (hX : 19 / 10 * l ≤ X) (hW : WgtOK r ph ph1)
    (hθ : JetR 6 θ) (hb : Jet 5 X th) (p0 : θ 0 0 = 0) (q0 : th 0 0 = 0) (q2 : th 2 0 = 0) (U0 : ∀ a x, 0 ≤ U a x) (A00 : 0 < J.A0)
    (hu : ∀ x ∈ Icc 0 (19 / 10 * l), |uOf θ th 1 x| ≤ U 1 x ∧ |uOf θ th 2 x| ≤ U 2 x ∧ cz l x ^ 4 * |uOf θ th 3 x| ≤ U 3 x)
    (hF : Far0 θ l lf J.κm ks) (hde : |E - Eb| ≤ J.de) (i0 : EN r 0 l (uOf θ th) ≤ J.A0 ^ 2) :
    ∃ tR M dM, At0 C r ph ph1 θ th thT l lT c lf Eb E t p J.κm ks tR M dM := by
  obtain ⟨tR, M, dM, h1, h2⟩ := hc.ric
  have Y0 : 0 ≤ 19 / 10 * l := by positivity
  have hs : Icc 0 (19 / 10 * l) ⊆ Icc 0 X := Icc_subset_Icc_right hX
  have wn : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ wA r x := fun x _ => sq_nonneg _
  have wc := (hW.log (19 / 10 * l)).wgt.cont
  have ju : Jet 5 (19 / 10 * l) (uOf θ th) := Jet.sub' hθ hb (by norm_num) hX
  have b2 := (hb.cont (j := 2) (by norm_num)).mono hs
  have b1 := (hb.cont (j := 1) (by norm_num)).mono hs
  have t2 : ContinuousOn (θ 2) (Icc 0 (19 / 10 * l)) := (hθ.cont (by norm_num)).continuousOn
  have u2 := ju.cont (j := 2) (by norm_num)
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 (19 / 10 * l)) → IntervalIntegrable f volume 0 (19 / 10 * l) := fun h => h.intervalIntegrable_of_Icc Y0
  refine ⟨tR, M, dM, ⟨h1, h2, hc.zone, hF, ?_, ⟨?_, ?_, ?_, ?_⟩, hc.s1, hc.s2, hc.hD⟩⟩
  · obtain ⟨a, b, d, e, f⟩ := hc.lam
    refine ⟨a, b, d, e, le_trans ?_ f⟩
    have w0 : 0 ≤ wA r l := sq_nonneg _
    have hd : (1000 * |E - Eb|) ^ 2 ≤ (1000 * J.de) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd w0) (by positivity)
  · refine le_trans (abs_le_of_sq_le_sq' i0 A00.le).2 hc.Nb
  · exact fun x hx => ((hu x hx).1).trans (hc.m x hx)
  · intro x hx
    have hsx : Icc 0 x ⊆ Icc 0 (19 / 10 * l) := Icc_subset_Icc_right hx.2
    have ix : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 (19 / 10 * l)) → IntervalIntegrable f volume 0 x := fun h => (h.mono hsx).intervalIntegrable_of_Icc hx.1
    have e : Rf (kOf th) (uOf θ th) x + Sf (uOf θ th) x = Jf θ th x := by
      rw [Rf_eq (hb.kOf hX (n := 3) (by norm_num)) (ju.two (by norm_num)) (by simp [uOf, p0, q0]) (by simp [kOf, q2]) hx]
      unfold Sf Jf
      change 2 * (∫ y in (0 : ℝ)..x, (th 2 * uOf θ th 2) y) + (∫ y in (0 : ℝ)..x, (uOf θ th 2 ^ 2) y) =
        (∫ y in (0 : ℝ)..x, (θ 2 ^ 2) y) - ∫ y in (0 : ℝ)..x, (th 2 ^ 2) y
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((ix (b2.mul u2)).const_mul 2) (ix (u2.pow 2)),
        ← intervalIntegral.integral_sub (ix (t2.pow 2)) (ix (b2.pow 2))]
      exact intervalIntegral.integral_congr fun y _ => by simp only [Pi.mul_apply, Pi.pow_apply, uOf]; ring
    rw [e]
    exact Jf_maj t2 b2 (U0 2) (fun x hx => (hu x hx).2.1) hc.iU hc.rm hx
  · have cT : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, U 2 y ^ 2) (Icc 0 (19 / 10 * l)) := by
      have := continuousOn_primitive_interval (μ := volume) (f := fun y => U 2 y ^ 2) (a := 0) (b := 19 / 10 * l)
        (by rw [uIcc_of_le Y0]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le Y0).1 hc.iU2)
      rwa [uIcc_of_le Y0] at this
    have cS : ContinuousOn (Sf (uOf θ th)) (Icc 0 (19 / 10 * l)) := Sf_cont Y0 u2
    refine le_trans (wl2_le_of_abs_le Y0 wn (fun x hx => ?_) (ii ?_) (ii ?_)) hc.f
    · have S0 : 0 ≤ Sf (uOf θ th) x := intervalIntegral.integral_nonneg hx.1 fun y _ => sq_nonneg _
      have hsx : Icc 0 x ⊆ Icc 0 (19 / 10 * l) := Icc_subset_Icc_right hx.2
      have S1 : Sf (uOf θ th) x ≤ ∫ y in (0 : ℝ)..x, U 2 y ^ 2 := by
        refine intervalIntegral.integral_mono_on hx.1 (((u2.pow 2).mono hsx).intervalIntegrable_of_Icc hx.1) (hc.iU2.mono_set ?_) fun y hy => ?_
        · rw [uIcc_of_le hx.1, uIcc_of_le Y0]; exact hsx
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu y (hsx hy)).2.1 2
      show |cz l x * (th 1 x * Sf (uOf θ th) x)| ≤ |th 1 x * ∫ y in (0 : ℝ)..x, U 2 y ^ 2|
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (cz_nonneg l x), abs_of_nonneg S0, abs_of_nonneg (S0.trans S1)]
      refine (mul_le_of_le_one_left (by positivity) (cz_le_one l x)).trans (mul_le_mul_of_nonneg_left S1 (abs_nonneg _))
    · show ContinuousOn (fun x => wA r x * (cz l x * (th 1 x * Sf (uOf θ th) x)) ^ 2) _
      fun_prop
    · fun_prop

theorem sz4_of (hc : Cert4 C D J r ph ph1 th thT l lT c U)
    (hu : ∀ x ∈ Icc 0 (19 / 10 * l), |uOf θ th 1 x| ≤ U 1 x ∧ |uOf θ th 2 x| ≤ U 2 x ∧ cz l x ^ 4 * |uOf θ th 3 x| ≤ U 3 x) :
    Sz4 (19 / 10 * l) (tF l) θ th D.g1 D.g2 D.g3 D.g4 D.a2 := by
  have e1 : ∀ j x, θ j x = th j x + uOf θ th j x := fun j x => by unfold uOf; ring
  have z0 := cz_nonneg l
  have z1 := cz_le_one l
  have s0 := fun x => (sg_pos x).le
  have q0 := fun x => Real.sqrt_nonneg (sg x)
  have t2 : ∀ x, tF l x ^ 2 = sg x * cz l x ^ 2 := fun x => by unfold tF; rw [mul_pow, sq_sg]
  have t4 : ∀ x, tF l x ^ 4 = sg x ^ 2 * cz l x ^ 4 := fun x => by rw [show 4 = 2 * 2 from rfl, pow_mul, t2]; ring
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨h1, h2, h3⟩ := hu x hx
  · refine le_trans ?_ (hc.g4 x hx)
    have a : |θ 1 x| ≤ |th 1 x| + U 1 x := by rw [e1 1 x]; exact (abs_add_le _ _).trans (by linarith)
    have b := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at b
    rw [t2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (s0 x)
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (z0 x) (z1 x))).trans b
  · refine le_trans ?_ (hc.g3 x hx)
    have a := sz_g3 (a := th 1 x) (b := th 2 x) h1 h2
    rw [← e1, ← e1] at a
    have e : tF l x ^ 3 = sg x * √(sg x) * cz l x ^ 3 := by rw [pow_succ, t2]; unfold tF; ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (s0 x) (q0 x))
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (z0 x) (z1 x))).trans a
  · refine le_trans ?_ (hc.g2 x hx)
    have a := sz_g2 (a := th 1 x) (b := th 2 x) (c := th 3 x) h1 h2
    rw [← e1, ← e1] at a
    rw [t4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (s0 x) 2)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (z0 x) (z1 x))).trans a
  · refine le_trans ?_ (hc.g1 x hx)
    have a := sz_g1 (a := th 1 x) (b := th 2 x) (c := th 3 x) (d := th 4 x) (pow_nonneg (z0 x) 4) (pow_le_one₀ (z0 x) (z1 x)) h1 h2 h3
    rw [← e1, ← e1, ← e1] at a
    rw [t4, mul_assoc]
    exact mul_le_mul_of_nonneg_left a (pow_nonneg (s0 x) 2)
  · refine le_trans ?_ (hc.a2 x hx)
    have a := sz_a2 (b := th 2 x) (c := th 3 x) (pow_nonneg (z0 x) 4) (pow_le_one₀ (z0 x) (z1 x)) h2 h3
    rw [← e1, ← e1] at a
    have e : tF l x ^ 5 = sg x ^ 2 * √(sg x) * (cz l x * cz l x ^ 4) := by rw [pow_succ, t4]; unfold tF; ring
    rw [e, mul_assoc, mul_assoc (cz l x)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (s0 x) 2) (q0 x))
    exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (z0 x) 4) (abs_nonneg _)) (z1 x)).trans a

/-- `At4` from the certificates and the majorants. -/
theorem at4_of (hP : C.Pos) (hc0 : Cert0 C J r ph ph1 th thT l lT c t p ks U) (hc : Cert4 C D J r ph ph1 th thT l lT c U) (hl : 0 < l)
    (hX : 19 / 10 * l ≤ X) (hW : WgtOK r ph ph1) (hθ : JetR 6 θ) (hb : Jet 5 X th) (U0 : ∀ a x, 0 ≤ U a x) (A00 : 0 < J.A0)
    (hu : ∀ x ∈ Icc 0 (19 / 10 * l), |uOf θ th 1 x| ≤ U 1 x ∧ |uOf θ th 2 x| ≤ U 2 x ∧ cz l x ^ 4 * |uOf θ th 3 x| ≤ U 3 x)
    (i0 : EN r 0 l (uOf θ th) ≤ J.A0 ^ 2) (hcf : cf = c + C.K' * gOf r l (kOf th) (uOf θ th)) :
    At4 D r ph ph1 θ th thT l lT c cf := by
  have Y0 : 0 ≤ 19 / 10 * l := by positivity
  have hs : Icc 0 (19 / 10 * l) ⊆ Icc 0 X := Icc_subset_Icc_right hX
  have wp : ∀ x ∈ Icc 0 (19 / 10 * l), 0 < wA r x := fun x _ => by have := hW.pos x; unfold wA; positivity
  have wn : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ wA r x := fun x hx => (wp x hx).le
  have wc := (hW.log (19 / 10 * l)).wgt.cont
  have ju : Jet 5 (19 / 10 * l) (uOf θ th) := Jet.sub' hθ hb (by norm_num) hX
  have b2 := (hb.cont (j := 2) (by norm_num)).mono hs
  have b1 := (hb.cont (j := 1) (by norm_num)).mono hs
  have t2 : ContinuousOn (θ 2) (Icc 0 (19 / 10 * l)) := (hθ.cont (by norm_num)).continuousOn
  have u2 := ju.cont (j := 2) (by norm_num)
  have u0 := ju.cont (j := 0) (by norm_num)
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 (19 / 10 * l)) → IntervalIntegrable f volume 0 (19 / 10 * l) := fun h => h.intervalIntegrable_of_Icc Y0
  -- the feedback
  have hG : |C.K' * gOf r l (kOf th) (uOf θ th)| ≤ J.Gm := by
    have g := gf_le (z := cz l) Y0 wc wn zc.continuousOn (fun x _ => cz_nonneg l x) (fun x _ => cz_le_one l x) (k := kOf th) (u := uOf θ th) b1 u0 hc0.zone.gk
    have n0 : wl2 (wA r) 0 (19 / 10 * l) (fun x => cz l x * uOf θ th 0 x) ≤ J.A0 := (abs_le_of_sq_le_sq' i0 A00.le).2
    have K0 := hP.K0.trans hP.hK.le
    rw [abs_mul, abs_of_nonneg K0]
    refine le_trans ?_ hc.Gm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left n0 hP.gk)) K0
  have Gm0 : 0 ≤ J.Gm := (abs_nonneg _).trans hG
  have hJf := fun x hx => Jf_maj (x := x) t2 b2 (U0 2) (fun x hx => (hu x hx).2.1) hc0.iU hc0.rm hx
  have hA : ∀ x ∈ Icc 0 (19 / 10 * l), |Af θ cf x - (Qf (kOf th) x - c * x)| ≤ C.rm + J.Gm * x := fun x hx => by
    have e : Af θ cf x - (Qf (kOf th) x - c * x) = Jf θ th x - C.K' * gOf r l (kOf th) (uOf θ th) * x := by
      rw [show Qf (kOf th) x = ∫ y in (0 : ℝ)..x, th 2 y ^ 2 from rfl, hcf]; unfold Af Jf; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (hJf x hx) ?_)
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right hG hx.1
  refine ⟨hc.wt, sz4_of hc hu, ?_, hc.kk2, hc.gx, hc.R2, fun x hx => ?_, fun x hx => ?_⟩
  · have e : (fun x => (θ 2 x + th 2 x) / wA r x) = fun x => 2 * th 2 x / wA r x + uOf θ th 2 x / wA r x := by funext x; unfold uOf; ring
    rw [e]
    have wi : ContinuousOn (fun x => (wA r x)⁻¹) (Icc 0 (19 / 10 * l)) := wc.inv₀ fun x hx => (wp x hx).ne'
    have c1 : ContinuousOn (fun x => 2 * th 2 x / wA r x) (Icc 0 (19 / 10 * l)) := (b2.const_mul 2).div wc fun x hx => (wp x hx).ne'
    have c2 : ContinuousOn (fun x => uOf θ th 2 x / wA r x) (Icc 0 (19 / 10 * l)) := u2.div wc fun x hx => (wp x hx).ne'
    refine (wl2_add_le Y0 wn (ii (wc.mul (c1.pow 2))) (ii (wc.mul (c2.pow 2))) (ii ((wc.mul c1).mul c2))).trans ((add_le_add hc.q1 ?_).trans hc.qJ)
    refine wl2_le_of_sq_le hc.q0 (le_trans ?_ hc.q2)
    refine intervalIntegral.integral_mono_on Y0 (ii (wc.mul (c2.pow 2))) hc.iq fun x hx => ?_
    have w := wp x hx
    have e2 : wA r x * (uOf θ th 2 x / wA r x) ^ 2 = |uOf θ th 2 x| ^ 2 / wA r x := by rw [sq_abs]; field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu x hx).2.1 2) w.le
  · refine le_trans ?_ (hc.damp x hx)
    have s0 := (sg_pos x).le
    have q := (abs_le.1 (sq_pert (b := th 2 x) (hu x hx).2.1)).2
    have e2 : th 2 x + uOf θ th 2 x = θ 2 x := by unfold uOf; ring
    rw [e2] at q
    have hcf' : -cf ≤ -c + J.Gm := by rw [hcf]; linarith [(abs_le.1 hG).1]
    have a1 := mul_le_mul_of_nonneg_right (by linarith : θ 2 x ^ 2 - cf ≤ th 2 x ^ 2 + 2 * |th 2 x| * U 2 x + U 2 x ^ 2 - c + J.Gm) (pow_nonneg s0 2)
    set P := ph x * sg x + 4 * (x / 32)
    have a2 : -((Af θ cf x - (Qf (kOf th) x - c * x)) * P) ≤ (C.rm + J.Gm * x) * |P| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA x hx) (abs_nonneg _)
    have a3 := mul_le_mul_of_nonneg_right a2 s0
    linarith
  · have h := (abs_le.1 (hA x ⟨by linarith [hx.1], hx.2⟩)).2
    linarith [hc.cut x hx]

end

/-- info: 'CWFlow.Hairclip.P2.at4_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at4_of

/-- info: 'CWFlow.Hairclip.P2.at0_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at0_of

end CWFlow.Hairclip.P2
