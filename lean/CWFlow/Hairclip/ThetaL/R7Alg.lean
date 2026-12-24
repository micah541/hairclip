import CWFlow.Hairclip.ThetaL.R7Defs

/-!
# THETA7: bilinear algebra of `⟨·,·⟩_ρ` and the lead lemma

`BB b f`: `f` is a.e. strongly measurable on `(0, b]` and bounded on `[0, b]` off a finite set.
`lead_bound`: from `Lead` (a `2 × 2` matrix of numbers is `⪰ 0`), `−(y₁⟨v, a₁⟩ + y₂⟨v, a₂⟩) ≤ q‖v‖²` for every `v`
with `⟨v, f_j⟩ = 0` and `y` the lead of `v`: with `T_i = a_i + Σ P_ij L*f_j + Σ D_ij f_j`,
`4q(q‖v‖² + y·⟨v, a⟩) = ‖2qv + y·T‖² + yᵀAy`, `A = −4q sym(PM) − Gram(T)`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.ModM CWFlow.Hairclip.ModM.BDf

/-- Bounded off a finite set on `[0, b]`, measurable on `(0, b]`. -/
def BB (b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) ∧
    ∃ (B : Finset ℝ) (M : ℝ), ∀ x ∈ Icc (0 : ℝ) b, x ∉ B → |f x| ≤ M

theorem BB.ii {b : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b) (h : BB b f) : IntervalIntegrable f volume 0 b := by
  obtain ⟨hm, B, M, hM⟩ := h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine ⟨hm, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (B : Set ℝ) :=
    B.finite_toSet.countable.ae_notMem volume
  filter_upwards [h0] with x hx hxI
  rw [Real.norm_eq_abs]
  exact hM x (Ioc_subset_Icc_self hxI) (by simpa using hx)

theorem BB.mul {b : ℝ} {f g : ℝ → ℝ} (hf : BB b f) (hg : BB b g) : BB b fun x => f x * g x := by
  classical
  obtain ⟨hfm, B, M, hM⟩ := hf
  obtain ⟨hgm, C, N, hN⟩ := hg
  refine ⟨hfm.mul hgm, B ∪ C, |M| * |N|, fun x hx hxB => ?_⟩
  simp only [Finset.mem_union, not_or] at hxB
  rw [abs_mul]
  exact mul_le_mul ((hM x hx hxB.1).trans (le_abs_self _)) ((hN x hx hxB.2).trans (le_abs_self _)) (abs_nonneg _)
    (abs_nonneg _)

theorem BB.add {b : ℝ} {f g : ℝ → ℝ} (hf : BB b f) (hg : BB b g) : BB b fun x => f x + g x := by
  classical
  obtain ⟨hfm, B, M, hM⟩ := hf
  obtain ⟨hgm, C, N, hN⟩ := hg
  refine ⟨hfm.add hgm, B ∪ C, M + N, fun x hx hxB => ?_⟩
  simp only [Finset.mem_union, not_or] at hxB
  exact (abs_add_le _ _).trans (add_le_add (hM x hx hxB.1) (hN x hx hxB.2))

theorem BB.of_contOn {b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b)) : BB b f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hf
  exact ⟨(hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc, ∅, M,
    fun x hx _ => by simpa [Real.norm_eq_abs] using hM x hx⟩

theorem BB.of_cont {b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : BB b f := BB.of_contOn hf.continuousOn

theorem BB.const_mul {b : ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : BB b f) : BB b fun x => c * f x :=
  (BB.of_cont (continuous_const (y := c))).mul hf

/-! ### Bilinearity -/

section ip

variable {S : Shrinker}

theorem ip_comm (f g : ℝ → ℝ) : ipRho S f g = ipRho S g f := by
  unfold ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; ring

theorem ip_int (hb : 0 ≤ S.xChi1) {f g : ℝ → ℝ} (hf : BB S.xChi1 f) (hg : BB S.xChi1 g) :
    IntervalIntegrable (fun x => rho x * f x * g x) volume 0 S.xChi1 :=
  (((BB.of_cont continuous_rhoE).mul hf).mul hg).ii hb

theorem ip_add_right (hb : 0 ≤ S.xChi1) {f g h : ℝ → ℝ} (hf : BB S.xChi1 f) (hg : BB S.xChi1 g) (hh : BB S.xChi1 h) :
    ipRho S f (fun x => g x + h x) = ipRho S f g + ipRho S f h := by
  unfold ipRho
  rw [← intervalIntegral.integral_add (ip_int hb hf hg) (ip_int hb hf hh)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce; ring

theorem ip_const_right (c : ℝ) (f g : ℝ → ℝ) : ipRho S f (fun x => c * g x) = c * ipRho S f g := by
  unfold ipRho
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce; ring

/-- `⟨f, c g + d h⟩ = c⟨f, g⟩ + d⟨f, h⟩`. -/
theorem ip_lin (hb : 0 ≤ S.xChi1) {f g h : ℝ → ℝ} (hf : BB S.xChi1 f) (hg : BB S.xChi1 g) (hh : BB S.xChi1 h)
    (c d : ℝ) : ipRho S f (fun x => c * g x + d * h x) = c * ipRho S f g + d * ipRho S f h := by
  rw [ip_add_right hb hf (hg.const_mul c) (hh.const_mul d), ip_const_right, ip_const_right]

theorem norm_eq_ip (f : ℝ → ℝ) : normRhoSq S f = ipRho S f f := by
  unfold normRhoSq ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; ring

theorem norm_nonneg' (hb : 0 ≤ S.xChi1) (f : ℝ → ℝ) : 0 ≤ normRhoSq S f :=
  intervalIntegral.integral_nonneg hb fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)

/-- `‖c g + d h‖² = c²‖g‖² + 2cd⟨g, h⟩ + d²‖h‖²`. -/
theorem norm_lin (hb : 0 ≤ S.xChi1) {g h : ℝ → ℝ} (hg : BB S.xChi1 g) (hh : BB S.xChi1 h) (c d : ℝ) :
    normRhoSq S (fun x => c * g x + d * h x)
      = c ^ 2 * normRhoSq S g + 2 * (c * d) * ipRho S g h + d ^ 2 * normRhoSq S h := by
  have hw : BB S.xChi1 fun x => c * g x + d * h x := (hg.const_mul c).add (hh.const_mul d)
  rw [norm_eq_ip, ip_lin hb hw hg hh, ip_comm _ g, ip_comm _ h, ip_lin hb hg hg hh, ip_lin hb hh hg hh,
    norm_eq_ip g, norm_eq_ip h, ip_comm h g]
  ring

theorem ip_cs (hb : 0 ≤ S.xChi1) {g h : ℝ → ℝ} (hg : BB S.xChi1 g) (hh : BB S.xChi1 h) :
    ipRho S g h ^ 2 ≤ normRhoSq S g * normRhoSq S h := by
  have h1 := discrim_le_zero (a := normRhoSq S h) (b := 2 * ipRho S g h) (c := normRhoSq S g) fun t => by
    have h2 := norm_nonneg' hb (S := S) fun x => 1 * g x + t * h x
    rw [norm_lin hb hg hh] at h2
    linarith
  unfold discrim at h1
  linarith

end ip

theorem psd2 {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * (x * y) + c * y ^ 2 := by
  rcases ha.eq_or_lt with h | h
  · have h0 : b = 0 := by rw [← h, zero_mul] at hb; exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hb (sq_nonneg b))
    rw [h0, ← h]; have := mul_nonneg hc (sq_nonneg y); linarith
  · have h1 : 0 ≤ a * (a * x ^ 2 + 2 * b * (x * y) + c * y ^ 2) := by
      have h2 := mul_nonneg (sub_nonneg.2 hb) (sq_nonneg y)
      have h3 := sq_nonneg (a * x + b * y)
      nlinarith
    exact nonneg_of_mul_nonneg_right h1 h

/-! ### The lead lemma -/

section lead

variable {S : Shrinker} {D : SlowData}

/-- The fixed functions used by the certificate are in `BB`. -/
structure BBs (S : Shrinker) (D : SlowData) : Prop where
  f1 : BB S.xChi1 (f1 S)
  f2 : BB S.xChi1 (f2 S)
  f3 : BB S.xChi1 D.f3
  r1 : BB S.xChi1 (rAdj S (Step3.f1 S))
  r2 : BB S.xChi1 (rAdj S (Step3.f2 S))

theorem corr_BB (B : BBs S D) {a : ℝ → ℝ} (ha : BB S.xChi1 a) (p1 p2 d1 d2 d3 : ℝ) :
    BB S.xChi1 (corr S D a p1 p2 d1 d2 d3) :=
  (ha.add ((B.r1.const_mul p1).add (B.r2.const_mul p2))).add
    (((B.f1.const_mul d1).add (B.f2.const_mul d2)).add (B.f3.const_mul d3))

theorem ip_corr (hb : 0 ≤ S.xChi1) (B : BBs S D) {v a : ℝ → ℝ} (hv : BB S.xChi1 v) (ha : BB S.xChi1 a)
    (p1 p2 d1 d2 d3 : ℝ) (h1 : ipRho S v (f1 S) = 0) (h2 : ipRho S v (f2 S) = 0) (h3 : d3 * ipRho S v D.f3 = 0) :
    ipRho S v (corr S D a p1 p2 d1 d2 d3)
      = ipRho S v a + (p1 * ipRho S v (rAdj S (f1 S)) + p2 * ipRho S v (rAdj S (f2 S))) := by
  have e : corr S D a p1 p2 d1 d2 d3 = fun x =>
      (a x + (p1 * rAdj S (f1 S) x + p2 * rAdj S (f2 S) x)) + ((d1 * f1 S x + d2 * f2 S x) + d3 * D.f3 x) := rfl
  have hr := (B.r1.const_mul p1).add (B.r2.const_mul p2)
  have hf := (B.f1.const_mul d1).add (B.f2.const_mul d2)
  rw [e, ip_add_right hb hv (ha.add hr) (hf.add (B.f3.const_mul d3)), ip_add_right hb hv ha hr,
    ip_lin hb hv B.r1 B.r2, ip_add_right hb hv hf (B.f3.const_mul d3), ip_lin hb hv B.f1 B.f2, ip_const_right, h1, h2, h3]
  ring

theorem lead_bound (hb : 0 ≤ S.xChi1) (B : BBs S D) {v a1 a2 : ℝ → ℝ} (hv : BB S.xChi1 v) (h1 : BB S.xChi1 a1)
    (h2 : BB S.xChi1 a2) {q : ℝ} (hq : 0 < q) {m : Mult} (hL : Lead S D q a1 a2 m)
    (c1 : ipRho S v (f1 S) = 0) (c2 : ipRho S v (f2 S) = 0) (z1 : m.d13 * ipRho S v D.f3 = 0)
    (z2 : m.d23 * ipRho S v D.f3 = 0) {y1 y2 : ℝ}
    (e1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S v (rAdj S (f1 S)))
    (e2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S v (rAdj S (f2 S))) :
    -(y1 * ipRho S v a1 + y2 * ipRho S v a2) ≤ q * normRhoSq S v := by
  obtain ⟨l1, l2, l3⟩ := hL
  have hT1 : BB S.xChi1 (T1 S D a1 m) := corr_BB B h1 _ _ _ _ _
  have hT2 : BB S.xChi1 (T2 S D a2 m) := corr_BB B h2 _ _ _ _ _
  have t1 : ipRho S v (T1 S D a1 m) = _ := ip_corr hb B hv h1 m.p11 m.p12 m.d11 m.d12 m.d13 c1 c2 z1
  have t2 : ipRho S v (T2 S D a2 m) = _ := ip_corr hb B hv h2 m.p21 m.p22 m.d21 m.d22 m.d23 c1 c2 z2
  have hw : BB S.xChi1 fun x => y1 * T1 S D a1 m x + y2 * T2 S D a2 m x := (hT1.const_mul y1).add (hT2.const_mul y2)
  have n0 := norm_nonneg' hb (S := S) fun x => (2 * q) * v x + 1 * (y1 * T1 S D a1 m x + y2 * T2 S D a2 m x)
  rw [norm_lin hb hv hw, norm_lin hb hT1 hT2, ip_lin hb hv hT1 hT2, t1, t2, ← e1, ← e2] at n0
  have n1 := psd2 l1 l2 l3 y1 y2
  unfold A11 A22 A12 at n1
  rw [ip_comm (f2 S) (f1 S)] at n0
  have n2 : 0 ≤ (4 * q) * (q * normRhoSq S v + (y1 * ipRho S v a1 + y2 * ipRho S v a2)) := by
    refine (add_nonneg n0 n1).trans_eq ?_
    ring
  have := nonneg_of_mul_nonneg_right n2 (by linarith)
  linarith

end lead

/-- info: 'CWFlow.Hairclip.ThetaL.lead_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lead_bound

end CWFlow.Hairclip.ThetaL
