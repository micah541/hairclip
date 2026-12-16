import CWFlow.Hairclip.Z3D.Arith
import CWFlow.Hairclip.Z3D.Member
import CWFlow.Hairclip.Z3D.T1Slope
import CWFlow.Hairclip.Z3D.Point
import CWFlow.Hairclip.Z3D.L2Piece
import CWFlow.Hairclip.Z3D.LemmaR
import CWFlow.Hairclip.Zone3V2.FrameChange
import CWFlow.Hairclip.Zone3V2.ConePiece
import CWFlow.Hairclip.Zone3V2.Z4L2
import CWFlow.Hairclip.LemmaU.Spec

/-!
# D5A Wave 3, U8: Zone-III outer-ramp norms (`LemmaU.rampNorms_input`)

Proves `rampNorms_of_bs : LemmaU.rampNorms_input B σ`:
1. `k = 0, 1, 2` pointwise in `τ ∈ [τ₁, σ]`, splitting `[ln(253 λ₁/λ), ln(379.5 λ₁/λ)]` at
   `331.5 λ₁/λ`, using a sharper Piece-1 box (`|v| ≤ 0.01383`, `|y f_y| ≤ 0.33`) on `[253, 331.5]`
   and `zoneIIIBox_of_bs` (`|v| ≤ 0.014306`, `|y f_y| ≤ 0.42016`) on `[331.5, 379.5]`;
2. `k = 3` time-averaged (`∫_{τ₁}^σ λ(τ)^4 ∫ |sDer 3 (B.v τ) s|^2 ds dτ ≤ λ₁^4 qU rampN2 3`),
   extending `Zone3V2.FC` to the 4th-order frame jet (`frame_jets_4`, `g4_bound`, `frame_change_g4_l2`),
   combining the `(1 + s_c^2)^{5/2}`-weighted `L²(x)` transfer with `LemmaR.member_h4_cone` via
   time-domain Minkowski (`Zone3V2.Z4.l2_mink`) and `t = ∫ λ⁴`.
-/

open Set Real Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI)

/-! ### Elementary helpers -/

private lemma sqrt_le_q' {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y ^ 2) : √x ≤ y :=
  (Real.sqrt_le_sqrt hxy).trans_eq (Real.sqrt_sq hy)

private lemma p32_le' {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (hs : √x ≤ y) : p32 x ≤ x * y :=
  mul_le_mul_of_nonneg_left hs hx

private lemma p32_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p32 x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

private lemma p32_mono' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p32 x ≤ p32 y :=
  mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (hx.trans hxy)

private lemma p52_nonneg' {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ p52 x := by
  unfold p52; positivity

private lemma p52_mono' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p52 x ≤ p52 y := by
  unfold p52
  exact mul_le_mul (pow_le_pow_left₀ hx hxy 2) (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (pow_nonneg (hx.trans hxy) 2)

private lemma log_ratio_le' {lam1 lamτ p q a b : ℝ} (hl1 : 0 < lam1) (hlτ : 0 < lamτ)
    (hpq : p ≤ q) (hp : 0 < p) (ha : 0 < a) (hlo : a ≤ lamτ * p / lam1) (hhi : lamτ * q / lam1 ≤ b) :
    Real.log (q / p) ≤ Real.log (b / a) := by
  have hq : 0 < q := hp.trans_le hpq
  have hb0 : 0 ≤ b := le_trans (div_nonneg (mul_nonneg hlτ.le hq.le) hl1.le) hhi
  have hr : q / p ≤ b / a := by
    rw [div_le_div_iff₀ hp ha]
    have h2 : a * lam1 ≤ lamτ * p := by rwa [le_div_iff₀ hl1] at hlo
    have h3 : lamτ * q ≤ b * lam1 := by rwa [div_le_iff₀ hl1] at hhi
    nlinarith [mul_le_mul h3 h2 (mul_nonneg ha.le hl1.le) (mul_nonneg hb0 hl1.le)]
  exact Real.log_le_log (div_pos hq hp) hr

private lemma intervalIntegral_congr_Ioo' {a b : ℝ} {F G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, F s = G s) :
    ∫ s in a..b, F s = ∫ s in a..b, G s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma integral_split_at' {a b m : ℝ} {f : ℝ → ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = (∫ x in a..m, f x) + ∫ x in m..b, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by rw [uIcc_of_le (ham.trans hmb), uIcc_of_le ham]; exact Icc_subset_Icc_right hmb))
    (hf.mono_set (by rw [uIcc_of_le (ham.trans hmb), uIcc_of_le hmb]; exact Icc_subset_Icc_left ham))).symm

private lemma continuousOn_parametric_intervalIntegral {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hcd : c ≤ d) (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s => ∫ x in c..d, F (s, x)) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · have he : Icc a b = ∅ := Icc_eq_empty (not_le_of_gt hba)
    rw [he]; exact continuousOn_empty _
  have huc : UniformContinuousOn F (Icc a b ×ˢ Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  set L : ℝ := d - c + 1 with hL_def
  have hL : 0 < L := by linarith
  have hε' : 0 < ε / L := div_pos hε hL
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / L) hε'
  refine ⟨δ, hδ, fun s' hs' hs_dist => ?_⟩
  have hii1 : IntervalIntegrable (fun x => F (s', x)) volume c d :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs', hx⟩).intervalIntegrable_of_Icc hcd
  have hii0 : IntervalIntegrable (fun x => F (s, x)) volume c d :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, hx⟩).intervalIntegrable_of_Icc hcd
  have hpt : ∀ x ∈ Icc c d, ‖F (s', x) - F (s, x)‖ ≤ ε / L := by
    intro x hx
    have hdist : dist (s', x) (s, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs_dist
    have hd := hδ_unif (s', x) ⟨hs', hx⟩ (s, x) ⟨hs, hx⟩ hdist
    rw [Real.dist_eq] at hd
    rw [Real.norm_eq_abs]
    exact hd.le
  have hbound : ‖(∫ x in c..d, F (s', x)) - ∫ x in c..d, F (s, x)‖ ≤ (ε / L) * (d - c) := by
    rw [← intervalIntegral.integral_sub hii1 hii0]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := ε / L)
      (f := fun x => F (s', x) - F (s, x)) fun x hx => by
      rw [uIoc_of_le hcd] at hx
      exact hpt x ⟨hx.1.le, hx.2⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hcd)] at h1
  have hstrict : (ε / L) * (d - c) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    nlinarith [sub_nonneg.2 hcd]
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  exact hbound.trans_lt hstrict

/-! ### Section 1: Fourth-order frame-change jets and `L²` transfer -/

private lemma at_derivs4 {g : ℝ → ℝ} {z : ℝ} (hg : ContDiffAt ℝ 4 g z) :
    HasDerivAt g (deriv g z) z ∧
    HasDerivAt (deriv g) (iteratedDeriv 2 g z) z ∧
    HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z ∧
    HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g z) z ∧
    ContinuousAt (iteratedDeriv 4 g) z := by
  have h0 : ContDiffAt ℝ 3 (deriv g) z := hg.derivWithin (by norm_num)
  have e1 : iteratedDeriv 2 g = deriv (deriv g) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e2 : iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) := by rw [iteratedDeriv_succ]
  have e3 : iteratedDeriv 4 g = deriv (iteratedDeriv 3 g) := by rw [iteratedDeriv_succ]
  have h1 : ContDiffAt ℝ 2 (iteratedDeriv 2 g) z := by rw [e1]; exact h0.derivWithin (by norm_num)
  have h2 : ContDiffAt ℝ 1 (iteratedDeriv 3 g) z := by rw [e2]; exact h1.derivWithin (by norm_num)
  have h3 : ContDiffAt ℝ 0 (iteratedDeriv 4 g) z := by rw [e3]; exact h2.derivWithin (by norm_num)
  refine ⟨(hg.differentiableAt (by norm_num)).hasDerivAt, ?_, ?_, ?_, h3.continuousAt⟩
  · rw [e1]; exact (h0.differentiableAt (by norm_num)).hasDerivAt
  · exact ((h1.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (congrFun e2 z).symm
  · exact ((h2.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (congrFun e3 z).symm

private lemma within_deriv_34 {S : Set ℝ} {G : ℝ → ℝ} (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ 4 G S) :
    ∀ x ∈ S, HasDerivWithinAt (iteratedDerivWithin 3 G S) (iteratedDerivWithin 4 G S x) S x := by
  have h1 : ContDiffOn ℝ 3 (derivWithin G S) S := hG.derivWithin hS (by norm_num)
  have e2 : iteratedDerivWithin 2 G S = derivWithin (derivWithin G S) S := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have e3 : iteratedDerivWithin 3 G S = derivWithin (iteratedDerivWithin 2 G S) S := by
    rw [iteratedDerivWithin_succ]
  have e4 : iteratedDerivWithin 4 G S = derivWithin (iteratedDerivWithin 3 G S) S := by
    rw [iteratedDerivWithin_succ]
  have h2 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 G S) S := by rw [e2]; exact h1.derivWithin hS (by norm_num)
  have h3 : ContDiffOn ℝ 1 (iteratedDerivWithin 3 G S) S := by rw [e3]; exact h2.derivWithin hS (by norm_num)
  intro x hx
  exact (((h3.differentiableOn (by norm_num)) x hx).hasDerivWithinAt).congr_deriv (congrFun e4 x).symm

/-- Fourth-order frame-change jet identity:
`g₄ D⁷ = λ³ (r D² - 10 s v t D + 15 s² v³)`. -/
theorem frame_jets_4 {S : Set ℝ} {G X g : ℝ → ℝ} {A B c s lam : ℝ}
    (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ 4 G S) (hg : ∀ y ∈ S, ContDiffAt ℝ 4 g (X y))
    (hX : ∀ y ∈ S, X y = A + lam * (c * y - s * G y))
    (hgX : ∀ y ∈ S, g (X y) = B + lam * (s * y + c * G y))
    (hcs : c ^ 2 + s ^ 2 = 1) (hlam : lam ≠ 0) :
    ∀ x ∈ S,
      iteratedDerivWithin 4 G S x * (c + s * deriv g (X x)) ^ 7 =
        lam ^ 3 * (iteratedDeriv 4 g (X x) * (c + s * deriv g (X x)) ^ 2 -
          10 * s * iteratedDeriv 2 g (X x) * iteratedDeriv 3 g (X x) * (c + s * deriv g (X x)) +
          15 * s ^ 2 * iteratedDeriv 2 g (X x) ^ 3) := by
  have J := FC.frame_jets hS (hG.of_le (by norm_num)) (fun y hy => (hg y hy).of_le (by norm_num))
    hX hgX hcs hlam
  have hG4 := within_deriv_34 hS hG
  set g1 := derivWithin G S
  set g2 := iteratedDerivWithin 2 G S
  set g3 := iteratedDerivWithin 3 G S
  set g4 := iteratedDerivWithin 4 G S
  intro x hx
  obtain ⟨hXd, _, he, _, hid3⟩ := J x hx
  obtain ⟨_, hd2, hd3, hd4, _⟩ := at_derivs4 (hg x hx)
  have hu : HasDerivWithinAt (deriv g ∘ X) (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x))) S x :=
    hd2.comp_hasDerivWithinAt x hXd
  have hv : HasDerivWithinAt (iteratedDeriv 2 g ∘ X) (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x))) S x :=
    hd3.comp_hasDerivWithinAt x hXd
  have ht : HasDerivWithinAt (iteratedDeriv 3 g ∘ X) (iteratedDeriv 4 g (X x) * (lam * (c - s * g1 x))) S x :=
    hd4.comp_hasDerivWithinAt x hXd
  have hDd : HasDerivWithinAt (fun z => c + s * (deriv g ∘ X) z)
      (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))) S x := (hu.const_mul s).const_add c
  have hD5 : HasDerivWithinAt (fun z => (c + s * (deriv g ∘ X) z) ^ 5)
      (5 * (c + s * (deriv g ∘ X) x) ^ 4 * (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x))))) S x := by
    have hp := hDd.pow 5
    rwa [show (5 : ℕ) - 1 = 4 from rfl, Nat.cast_ofNat] at hp
  have hL : HasDerivWithinAt (fun z => g3 z * (c + s * (deriv g ∘ X) z) ^ 5)
      (g4 x * (c + s * (deriv g ∘ X) x) ^ 5 +
        g3 x * (5 * (c + s * (deriv g ∘ X) x) ^ 4 *
          (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))))) S x :=
    (hG4 x hx).mul hD5
  have hR_in : HasDerivWithinAt
      (fun z => (iteratedDeriv 3 g ∘ X) z * (c + s * (deriv g ∘ X) z) -
        3 * s * ((iteratedDeriv 2 g ∘ X) z) ^ 2)
      (iteratedDeriv 4 g (X x) * (lam * (c - s * g1 x)) * (c + s * (deriv g ∘ X) x) +
        (iteratedDeriv 3 g ∘ X) x * (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))) -
        3 * s * (2 * (iteratedDeriv 2 g ∘ X) x * (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x))))) S x := by
    have hv2 : HasDerivWithinAt (fun z => ((iteratedDeriv 2 g ∘ X) z) ^ 2)
        (2 * (iteratedDeriv 2 g ∘ X) x * (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x)))) S x := by
      have hp := hv.pow 2
      rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at hp
    exact (ht.mul hDd).sub (hv2.const_mul (3 * s))
  have hR0 := hR_in.const_mul (lam ^ 2)
  have hR : HasDerivWithinAt (fun z => g3 z * (c + s * (deriv g ∘ X) z) ^ 5)
      (lam ^ 2 * (iteratedDeriv 4 g (X x) * (lam * (c - s * g1 x)) * (c + s * (deriv g ∘ X) x) +
        (iteratedDeriv 3 g ∘ X) x * (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))) -
        3 * s * (2 * (iteratedDeriv 2 g ∘ X) x * (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x)))))) S x :=
    hR0.congr_of_mem (fun z hz => by
      simp only [Function.comp]
      exact (J z hz).2.2.2.2) hx
  have e := (hS x hx).eq_deriv S hL hR
  simp only [Function.comp] at e
  set D := c + s * deriv g (X x)
  set v := iteratedDeriv 2 g (X x)
  set t := iteratedDeriv 3 g (X x)
  set r := iteratedDeriv 4 g (X x)
  linear_combination D ^ 2 * e +
    (lam ^ 3 * r * D ^ 2 - 5 * lam ^ 3 * s * v * t * D -
      5 * s * v * lam * (g3 x * D ^ 5)) * he -
    5 * s * v * lam * hid3

/-- Pointwise fourth-derivative bound:
`|g₄| ≤ (1 + sc^2)^(5/2) * (λ^3 |r| + 10 (sc + sm) kc λ^2 |t| + 15 (sc + sm)^2 kc^3)`. -/
theorem g4_bound {c s u D g1 g2 g3 g4 v t r lam sc sm kc : ℝ}
    (hD : 0 < D) (hDd : D = c + s * u) (hcs : c ^ 2 + s ^ 2 = 1)
    (h1 : g1 * D = c * u - s) (h2 : g2 * D ^ 3 = lam * v)
    (_h3 : g3 * D ^ 5 = lam ^ 2 * (t * D - 3 * s * v ^ 2))
    (h4 : g4 * D ^ 7 = lam ^ 3 * (r * D ^ 2 - 10 * s * v * t * D + 15 * s ^ 2 * v ^ 3))
    (hsc : |g1| ≤ sc) (hsm : |u| ≤ sm) (hk : g2 ^ 2 ≤ kc ^ 2 * (1 + g1 ^ 2) ^ 3)
    (hkc0 : 0 ≤ kc) (hlam0 : 0 ≤ lam) :
    |g4| ≤ p52 (1 + sc ^ 2) *
      (lam ^ 3 * |r| + 10 * (sc + sm) * kc * lam ^ 2 * |t| + 15 * (sc + sm) ^ 2 * kc ^ 3) := by
  set Q := 1 + g1 ^ 2 with hQdef
  set P := 1 + u ^ 2 with hPdef
  have hQ1 : 1 ≤ Q := by simp only [hQdef]; nlinarith [sq_nonneg g1]
  have hP1 : 1 ≤ P := by simp only [hPdef]; nlinarith [sq_nonneg u]
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hQP : Q * D ^ 2 = P := FC.q_id hDd hcs h1
  have hgu : (g1 - u) * D = -s * P := by simp only [hPdef]; linear_combination h1 - u * hDd
  have hsc0 : 0 ≤ sc := (abs_nonneg _).trans hsc
  have hsm0 : 0 ≤ sm := (abs_nonneg _).trans hsm
  have hsQm : 0 ≤ sc + sm := add_nonneg hsc0 hsm0
  have hQsc : Q ≤ 1 + sc ^ 2 := by
    have : g1 ^ 2 ≤ sc ^ 2 := by rw [← sq_abs g1]; exact pow_le_pow_left₀ (abs_nonneg _) hsc 2
    linarith
  have hQ52 : 1 ≤ p52 Q * D ^ 5 := by
    have hsq : 1 ≤ (p52 Q * D ^ 5) ^ 2 := by
      have e : (p52 Q * D ^ 5) ^ 2 = P ^ 5 := by
        unfold p52
        rw [mul_pow, mul_pow, Real.sq_sqrt hQ0.le, ← hQP]
        ring
      rw [e]; exact one_le_pow₀ hP1
    have hnn : 0 ≤ p52 Q * D ^ 5 := mul_nonneg (p52_nonneg' hQ0.le) (pow_nonneg hD.le 5)
    nlinarith
  have hQ2 : 1 ≤ Q ^ 2 * D ^ 4 := by
    have e : Q ^ 2 * D ^ 4 = P ^ 2 := by rw [← hQP]; ring
    rw [e]; nlinarith
  have hg2_abs : |g2| ≤ kc * (Q * √Q) := by
    rw [← Real.sqrt_sq (abs_nonneg g2)]
    refine sqrt_le_q' (by positivity) ?_
    have e : (kc * (Q * √Q)) ^ 2 = kc ^ 2 * Q ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0.le]; ring
    rw [e, sq_abs]; exact hk
  have hsDQ : |s| * D * Q = |g1 - u| := by
    have h1' : |g1 - u| * D = |s| * P := by
      have := congrArg abs hgu
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hD, abs_of_pos hP0] at this
      exact this
    have e : (|s| * D * Q) * D = |g1 - u| * D := by
      calc |s| * D * Q * D = |s| * (Q * D ^ 2) := by ring
        _ = |s| * P := by rw [hQP]
        _ = |g1 - u| * D := h1'.symm
    exact mul_right_cancel₀ hD.ne' e
  have hgu_le : |g1 - u| ≤ sc + sm := (abs_sub _ _).trans (add_le_add hsc hsm)
  have hsD_le : |s| * D ≤ (sc + sm) / Q := by
    rw [le_div_iff₀ hQ0, hsDQ]; exact hgu_le
  -- `|g4| * D^7` triangle inequality
  have hD7 : 0 < D ^ 7 := pow_pos hD 7
  have hA : |g4| * D ^ 7 ≤ lam ^ 3 * |r| * D ^ 2 + 10 * lam ^ 2 * |t| * (|s| * lam * |v| * D) +
      15 * (s ^ 2 * lam ^ 3 * |v| ^ 3) := by
    have e : |g4| * D ^ 7 = lam ^ 3 * |r * D ^ 2 - 10 * s * v * t * D + 15 * s ^ 2 * v ^ 3| := by
      rw [← abs_of_pos hD7, ← abs_mul, h4, abs_mul, abs_of_nonneg (pow_nonneg hlam0 3)]
    rw [e]
    have htri : |r * D ^ 2 - 10 * s * v * t * D + 15 * s ^ 2 * v ^ 3| ≤
        |r| * D ^ 2 + 10 * |s| * |v| * |t| * D + 15 * s ^ 2 * |v| ^ 3 := by
      calc |r * D ^ 2 - 10 * s * v * t * D + 15 * s ^ 2 * v ^ 3|
          ≤ |r * D ^ 2 - 10 * s * v * t * D| + |15 * s ^ 2 * v ^ 3| := abs_add_le _ _
        _ ≤ (|r * D ^ 2| + |10 * s * v * t * D|) + |15 * s ^ 2 * v ^ 3| := by
            gcongr; exact abs_sub _ _
        _ = |r| * D ^ 2 + 10 * |s| * |v| * |t| * D + 15 * s ^ 2 * |v| ^ 3 := by
            simp only [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg D), abs_of_nonneg (sq_nonneg s),
              abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos (by norm_num : (0 : ℝ) < 15),
              abs_of_pos hD]
    have hlam3 : 0 ≤ lam ^ 3 := pow_nonneg hlam0 3
    calc lam ^ 3 * |r * D ^ 2 - 10 * s * v * t * D + 15 * s ^ 2 * v ^ 3|
        ≤ lam ^ 3 * (|r| * D ^ 2 + 10 * |s| * |v| * |t| * D + 15 * s ^ 2 * |v| ^ 3) :=
          mul_le_mul_of_nonneg_left htri hlam3
      _ = lam ^ 3 * |r| * D ^ 2 + 10 * lam ^ 2 * |t| * (|s| * lam * |v| * D) +
          15 * (s ^ 2 * lam ^ 3 * |v| ^ 3) := by ring
  have hlamv : lam * |v| = |g2| * D ^ 3 := by
    have := congrArg abs h2
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hD 3), abs_of_nonneg hlam0] at this
    exact this.symm
  -- Term 1
  have hT1 : lam ^ 3 * |r| * D ^ 2 ≤ p52 Q * (lam ^ 3 * |r|) * D ^ 7 := by
    calc lam ^ 3 * |r| * D ^ 2
        ≤ lam ^ 3 * |r| * D ^ 2 * (p52 Q * D ^ 5) :=
          le_mul_of_one_le_right (by positivity) hQ52
      _ = p52 Q * (lam ^ 3 * |r|) * D ^ 7 := by ring
  -- Term 2
  have hT2_in : |s| * lam * |v| * D ≤ (sc + sm) * kc * √Q * D ^ 3 := by
    calc |s| * lam * |v| * D = (|s| * D) * (lam * |v|) := by ring
      _ = (|s| * D) * (|g2| * D ^ 3) := by rw [hlamv]
      _ ≤ ((sc + sm) / Q) * (kc * (Q * √Q) * D ^ 3) := by
          refine mul_le_mul hsD_le (mul_le_mul_of_nonneg_right hg2_abs (by positivity))
            (by positivity) (by positivity)
      _ = (sc + sm) * kc * √Q * D ^ 3 := by field_simp [hQ0.ne']
  have hT2 : 10 * lam ^ 2 * |t| * (|s| * lam * |v| * D) ≤
      p52 Q * (10 * (sc + sm) * kc * lam ^ 2 * |t|) * D ^ 7 := by
    calc 10 * lam ^ 2 * |t| * (|s| * lam * |v| * D)
        ≤ 10 * lam ^ 2 * |t| * ((sc + sm) * kc * √Q * D ^ 3) :=
          mul_le_mul_of_nonneg_left hT2_in (by positivity)
      _ ≤ 10 * lam ^ 2 * |t| * ((sc + sm) * kc * √Q * D ^ 3) * (Q ^ 2 * D ^ 4) :=
          le_mul_of_one_le_right (by positivity) hQ2
      _ = p52 Q * (10 * (sc + sm) * kc * lam ^ 2 * |t|) * D ^ 7 := by
          unfold p52; ring
  -- Term 3
  have hsD_sq : (|s| * D) ^ 2 ≤ ((sc + sm) / Q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsD_le 2
  have hg2_cu : |g2| ^ 3 ≤ kc ^ 3 * Q ^ 4 * √Q := by
    calc |g2| ^ 3 ≤ (kc * (Q * √Q)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hg2_abs 3
      _ = kc ^ 3 * Q ^ 3 * (√Q ^ 2 * √Q) := by ring
      _ = kc ^ 3 * Q ^ 4 * √Q := by rw [Real.sq_sqrt hQ0.le]; ring
  have hT3 : 15 * (s ^ 2 * lam ^ 3 * |v| ^ 3) ≤ p52 Q * (15 * (sc + sm) ^ 2 * kc ^ 3) * D ^ 7 := by
    have e1 : s ^ 2 * lam ^ 3 * |v| ^ 3 * D ^ 2 = (|s| * D) ^ 2 * (lam * |v|) ^ 3 := by
      rw [← sq_abs s]; ring
    have e2 : (|s| * D) ^ 2 * (lam * |v|) ^ 3 = (|s| * D) ^ 2 * |g2| ^ 3 * D ^ 9 := by
      rw [hlamv]; ring
    have hmain3 : (|s| * D) ^ 2 * |g2| ^ 3 ≤ (sc + sm) ^ 2 * kc ^ 3 * p52 Q := by
      calc (|s| * D) ^ 2 * |g2| ^ 3 ≤ ((sc + sm) / Q) ^ 2 * (kc ^ 3 * Q ^ 4 * √Q) :=
            mul_le_mul hsD_sq hg2_cu (by positivity) (by positivity)
        _ = (sc + sm) ^ 2 * kc ^ 3 * p52 Q := by unfold p52; field_simp [hQ0.ne']
    have hD2_pos : 0 < D ^ 2 := pow_pos hD 2
    have h3' : s ^ 2 * lam ^ 3 * |v| ^ 3 * D ^ 2 ≤ (sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 9 := by
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hmain3 (pow_nonneg hD.le 9)
    have h3'' : s ^ 2 * lam ^ 3 * |v| ^ 3 ≤ (sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 7 := by
      have : s ^ 2 * lam ^ 3 * |v| ^ 3 * D ^ 2 ≤ ((sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 7) * D ^ 2 := by
        calc s ^ 2 * lam ^ 3 * |v| ^ 3 * D ^ 2 ≤ (sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 9 := h3'
          _ = (sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 7 * D ^ 2 := by ring
      exact le_of_mul_le_mul_right this hD2_pos
    calc 15 * (s ^ 2 * lam ^ 3 * |v| ^ 3)
        ≤ 15 * ((sc + sm) ^ 2 * kc ^ 3 * p52 Q * D ^ 7) := by gcongr
      _ = p52 Q * (15 * (sc + sm) ^ 2 * kc ^ 3) * D ^ 7 := by ring
  have hsum : |g4| * D ^ 7 ≤ (p52 Q * (lam ^ 3 * |r| + 10 * (sc + sm) * kc * lam ^ 2 * |t| +
      15 * (sc + sm) ^ 2 * kc ^ 3)) * D ^ 7 := by
    calc |g4| * D ^ 7 ≤ lam ^ 3 * |r| * D ^ 2 + 10 * lam ^ 2 * |t| * (|s| * lam * |v| * D) +
          15 * (s ^ 2 * lam ^ 3 * |v| ^ 3) := hA
      _ ≤ p52 Q * (lam ^ 3 * |r|) * D ^ 7 +
          p52 Q * (10 * (sc + sm) * kc * lam ^ 2 * |t|) * D ^ 7 +
          p52 Q * (15 * (sc + sm) ^ 2 * kc ^ 3) * D ^ 7 := by gcongr
      _ = _ := by ring
  have hg4 : |g4| ≤ p52 Q * (lam ^ 3 * |r| + 10 * (sc + sm) * kc * lam ^ 2 * |t| +
      15 * (sc + sm) ^ 2 * kc ^ 3) := le_of_mul_le_mul_right hsum hD7
  exact hg4.trans (mul_le_mul_of_nonneg_right (p52_mono' hQ0.le hQsc) (by positivity))

/-- `L²` fourth-derivative transfer on `[p, q]`:
`√(∫_p^q G⁽⁴⁾²) ≤ (1+sc²)^{5/2} ((1+sm²)^{1/4} λ^{5/2} ‖g⁽⁴⁾‖_{L²(-1,1)} + 10(sc+sm)kc(1+sm²)^{1/4} λ^{3/2} n₃ + 15(sc+sm)² kc³ √(q-p))`. -/
theorem frame_change_g4_l2 {G X g : ℝ → ℝ} {p q A B c s lam β sm sc kc n3 n4 : ℝ}
    (hpq : p < q) (hG : ContDiffOn ℝ 4 G (Icc p q)) (hg : ∀ x ∈ Icc p q, ContDiffAt ℝ 4 g (X x))
    (hg1 : ∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 4 g x)
    (hXc : ContinuousOn X (Icc p q)) (hmono : StrictMonoOn X (Icc p q))
    (hmap : MapsTo X (Icc p q) (Icc (-1) 1))
    (hX : ∀ y ∈ Icc p q, X y = A + lam * (c * y - s * G y))
    (hgX : ∀ y ∈ Icc p q, g (X y) = B + lam * (s * y + c * G y))
    (hcs : c ^ 2 + s ^ 2 = 1) (hlam : 0 < lam) (hβ : 0 ≤ β) (hsm : 0 ≤ sm)
    (hn3 : 0 ≤ n3) (hn4 : 0 ≤ n4) (hlt : Real.arctan sm + β < π / 2)
    (hc : Real.cos β ≤ c) (hs : |s| ≤ Real.sin β)
    (hu : ∀ x ∈ Icc p q, |deriv g (X x)| ≤ sm)
    (hsc : ∀ x ∈ Icc p q, |derivWithin G (Icc p q) x| ≤ sc)
    (hk : ∀ x ∈ Icc p q,
      |iteratedDerivWithin 2 G (Icc p q) x| / (1 + derivWithin G (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc)
    (hint3 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 g x ^ 2 ≤ n3 ^ 2)
    (hint4 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 4 g x ^ 2 ≤ n4 ^ 2) :
    √(∫ x in p..q, iteratedDerivWithin 4 G (Icc p q) x ^ 2) ≤
      p52 (1 + sc ^ 2) *
        (√(√(1 + sm ^ 2)) * (lam ^ 2 * √lam) * n4 +
          10 * (sc + sm) * kc * √(√(1 + sm ^ 2)) * (lam * √lam) * n3 +
          15 * (sc + sm) ^ 2 * kc ^ 3 * √(q - p)) := by
  have hS : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have J := FC.frame_jets hS (hG.of_le (by norm_num)) (fun y hy => (hg y hy).of_le (by norm_num))
    hX hgX hcs hlam.ne'
  have J4 := frame_jets_4 hS hG hg hX hgX hcs hlam.ne'
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hkc : 0 ≤ kc := le_trans (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)) (hk p hp)
  have hsc0 : 0 ≤ sc := (abs_nonneg _).trans (hsc p hp)
  have hDpos : ∀ x ∈ Icc p q, 0 < c + s * deriv g (X x) := fun x hx =>
    (FC.slope_bound hβ hsm hlt hc hs (hu x hx)).1
  have hk' : ∀ x ∈ Icc p q, iteratedDerivWithin 2 G (Icc p q) x ^ 2 ≤
      kc ^ 2 * (1 + derivWithin G (Icc p q) x ^ 2) ^ 3 := by
    intro x hx
    set Q := 1 + derivWithin G (Icc p q) x ^ 2
    have hQ : 0 < Q := by positivity
    have h1 := hk x hx
    rw [FC.rpow32 hQ.le, div_le_iff₀ (by positivity)] at h1
    have h2 : iteratedDerivWithin 2 G (Icc p q) x ^ 2 ≤ (kc * (Q * √Q)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e : (kc * (Q * √Q)) ^ 2 = kc ^ 2 * Q ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ.le]; ring
    linarith
  set T3 := iteratedDeriv 3 g
  set T4 := iteratedDeriv 4 g
  have hT3c : ContinuousOn T3 (Icc (-1) 1) :=
    fun y hy => ((at_derivs4 (hg1 y hy)).2.2.2.1.continuousAt).continuousWithinAt
  have hT4c : ContinuousOn T4 (Icc (-1) 1) :=
    fun y hy => (at_derivs4 (hg1 y hy)).2.2.2.2.continuousWithinAt
  set K4 := p52 (1 + sc ^ 2) * lam ^ 3
  set K3 := p52 (1 + sc ^ 2) * (10 * (sc + sm) * kc * lam ^ 2)
  set K0 := p52 (1 + sc ^ 2) * (15 * (sc + sm) ^ 2 * kc ^ 3)
  set M := √(1 + sm ^ 2) / lam
  have hpt : ∀ x ∈ Icc p q, |iteratedDerivWithin 4 G (Icc p q) x| ≤ K4 * |T4 (X x)| + K3 * |T3 (X x)| + K0 := by
    intro x hx
    have h := g4_bound (hDpos x hx) rfl hcs (J x hx).2.1 (J x hx).2.2.2.1 (J x hx).2.2.2.2 (J4 x hx)
      (hsc x hx) (hu x hx) (hk' x hx) hkc hlam.le
    calc |iteratedDerivWithin 4 G (Icc p q) x| ≤ _ := h
      _ = K4 * |T4 (X x)| + K3 * |T3 (X x)| + K0 := by simp only [K4, K3, K0, T3, T4]; ring
  have hg1c : ContinuousOn (derivWithin G (Icc p q)) (Icc p q) := hG.continuousOn_derivWithin hS (by norm_num)
  have hX'c : ContinuousOn (fun x => lam * (c - s * derivWithin G (Icc p q) x)) (Icc p q) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hg1c))
  have hM : ∀ x ∈ Icc p q, 1 ≤ M * (lam * (c - s * derivWithin G (Icc p q) x)) := by
    intro x hx
    have he := (J x hx).2.2.1
    have hD := hDpos x hx
    set u := deriv g (X x)
    have hDle : c + s * u ≤ √(1 + sm ^ 2) := by
      rw [Real.le_sqrt hD.le (by positivity)]
      have hu2 : u ^ 2 ≤ sm ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x hx) 2
      nlinarith [sq_nonneg (c * u - s)]
    calc 1 = ((c - s * derivWithin G (Icc p q) x) * (c + s * u)) ^ 1 := by rw [he, pow_one]
      _ ≤ (c - s * derivWithin G (Icc p q) x) * √(1 + sm ^ 2) := by
          have hcm : 0 ≤ c - s * derivWithin G (Icc p q) x := by nlinarith
          nlinarith
      _ = M * (lam * (c - s * derivWithin G (Icc p q) x)) := by simp only [M]; field_simp [hlam.ne']
  have hM0 : 0 ≤ M := by positivity
  have hcov3 : ∫ x in p..q, T3 (X x) ^ 2 ≤ M * n3 ^ 2 :=
    FC.cov_bound hpq hXc (fun x hx => (J x hx).1) hX'c hmap
      (hmono.monotoneOn ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le) hT3c hM0 hM hint3
  have hcov4 : ∫ x in p..q, T4 (X x) ^ 2 ≤ M * n4 ^ 2 :=
    FC.cov_bound hpq hXc (fun x hx => (J x hx).1) hX'c hmap
      (hmono.monotoneOn ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le) hT4c hM0 hM hint4
  have hG4c : ContinuousOn (iteratedDerivWithin 4 G (Icc p q)) (Icc p q) :=
    hG.continuousOn_iteratedDerivWithin le_rfl hS
  have hT3Xc : ContinuousOn (fun x => K3 * |T3 (X x)|) (Icc p q) :=
    continuousOn_const.mul (hT3c.comp hXc hmap).abs
  have hT4Xc : ContinuousOn (fun x => K4 * |T4 (X x)|) (Icc p q) :=
    continuousOn_const.mul (hT4c.comp hXc hmap).abs
  have h12 : ContinuousOn (fun x => K4 * |T4 (X x)| + K3 * |T3 (X x)|) (Icc p q) := hT4Xc.add hT3Xc
  have hN4 : ∫ x in p..q, (K4 * |T4 (X x)|) ^ 2 ≤ (K4 * √M * n4) ^ 2 := by
    have e : (fun x => (K4 * |T4 (X x)|) ^ 2) = fun x => K4 ^ 2 * T4 (X x) ^ 2 := by
      funext x; rw [mul_pow, sq_abs]
    rw [e, intervalIntegral.integral_const_mul]
    calc K4 ^ 2 * ∫ x in p..q, T4 (X x) ^ 2 ≤ K4 ^ 2 * (M * n4 ^ 2) :=
          mul_le_mul_of_nonneg_left hcov4 (sq_nonneg _)
      _ = (K4 * √M * n4) ^ 2 := by
          have e1 : (K4 * √M * n4) ^ 2 = K4 ^ 2 * (√M) ^ 2 * n4 ^ 2 := by ring
          rw [e1, Real.sq_sqrt hM0]; ring
  have hN3 : ∫ x in p..q, (K3 * |T3 (X x)|) ^ 2 ≤ (K3 * √M * n3) ^ 2 := by
    have e : (fun x => (K3 * |T3 (X x)|) ^ 2) = fun x => K3 ^ 2 * T3 (X x) ^ 2 := by
      funext x; rw [mul_pow, sq_abs]
    rw [e, intervalIntegral.integral_const_mul]
    calc K3 ^ 2 * ∫ x in p..q, T3 (X x) ^ 2 ≤ K3 ^ 2 * (M * n3 ^ 2) :=
          mul_le_mul_of_nonneg_left hcov3 (sq_nonneg _)
      _ = (K3 * √M * n3) ^ 2 := by
          have e1 : (K3 * √M * n3) ^ 2 = K3 ^ 2 * (√M) ^ 2 * n3 ^ 2 := by ring
          rw [e1, Real.sq_sqrt hM0]; ring
  have hmink12 : √(∫ x in p..q, (K4 * |T4 (X x)| + K3 * |T3 (X x)|) ^ 2) ≤
      K4 * √M * n4 + K3 * √M * n3 := by
    have hm := Zone3V2.Z4.l2_mink hpq.le h12 hT4Xc hT3Xc
      (fun _ _ => le_of_eq (abs_of_nonneg (add_nonneg
        (mul_nonneg (by unfold K4; exact mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (abs_nonneg _))
        (mul_nonneg (by unfold K3; exact mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (abs_nonneg _)))))
      (fun x _ => mul_nonneg (by unfold K4; exact mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (abs_nonneg _))
      (fun x _ => mul_nonneg (by unfold K3; exact mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (abs_nonneg _))
    have hs4 : √(∫ x in p..q, (K4 * |T4 (X x)|) ^ 2) ≤ K4 * √M * n4 :=
      sqrt_le_q' (by unfold K4; exact mul_nonneg (mul_nonneg (mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) hn4) hN4
    have hs3 : √(∫ x in p..q, (K3 * |T3 (X x)|) ^ 2) ≤ K3 * √M * n3 :=
      sqrt_le_q' (by unfold K3; exact mul_nonneg (mul_nonneg (mul_nonneg (p52_nonneg' (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) hn3) hN3
    exact hm.trans (add_le_add hs4 hs3)
  have hN12 : ∫ x in p..q, (K4 * |T4 (X x)| + K3 * |T3 (X x)|) ^ 2 ≤ (K4 * √M * n4 + K3 * √M * n3) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink12 2
    rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg hpq.le fun _ _ => sq_nonneg _)] at h1
  have hK00 : 0 ≤ K0 := mul_nonneg (p52_nonneg' (by positivity)) (by positivity)
  have hN12_0 : 0 ≤ K4 * √M * n4 + K3 * √M * n3 := by
    unfold K4 K3
    have := p52_nonneg' (by positivity : 0 ≤ 1 + sc ^ 2)
    positivity
  have hL2 := FC.l2_add_const hpq.le hG4c h12 hK00 hN12_0 hpt hN12
  have hsM_lam3 : lam ^ 3 * √M = √(√(1 + sm ^ 2)) * (lam ^ 2 * √lam) := by
    rw [show M = √(1 + sm ^ 2) / lam by rfl, Real.sqrt_div (by positivity)]
    have e : lam ^ 3 / √lam = lam ^ 2 * √lam := by
      calc lam ^ 3 / √lam = lam ^ 2 * (√lam * √lam) / √lam := by rw [Real.mul_self_sqrt hlam.le]; ring
        _ = lam ^ 2 * √lam := by field_simp [(Real.sqrt_pos.2 hlam).ne']
    rw [show lam ^ 3 * (√(√(1 + sm ^ 2)) / √lam) = √(√(1 + sm ^ 2)) * (lam ^ 3 / √lam) by ring, e]
  have hsM_lam2 : lam ^ 2 * √M = √(√(1 + sm ^ 2)) * (lam * √lam) := by
    rw [show M = √(1 + sm ^ 2) / lam by rfl, Real.sqrt_div (by positivity)]
    have e : lam ^ 2 / √lam = lam * √lam := by
      calc lam ^ 2 / √lam = lam * (√lam * √lam) / √lam := by rw [Real.mul_self_sqrt hlam.le]; ring
        _ = lam * √lam := by field_simp [(Real.sqrt_pos.2 hlam).ne']
    rw [show lam ^ 2 * (√(√(1 + sm ^ 2)) / √lam) = √(√(1 + sm ^ 2)) * (lam ^ 2 / √lam) by ring, e]
  calc √(∫ x in p..q, iteratedDerivWithin 4 G (Icc p q) x ^ 2)
      ≤ K4 * √M * n4 + K3 * √M * n3 + K0 * √(q - p) := hL2
    _ = p52 (1 + sc ^ 2) * (√(√(1 + sm ^ 2)) * (lam ^ 2 * √lam) * n4 +
          10 * (sc + sm) * kc * √(√(1 + sm ^ 2)) * (lam * √lam) * n3 +
          15 * (sc + sm) ^ 2 * kc ^ 3 * √(q - p)) := by
        simp only [K4, K3, K0]
        calc p52 (1 + sc ^ 2) * lam ^ 3 * √M * n4 +
              p52 (1 + sc ^ 2) * (10 * (sc + sm) * kc * lam ^ 2) * √M * n3 +
              p52 (1 + sc ^ 2) * (15 * (sc + sm) ^ 2 * kc ^ 3) * √(q - p)
            = p52 (1 + sc ^ 2) * ((lam ^ 3 * √M) * n4 +
                10 * (sc + sm) * kc * (lam ^ 2 * √M) * n3 +
                15 * (sc + sm) ^ 2 * kc ^ 3 * √(q - p)) := by ring
          _ = _ := by rw [hsM_lam3, hsM_lam2]; ring

/-! ### Section 2: Third `sDer` on a single covered cone cylinder -/

theorem sDer_f_three {B : BSData} {τ p q s : ℝ} (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hf : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)))
    (hG : ContDiffOn ℝ 4 (fun y => B.h (τ, y)) (Icc p q))
    (hs : s ∈ Ioo (Real.log p) (Real.log q)) :
    sDer 3 (B.f τ) s = B.fD τ (Real.exp s) +
      3 * (Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) +
      Real.exp s ^ 3 * iteratedDerivWithin 4 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hyI : Real.exp s ∈ Ioo p q :=
    ⟨by rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.2 hs.1,
     by rw [← Real.exp_log hq0]; exact Real.exp_lt_exp.2 hs.2⟩
  have hsub : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  have hy_nhds_pq : Icc p q ∈ 𝓝 (Real.exp s) := Icc_mem_nhds hyI.1 hyI.2
  have hy_nhds_big : Icc yG0 (B.Ymax τ) ∈ 𝓝 (Real.exp s) := Icc_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq)
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hs2_fun : ∀ x ∈ Ioo (Real.log p) (Real.log q),
      sDer 2 (B.f τ) x = B.fD τ (Real.exp x) +
        Real.exp x ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp x) := fun x hx =>
    (sDer_f_identities hpq hp hq hf (hG.of_le (by norm_num)) hx).2.2
  have hs2_ev : sDer 2 (B.f τ) =ᶠ[𝓝 s] fun x =>
      Real.exp x * deriv (B.f τ) (Real.exp x) +
        Real.exp x ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp x) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    have hxI : Real.exp x ∈ Ioo p q :=
      ⟨by rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.2 hx.1,
       by rw [← Real.exp_log hq0]; exact Real.exp_lt_exp.2 hx.2⟩
    have hx_nhds_big : Icc yG0 (B.Ymax τ) ∈ 𝓝 (Real.exp x) :=
      Icc_mem_nhds (hp.trans_lt hxI.1) (hxI.2.trans_le hq)
    rw [hs2_fun x hx]
    show Real.exp x * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp x) + _ = _
    rw [derivWithin_of_mem_nhds hx_nhds_big]
  have hf_d1 : ContDiffOn ℝ ∞ (deriv (B.f τ)) (Ioo yG0 (B.Ymax τ)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (hf.mono Ioo_subset_Icc_self)).2
  have hf_d2 : ContDiffOn ℝ ∞ (deriv (deriv (B.f τ))) (Ioo yG0 (B.Ymax τ)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hf_d1).2
  have hf_d1_diff : DifferentiableAt ℝ (deriv (B.f τ)) (Real.exp s) :=
    (hf_d1.contDiffAt (Ioo_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq))).differentiableAt (by simp)
  have hf_d2_diff : DifferentiableAt ℝ (deriv (deriv (B.f τ))) (Real.exp s) :=
    (hf_d2.contDiffAt (Ioo_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq))).differentiableAt (by simp)
  have hG3_diff : DifferentiableAt ℝ (iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q)) (Real.exp s) :=
    ((within_deriv_34 hU_pq hG (Real.exp s) (Ioo_subset_Icc_self hyI)).differentiableWithinAt.differentiableAt
      hy_nhds_pq)
  have hterm1 : HasDerivAt (fun x => Real.exp x * deriv (B.f τ) (Real.exp x))
      (Real.exp s * deriv (B.f τ) (Real.exp s) +
        Real.exp s * (deriv (deriv (B.f τ)) (Real.exp s) * Real.exp s)) s :=
    (Real.hasDerivAt_exp s).mul (hf_d1_diff.hasDerivAt.comp s (Real.hasDerivAt_exp s))
  have hexp2 : HasDerivAt (fun x => Real.exp x ^ 2) (2 * Real.exp s * Real.exp s) s := by
    have := (Real.hasDerivAt_exp s).pow 2
    rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at this
  have hterm2 : HasDerivAt (fun x => Real.exp x ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp x))
      ((2 * Real.exp s * Real.exp s) * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) +
        Real.exp s ^ 2 * (deriv (iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q)) (Real.exp s) * Real.exp s)) s :=
    hexp2.mul (hG3_diff.hasDerivAt.comp s (Real.hasDerivAt_exp s))
  have hs3 : sDer 3 (B.f τ) s = deriv (sDer 2 (B.f τ)) s := by
    unfold sDer; rw [iteratedDeriv_succ]
  have hadd : HasDerivAt (fun x => Real.exp x * deriv (B.f τ) (Real.exp x) +
        Real.exp x ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp x))
      ((Real.exp s * deriv (B.f τ) (Real.exp s) +
          Real.exp s * (deriv (deriv (B.f τ)) (Real.exp s) * Real.exp s)) +
        ((2 * Real.exp s * Real.exp s) * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) +
          Real.exp s ^ 2 * (deriv (iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q)) (Real.exp s) * Real.exp s))) s :=
    hterm1.add hterm2
  rw [hs3, hs2_ev.deriv_eq, hadd.deriv]
  have hfev : B.f τ =ᶠ[𝓝 (Real.exp s)] deriv (fun y => B.h (τ, y)) := by
    filter_upwards [Ioo_mem_nhds (hp.trans_lt hyI.1) (hyI.2.trans_le hq)] with y hy
    show derivWithin (fun z => B.h (τ, z)) (Icc yG0 (B.Ymax τ)) y = deriv (fun z => B.h (τ, z)) y
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hdd_eq : deriv (deriv (B.f τ)) (Real.exp s) =
      iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
    have h1 : iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) =
        iteratedDeriv 3 (fun y => B.h (τ, y)) (Real.exp s) :=
      iteratedDerivWithin_eq_iteratedDeriv hU_pq
        ((hG.contDiffAt hy_nhds_pq).of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by norm_num : 3 ≤ 4))))
        (Ioo_subset_Icc_self hyI)
    have h2 : deriv (deriv (B.f τ)) (Real.exp s) = iteratedDeriv 3 (fun y => B.h (τ, y)) (Real.exp s) := by
      rw [hfev.deriv.deriv_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.trans h1.symm
  have hG4_eq : deriv (iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q)) (Real.exp s) =
      iteratedDerivWithin 4 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s) := by
    rw [← derivWithin_of_mem_nhds hy_nhds_pq, ← iteratedDerivWithin_succ]
  have hfD_eq : Real.exp s * deriv (B.f τ) (Real.exp s) = B.fD τ (Real.exp s) := by
    rw [← derivWithin_of_mem_nhds hy_nhds_big]; rfl
  rw [hfD_eq, hdd_eq, hG4_eq]; ring

private lemma piece_exp_l2_rescale_4 (G : ℝ → ℝ) {lam1 lamτ FLrel lam_fc p q a b Fb s_lim m_lim n3_lim n4_lim : ℝ}
    (hl1 : 0 < lam1) (hlτ : 0 < lamτ) (hFLrel : 0 < FLrel)
    (hlam_fc : 0 < lam_fc) (hlam_fc_eq : lam_fc = lamτ / (FLrel * lam1))
    (hpq : p < q) (hp0 : 0 < p) (hrlo : a ≤ lamτ * p / lam1) (hrhi : lamτ * q / lam1 ≤ b)
    (hFb0 : 0 ≤ Fb) (hsm0 : 0 ≤ s_lim) (hm0 : 0 ≤ m_lim) (hn30 : 0 ≤ n3_lim) (hn40 : 0 ≤ n4_lim)
    (hG_cd : ContDiffOn ℝ 4 G (Icc p q))
    (hL2_G : √(∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) ≤
      p52 (1 + Fb ^ 2) *
        (√(√(1 + s_lim ^ 2)) * (lam_fc ^ 2 * √lam_fc) * n4_lim +
          10 * (Fb + s_lim) * (lam_fc * m_lim) * √(√(1 + s_lim ^ 2)) * (lam_fc * √lam_fc) * n3_lim +
          15 * (Fb + s_lim) ^ 2 * (lam_fc * m_lim) ^ 3 * √(q - p))) :
    √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) ^ 2) ≤
      p52 (b / FLrel) * p52 (1 + Fb ^ 2) *
        (√(√(1 + s_lim ^ 2)) * n4_lim +
          10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * n3_lim +
          15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * √((b - a) / FLrel)) := by
  have _ := hm0
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hG4c : ContinuousOn (iteratedDerivWithin 4 G (Icc p q)) (Icc p q) :=
    hG_cd.continuousOn_iteratedDerivWithin le_rfl hU_pq
  have hmaps_exp : MapsTo Real.exp (uIcc (Real.log p) (Real.log q)) (Icc p q) := by
    intro s hs
    rw [uIcc_of_le hlog] at hs
    exact ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
           by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
  have hcv := intervalIntegral.integral_comp_mul_deriv'' (f := Real.exp) (f' := Real.exp)
    (g := fun y => y ^ 5 * iteratedDerivWithin 4 G (Icc p q) y ^ 2)
    Real.continuous_exp.continuousOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.continuous_exp.continuousOn ((continuousOn_id.pow 5).mul (hG4c.pow 2) |>.mono
      (mapsTo_iff_image_subset.1 hmaps_exp))
  rw [Real.exp_log hp0, Real.exp_log hq0] at hcv
  have hlog_eq : (∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) ^ 2) =
      ∫ y in p..q, y ^ 5 * iteratedDerivWithin 4 G (Icc p q) y ^ 2 := by
    rw [← hcv]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Function.comp_def]; ring
  have hpow_le : ∫ y in p..q, y ^ 5 * iteratedDerivWithin 4 G (Icc p q) y ^ 2 ≤
      q ^ 5 * ∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpq.le
      (((continuousOn_id.pow 5).mul (hG4c.pow 2)).intervalIntegrable_of_Icc hpq.le)
      ((continuousOn_const.mul (hG4c.pow 2)).intervalIntegrable_of_Icc hpq.le) fun y hy => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp0.le.trans hy.1) hy.2 5) (sq_nonneg _)
  have hsqrt_le : √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) ^ 2) ≤
      p52 q * √(∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) := by
    rw [hlog_eq]
    have hq5 : √(q ^ 5) = p52 q := by
      unfold p52
      rw [show q ^ 5 = (q ^ 2) ^ 2 * q by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg q)]
    calc √(∫ y in p..q, y ^ 5 * iteratedDerivWithin 4 G (Icc p q) y ^ 2)
        ≤ √(q ^ 5 * ∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) := Real.sqrt_le_sqrt hpow_le
      _ = √(q ^ 5) * √(∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) :=
          Real.sqrt_mul (pow_nonneg hq0.le 5) _
      _ = p52 q * √(∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) := by rw [hq5]
  have hb0 : 0 ≤ b := (div_nonneg (mul_nonneg hlτ.le hq0.le) hl1.le).trans hrhi
  have hqlam_le : q * lam_fc ≤ b / FLrel := by
    have e : q * lam_fc = (lamτ * q / lam1) / FLrel := by
      rw [hlam_fc_eq]; field_simp [hl1.ne', hFLrel.ne']
    rw [e]
    exact div_le_div_of_nonneg_right hrhi hFLrel.le
  have hp52_mul : p52 q * (lam_fc ^ 2 * √lam_fc) ≤ p52 (b / FLrel) := by
    have e : p52 q * (lam_fc ^ 2 * √lam_fc) = p52 (q * lam_fc) := by
      unfold p52; rw [Real.sqrt_mul hq0.le]; ring
    rw [e]
    exact p52_mono' (mul_nonneg hq0.le hlam_fc.le) hqlam_le
  have hcurv_mul : p52 q * lam_fc ^ 3 * √(q - p) ≤ p52 (b / FLrel) * √((b - a) / FLrel) := by
    have hlam_diff : lam_fc * (q - p) ≤ (b - a) / FLrel := by
      have e : lam_fc * (q - p) = (lamτ * q / lam1 - lamτ * p / lam1) / FLrel := by
        rw [hlam_fc_eq]; field_simp [hl1.ne', hFLrel.ne']
      rw [e]
      exact div_le_div_of_nonneg_right (sub_le_sub hrhi hrlo) hFLrel.le
    have e : p52 q * lam_fc ^ 3 * √(q - p) = p52 (q * lam_fc) * √(lam_fc * (q - p)) := by
      unfold p52
      rw [Real.sqrt_mul hq0.le, Real.sqrt_mul hlam_fc.le]
      calc (q ^ 2 * √q) * lam_fc ^ 3 * √(q - p)
          = q ^ 2 * √q * lam_fc ^ 2 * (√lam_fc * √lam_fc) * √(q - p) := by
              rw [Real.mul_self_sqrt hlam_fc.le]; ring
        _ = _ := by ring
    rw [e]
    exact mul_le_mul (p52_mono' (mul_nonneg hq0.le hlam_fc.le) hqlam_le)
      (Real.sqrt_le_sqrt hlam_diff) (Real.sqrt_nonneg _) (p52_nonneg' (div_nonneg hb0 hFLrel.le))
  calc √(∫ s in Real.log p..Real.log q,
          (Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) ^ 2)
      ≤ p52 q * √(∫ y in p..q, iteratedDerivWithin 4 G (Icc p q) y ^ 2) := hsqrt_le
    _ ≤ p52 q * (p52 (1 + Fb ^ 2) *
          (√(√(1 + s_lim ^ 2)) * (lam_fc ^ 2 * √lam_fc) * n4_lim +
            10 * (Fb + s_lim) * (lam_fc * m_lim) * √(√(1 + s_lim ^ 2)) * (lam_fc * √lam_fc) * n3_lim +
            15 * (Fb + s_lim) ^ 2 * (lam_fc * m_lim) ^ 3 * √(q - p))) :=
        mul_le_mul_of_nonneg_left hL2_G (p52_nonneg' hq0.le)
    _ = p52 (1 + Fb ^ 2) *
          (√(√(1 + s_lim ^ 2)) * (p52 q * (lam_fc ^ 2 * √lam_fc)) * n4_lim +
            10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * (p52 q * (lam_fc ^ 2 * √lam_fc)) * n3_lim +
            15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * (p52 q * lam_fc ^ 3 * √(q - p))) := by ring
    _ ≤ p52 (1 + Fb ^ 2) *
          (√(√(1 + s_lim ^ 2)) * p52 (b / FLrel) * n4_lim +
            10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * p52 (b / FLrel) * n3_lim +
            15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * (p52 (b / FLrel) * √((b - a) / FLrel))) := by
        have ht1 : 0 ≤ 10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * n3_lim := by positivity
        have ht2 : 0 ≤ 15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 := by positivity
        have hsum_le : √(√(1 + s_lim ^ 2)) * (p52 q * (lam_fc ^ 2 * √lam_fc)) * n4_lim +
              10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * (p52 q * (lam_fc ^ 2 * √lam_fc)) * n3_lim +
              15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * (p52 q * lam_fc ^ 3 * √(q - p)) ≤
            √(√(1 + s_lim ^ 2)) * p52 (b / FLrel) * n4_lim +
              10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * p52 (b / FLrel) * n3_lim +
              15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * (p52 (b / FLrel) * √((b - a) / FLrel)) := by
          gcongr
        exact mul_le_mul_of_nonneg_left hsum_le (p52_nonneg' (by positivity))
    _ = p52 (b / FLrel) * p52 (1 + Fb ^ 2) *
          (√(√(1 + s_lim ^ 2)) * n4_lim +
            10 * (Fb + s_lim) * m_lim * √(√(1 + s_lim ^ 2)) * n3_lim +
            15 * (Fb + s_lim) ^ 2 * m_lim ^ 3 * √((b - a) / FLrel)) := by ring

private lemma piece_geff_4_cont {gm : ℝ → ℝ} {X s_dir : ℝ} (hs : s_dir = 1 ∨ s_dir = -1)
    (hgm : ContDiffOn ℝ ∞ gm (Icc (-X) X)) {y : ℝ} (hy : y ∈ Ioo (-X) X) :
    ContDiffAt ℝ 4 (fun x => s_dir * gm (s_dir * x)) y := by
  have hmem : Icc (-X) X ∈ 𝓝 (s_dir * y) := by
    rcases hs with rfl | rfl
    · simpa using Icc_mem_nhds hy.1 hy.2
    · exact Icc_mem_nhds (by linarith [hy.2]) (by linarith [hy.1])
  have hgAt : ContDiffAt ℝ 4 gm (s_dir * y) := (hgm.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  exact contDiffAt_const.mul (hgAt.comp y (contDiffAt_const.mul contDiffAt_id))

private lemma piece_geff_4_l2 {gm : ℝ → ℝ} {X s_dir : ℝ} (hX2 : 2 ≤ X) (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (hgmS : ContDiffOn ℝ ∞ gm (Icc (-X) X)) :
    (∫ x in (-1 : ℝ)..1, iteratedDeriv 4 (fun x => s_dir * gm (s_dir * x)) x ^ 2) =
      ∫ x in (-1 : ℝ)..1, iteratedDeriv 4 gm x ^ 2 := by
  rcases hs_dir with rfl | rfl
  · have e : (fun x : ℝ => (1 : ℝ) * gm ((1 : ℝ) * x)) = gm := by funext x; simp
    rw [e]
  · have e : (fun x : ℝ => (-1 : ℝ) * gm ((-1 : ℝ) * x)) = fun x => -gm (-x) := by funext x; simp
    rw [e]
    have hgmO : ContDiffOn ℝ ∞ gm (Ioo (-X) X) := hgmS.mono Ioo_subset_Icc_self
    have hgm1O : ContDiffOn ℝ ∞ (deriv gm) (Ioo (-X) X) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgmO).2
    have hgm2O : ContDiffOn ℝ ∞ (deriv (deriv gm)) (Ioo (-X) X) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgm1O).2
    have hgm3O : ContDiffOn ℝ ∞ (deriv (deriv (deriv gm))) (Ioo (-X) X) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgm2O).2
    have hd0 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ gm (-y) := fun y hy =>
      (hgmO.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have hd1 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ (deriv gm) (-y) := fun y hy =>
      (hgm1O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have hd2 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ (deriv (deriv gm)) (-y) := fun y hy =>
      (hgm2O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have hd3 : ∀ y ∈ Ioo (-X) X, DifferentiableAt ℝ (deriv (deriv (deriv gm))) (-y) := fun y hy =>
      (hgm3O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
    have he1 : ∀ y ∈ Ioo (-X) X, deriv (fun z => -gm (-z)) y = deriv gm (-y) := fun y hy =>
      ((((hd0 y hy).hasDerivAt.comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring)).deriv
    have he2 : ∀ x ∈ Ioo (-X) X, iteratedDeriv 2 (fun z => -gm (-z)) x = -iteratedDeriv 2 gm (-x) := by
      intro x hx
      have hev : deriv (fun z => -gm (-z)) =ᶠ[𝓝 x] fun y => deriv gm (-y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact he1 y hy
      have hd : HasDerivAt (fun y => deriv gm (-y)) (-deriv (deriv gm) (-x)) x :=
        ((hd1 x hx).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv, iteratedDeriv_succ, iteratedDeriv_one]
    have he3 : ∀ x ∈ Ioo (-X) X, iteratedDeriv 3 (fun z => -gm (-z)) x = iteratedDeriv 3 gm (-x) := by
      intro x hx
      have hev : iteratedDeriv 2 (fun z => -gm (-z)) =ᶠ[𝓝 x] fun y => -deriv (deriv gm) (-y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [he2 y hy, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : HasDerivAt (fun y => -deriv (deriv gm) (-y)) (deriv (deriv (deriv gm)) (-x)) x :=
        (((hd2 x hx).hasDerivAt.comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have he4 : ∀ x ∈ Ioo (-X) X, iteratedDeriv 4 (fun z => -gm (-z)) x = -iteratedDeriv 4 gm (-x) := by
      intro x hx
      have hev : iteratedDeriv 3 (fun z => -gm (-z)) =ᶠ[𝓝 x] fun y => deriv (deriv (deriv gm)) (-y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [he3 y hy, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : HasDerivAt (fun y => deriv (deriv (deriv gm)) (-y))
          (-deriv (deriv (deriv (deriv gm))) (-x)) x :=
        ((hd3 x hx).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h4eq : ∀ x ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv 4 (fun z => -gm (-z)) x ^ 2 = iteratedDeriv 4 gm (-x) ^ 2 := fun x hx => by
      rw [he4 x ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩, neg_sq]
    rw [intervalIntegral_congr_Ioo' (by norm_num) h4eq,
      intervalIntegral.integral_comp_neg (f := fun t => iteratedDeriv 4 gm t ^ 2)]
    norm_num

private lemma piece_geff_bounds {gm : ℝ → ℝ} {X s_dir sm m2 n3 : ℝ}
    (hX2 : 2 ≤ X) (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (hgmS : ContDiffOn ℝ ∞ gm (Icc (-X) X))
    (hgm_slope : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv gm x| ≤ sm)
    (hgm_curv : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 gm x| ≤ m2)
    (hgm_l2_3 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ n3 ^ 2) :
    (∀ x ∈ Icc (-1 : ℝ) 1, |deriv (fun z => s_dir * gm (s_dir * z)) x| ≤ sm) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 (fun z => s_dir * gm (s_dir * z)) x| ≤ m2) ∧
    (∫ x in (-1 : ℝ)..1, iteratedDeriv 3 (fun z => s_dir * gm (s_dir * z)) x ^ 2 ≤ n3 ^ 2) := by
  let g_eff : ℝ → ℝ := fun z => s_dir * gm (s_dir * z)
  have hgeff_der : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv g_eff x| ≤ sm := by
    intro x hx
    rcases hs_dir with rfl | rfl
    · have e : g_eff = gm := by funext z; simp [g_eff]
      rw [e]; exact hgm_slope x hx
    · have eg : g_eff = fun z => -gm (-z) := by funext z; simp [g_eff]
      have hd : DifferentiableAt ℝ gm (-x) :=
        (hgmS.contDiffAt (Icc_mem_nhds (by linarith [hx.2, hX2]) (by linarith [hx.1, hX2]))).differentiableAt (by simp)
      have hdx : HasDerivAt (fun z => -gm (-z)) (deriv gm (-x)) x :=
        ((hd.hasDerivAt.comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
      rw [eg, hdx.deriv]
      exact hgm_slope (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgeff_curv : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 g_eff x| ≤ m2 := by
    intro x hx
    rcases hs_dir with rfl | rfl
    · have e : g_eff = gm := by funext z; simp [g_eff]
      rw [e]; exact hgm_curv x hx
    · have eg : g_eff = fun z => -gm (-z) := by funext z; simp [g_eff]
      have hgmO : ContDiffOn ℝ ∞ gm (Ioo (-X) X) := hgmS.mono Ioo_subset_Icc_self
      have hgm1O : ContDiffOn ℝ ∞ (deriv gm) (Ioo (-X) X) :=
        ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgmO).2
      have hdx : iteratedDeriv 2 g_eff x = -iteratedDeriv 2 gm (-x) := by
        have hev : deriv g_eff =ᶠ[𝓝 x] fun y => deriv gm (-y) := by
          filter_upwards [Ioo_mem_nhds (a := -X) (b := X) (by linarith [hx.1, hX2]) (by linarith [hx.2, hX2])] with y hy
          have hd : DifferentiableAt ℝ gm (-y) :=
            (hgmO.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
          rw [eg]
          exact (((hd.hasDerivAt.comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring)).deriv
        have hd1 : DifferentiableAt ℝ (deriv gm) (-x) :=
          (hgm1O.contDiffAt (Ioo_mem_nhds (by linarith [hx.2, hX2]) (by linarith [hx.1, hX2]))).differentiableAt (by simp)
        have hdd : HasDerivAt (fun y => deriv gm (-y)) (-deriv (deriv gm) (-x)) x :=
          ((hd1.hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring))
        rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hdd.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hdx, abs_neg]
      exact hgm_curv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgeff_l2_3 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 g_eff x ^ 2 ≤ n3 ^ 2 := by
    have hgm_geff3 : (∫ x in (-1 : ℝ)..1, iteratedDeriv 3 g_eff x ^ 2) =
        ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 := by
      rcases hs_dir with rfl | rfl
      · have e : g_eff = gm := by funext z; simp [g_eff]
        rw [e]
      · have eg : g_eff = fun z => -gm (-z) := by funext z; simp [g_eff]
        have hgmO : ContDiffOn ℝ ∞ gm (Ioo (-X) X) := hgmS.mono Ioo_subset_Icc_self
        have hgm1O : ContDiffOn ℝ ∞ (deriv gm) (Ioo (-X) X) :=
          ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgmO).2
        have hgm2O : ContDiffOn ℝ ∞ (deriv (deriv gm)) (Ioo (-X) X) :=
          ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hgm1O).2
        have he3 : ∀ y ∈ Ioo (-X) X, iteratedDeriv 3 g_eff y = iteratedDeriv 3 gm (-y) := by
          intro y hy
          have hev2 : iteratedDeriv 2 g_eff =ᶠ[𝓝 y] fun z => -deriv (deriv gm) (-z) := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            have hev1 : deriv g_eff =ᶠ[𝓝 z] fun w => deriv gm (-w) := by
              filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
              have hd : DifferentiableAt ℝ gm (-w) :=
                (hgmO.contDiffAt (Ioo_mem_nhds (by linarith [hw.2]) (by linarith [hw.1]))).differentiableAt (by simp)
              rw [eg]
              exact (((hd.hasDerivAt.comp w (hasDerivAt_neg w)).neg).congr_deriv (by ring)).deriv
            have hd1 : DifferentiableAt ℝ (deriv gm) (-z) :=
              (hgm1O.contDiffAt (Ioo_mem_nhds (by linarith [hz.2]) (by linarith [hz.1]))).differentiableAt (by simp)
            have hdd : HasDerivAt (fun w => deriv gm (-w)) (-deriv (deriv gm) (-z)) z :=
              ((hd1.hasDerivAt.comp z (hasDerivAt_neg z)).congr_deriv (by ring))
            rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq, hdd.deriv]
          have hd2 : DifferentiableAt ℝ (deriv (deriv gm)) (-y) :=
            (hgm2O.contDiffAt (Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1]))).differentiableAt (by simp)
          have hdd2 : HasDerivAt (fun z => -deriv (deriv gm) (-z)) (deriv (deriv (deriv gm)) (-y)) y :=
            (((hd2.hasDerivAt.comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring))
          rw [iteratedDeriv_succ, hev2.deriv_eq, hdd2.deriv, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
        have h3eq : ∀ y ∈ Ioo (-1 : ℝ) 1, iteratedDeriv 3 g_eff y ^ 2 = iteratedDeriv 3 gm (-y) ^ 2 := fun y hy => by
          rw [he3 y ⟨by linarith [hy.1, hX2], by linarith [hy.2, hX2]⟩]
        rw [intervalIntegral_congr_Ioo' (by norm_num) h3eq,
          intervalIntegral.integral_comp_neg (f := fun t => iteratedDeriv 3 gm t ^ 2)]
        norm_num
    rw [hgm_geff3]; exact hgm_l2_3
  exact ⟨hgeff_der, hgeff_curv, hgeff_l2_3⟩

private lemma piece_ray_frame_4 {S : Shrinker} {γ : ℝ × ℝ → ℂ} {B : BSData} {C : Cyl} {gm : ℝ → ℝ}
    {τ p q s_dir Fb : ℝ} {e_eff w : ℂ}
    (hCLp : 0 < C.L) (hlτ : 0 < B.lam τ) (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (he_eff : e_eff = (s_dir : ℂ) * C.e) (hw : w = S.rayDir * conj e_eff)
    (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hcosβ : Real.cos (π / 6) ≤ w.re) (hsinβ : |w.im| ≤ Real.sin (π / 6))
    (hgam : ∀ y ∈ Icc p q, γ ((B.P τ).t, B.ϑ (τ, y)) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ))
    (heta : ∀ y ∈ Icc p q, C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) = C.L * gm (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L))
    (hxi1 : ∀ y ∈ Icc p q, |C.xi (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ C.L)
    (_hpq : p < q) (hG_cd : ContDiffOn ℝ 4 (fun y => B.h (τ, y)) (Icc p q))
    (hG_deriv : ∀ y ∈ Icc p q, derivWithin (fun y => B.h (τ, y)) (Icc p q) y = B.f τ y) :
    let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
    let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
    let G : ℝ → ℝ := fun y => B.h (τ, y)
    let A0 : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.re |> (· / C.L)
    let B0_c : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.im |> (· / C.L)
    let lam_fc : ℝ := B.lam τ / C.L
    MapsTo X_eff (Icc p q) (Icc (-1) 1) ∧
    (∀ y ∈ Icc p q, X_eff y = A0 + lam_fc * (w.re * y - w.im * G y)) ∧
    (∀ y ∈ Icc p q, g_eff (X_eff y) = B0_c + lam_fc * (w.im * y + w.re * G y)) ∧
    ContinuousOn X_eff (Icc p q) ∧
    StrictMonoOn X_eff (Icc p q) := by
  let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
  let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
  let G : ℝ → ℝ := fun y => B.h (τ, y)
  let A0 : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.re |> (· / C.L)
  let B0_c : ℝ := (((B.P τ).xi : ℂ) - C.z0) * conj e_eff |>.im |> (· / C.L)
  let lam_fc : ℝ := B.lam τ / C.L
  have hlam_fc : 0 < lam_fc := div_pos hlτ hCLp
  have habs_s : |s_dir| = 1 := by rcases hs_dir with rfl | rfl <;> simp
  have hs2 : s_dir * s_dir = 1 := by rcases hs_dir with rfl | rfl <;> norm_num
  have hX_map : MapsTo X_eff (Icc p q) (Icc (-1) 1) := by
    intro y hy
    have hx : |X_eff y| ≤ 1 := by
      simp only [X_eff, abs_mul, habs_s, one_mul, abs_div, abs_of_pos hCLp, div_le_one hCLp]
      exact hxi1 y hy
    exact abs_le.1 hx
  have hX_id : ∀ y ∈ Icc p q, X_eff y = A0 + lam_fc * (w.re * y - w.im * G y) := by
    intro y hy
    set z := γ ((B.P τ).t, B.ϑ (τ, y))
    have hrot : (z - C.z0) * conj e_eff =
        (((B.P τ).xi : ℂ) - C.z0) * conj e_eff +
          (B.lam τ : ℂ) * (w * ((y : ℂ) + (G y : ℂ) * Complex.I)) := by
      rw [show z = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) from hgam y hy]
      unfold Shrinker.rayPt; simp only [hw, G]; ring
    have hre_lhs : ((z - C.z0) * conj e_eff).re = C.L * X_eff y := by
      have e : (z - C.z0) * conj e_eff = (s_dir : ℂ) * ((z - C.z0) * conj C.e) := by
        simp only [he_eff, map_mul, Complex.conj_ofReal]; ring
      rw [e, Complex.re_ofReal_mul]
      show s_dir * C.xi z = C.L * (s_dir * (C.xi z / C.L))
      field_simp [hCLp.ne']
    have hre : C.L * X_eff y = ((((B.P τ).xi : ℂ) - C.z0) * conj e_eff).re +
        B.lam τ * (w.re * y - w.im * G y) := by
      rw [← hre_lhs, hrot, Complex.add_re]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    simp only [A0, lam_fc]
    field_simp [hCLp.ne'] at hre ⊢
    linarith [hre]
  have hgX_id : ∀ y ∈ Icc p q, g_eff (X_eff y) = B0_c + lam_fc * (w.im * y + w.re * G y) := by
    intro y hy
    set z := γ ((B.P τ).t, B.ϑ (τ, y))
    have hg_lhs : g_eff (X_eff y) = s_dir * gm (C.xi z / C.L) := by
      simp only [g_eff, X_eff, z]
      rw [show s_dir * (s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)) =
          (s_dir * s_dir) * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L) by ring, hs2, one_mul]
    have him_lhs : ((z - C.z0) * conj e_eff).im = C.L * g_eff (X_eff y) := by
      have e : (z - C.z0) * conj e_eff = (s_dir : ℂ) * ((z - C.z0) * conj C.e) := by
        simp only [he_eff, map_mul, Complex.conj_ofReal]; ring
      rw [e, Complex.im_ofReal_mul]
      show s_dir * C.eta z = C.L * g_eff (X_eff y)
      rw [heta y hy, hg_lhs]; ring
    have hrot : (z - C.z0) * conj e_eff =
        (((B.P τ).xi : ℂ) - C.z0) * conj e_eff +
          (B.lam τ : ℂ) * (w * ((y : ℂ) + (G y : ℂ) * Complex.I)) := by
      rw [show z = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) from hgam y hy]
      unfold Shrinker.rayPt; simp only [hw, G]; ring
    have him : C.L * g_eff (X_eff y) = ((((B.P τ).xi : ℂ) - C.z0) * conj e_eff).im +
        B.lam τ * (w.im * y + w.re * G y) := by
      rw [← him_lhs, hrot, Complex.add_im]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    simp only [B0_c, lam_fc]
    field_simp [hCLp.ne'] at him ⊢
    linarith [him]
  have hXc : ContinuousOn X_eff (Icc p q) :=
    (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hG_cd.continuousOn)))).congr
      (fun y hy => hX_id y hy)
  have hXmono : StrictMonoOn X_eff (Icc p q) := by
    intro y1 hy1 y2 hy2 h12
    rw [hX_id y1 hy1, hX_id y2 hy2]
    have hGd : DifferentiableOn ℝ G (Icc p q) := hG_cd.differentiableOn (by norm_num)
    have hG_lip : |G y2 - G y1| ≤ Fb * (y2 - y1) := by
      have hm := (convex_Icc p q).norm_image_sub_le_of_norm_derivWithin_le hGd
        (fun z hz => by rw [Real.norm_eq_abs, hG_deriv z hz]; exact hf z hz) hy1 hy2
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 h12)] at hm
    have hsin' : |w.im| ≤ 1 / 2 := by rwa [Real.sin_pi_div_six] at hsinβ
    have hw_diff : |w.im * (G y2 - G y1)| ≤ (1 / 2) * (Fb * (y2 - y1)) := by
      rw [abs_mul]; exact mul_le_mul hsin' hG_lip (abs_nonneg _) (by norm_num)
    have hw_re_gt : (1 / 2) * Fb < w.re := by
      have hcos' : √3 / 2 ≤ w.re := by rwa [Real.cos_pi_div_six] at hcosβ
      have hsq3 : (0.8 : ℝ) < √3 / 2 := by
        have : (1.6 : ℝ) ^ 2 < 3 := by norm_num
        nlinarith [Real.lt_sqrt_of_sq_lt this]
      linarith [hFb25]
    have he : A0 + lam_fc * (w.re * y2 - w.im * G y2) - (A0 + lam_fc * (w.re * y1 - w.im * G y1)) =
        lam_fc * (w.re * (y2 - y1) - w.im * (G y2 - G y1)) := by ring
    have hpos_in : 0 < w.re * (y2 - y1) - w.im * (G y2 - G y1) := by
      have h1 := (abs_le.1 hw_diff).2
      have h2 : (1 / 2) * Fb * (y2 - y1) < w.re * (y2 - y1) :=
        mul_lt_mul_of_pos_right hw_re_gt (sub_pos.2 h12)
      linarith
    have hlt := mul_pos hlam_fc hpos_in
    linarith [he]
  exact ⟨hX_map, hX_id, hgX_id, hXc, hXmono⟩

/-- Graph restriction to a sub-interval `[ta, tb'] ⊆ [ta, tb]`. -/
theorem graphArc_restrict {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb tb' : ℝ} {um up : ℝ → ℝ}
    (hJ : GraphArc γ C ta tb um up) (_hta : ta ≤ tb') (htb' : tb' ≤ tb) :
    GraphArc γ C ta tb' um up :=
  let hsub : Icc ta tb' ⊆ Icc ta tb := Icc_subset_Icc_right htb'
  { cont_m := hJ.cont_m.mono hsub
    cont_p := hJ.cont_p.mono hsub
    le := fun t ht => hJ.le t (hsub ht)
    pos := fun t ht u hu => hJ.pos t (hsub ht) u hu
    left := fun t ht => hJ.left t (hsub ht)
    right := fun t ht => hJ.right t (hsub ht) }

/-- Single-member `L²` bound for `y^3 ∂_y^4 h` on `[ln p, ln q]` inside a fixed cone cylinder `(C, umσ, upσ)`. -/
private lemma piece_g4_l2_of_cyl {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    {C : Cyl} {umσ upσ : ℝ → ℝ} {τ p q a b yc Fb : ℝ}
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    (hJσ : GraphArc γ C B.t1 (B.P σ).t umσ upσ) (hθσ : B.ϑ₁ yc ∈ Icc (umσ B.t1) (upσ B.t1))
    (hτ : τ ∈ Icc B.τ₁ σ) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hrlo : a ≤ B.lam τ * p / B.lam1) (hrhi : B.lam τ * q / B.lam1 ≤ b)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y))) :
    √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 3 * iteratedDerivWithin 4 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) ^ 2) ≤
      p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
        (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) *
            √(∫ x in (-1 : ℝ)..1,
                dx 3 (graphFn γ C B.t1 umσ upσ) 4 (((B.P τ).t - B.t1) / C.L ^ 4) x ^ 2) +
          10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
          15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
            √((b - a) / coneFam.Lrel)) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
  have htτσ : (B.P τ).t ≤ (B.P σ).t := (htm τ hτ).2
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right htτσ).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  obtain ⟨C', um, up, ac, bc, hC', hArc, hOD, hJ, hθ, _hA, hdev, hcov_pq⟩ :=
    piece_uniform_cov hγ hτ hwinτ httτ hpq.le hcov
  have hCC' : C' = C := by
    cases C'; cases C
    obtain ⟨hz0', he', hL', hX'⟩ := hC'
    obtain ⟨hz0, he, hL, hX⟩ := hC
    simp only [Cyl.mk.injEq]
    exact ⟨hz0'.trans hz0.symm, he'.trans he.symm, hL'.trans hL.symm, hX'.trans hX.symm⟩
  subst C'
  have hCL : C.L = coneFam.Lrel * B.lam1 := hC.2.2.1
  have hCX : C.X = coneFam.X := hC.2.2.2
  have hCLp : 0 < C.L := C.L_pos
  have hX1 : 1 ≤ C.X := by rw [hCX]; norm_num [coneFam]
  have hX2 : 2 ≤ C.X := by rw [hCX]; norm_num [coneFam]
  have hFLrel : (0 : ℝ) < coneFam.Lrel := by norm_num [coneFam]
  have hFs0 : (0 : ℝ) ≤ coneFam.s0 := by norm_num [coneFam]
  have hsm_lim : coneFam.s0 + devC.d1 ≤ 1 / 4 := by norm_num [coneFam, devC]
  have hFm2 : (0 : ℝ) ≤ coneFam.m2 := by norm_num [coneFam]
  have hd1 : (0 : ℝ) ≤ devC.d1 := by norm_num [devC]
  have hd2 : (0 : ℝ) ≤ devC.d2 := by norm_num [devC]
  have hFn3 : (0 : ℝ) ≤ coneFam.n3 := by norm_num [coneFam]
  have hd3 : (0 : ℝ) ≤ devC.d3 := by norm_num [devC]
  -- `graphFn` agreement between `(um, up)` and `(umσ, upσ)` at `τM`
  set τM : ℝ := ((B.P τ).t - B.t1) / C.L ^ 4 with hτM_def
  have hτM_nn : 0 ≤ τM := div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le
  have hτM_τ : τM ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) := ⟨hτM_nn, le_rfl⟩
  have hτM_σ : τM ∈ Icc 0 (((B.P σ).t - B.t1) / C.L ^ 4) :=
    ⟨hτM_nn, div_le_div_of_nonneg_right (sub_le_sub_right htτσ _) (pow_pos hCLp 4).le⟩
  have hJτ_σ : GraphArc γ C B.t1 (B.P τ).t umσ upσ := graphArc_restrict hJσ httτ htτσ
  have heq_gm : ∀ x ∈ Icc (-C.X) C.X,
      graphFn γ C B.t1 um up (τM, x) = graphFn γ C B.t1 umσ upσ (τM, x) := by
    intro x hx
    obtain ⟨u1, hu1, hxi1, heta1, _⟩ := Gauge.graphFn_spec hJ hτM_τ hx
    obtain ⟨u2, hu2, hxi2, heta2, huniq2⟩ := Gauge.graphFn_spec hJτ_σ hτM_τ hx
    have hσ1 : B.t1 ∈ Icc B.t1 (B.P τ).t := ⟨le_rfl, httτ⟩
    have hστ' : (B.P τ).t ∈ Icc B.t1 (B.P τ).t := ⟨httτ, le_rfl⟩
    have heq0 := arcAt_unique (graphArc_slice hJ hσ1) (graphArc_slice hJτ_σ hσ1) hθ hθσ
    have hu_eq := Gauge.arcUnique I γ C B.t1 (B.P τ).t um up umσ upσ hγ hwinτ hJ hJτ_σ
      heq0.1 heq0.2 (B.P τ).t hστ'
    have h12 : u1 ∈ Icc (umσ (B.t1 + C.L ^ 4 * τM)) (upσ (B.t1 + C.L ^ 4 * τM)) := by
      have ht_eq : B.t1 + C.L ^ 4 * τM = (B.P τ).t := by simp only [τM]; field_simp [hCLp.ne']; ring
      rw [ht_eq, ← hu_eq.1, ← hu_eq.2, ← ht_eq]; exact hu1
    have hu_eq' : u1 = u2 := huniq2 u1 h12 hxi1
    rw [heta1, heta2, hu_eq']
  have heq_dx4 : ∫ x in (-1 : ℝ)..1, dx C.X (graphFn γ C B.t1 um up) 4 τM x ^ 2 =
      ∫ x in (-1 : ℝ)..1, dx 3 (graphFn γ C B.t1 umσ upσ) 4 τM x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [hCX]; show dx coneFam.X (graphFn γ C B.t1 um up) 4 τM x ^ 2 =
      dx 3 (graphFn γ C B.t1 umσ upσ) 4 τM x ^ 2
    have e3 : coneFam.X = (3 : ℝ) := by norm_num [coneFam]
    rw [e3]
    congr 1
    exact iteratedDerivWithin_congr (fun y hy => heq_gm y (by rwa [hCX, e3]))
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- 1. `g''''` transfer on `[p, q]`
  obtain ⟨s_dir, hs_dir, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨hq0_re, hq_im⟩ := hax_fn yc hyc hC
  let e_eff : ℂ := (s_dir : ℂ) * C.e
  have he_eff_norm : ‖e_eff‖ = 1 := by
    have habs : |s_dir| = 1 := by rcases hs_dir with rfl | rfl <;> simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs, one_mul, C.norm_e]
  let w : ℂ := S.rayDir * conj e_eff
  have hwn : ‖w‖ = 1 := by rw [norm_mul, Complex.norm_conj, S.norm_rayDir, he_eff_norm, mul_one]
  have hcs : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hwn, Complex.normSq_apply] at this; linarith
  have hw_conj : w = conj (C.e * conj ((s_dir : ℂ) * S.rayDir)) := by
    simp only [w, e_eff, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
  have hw_re : 0 < w.re := by rw [hw_conj, Complex.conj_re]; exact hq0_re
  have hw_im : |w.im| ≤ AX700 * w.re := by
    rw [hw_conj, Complex.conj_im, abs_neg, Complex.conj_re]
    exact hq_im.trans (mul_le_mul_of_nonneg_right hAX hq0_re.le)
  have hcosβ : Real.cos (π / 6) ≤ w.re := by
    rw [Real.cos_pi_div_six]
    have him2 : w.im ^ 2 ≤ AX700 ^ 2 * w.re ^ 2 := by
      calc w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
        _ ≤ (AX700 * w.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_im 2
        _ = AX700 ^ 2 * w.re ^ 2 := by ring
    have hre2 : 3 / 4 ≤ w.re ^ 2 := by nlinarith only [hcs, him2, show AX700 = 0.1743 by rfl]
    have hsq : (√(3 : ℝ) / 2) ^ 2 ≤ w.re ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num; exact hre2
    nlinarith only [hsq, hw_re, Real.sqrt_nonneg 3]
  have hsinβ : |w.im| ≤ Real.sin (π / 6) := by
    rw [Real.sin_pi_div_six]
    have hre1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
    calc |w.im| ≤ AX700 * w.re := hw_im
      _ ≤ 0.1743 * 1 := mul_le_mul_of_nonneg_left hre1 (by norm_num [AX700])
      _ ≤ 1 / 2 := by norm_num [AX700]
  set gm : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (τM, x)
  have hgmS : ContDiffOn ℝ ∞ gm (Icc (-C.X) C.X) := slice_smooth_le hγ hwinτ httτ hJ hτM_τ
  have hgm0S : ContDiffOn ℝ ∞ (fun x => graphFn γ C B.t1 um up (0, x)) (Icc (-C.X) C.X) :=
    slice_smooth_le hγ hwinτ httτ hJ ⟨le_rfl, hτM_nn⟩
  have hU_C : UniqueDiffOn ℝ (Icc (-C.X) C.X) := uniqueDiffOn_Icc (by linarith [C.X_pos])
  have hgmD_Ioo : ∀ k : ℕ, ∀ x ∈ Ioo (-C.X) C.X,
      dx C.X (graphFn γ C B.t1 um up) k τM x = iteratedDeriv k gm x := fun k x hx =>
    iteratedDerivWithin_eq_iteratedDeriv hU_C
      ((hgmS.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (WithTop.coe_le_coe.2 le_top))
      (Ioo_subset_Icc_self hx)
  have hτ0 : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) := ⟨le_rfl, hτM_nn⟩
  have hdev_τM := hdev τM hτM_τ
  have h1m : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) := hθ
  have h_arc_slice := graphArc_slice hJ ⟨le_rfl, httτ⟩
  obtain ⟨hma, hpb⟩ := arcAt_unique h_arc_slice hArc.1 h1m hArc.2
  have hgm_slope : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv gm x| ≤ coneFam.s0 + devC.d1 := by
    intro x hx
    have hxO : x ∈ Ioo (-C.X) C.X := ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩
    have hxX : x ∈ Icc (-C.X) C.X := Ioo_subset_Icc_self hxO
    rw [← iteratedDeriv_one, ← hgmD_Ioo 1 x hxO]
    have h0 : |dx C.X (graphFn γ C B.t1 um up) 1 0 x| ≤ coneFam.s0 := by
      rw [dx_zero hma hpb 1 x]; exact hOD.slope x hxX
    calc |dx C.X (graphFn γ C B.t1 um up) 1 τM x|
        ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 x| +
            |dx C.X (graphFn γ C B.t1 um up) 1 τM x - dx C.X (graphFn γ C B.t1 um up) 1 0 x| :=
          by calc |dx C.X (graphFn γ C B.t1 um up) 1 τM x|
              = |dx C.X (graphFn γ C B.t1 um up) 1 0 x +
                  (dx C.X (graphFn γ C B.t1 um up) 1 τM x - dx C.X (graphFn γ C B.t1 um up) 1 0 x)| :=
                congrArg abs (by ring)
            _ ≤ _ := abs_add_le _ _
      _ ≤ coneFam.s0 + devC.d1 := add_le_add h0 (hdev_τM.1 x hx).1
  have hgm_curv : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 gm x| ≤ coneFam.m2 + devC.d2 := by
    intro x hx
    have hxO : x ∈ Ioo (-C.X) C.X := ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩
    have hxX : x ∈ Icc (-C.X) C.X := Ioo_subset_Icc_self hxO
    rw [← hgmD_Ioo 2 x hxO]
    have h0 : |dx C.X (graphFn γ C B.t1 um up) 2 0 x| ≤ coneFam.m2 := by
      rw [dx_zero hma hpb 2 x]; exact hOD.curv x hxX
    calc |dx C.X (graphFn γ C B.t1 um up) 2 τM x|
        ≤ |dx C.X (graphFn γ C B.t1 um up) 2 0 x| +
            |dx C.X (graphFn γ C B.t1 um up) 2 τM x - dx C.X (graphFn γ C B.t1 um up) 2 0 x| :=
          by calc |dx C.X (graphFn γ C B.t1 um up) 2 τM x|
              = |dx C.X (graphFn γ C B.t1 um up) 2 0 x +
                  (dx C.X (graphFn γ C B.t1 um up) 2 τM x - dx C.X (graphFn γ C B.t1 um up) 2 0 x)| :=
                congrArg abs (by ring)
            _ ≤ _ := abs_add_le _ _
      _ ≤ coneFam.m2 + devC.d2 := add_le_add h0 (hdev_τM.1 x hx).2
  have hgm_l2_3 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ (coneFam.n3 + devC.d3) ^ 2 := by
    have h0c : ContinuousOn (fun y => dx C.X (graphFn γ C B.t1 um up) 3 0 y) (Icc (-C.X) C.X) :=
      hgm0S.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hU_C
    have hτc : ContinuousOn (fun y => dx C.X (graphFn γ C B.t1 um up) 3 τM y) (Icc (-C.X) C.X) :=
      hgmS.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hU_C
    have hl2_0 : ∫ y in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 0 y ^ 2 ≤ coneFam.n3 ^ 2 := by
      have e : (∫ y in (-C.X)..C.X, dx C.X (graphFn γ C B.t1 um up) 3 0 y ^ 2) =
          ∫ y in (-C.X)..C.X, dx C.X (h0Fn γ C B.t1 ac bc) 3 0 y ^ 2 := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [dx_zero hma hpb 3 y]; rfl
      rw [e]; exact hOD.l2
    have hmn := member_n hX1 h0c hτc hl2_0 hFn3 hdev_τM.2 hd3
    have heq : ∀ y ∈ Ioo (-1 : ℝ) 1, iteratedDeriv 3 gm y ^ 2 = dx C.X (graphFn γ C B.t1 um up) 3 τM y ^ 2 := by
      intro y hy
      rw [hgmD_Ioo 3 y ⟨by linarith [hy.1, hX2], by linarith [hy.2, hX2]⟩]
    exact (intervalIntegral_congr_Ioo' (by norm_num) heq).trans_le hmn
  set n4 : ℝ := √(∫ x in (-1 : ℝ)..1, dx 3 (graphFn γ C B.t1 umσ upσ) 4 τM x ^ 2)
  have hgm_l2_4 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 4 gm x ^ 2 ≤ n4 ^ 2 := by
    have heq4 : ∀ y ∈ Ioo (-1 : ℝ) 1, iteratedDeriv 4 gm y ^ 2 = dx C.X (graphFn γ C B.t1 um up) 4 τM y ^ 2 := by
      intro y hy
      rw [hgmD_Ioo 4 y ⟨by linarith [hy.1, hX2], by linarith [hy.2, hX2]⟩]
    rw [intervalIntegral_congr_Ioo' (by norm_num) heq4, heq_dx4]
    exact (Real.sq_sqrt (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)).symm.le
  let g_eff : ℝ → ℝ := fun x => s_dir * gm (s_dir * x)
  let X_eff : ℝ → ℝ := fun y => s_dir * (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
  let G : ℝ → ℝ := fun y => B.h (τ, y)
  have hsub_pq : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  have hf_cd : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)) := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hG_cd_big : ContDiffOn ℝ ∞ G (Icc yG0 (B.Ymax τ)) := h_contDiffOn_of_smooth hYτ hrayτ hf_cd
  have hG_cd : ContDiffOn ℝ 4 G (Icc p q) := (hG_cd_big.mono hsub_pq).of_le (WithTop.coe_le_coe.2 le_top)
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hU_big : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hYτ
  have hG_deriv : ∀ y ∈ Icc p q, derivWithin G (Icc p q) y = B.f τ y := by
    intro y hy
    have hd : DifferentiableWithinAt ℝ G (Icc yG0 (B.Ymax τ)) y :=
      (hG_cd_big.differentiableOn (by simp)) y (hsub_pq hy)
    exact ((hd.hasDerivWithinAt.mono hsub_pq).derivWithin (hU_pq y hy)).trans rfl
  have hgam : ∀ y ∈ Icc p q,
      γ ((B.P τ).t, B.ϑ (τ, y)) = (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) := by
    intro y hy
    rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
    exact congrArg (fun q => ((B.P τ).lam : ℂ) * q + ((B.P τ).xi : ℂ)) (hrayτ.graph y (hsub_pq hy))
  have heta : ∀ y ∈ Icc p q,
      C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) = C.L * gm (C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L) := by
    intro y hy
    exact eta_at hJ ⟨httτ, le_rfl⟩ (hcov_pq y hy).1 (y := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L)
      (by field_simp [hCLp.ne'])
  obtain ⟨hX_map, hX_id, hgX_id, hXc, hXmono⟩ :=
    piece_ray_frame_4 hCLp hlτ hs_dir rfl rfl hFb25 hf hcosβ hsinβ hgam heta
      (fun y hy => (hcov_pq y hy).2) hpq hG_cd hG_deriv
  have hgeff_1 : ∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 4 g_eff x := fun x hx =>
    piece_geff_4_cont hs_dir hgmS ⟨by linarith [hx.1, hX2], by linarith [hx.2, hX2]⟩
  have hgeff_at : ∀ x ∈ Icc p q, ContDiffAt ℝ 4 g_eff (X_eff x) :=
    fun x hx => hgeff_1 (X_eff x) (hX_map hx)
  obtain ⟨hgeff_der, hgeff_curv, hgeff_l2_3⟩ :=
    piece_geff_bounds hX2 hs_dir hgmS hgm_slope hgm_curv hgm_l2_3
  have hgeff_l2_4 : ∫ x in (-1 : ℝ)..1, iteratedDeriv 4 g_eff x ^ 2 ≤ n4 ^ 2 := by
    rw [piece_geff_4_l2 hX2 hs_dir hgmS]
    exact hgm_l2_4
  have hlam_fc : 0 < B.lam τ / C.L := div_pos hlτ hCLp
  have hsm0 : 0 ≤ coneFam.s0 + devC.d1 := add_nonneg hFs0 hd1
  have hm0 : 0 ≤ coneFam.m2 + devC.d2 := add_nonneg hFm2 hd2
  have hn30 : 0 ≤ coneFam.n3 + devC.d3 := add_nonneg hFn3 hd3
  have hn40 : 0 ≤ n4 := Real.sqrt_nonneg _
  have hltβ : Real.arctan (coneFam.s0 + devC.d1) + π / 6 < π / 2 := by
    have : Real.arctan (coneFam.s0 + devC.d1) ≤ π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith)
    linarith [Real.pi_pos]
  obtain ⟨-, hcurv_id, -⟩ :=
    FC.frame_change_core (sc := Fb) (kc := (B.lam τ / C.L) * (coneFam.m2 + devC.d2))
      hpq (hG_cd.of_le (by norm_num)) (fun x hx => (hgeff_at x hx).of_le (by norm_num))
      hXc hXmono hX_map hX_id hgX_id hcs hlam_fc
      (by positivity : (0 : ℝ) ≤ π / 6) hsm0 hn30 hltβ hcosβ hsinβ
      (fun x hx => hgeff_der (X_eff x) (hX_map hx))
  have hkc_bound : ∀ x ∈ Icc p q,
      |iteratedDerivWithin 2 G (Icc p q) x| / (1 + derivWithin G (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤
        (B.lam τ / C.L) * (coneFam.m2 + devC.d2) := by
    intro x hx
    rw [← abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _), ← abs_div]
    rw [hcurv_id x hx, abs_mul, abs_of_pos hlam_fc]
    refine mul_le_mul_of_nonneg_left ?_ hlam_fc.le
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _)]
    exact (div_le_self (abs_nonneg _) (by
      have h1 : 1 ≤ 1 + deriv g_eff (X_eff x) ^ 2 := by linarith [sq_nonneg (deriv g_eff (X_eff x))]
      exact Real.one_le_rpow h1 (by norm_num))).trans
      (hgeff_curv (X_eff x) (hX_map hx))
  have hL2_G4 := frame_change_g4_l2 hpq hG_cd hgeff_at hgeff_1 hXc hXmono hX_map hX_id hgX_id hcs hlam_fc
    (by positivity : (0 : ℝ) ≤ π / 6) hsm0 hn30 hn40 hltβ hcosβ hsinβ
    (fun x hx => hgeff_der (X_eff x) (hX_map hx))
    (fun x hx => by rw [hG_deriv x hx]; exact hf x hx)
    hkc_bound hgeff_l2_3 hgeff_l2_4
  have hlam_fc_eq : B.lam τ / C.L = B.lam τ / (coneFam.Lrel * B.lam1) := by rw [hCL]
  exact piece_exp_l2_rescale_4 G hl1 hlτ hFLrel hlam_fc hlam_fc_eq hpq hp0 hrlo hrhi
    hFb0 hsm0 hm0 hn30 hn40 hG_cd hL2_G4

/-- Single-member `L²` bound for `sDer 3 (B.v τ)` on `[ln p, ln q]` inside a fixed cone cylinder `(C, umσ, upσ)`. -/
theorem piece_l2_k3_of_cyl {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    (hα1 : |B.alpha B.τ₁| ≤ alpha1)
    {C : Cyl} {umσ upσ : ℝ → ℝ} {τ p q a b yc Fb D1 : ℝ}
    (hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C)
    (hJσ : GraphArc γ C B.t1 (B.P σ).t umσ upσ) (hθσ : B.ϑ₁ yc ∈ Icc (umσ B.t1) (upσ B.t1))
    (hτ : τ ∈ Icc B.τ₁ σ) (hpq : p < q) (hp : yG0 ≤ p) (hq : q ≤ B.Ymax τ)
    (hrlo : a ≤ B.lam τ * p / B.lam1) (hrhi : B.lam τ * q / B.lam1 ≤ b)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hf : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb)
    (hD1 : 0 ≤ D1) (hfD : ∀ y ∈ Icc p q, |B.fD τ y| ≤ D1)
    (hcov : ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y))) :
    √(∫ s in Real.log p..Real.log q, sDer 3 (B.v τ) s ^ 2) ≤
      p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
        (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) *
            √(∫ x in (-1 : ℝ)..1,
                dx 3 (graphFn γ C B.t1 umσ upσ) 4 (((B.P τ).t - B.t1) / C.L ^ 4) x ^ 2) +
          10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
          15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
            √((b - a) / coneFam.Lrel)) +
        3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
          (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
            3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
              √((b - a) / coneFam.Lrel))) +
        (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p)) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hYτ : yG0 < B.Ymax τ := by linarith [hp, hpq, hq]
  have hp0 : 0 < p := by unfold yG0 at hp; linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
  have hsub_pq : Icc p q ⊆ Icc yG0 (B.Ymax τ) := Icc_subset_Icc hp hq
  let G : ℝ → ℝ := fun y => B.h (τ, y)
  have hf_cd : ContDiffOn ℝ ∞ (B.f τ) (Icc yG0 (B.Ymax τ)) := f_contDiffOn_of_smooth hsm hτ hl1 hlτ
  have hrayτ := (hBS τ hτ).1.2.1.ray
  have hG_cd_big : ContDiffOn ℝ ∞ G (Icc yG0 (B.Ymax τ)) := h_contDiffOn_of_smooth hYτ hrayτ hf_cd
  have hG_cd : ContDiffOn ℝ 4 G (Icc p q) := (hG_cd_big.mono hsub_pq).of_le (WithTop.coe_le_coe.2 le_top)
  have hU_pq : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hU_big : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hYτ
  have hG4_l2 := piece_g4_l2_of_cyl hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hC hJσ hθσ
    hτ hpq hp hq hrlo hrhi hyc hAX hFb0 hFb25 hf hcov
  have hG3_l2 := piece_g3_l2 hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hτ hpq hp hq hrlo hrhi
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam, devC])
    (by norm_num [coneFam]) (by norm_num [devC]) (by norm_num [devC]) (by norm_num [coneFam]) (by norm_num [devC])
    hyc hAX hFb0 hFb25 hf hcov
  have hmaps_pq : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc p q) := fun s hs =>
    ⟨by rw [← Real.exp_log hp0]; exact Real.exp_le_exp.2 hs.1,
     by rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hs.2⟩
  have hmaps_big : MapsTo Real.exp (Icc (Real.log p) (Real.log q)) (Icc yG0 (B.Ymax τ)) :=
    hmaps_pq.mono subset_rfl hsub_pq
  let A4_fn : ℝ → ℝ := fun s => |Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)|
  let A3_fn : ℝ → ℝ := fun s => 3 * |Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)|
  let B_fn : ℝ → ℝ := fun s => |B.fD τ (Real.exp s)| + pExp ^ 3 * |U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|
  let F3 : ℝ → ℝ := fun s => B.fD τ (Real.exp s) +
    3 * (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) +
    Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s) -
    pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)
  have hfD_cont : ContinuousOn (fun s => B.fD τ (Real.exp s)) (Icc (Real.log p) (Real.log q)) := by
    have e : (fun s => B.fD τ (Real.exp s)) =
        fun s => Real.exp s * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) (Real.exp s) := rfl
    rw [e]
    exact Real.continuous_exp.continuousOn.mul
      ((hf_cd.continuousOn_derivWithin hU_big (WithTop.coe_le_coe.2 le_top)).comp
        Real.continuous_exp.continuousOn hmaps_big)
  have hU_cont : ContinuousOn (fun s => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s))
      (Icc (Real.log p) (Real.log q)) := by
    unfold U1At U1
    exact continuousOn_const.mul
      (((Real.continuous_exp.continuousOn.const_mul _).div_const _).rpow continuousOn_const fun s _ =>
        Or.inl (div_pos (mul_pos hlτ (Real.exp_pos s)) hl1).ne')
  have hG3_cont : ContinuousOn (fun s => Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s))
      (Icc (Real.log p) (Real.log q)) :=
    (Real.continuous_exp.continuousOn.pow 2).mul
      (((hG_cd.of_le (by norm_num)).continuousOn_iteratedDerivWithin le_rfl hU_pq).comp
        Real.continuous_exp.continuousOn hmaps_pq)
  have hG4_cont : ContinuousOn (fun s => Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s))
      (Icc (Real.log p) (Real.log q)) :=
    (Real.continuous_exp.continuousOn.pow 3).mul
      ((hG_cd.continuousOn_iteratedDerivWithin le_rfl hU_pq).comp Real.continuous_exp.continuousOn hmaps_pq)
  have hA4c : ContinuousOn A4_fn (Icc (Real.log p) (Real.log q)) := hG4_cont.abs
  have hA3c : ContinuousOn A3_fn (Icc (Real.log p) (Real.log q)) := continuousOn_const.mul hG3_cont.abs
  have hBc : ContinuousOn B_fn (Icc (Real.log p) (Real.log q)) :=
    hfD_cont.abs.add (continuousOn_const.mul hU_cont.abs)
  have hFc : ContinuousOn F3 (Icc (Real.log p) (Real.log q)) :=
    ((hfD_cont.add (continuousOn_const.mul hG3_cont)).add hG4_cont).sub (continuousOn_const.mul hU_cont)
  have hmink1 := Zone3V2.Z4.l2_mink hlog hFc hA4c (hA3c.add hBc)
    (fun s _ => by
      have hp3 : (0 : ℝ) ≤ pExp ^ 3 := by norm_num [pExp]
      calc |F3 s|
          = |(Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) +
              ((3 * (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s))) +
              (B.fD τ (Real.exp s) - pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)))| :=
            congrArg abs (by simp only [F3]; ring)
        _ ≤ A4_fn s + |3 * (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s)) +
              (B.fD τ (Real.exp s) - pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s))| :=
            abs_add_le _ _
        _ ≤ A4_fn s + (|3 * (Real.exp s ^ 2 * iteratedDerivWithin 3 G (Icc p q) (Real.exp s))| +
              |B.fD τ (Real.exp s) - pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|) := by
            gcongr; exact abs_add_le _ _
        _ ≤ A4_fn s + (A3_fn s + B_fn s) := by
            gcongr
            · simp only [A3_fn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; rfl
            · calc |B.fD τ (Real.exp s) - pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)|
                  ≤ |B.fD τ (Real.exp s)| + |pExp ^ 3 * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)| :=
                    abs_sub _ _
                _ = B_fn s := by simp only [B_fn, abs_mul, abs_of_nonneg hp3])
    (fun _ _ => abs_nonneg _)
    (fun _ _ => add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num [pExp]) (abs_nonneg _))))
  have hmink2 := Zone3V2.Z4.l2_mink hlog (hA3c.add hBc) hA3c hBc
    (fun s _ => (abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num [pExp]) (abs_nonneg _))))).le)
    (fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
    (fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num [pExp]) (abs_nonneg _)))
  have hA4_eq : (∫ s in Real.log p..Real.log q, A4_fn s ^ 2) =
      ∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 3 * iteratedDerivWithin 4 G (Icc p q) (Real.exp s)) ^ 2 :=
    intervalIntegral.integral_congr fun s _ => by simp only [A4_fn, sq_abs]
  have hA3_eq : (∫ s in Real.log p..Real.log q, A3_fn s ^ 2) =
      9 * ∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [A3_fn, G, mul_pow, sq_abs]; norm_num
  have hA3_sqrt : √(∫ s in Real.log p..Real.log q, A3_fn s ^ 2) =
      3 * √(∫ s in Real.log p..Real.log q,
        (Real.exp s ^ 2 * iteratedDerivWithin 3 (fun y => B.h (τ, y)) (Icc p q) (Real.exp s)) ^ 2) := by
    rw [hA3_eq, Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hB_le : ∫ s in Real.log p..Real.log q, B_fn s ^ 2 ≤
      ((D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p))) ^ 2 := by
    have hptB : ∀ s ∈ Icc (Real.log p) (Real.log q), B_fn s ^ 2 ≤ (D1 + pExp ^ 3 * Uprof alpha1 b) ^ 2 := by
      intro s hs
      have hy : Real.exp s ∈ Icc p q := hmaps_pq hs
      have hb' : B.lam τ * Real.exp s / B.lam1 ≤ b :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans hrhi
      have hU := sDer_U1At_abs_le 3 hα1 hl1 hlτ hb'
      rw [sDer_U1At_eq 3 hl1 hlτ, abs_mul, abs_of_nonneg (by norm_num [pExp] : (0 : ℝ) ≤ pExp ^ 3)] at hU
      have hle : B_fn s ≤ D1 + pExp ^ 3 * Uprof alpha1 b := add_le_add (hfD _ hy) hU
      have h0 : 0 ≤ B_fn s := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num [pExp]) (abs_nonneg _))
      exact pow_le_pow_left₀ h0 hle 2
    refine (intervalIntegral.integral_mono_on hlog ((hBc.pow 2).intervalIntegrable_of_Icc hlog)
      intervalIntegrable_const hptB).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ← Real.log_div hq0.ne' hp0.ne',
      mul_pow, Real.sq_sqrt (Real.log_nonneg ((one_le_div hp0).2 hpq.le)), mul_comm]
  have hB_sqrt : √(∫ s in Real.log p..Real.log q, B_fn s ^ 2) ≤
      (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p)) := by
    have hU0 : 0 ≤ Uprof alpha1 b := by
      unfold Uprof cU alpha1
      have hb0 : 0 ≤ b := (div_nonneg (mul_nonneg hlτ.le hq0.le) hl1.le).trans hrhi
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hb0 _)
    exact sqrt_le_q' (mul_nonneg (add_nonneg hD1 (mul_nonneg (by norm_num [pExp]) hU0)) (Real.sqrt_nonneg _)) hB_le
  have hF3_eq : ∀ s ∈ Ioo (Real.log p) (Real.log q), sDer 3 (B.v τ) s ^ 2 = F3 s ^ 2 := by
    intro s hs
    rw [sDer_v_eq_sub 3 hpq hp hq hf_cd hl1 hlτ hs,
      sDer_f_three hpq hp hq hf_cd hG_cd hs, sDer_U1At_eq 3 hl1 hlτ]
  have hmink_sq : √(∫ s in Real.log p..Real.log q, (A3_fn s + B_fn s) ^ 2) ≤
      √(∫ s in Real.log p..Real.log q, A3_fn s ^ 2) + √(∫ s in Real.log p..Real.log q, B_fn s ^ 2) := hmink2
  rw [intervalIntegral_congr_Ioo' hlog hF3_eq]
  calc √(∫ s in Real.log p..Real.log q, F3 s ^ 2)
      ≤ √(∫ s in Real.log p..Real.log q, A4_fn s ^ 2) +
          √(∫ s in Real.log p..Real.log q, (A3_fn s + B_fn s) ^ 2) := hmink1
    _ ≤ √(∫ s in Real.log p..Real.log q, A4_fn s ^ 2) +
          (√(∫ s in Real.log p..Real.log q, A3_fn s ^ 2) +
            √(∫ s in Real.log p..Real.log q, B_fn s ^ 2)) := add_le_add le_rfl hmink_sq
    _ = (√(∫ s in Real.log p..Real.log q, A4_fn s ^ 2) +
          √(∫ s in Real.log p..Real.log q, A3_fn s ^ 2)) +
          √(∫ s in Real.log p..Real.log q, B_fn s ^ 2) := (add_assoc _ _ _).symm
    _ ≤ _ := by
        rw [hA4_eq, hA3_sqrt]
        exact add_le_add (add_le_add hG4_l2 (mul_le_mul_of_nonneg_left hG3_l2 (by norm_num))) hB_sqrt

/-! ### Section 3: Time integration (`piece_time_k3`) and continuity on `[τ₁, σ]` -/

private lemma time_integral_lam4 {B : BSData} {σ : ℝ} (hστ : B.τ₁ ≤ σ)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ) :
    ∫ τ in B.τ₁..σ, B.lam τ ^ 4 = (B.P σ).t - B.t1 := by
  have hlam_c : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hderiv : ∀ τ ∈ uIcc B.τ₁ σ, HasDerivAt (fun τ' => (B.P τ').t) (B.lam τ ^ 4) τ := fun τ hτ => by
    rw [uIcc_of_le hστ] at hτ
    exact (hFL τ hτ).t_deriv
  have hint : IntervalIntegrable (fun τ => B.lam τ ^ 4) volume B.τ₁ σ :=
    (hlam_c.pow 4).intervalIntegrable_of_Icc hστ
  have _ := hlam
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rfl

private lemma lt_t_of_lt_tau {B : BSData} {σ : ℝ} (hστ : B.τ₁ < σ)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ) :
    B.t1 < (B.P σ).t := by
  have hlam_c : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hpos : ∫ τ in B.τ₁..σ, B.lam τ ^ 4 > 0 :=
    intervalIntegral.integral_pos hστ (hlam_c.pow 4) (fun τ hτ => pow_nonneg (hlam τ (Ioc_subset_Icc_self hτ)).le 4)
      ⟨B.τ₁, ⟨le_rfl, hστ.le⟩, pow_pos (hlam B.τ₁ ⟨le_rfl, hστ.le⟩) 4⟩
  rw [time_integral_lam4 hστ.le hFL hlam] at hpos
  linarith

private lemma graphFn_h4_continuousOn {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl}
    {ta tb : ℝ} {um up : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hlt : ta < tb) (hJ : GraphArc γ C ta tb um up)
    (hCX : C.X = 3) :
    ContinuousOn (fun s => ∫ x in (-1 : ℝ)..1, dx 3 (graphFn γ C ta um up) 4 s x ^ 2)
      (Icc 0 ((tb - ta) / C.L ^ 4)) := by
  set T : ℝ := (tb - ta) / C.L ^ 4 with hT_def
  have hT : 0 < T := div_pos (sub_pos.2 hlt) (pow_pos C.L_pos 4)
  have hXneg : -3 < (3 : ℝ) := by norm_num
  have hcdf := Gauge.graphGauge I γ C ta tb um up hγ hsub hlt hJ
  have hsm : ContDiffOn ℝ ∞ (graphFn γ C ta um up) (LemmaO.rect T (-3) 3) := by
    have hsm' := hcdf.smooth
    rwa [hCX] at hsm'
  have hp4 : ContinuousOn ((LemmaO.pdx T (-3) 3)^[4] (graphFn γ C ta um up)) (LemmaO.rect T (-3) 3) :=
    (LemmaO.contDiffOn_pdx_iterate hsm hT hXneg 4).continuousOn
  have heq : ∀ q ∈ Icc 0 T ×ˢ Icc (-1 : ℝ) 1,
      dx 3 (graphFn γ C ta um up) 4 q.1 q.2 ^ 2 =
        ((LemmaO.pdx T (-3) 3)^[4] (graphFn γ C ta um up) q) ^ 2 := by
    intro q hq
    have hq_rect : q ∈ LemmaO.rect T (-3) 3 := ⟨hq.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    have h1 := LemmaO.iteratedDerivWithin_eq_pdx_iterate hsm hT hXneg hq.1 4 q.2 hq_rect.2
    unfold dx
    rw [h1]
  have hcont_prod : ContinuousOn (fun q : ℝ × ℝ => dx 3 (graphFn γ C ta um up) 4 q.1 q.2 ^ 2)
      (Icc 0 T ×ˢ Icc (-1) 1) := by
    refine (hp4.pow 2).mono (Set.prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num))) |>.congr ?_
    intro q hq; exact heq q hq
  exact continuousOn_parametric_intervalIntegral (by norm_num) hcont_prod

/-- Continuity of `τ ↦ ∫ s in ln(a λ₁/λ(τ))..ln(b λ₁/λ(τ)), sDer 3 (B.v τ) s ^ 2` on `[τ₁, σ]`
for any `[a, b] ⊆ [253, 379.5]`. -/
theorem ramp_k3_piece_continuousOn {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hid : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hστ : B.τ₁ ≤ σ) (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ')
    (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ') (hBS : Step3.BS S D γ θ₀ B K σ)
    (hsm : LemmaU.smooth_input B σ) {a b : ℝ} (hab : a < b) (ha : 253 ≤ a) (hb : b ≤ 379.5) :
    ContinuousOn (fun τ =>
      ∫ s in Real.log (a * B.lam1 / B.lam τ)..Real.log (b * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2)
      (Icc B.τ₁ σ) := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨-, hlam_le, -, -⟩ := frame_bounds hστ hFL hlam hF2
  rcases eq_or_lt_of_le hστ with h_eq | hlt
  · have he : Icc B.τ₁ σ = {B.τ₁} := by rw [← h_eq, Icc_self]
    rw [he]; exact continuousOn_singleton _ _
  have hlam_c : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hshift_eq : ∀ τ ∈ Icc B.τ₁ σ,
      (∫ s in Real.log (a * B.lam1 / B.lam τ)..Real.log (b * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2) =
        ∫ u in Real.log a..Real.log b,
          sDer 3 (B.v τ) (u + Real.log (B.lam1 / B.lam τ)) ^ 2 := by
    intro τ hτ
    have hlτ : 0 < B.lam τ := hlam τ hτ
    have hr : 0 < B.lam1 / B.lam τ := div_pos hl1 hlτ
    have e1 : Real.log (a * B.lam1 / B.lam τ) = Real.log a + Real.log (B.lam1 / B.lam τ) := by
      rw [mul_div_assoc, Real.log_mul ha0.ne' hr.ne']
    have e2 : Real.log (b * B.lam1 / B.lam τ) = Real.log b + Real.log (B.lam1 / B.lam τ) := by
      rw [mul_div_assoc, Real.log_mul hb0.ne' hr.ne']
    rw [e1, e2, ← intervalIntegral.integral_comp_add_right
      (fun s => sDer 3 (B.v τ) s ^ 2) (Real.log (B.lam1 / B.lam τ))]
  rw [continuousOn_congr hshift_eq]
  intro τ₀ hτ₀
  let R0 : ℝ := Real.log (B.lam1 / B.lam τ₀)
  let sa : ℝ := Real.log a + R0 - 1 / 10
  let sb : ℝ := Real.log b + R0 + 1 / 10
  have hlam0 : 0 < B.lam τ₀ := hlam τ₀ hτ₀
  have hlam0_le : B.lam τ₀ ≤ B.lam1 := hlam_le τ₀ hτ₀
  have hsa_gt : Real.log 14 < sa := by
    have h1 : (0 : ℝ) ≤ R0 := Real.log_nonneg ((one_le_div hlam0).2 hlam0_le)
    have h2 : (1 / 10 : ℝ) < Real.log (253 / 14) := by
      have hre : Real.exp (1 / 10 : ℝ) < 253 / 14 := by
        have h := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 2) (by norm_num) (by positivity)
        have hsum : ∑ m ∈ Finset.range 2, (1 / 10 : ℝ) ^ m / m.factorial ≤ 11 / 10 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        have hrem : |(1 / 10 : ℝ)| ^ 2 * ((2 + 1 : ℝ) / (Nat.factorial 2 * 2)) ≤ 1 / 100 := by
          norm_num [Nat.factorial]
        have habs := (abs_le.1 h).2
        linarith
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; exact hre
    have h3 : Real.log 14 + 1 / 10 < Real.log 253 := by
      rw [show (253 : ℝ) = 14 * (253 / 14) by norm_num, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have h4 : Real.log 253 ≤ Real.log a := Real.log_le_log (by norm_num) ha
    show Real.log 14 < Real.log a + R0 - 1 / 10
    linarith
  have hsb_lt : sb < Real.log (B.Ymax τ₀) := by
    have hY0 : B.Ymax τ₀ = 700 * (B.lam1 / B.lam τ₀) := by unfold BSData.Ymax; ring
    have h2 : (1 / 10 : ℝ) < Real.log (700 / 379.5) := by
      have hre : Real.exp (1 / 10 : ℝ) < 700 / 379.5 := by
        have h := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 2) (by norm_num) (by positivity)
        have hsum : ∑ m ∈ Finset.range 2, (1 / 10 : ℝ) ^ m / m.factorial ≤ 11 / 10 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        have hrem : |(1 / 10 : ℝ)| ^ 2 * ((2 + 1 : ℝ) / (Nat.factorial 2 * 2)) ≤ 1 / 100 := by
          norm_num [Nat.factorial]
        have habs := (abs_le.1 h).2
        linarith
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; exact hre
    have h3 : Real.log b ≤ Real.log 379.5 := Real.log_le_log hb0 hb
    have h4 : Real.log (B.Ymax τ₀) = Real.log 700 + R0 := by
      rw [hY0, Real.log_mul (by norm_num) (div_pos hl1 hlam0).ne']
    have h5 : Real.log 379.5 + 1 / 10 < Real.log 700 := by
      rw [show (700 : ℝ) = 379.5 * (700 / 379.5) by norm_num, Real.log_mul (by norm_num) (by positivity)]
      linarith
    show Real.log b + R0 + 1 / 10 < Real.log (B.Ymax τ₀)
    linarith
  have hRc : ContinuousAt (fun τ => Real.log (B.lam1 / B.lam τ)) τ₀ := by
    have hlc := (hFL τ₀ hτ₀).lam_deriv.continuousAt
    exact ((continuousAt_const.div hlc hlam0.ne').log (div_pos hl1 hlam0).ne')
  have hYc : ContinuousAt (fun τ => Real.log (B.Ymax τ)) τ₀ := by
    have hlc := (hFL τ₀ hτ₀).lam_deriv.continuousAt
    have hYc' : ContinuousAt B.Ymax τ₀ := continuousAt_const.div hlc hlam0.ne'
    exact hYc'.log (div_pos (mul_pos (by norm_num) hl1) hlam0).ne'
  rw [Metric.continuousAt_iff] at hRc hYc
  obtain ⟨δ1, hδ1, hδ1p⟩ := hRc (1 / 20) (by norm_num)
  obtain ⟨δ2, hδ2, hδ2p⟩ := hYc ((Real.log (B.Ymax τ₀) - sb) / 2) (by linarith)
  let δ := min (min (δ1 / 2) (δ2 / 2)) ((σ - B.τ₁) / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ1) (half_pos hδ2)) (by linarith)
  let τa := max B.τ₁ (τ₀ - δ)
  let τb := min σ (τ₀ + δ)
  have hτa_ge : B.τ₁ ≤ τa := le_max_left _ _
  have hτb_le : τb ≤ σ := min_le_left _ _
  have hτab : τa < τb := by
    dsimp [τa, τb]
    refine max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨hlt, by linarith [hτ₀.1]⟩, lt_min_iff.mpr ⟨by linarith [hτ₀.2], by linarith⟩⟩
  have hτ_sub : Icc τa τb ⊆ Icc B.τ₁ σ := Icc_subset_Icc hτa_ge hτb_le
  have hτ₀_mem : τ₀ ∈ Icc τa τb :=
    ⟨max_le hτ₀.1 (by linarith), le_min hτ₀.2 (by linarith)⟩
  have hnhds_sub : Icc τa τb ∈ 𝓝[Icc B.τ₁ σ] τ₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioo (τ₀ - δ) (τ₀ + δ), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    intro τ hτ
    exact ⟨max_le hτ.2.1 hτ.1.1.le, le_min hτ.2.2 hτ.1.2.le⟩
  have hsab : sa < sb := by
    have : Real.log a < Real.log b := Real.log_lt_log ha0 hab
    dsimp [sa, sb]; linarith
  have hT_pos : 0 < τb - τa := sub_pos.2 hτab
  let u_fn : ℝ × ℝ → ℝ := fun q => B.f (τa + q.1) (Real.exp q.2)
  have hτ_near : ∀ τ ∈ Icc τa τb, dist τ τ₀ < min δ1 δ2 := by
    intro τ hτ
    have h1 : τ₀ - δ ≤ τ := (le_max_right _ _).trans hτ.1
    have h2 : τ ≤ τ₀ + δ := hτ.2.trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]
    have hδ12 : δ < min δ1 δ2 :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1)))
             (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2)))
    exact ⟨by linarith, by linarith⟩
  have hmaps_rect : MapsTo (fun q : ℝ × ℝ => (τa + q.1, q.2))
      (LemmaO.rect (τb - τa) sa sb)
      {q : ℝ × ℝ | q.1 ∈ Icc B.τ₁ σ ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))} := by
    intro q hq
    have hτq : τa + q.1 ∈ Icc τa τb := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hd2 : dist (τa + q.1) τ₀ < δ2 := (hτ_near _ hτq).trans_le (min_le_right _ _)
    have hY_near := hδ2p hd2
    rw [Real.dist_eq, abs_lt] at hY_near
    refine ⟨hτ_sub hτq, by linarith [hq.2.1, hsa_gt], ?_⟩
    have hq2 : q.2 ≤ sb := hq.2.2
    linarith
  have hu_sm : ContDiffOn ℝ ∞ u_fn (LemmaO.rect (τb - τa) sa sb) :=
    hsm.comp (ContDiffOn.prodMk (contDiffOn_const.add contDiffOn_fst) contDiffOn_snd) hmaps_rect
  have hp3 : ContinuousOn ((LemmaO.pdx (τb - τa) sa sb)^[3] u_fn) (LemmaO.rect (τb - τa) sa sb) :=
    (LemmaO.contDiffOn_pdx_iterate hu_sm hT_pos hsab 3).continuousOn
  have hl_log_cont : ContinuousOn (fun τ => Real.log (B.lam1 / B.lam τ)) (Icc τa τb) := by
    refine ContinuousOn.log (continuousOn_const.div (hlam_c.mono hτ_sub) fun τ hτ => (hlam τ (hτ_sub hτ)).ne') ?_
    intro τ hτ; exact (div_pos hl1 (hlam τ (hτ_sub hτ))).ne'
  let map_fn : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - τa, q.2 + Real.log (B.lam1 / B.lam q.1))
  have hmap_rect : MapsTo map_fn (Icc τa τb ×ˢ Icc (Real.log a) (Real.log b))
      (LemmaO.rect (τb - τa) sa sb) := by
    intro q hq
    have hd1 : dist q.1 τ₀ < δ1 := (hτ_near q.1 hq.1).trans_le (min_le_left _ _)
    have hR_near := hδ1p hd1
    rw [Real.dist_eq, abs_lt] at hR_near
    refine ⟨⟨sub_nonneg.2 hq.1.1, sub_le_sub_right hq.1.2 τa⟩, ?_, ?_⟩
    · dsimp [sa, map_fn]; linarith [hq.2.1, hR_near.1]
    · dsimp [sb, map_fn]; linarith [hq.2.2, hR_near.2]
  have hmap_cont : ContinuousOn map_fn (Icc τa τb ×ˢ Icc (Real.log a) (Real.log b)) :=
    (continuousOn_fst.sub continuousOn_const).prodMk
      (continuousOn_snd.add (hl_log_cont.comp continuousOn_fst fun _ hq => hq.1))
  let G_fn : ℝ × ℝ → ℝ := fun q =>
    ((LemmaO.pdx (τb - τa) sa sb)^[3] u_fn (map_fn q) - pExp ^ 3 * Uprof (B.alpha B.τ₁) (Real.exp q.2)) ^ 2
  have hU_cont : ContinuousOn (fun q : ℝ × ℝ => pExp ^ 3 * Uprof (B.alpha B.τ₁) (Real.exp q.2))
      (Icc τa τb ×ˢ Icc (Real.log a) (Real.log b)) := by
    unfold Uprof
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact (Real.continuous_exp.continuousOn.comp continuousOn_snd fun _ _ => mem_univ _).rpow continuousOn_const
      fun q _ => Or.inl (Real.exp_pos q.2).ne'
  have hG_cont : ContinuousOn G_fn (Icc τa τb ×ˢ Icc (Real.log a) (Real.log b)) :=
    ((hp3.comp hmap_cont hmap_rect).sub hU_cont).pow 2
  have hG_eq : ∀ q ∈ Icc τa τb ×ˢ Icc (Real.log a) (Real.log b),
      G_fn q = sDer 3 (B.v q.1) (q.2 + Real.log (B.lam1 / B.lam q.1)) ^ 2 := by
    intro q hq
    have hτq : q.1 ∈ Icc B.τ₁ σ := hτ_sub hq.1
    have hlτ : 0 < B.lam q.1 := hlam q.1 hτq
    have hq_rect : map_fn q ∈ LemmaO.rect (τb - τa) sa sb := hmap_rect hq
    have hd1 : dist q.1 τ₀ < δ1 := (hτ_near q.1 hq.1).trans_le (min_le_left _ _)
    have hR_near := hδ1p hd1
    rw [Real.dist_eq, abs_lt] at hR_near
    have hd2 : dist q.1 τ₀ < δ2 := (hτ_near q.1 hq.1).trans_le (min_le_right _ _)
    have hY_near := hδ2p hd2
    rw [Real.dist_eq, abs_lt] at hY_near
    set s := q.2 + Real.log (B.lam1 / B.lam q.1)
    have hs_oo_sa : s ∈ Ioo sa sb := ⟨by dsimp [sa, s]; linarith [hq.2.1, hR_near.1],
      by dsimp [sb, s]; linarith [hq.2.2, hR_near.2]⟩
    have hs_oo_big : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax q.1)) :=
      ⟨lt_of_lt_of_le hsa_gt hs_oo_sa.1.le, by linarith [hs_oo_sa.2, hY_near.1]⟩
    have hv_sub : sDer 3 (B.v q.1) s =
        sDer 3 (B.f q.1) s - sDer 3 (U1At (B.alpha B.τ₁) B.lam1 (B.lam q.1)) s := by
      have h14Y : (14 : ℝ) < B.Ymax q.1 := by
        have hYpos : 0 < B.Ymax q.1 := by unfold BSData.Ymax; positivity
        exact (Real.log_lt_log_iff (by norm_num) hYpos).mp (hs_oo_big.1.trans hs_oo_big.2)
      have h14Y' : yG0 < B.Ymax q.1 := by unfold yG0; exact h14Y
      exact sDer_v_eq_sub 3 h14Y' le_rfl le_rfl (f_contDiffOn_of_smooth hsm hτq hl1 hlτ) hl1 hlτ hs_oo_big
    have hU_eq : sDer 3 (U1At (B.alpha B.τ₁) B.lam1 (B.lam q.1)) s =
        pExp ^ 3 * Uprof (B.alpha B.τ₁) (Real.exp q.2) := by
      rw [sDer_U1At_eq 3 hl1 hlτ]
      congr 1
      unfold U1At U1 Uprof
      have hexp : Real.exp s = Real.exp q.2 * (B.lam1 / B.lam q.1) := by
        simp only [s, Real.exp_add, Real.exp_log (div_pos hl1 hlτ)]
      rw [hexp]
      congr 1; congr 1
      field_simp [hl1.ne', hlτ.ne']
    have hf_eq : sDer 3 (B.f q.1) s = (LemmaO.pdx (τb - τa) sa sb)^[3] u_fn (map_fn q) := by
      have hslice_eq : EqOn (fun s' => B.f q.1 (Real.exp s')) (fun s' => u_fn (q.1 - τa, s')) (Icc sa sb) := by
        intro s' _; simp only [u_fn, add_sub_cancel]
      have hnh : Icc sa sb ∈ 𝓝 s := Icc_mem_nhds hs_oo_sa.1 hs_oo_sa.2
      have hu_slice : ContDiffOn ℝ ∞ (fun s' => u_fn (q.1 - τa, s')) (Icc sa sb) :=
        hu_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun s' hs' => ⟨hq_rect.1, hs'⟩
      have hU_sa : UniqueDiffOn ℝ (Icc sa sb) := uniqueDiffOn_Icc hsab
      have h1 : iteratedDeriv 3 (fun s' => B.f q.1 (Real.exp s')) s =
          iteratedDeriv 3 (fun s' => u_fn (q.1 - τa, s')) s :=
        Filter.EventuallyEq.iteratedDeriv_eq 3 (hslice_eq.eventuallyEq_of_mem hnh)
      have h2 : iteratedDeriv 3 (fun s' => u_fn (q.1 - τa, s')) s =
          iteratedDerivWithin 3 (fun s' => u_fn (q.1 - τa, s')) (Icc sa sb) s :=
        (iteratedDerivWithin_eq_iteratedDeriv hU_sa
          ((hu_slice.contDiffAt hnh).of_le (WithTop.coe_le_coe.2 le_top)) (Ioo_subset_Icc_self hs_oo_sa)).symm
      have h3 := LemmaO.iteratedDerivWithin_eq_pdx_iterate hu_sm hT_pos hsab hq_rect.1 3 s (Ioo_subset_Icc_self hs_oo_sa)
      show sDer 3 (B.f q.1) s = _
      unfold sDer
      rw [h1, h2, h3]
    show G_fn q = sDer 3 (B.v q.1) s ^ 2
    rw [hv_sub, hU_eq, hf_eq]
  have hlog_ab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab.le
  have hcont_sub : ContinuousOn
      (fun τ => ∫ u in Real.log a..Real.log b, sDer 3 (B.v τ) (u + Real.log (B.lam1 / B.lam τ)) ^ 2)
      (Icc τa τb) := by
    have hcont_G : ContinuousOn (fun τ => ∫ u in Real.log a..Real.log b, G_fn (τ, u)) (Icc τa τb) :=
      continuousOn_parametric_intervalIntegral hlog_ab hG_cont
    refine hcont_G.congr fun τ hτ => intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hlog_ab] at hu
    exact (hG_eq (τ, u) ⟨hτ, hu⟩).symm
  exact (hcont_sub τ₀ hτ₀_mem).mono_of_mem_nhdsWithin hnhds_sub

/-- Time-averaged `k = 3` cone-piece bound over `[τ₁, σ]`, combining `piece_l2_k3_of_cyl`,
time-domain Minkowski (`Zone3V2.Z4.l2_mink`), `LemmaR.member_h4_cone`, and `t = ∫ λ⁴`. -/
theorem piece_time_k3 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ) (hsm : LemmaU.smooth_input B σ)
    (hα1 : |B.alpha B.τ₁| ≤ alpha1)
    {a b yc Fb D1 α β : ℝ}
    (hab : a < b) (ha : 253 ≤ a) (hb : b ≤ 379.5)
    (hyc : yc ∈ Icc yG0 700) (hAX : |B.f B.τ₁ yc| ≤ AX700)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hD1 : 0 ≤ D1)
    (hpt : ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (a * B.lam1 / B.lam τ) (b * B.lam1 / B.lam τ),
      |B.f τ y| ≤ Fb ∧ |B.fD τ y| ≤ D1)
    (hcov : ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (a * B.lam1 / B.lam τ) (b * B.lam1 / B.lam τ),
      MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)))
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
        √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) ≤ α)
    (hβ : p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
          (10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
              √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
            15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
              √((b - a) / coneFam.Lrel)) +
        3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
          (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
            3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
              √((b - a) / coneFam.Lrel))) +
        (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (b / a)) ≤ β) :
    ∫ τ in B.τ₁..σ, B.lam τ ^ 4 *
        ∫ s in Real.log (a * B.lam1 / B.lam τ)..Real.log (b * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2 ≤
      (α * (√2 * (3 / 25 : ℝ) + √coneR_R4) + β) ^ 2 * ((B.P σ).t - B.t1) := by
  have _ := ht
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, _, _, hhor⟩ := frame_bounds hστ hFL hlam hF2
  rcases eq_or_lt_of_le hστ with h_eq | hlt_τσ
  · subst h_eq
    have ht1 : (B.P B.τ₁).t = B.t1 := rfl
    rw [intervalIntegral.integral_same, ht1, sub_self, mul_zero]
  have httσ : B.t1 < (B.P σ).t := lt_t_of_lt_tau hlt_τσ hFL hlam
  have hlσ : 0 < B.lam σ := hlam σ ⟨hστ, le_rfl⟩
  set yσ : ℝ := a * B.lam1 / B.lam σ with hyσ_def
  have hyσ_mem : yσ ∈ Icc (a * B.lam1 / B.lam σ) (b * B.lam1 / B.lam σ) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab.le hl1.le) hlσ.le⟩
  obtain ⟨C, umσ, upσ, ac, bc, hmcσ⟩ := hcov σ ⟨hστ, le_rfl⟩ yσ hyσ_mem
  have hC : IsMemberCyl (fun θ => γ (B.t1, θ)) (B.ϑ₁ yc) (coneFam.Lrel * B.lam1) coneFam.X C := hmcσ.hC
  have hCL : C.L = 50 * B.lam1 := by rw [hC.2.2.1]; norm_num [coneFam]
  have hCX : C.X = 3 := by rw [hC.2.2.2]; norm_num [coneFam]
  have hCLp : 0 < C.L := C.L_pos
  have hL4p : 0 < C.L ^ 4 := pow_pos hCLp 4
  set Tσ : ℝ := ((B.P σ).t - B.t1) / C.L ^ 4 with hTσ_def
  have hTσ_pos : 0 < Tσ := div_pos (sub_pos.2 httσ) hL4p
  have hTσ_hor : Tσ ≤ 16001 / 100000000000 := by
    have h1 : (B.P σ).t - B.t1 ≤ B.lam1 ^ 4 / (1 - 4 / 1000000) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : Tσ ≤ (B.lam1 ^ 4 / (1 - 4 / 1000000)) / (50 * B.lam1) ^ 4 := by
      rw [hTσ_def, hCL]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have e : (B.lam1 ^ 4 / (1 - 4 / 1000000 : ℝ)) / (50 * B.lam1) ^ 4 =
        1 / ((1 - 4 / 1000000 : ℝ) * 50 ^ 4) := by field_simp [hl1.ne']
    rw [e] at h2
    exact h2.trans (by norm_num)
  let Hs : ℝ → ℝ := fun s => ∫ x in (-1 : ℝ)..1, dx 3 (graphFn γ C B.t1 umσ upσ) 4 s x ^ 2
  have hHs_cont : ContinuousOn Hs (Icc 0 Tσ) :=
    graphFn_h4_continuousOn hγ hwinσ httσ hmcσ.hJ hCX
  have hHs_int : ∫ s in (0 : ℝ)..Tσ, Hs s ≤ (√2 * (3 / 25 : ℝ) + √coneR_R4) ^ 2 * Tσ :=
    member_h4_cone hγ hwinσ httσ.le hCX hmcσ.hArc hmcσ.hOD hmcσ.hJ hmcσ.hθ hmcσ.hA hTσ_hor
  let sτ : ℝ → ℝ := fun τ => ((B.P τ).t - B.t1) / C.L ^ 4
  let Hτ : ℝ → ℝ := fun τ => Hs (sτ τ)
  let Jτ : ℝ → ℝ := fun τ =>
    ∫ s in Real.log (a * B.lam1 / B.lam τ)..Real.log (b * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2
  have hsτ_cont : ContinuousOn sτ (Icc B.τ₁ σ) := fun τ hτ =>
    (((hFL τ hτ).t_deriv.continuousAt.sub continuousAt_const).div_const _).continuousWithinAt
  have hsτ_maps : MapsTo sτ (Icc B.τ₁ σ) (Icc 0 Tσ) := fun τ hτ =>
    ⟨div_nonneg (sub_nonneg.2 (htm τ hτ).1) hL4p.le,
     div_le_div_of_nonneg_right (sub_le_sub_right (htm τ hτ).2 _) hL4p.le⟩
  have hH_cont : ContinuousOn Hτ (Icc B.τ₁ σ) := hHs_cont.comp hsτ_cont hsτ_maps
  have hJ_cont : ContinuousOn Jτ (Icc B.τ₁ σ) :=
    ramp_k3_piece_continuousOn hid H hστ hFL hlam hBS hsm hab ha hb
  have hlam_c : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun τ => B.lam τ ^ 2 * √(Jτ τ)) (Icc B.τ₁ σ) :=
    (hlam_c.pow 2).mul hJ_cont.sqrt
  have hA_cont : ContinuousOn (fun τ => α * B.lam τ ^ 2 * √(Hτ τ)) (Icc B.τ₁ σ) :=
    (continuousOn_const.mul (hlam_c.pow 2)).mul hH_cont.sqrt
  have hB_cont : ContinuousOn (fun τ => β * B.lam τ ^ 2) (Icc B.τ₁ σ) :=
    continuousOn_const.mul (hlam_c.pow 2)
  have hpt_sqrt : ∀ τ ∈ Icc B.τ₁ σ, √(Jτ τ) ≤ α * √(Hτ τ) + β := by
    intro τ hτ
    have hlτ : 0 < B.lam τ := hlam τ hτ
    have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
    set p := a * B.lam1 / B.lam τ
    set q := b * B.lam1 / B.lam τ
    have hp_pos : 0 < p := by positivity
    have hpq : p < q := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hl1) hlτ
    have hp_yG0 : yG0 ≤ p := by
      have ha1 : a ≤ p := by
        rw [show p = a * (B.lam1 / B.lam τ) by ring]
        exact le_mul_of_one_le_right ha0.le ((one_le_div hlτ).2 hlτ_le)
      unfold yG0; linarith
    have hq_Ym : q ≤ B.Ymax τ := by
      unfold BSData.Ymax
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl1.le) hlτ.le
    have hrlo : a ≤ B.lam τ * p / B.lam1 := by
      rw [show B.lam τ * p / B.lam1 = a by simp only [p]; field_simp [hl1.ne', hlτ.ne']]
    have hrhi : B.lam τ * q / B.lam1 ≤ b := by
      rw [show B.lam τ * q / B.lam1 = b by simp only [q]; field_simp [hl1.ne', hlτ.ne']]
    have hk3 := piece_l2_k3_of_cyl hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hα1 hC hmcσ.hJ hmcσ.hθ
      hτ hpq hp_yG0 hq_Ym hrlo hrhi hyc hAX hFb0 hFb25
      (fun y hy => (hpt τ hτ y hy).1) hD1 (fun y hy => (hpt τ hτ y hy).2) (hcov τ hτ)
    have hlog_le : Real.log (q / p) ≤ Real.log (b / a) :=
      log_ratio_le' hl1 hlτ hpq.le hp_pos ha0 hrlo hrhi
    have hHs_nn : 0 ≤ Hτ τ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hsqrt_H : 0 ≤ √(Hτ τ) := Real.sqrt_nonneg _
    have hP_pos : 0 ≤ √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) := Real.sqrt_nonneg _
    have hp52_nn : 0 ≤ p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) :=
      mul_nonneg (p52_nonneg' (by norm_num [coneFam]; linarith)) (p52_nonneg' (by positivity))
    have hU0 : 0 ≤ Uprof alpha1 b := by
      unfold Uprof cU alpha1; exact mul_nonneg (by positivity) (Real.rpow_nonneg hb0.le _)
    have hterm1 : p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
          (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * √(Hτ τ)) ≤ α * √(Hτ τ) := by
      calc p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
            (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * √(Hτ τ))
          = (p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
              √(√(1 + (coneFam.s0 + devC.d1) ^ 2))) * √(Hτ τ) := by ring
        _ ≤ α * √(Hτ τ) := mul_le_mul_of_nonneg_right hα hsqrt_H
    have hterm2 : p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
            (10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
                √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
              15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
                √((b - a) / coneFam.Lrel)) +
          3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
            (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
              3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
                √((b - a) / coneFam.Lrel))) +
          (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p)) ≤ β := by
      have hslog : √(Real.log (q / p)) ≤ √(Real.log (b / a)) := Real.sqrt_le_sqrt hlog_le
      have hD_nn : 0 ≤ D1 + pExp ^ 3 * Uprof alpha1 b := add_nonneg hD1 (mul_nonneg (by norm_num [pExp]) hU0)
      calc _ ≤ p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
              (10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
                  √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
                15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
                  √((b - a) / coneFam.Lrel)) +
            3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
              (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
                3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
                  √((b - a) / coneFam.Lrel))) +
            (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (b / a)) := by gcongr
        _ ≤ β := hβ
    have hsplit_hk3 :
        p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
            (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * √(Hτ τ) +
              10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
                √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
              15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
                √((b - a) / coneFam.Lrel)) +
          3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
            (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
              3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
                √((b - a) / coneFam.Lrel))) +
          (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p)) =
        p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
            (√(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * √(Hτ τ)) +
          (p52 (b / coneFam.Lrel) * p52 (1 + Fb ^ 2) *
            (10 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
                √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
              15 * (Fb + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
                √((b - a) / coneFam.Lrel)) +
          3 * (p32 (b / coneFam.Lrel) * sq1 Fb ^ 2 *
            (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
              3 * (Fb + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
                √((b - a) / coneFam.Lrel))) +
          (D1 + pExp ^ 3 * Uprof alpha1 b) * √(Real.log (q / p))) := by ring
    calc √(Jτ τ) ≤ _ := hk3
      _ = _ := hsplit_hk3
      _ ≤ α * √(Hτ τ) + β := add_le_add hterm1 hterm2
  have hmink := Zone3V2.Z4.l2_mink hστ hF_cont hA_cont hB_cont
    (fun τ hτ => by
      have hJ0 : 0 ≤ Jτ τ := by
        have hp_pos : 0 < a * B.lam1 / B.lam τ := div_pos (mul_pos ha0 hl1) (hlam τ hτ)
        have hpq : a * B.lam1 / B.lam τ < b * B.lam1 / B.lam τ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hl1) (hlam τ hτ)
        exact intervalIntegral.integral_nonneg (Real.log_le_log hp_pos hpq.le) fun _ _ => sq_nonneg _
      have hl4 : 0 ≤ B.lam τ ^ 2 := sq_nonneg _
      rw [abs_of_nonneg (mul_nonneg hl4 (Real.sqrt_nonneg _))]
      calc B.lam τ ^ 2 * √(Jτ τ) ≤ B.lam τ ^ 2 * (α * √(Hτ τ) + β) :=
            mul_le_mul_of_nonneg_left (hpt_sqrt τ hτ) hl4
        _ = α * B.lam τ ^ 2 * √(Hτ τ) + β * B.lam τ ^ 2 := by ring)
    (fun τ _ => mul_nonneg (mul_nonneg hα0 (sq_nonneg _)) (Real.sqrt_nonneg _))
    (fun τ _ => mul_nonneg hβ0 (sq_nonneg _))
  -- Change of variables `∫ τ₁^σ λ⁴ H(τ) = C.L^4 * ∫₀^{Tσ} Hs`
  have hH_cv : ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Hτ τ = C.L ^ 4 * ∫ u in (0 : ℝ)..Tσ, Hs u := by
    have hderiv : ∀ τ ∈ Ioo (min B.τ₁ σ) (max B.τ₁ σ),
        HasDerivWithinAt sτ (B.lam τ ^ 4 / C.L ^ 4) (Ioi τ) τ := by
      intro τ hτ
      rw [min_eq_left hστ, max_eq_right hστ] at hτ
      exact (((hFL τ (Ioo_subset_Icc_self hτ)).t_deriv.sub_const _).div_const _).hasDerivWithinAt
    have hcv := intervalIntegral.integral_comp_mul_deriv'' (f := sτ) (f' := fun τ => B.lam τ ^ 4 / C.L ^ 4)
      (g := Hs) (hsτ_cont.mono (by rw [uIcc_of_le hστ])) hderiv
      (((hlam_c.pow 4).div_const _).mono (by rw [uIcc_of_le hστ]))
      (hHs_cont.mono (by rw [uIcc_of_le hστ]; exact mapsTo_iff_image_subset.1 hsτ_maps))
    have hsτ_0 : sτ B.τ₁ = 0 := by
      have : (B.P B.τ₁).t = B.t1 := rfl
      simp only [sτ, this, sub_self, zero_div]
    rw [hsτ_0] at hcv
    calc ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Hτ τ
        = C.L ^ 4 * ∫ τ in B.τ₁..σ, (Hs ∘ sτ) τ * (B.lam τ ^ 4 / C.L ^ 4) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun τ _ => ?_
          simp only [Function.comp_def, Hτ]; field_simp [hL4p.ne']
      _ = C.L ^ 4 * ∫ u in (0 : ℝ)..Tσ, Hs u := by rw [hcv]
  have hA_sq_le : ∫ τ in B.τ₁..σ, (α * B.lam τ ^ 2 * √(Hτ τ)) ^ 2 ≤
      (α * (√2 * (3 / 25 : ℝ) + √coneR_R4)) ^ 2 * ((B.P σ).t - B.t1) := by
    have e2 : ∫ τ in B.τ₁..σ, (α * B.lam τ ^ 2 * √(Hτ τ)) ^ 2 = α ^ 2 * ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Hτ τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have hH0 : 0 ≤ Hτ τ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      rw [mul_pow, mul_pow, Real.sq_sqrt hH0]; ring
    rw [e2, hH_cv]
    calc α ^ 2 * (C.L ^ 4 * ∫ u in (0 : ℝ)..Tσ, Hs u)
        ≤ α ^ 2 * (C.L ^ 4 * ((√2 * (3 / 25 : ℝ) + √coneR_R4) ^ 2 * Tσ)) := by
          gcongr
      _ = (α * (√2 * (3 / 25 : ℝ) + √coneR_R4)) ^ 2 * ((B.P σ).t - B.t1) := by
          simp only [Tσ]; field_simp [hL4p.ne']
  have hB_sq_eq : ∫ τ in B.τ₁..σ, (β * B.lam τ ^ 2) ^ 2 = β ^ 2 * ((B.P σ).t - B.t1) := by
    have e : (fun τ => (β * B.lam τ ^ 2) ^ 2) = fun τ => β ^ 2 * B.lam τ ^ 4 := by funext τ; ring
    rw [e, intervalIntegral.integral_const_mul, time_integral_lam4 hστ hFL hlam]
  have hF_sq_eq : ∫ τ in B.τ₁..σ, (B.lam τ ^ 2 * √(Jτ τ)) ^ 2 =
      ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Jτ τ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hστ] at hτ
    have hp_pos : 0 < a * B.lam1 / B.lam τ := div_pos (mul_pos ha0 hl1) (hlam τ hτ)
    have hpq : a * B.lam1 / B.lam τ < b * B.lam1 / B.lam τ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hl1) (hlam τ hτ)
    have hJ0 : 0 ≤ Jτ τ := intervalIntegral.integral_nonneg (Real.log_le_log hp_pos hpq.le) fun _ _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hJ0]; ring
  have hdt0 : 0 ≤ (B.P σ).t - B.t1 := sub_nonneg.2 httσ.le
  have hsqrt_F : √(∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Jτ τ) ≤
      (α * (√2 * (3 / 25 : ℝ) + √coneR_R4) + β) * √((B.P σ).t - B.t1) := by
    have h1 : √(∫ τ in B.τ₁..σ, (α * B.lam τ ^ 2 * √(Hτ τ)) ^ 2) ≤
        α * (√2 * (3 / 25 : ℝ) + √coneR_R4) * √((B.P σ).t - B.t1) := by
      refine (Real.sqrt_le_sqrt hA_sq_le).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : √(∫ τ in B.τ₁..σ, (β * B.lam τ ^ 2) ^ 2) ≤ β * √((B.P σ).t - B.t1) := by
      rw [hB_sq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ0]
    rw [← hF_sq_eq]
    calc √(∫ τ in B.τ₁..σ, (B.lam τ ^ 2 * √(Jτ τ)) ^ 2)
        ≤ √(∫ τ in B.τ₁..σ, (α * B.lam τ ^ 2 * √(Hτ τ)) ^ 2) +
            √(∫ τ in B.τ₁..σ, (β * B.lam τ ^ 2) ^ 2) := hmink
      _ ≤ _ := add_le_add h1 h2
      _ = (α * (√2 * (3 / 25 : ℝ) + √coneR_R4) + β) * √((B.P σ).t - B.t1) := by ring
  have hI0 : 0 ≤ ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * Jτ τ := by
    rw [← hF_sq_eq]; exact intervalIntegral.integral_nonneg hστ fun _ _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_F 2
  rw [Real.sq_sqrt hI0, mul_pow, Real.sq_sqrt hdt0] at hsq
  exact hsq

/-! ### Section 4: Sharper Piece-1 box and certified rational bounds -/

private lemma piece1_sharp_box {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hrlo : rChi * B.lam1 ≤ B.lam τ * y) (hrhi : B.lam τ * y / B.lam1 ≤ 331.5) :
    |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 367 / 1000 ∧ |B.v τ y| ≤ 1385 / 100000 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hy : y ∈ Icc yG0 (B.Ymax τ) := by
    refine ⟨?_, ?_⟩
    · have h253 : B.lam τ * 253 ≤ B.lam τ * y := by
        calc B.lam τ * 253 ≤ 253 * B.lam1 := by
              rw [mul_comm (B.lam τ) 253]
              exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
          _ ≤ B.lam τ * y := by rw [show rChi = (253 : ℝ) from rfl] at hrlo; exact hrlo
      have : 253 ≤ y := le_of_mul_le_mul_left h253 hlτ
      unfold yG0; linarith
    · unfold BSData.Ymax
      rw [le_div_iff₀ hlτ]
      have h1 : B.lam τ * y ≤ 331.5 * B.lam1 := by rwa [div_le_iff₀ hl1] at hrhi
      linarith
  have hrlo' : 253 ≤ B.lam τ * y / B.lam1 := by
    rw [le_div_iff₀ hl1]; simpa [rChi] using hrlo
  have hU : Uprof alpha1 ((332 : ℕ) / (1 : ℕ)) ≤ cU * alpha1 * (((332 : ℕ) / (1 : ℕ)) * ((11535064 : ℕ) / 10 ^ 7)) :=
    Uprof_cert_rat (a := 332) (b := 1) (m := 11535064) (k := 7) (by norm_num) (by norm_num) (by decide +kernel)
  have hU' : Uprof alpha1 332 ≤ cU * alpha1 * (332 * (11535064 / 10 ^ 7)) := by
    simpa using hU
  have hS0 : S0H3 332 ≤ 627581 / 100000000 := by
    unfold S0H3
    exact sob_H3_le (W := 332) (t0 := H3thr 0) (t1 := H3thr 1) (s := 707107 / 500000000000)
      (r := 627581 / 100000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
      (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
  have hS1 : S1H3 332 ≤ 575313 / 25000000 := by
    unfold S1H3
    exact sob_H3_le (W := 332) (t0 := H3thr 1) (t1 := H3thr 2) (s := 1 / 100000)
      (r := 575313 / 25000000) (by norm_num) (by norm_num [H3thr]) (by norm_num [H3thr]) (by norm_num)
      (by norm_num [H3thr]) (by norm_num) (by norm_num [H3thr])
  have hU0 : 0 ≤ Uprof alpha1 332 := by unfold Uprof cU alpha1; positivity
  have hF0 : Uprof alpha1 332 + S0H3 332 ≤ cU * alpha1 * (332 * (11535064 / 10 ^ 7)) + 627581 / 100000000 :=
    add_le_add hU' hS0
  have hF00 : 0 ≤ Uprof alpha1 332 + S0H3 332 := add_nonneg hU0 (Real.sqrt_nonneg _)
  set Fup := cU * alpha1 * (332 * ((11535064 : ℝ) / 10 ^ 7)) + 627581 / 100000000
  have hpi_up : Real.arctan Fup + devC.d1 < π / 2 :=
    arctan_add_lt_pi_div_two (by norm_num [Fup, cU, alpha1]) (by norm_num [devC]) (by norm_num [devC])
      (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])
  have hpi : Real.arctan (Uprof alpha1 332 + S0H3 332) + devC.d1 < π / 2 := by
    have : Real.arctan (Uprof alpha1 332 + S0H3 332) ≤ Real.arctan Fup := Real.arctan_strictMono.monotone hF0
    linarith
  have htan : tanAdd (Uprof alpha1 332 + S0H3 332) devC.d1 ≤ 8881072 / 100000000 := by
    have h1 := tanAdd_mono hF00 hF0 (by norm_num [devC]) le_rfl hpi_up
    have h2 := (tanAdd_sharp (s := Fup) (d := devC.d1) (by norm_num [Fup, cU, alpha1]) (by norm_num [devC])
      (by norm_num [devC]) (by norm_num [devC]) (by norm_num [Fup, cU, alpha1, devC])).2
    have h3 : (Fup + devC.d1 / (1 - devC.d1 ^ 2 / 2)) / (1 - Fup * (devC.d1 / (1 - devC.d1 ^ 2 / 2))) ≤
        8881072 / 100000000 := by norm_num [Fup, cU, alpha1, devC]
    exact h1.trans (h2.trans h3)
  obtain ⟨hf, hv, hfD⟩ := z3_point_cone hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hτ hy
    (a := 253) (b := 331.5) (W := 332) (b0 := 8881072 / 100000000)
    hrlo' hrhi le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) htan hpi
  have hp32 : p32 (sq1 (8881072 / 100000000)) ≤
      sq1 (8881072 / 100000000) * (100393593 / 100000000) := by
    refine p32_le' (sq1_nonneg _) (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num [sq1]))
  have hf_ok : |B.f τ y| ≤ 0.10032 := hf.trans (by norm_num)
  have hv_ok : |B.v τ y| ≤ 1385 / 100000 := by
    calc |B.v τ y| ≤ (1 + (8881072 / 100000000) ^ 2) * devC.d1 + S0H3 332 +
            pExp * Uprof alpha1 332 / 332 * (11351 / 100000) := hv
      _ ≤ (1 + (8881072 / 100000000) ^ 2) * devC.d1 + (627581 / 100000000) +
            pExp * (cU * alpha1 * (332 * (11535064 / 10 ^ 7))) / 332 * (11351 / 100000) := by
          have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
          gcongr
      _ ≤ 1385 / 100000 := by norm_num [devC, pExp, cU, alpha1]
  have hfD_ok : |B.fD τ y| ≤ 367 / 1000 := by
    have hfac0 : 0 ≤ (pExp * Uprof alpha1 332 + S1H3 332) * ((253 : ℝ) / (253 - 11351 / 100000)) +
        (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1)) := by
      have hd0 : 0 ≤ devC.d1 := by norm_num [devC]
      have hd2 : 0 ≤ devC.d2 := by norm_num [devC]
      have hS10 : 0 ≤ S1H3 332 := Real.sqrt_nonneg _
      have hp : 0 ≤ pExp := by norm_num [pExp]
      positivity
    calc |B.fD τ y| ≤ p32 (sq1 (8881072 / 100000000)) *
            ((pExp * Uprof alpha1 332 + S1H3 332) * ((253 : ℝ) / (253 - 11351 / 100000)) +
              (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := hfD
      _ ≤ (sq1 (8881072 / 100000000) * (100393593 / 100000000)) *
            ((pExp * (cU * alpha1 * (332 * (11535064 / 10 ^ 7))) + 575313 / 25000000) *
              ((253 : ℝ) / (253 - 11351 / 100000)) +
              (331.5 / 50) * (devC.d2 + 0.03 * (3 / 2) * devC.d1 * (2 * 0.08 + devC.d1))) := by
          refine mul_le_mul hp32 ?_ hfac0 (by norm_num [sq1])
          have hp : 0 ≤ pExp := by norm_num [pExp]
          gcongr
      _ ≤ 367 / 1000 := by norm_num [sq1, pExp, cU, alpha1, devC]
  exact ⟨hf_ok, hfD_ok, hv_ok⟩

private lemma uprof_331' : Uprof alpha1 (331.5 : ℝ) ≤ 75 / 1000 := by
  have h := Uprof_cert_rat (a := 663) (b := 2) (m := 11536) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (331.5 : ℝ) ≤ cU * alpha1 * (331.5 * (11536 / 10 ^ 4)) := by
    norm_num at h ⊢; exact h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma uprof_379' : Uprof alpha1 (379.5 : ℝ) ≤ 861 / 10000 := by
  have h := Uprof_cert_rat (a := 759) (b := 2) (m := 11575) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (379.5 : ℝ) ≤ cU * alpha1 * (379.5 * (11575 / 10 ^ 4)) := by
    norm_num at h ⊢; exact h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma log_253_331' : Real.log ((331.5 : ℝ) / 253) ≤ 270239 / 1000000 :=
  log_le_of_taylor (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_331_379' : Real.log ((379.5 : ℝ) / 331.5) ≤ 135227 / 1000000 :=
  log_le_of_taylor (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma sm14_le : √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) ≤ 100191 / 100000 :=
  rpow14_le (q1 := 100382 / 100000) (by norm_num) (by norm_num) (by norm_num [coneFam, devC]) (by norm_num)

private lemma sm14_sq1_le : √(√(sq1 (coneFam.s0 + devC.d1))) ≤ 100191 / 100000 := by
  rw [show sq1 (coneFam.s0 + devC.d1) = 1 + (coneFam.s0 + devC.d1) ^ 2 from rfl]
  exact sm14_le

private lemma p52_Fb_le : p52 (1 + (0.10032 : ℝ) ^ 2) ≤
    (1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000) :=
  p52_le (by positivity) (sqrt_le_q' (by norm_num) (by norm_num))

private lemma kap4_cone_le : √2 * (3 / 25 : ℝ) + √coneR_R4 ≤ 775 / 1000 := by
  have h1 : √(2 : ℝ) ≤ 141422 / 100000 := sqrt_le_q' (by norm_num) (by norm_num)
  have h2 : √coneR_R4 ≤ 60501 / 100000 := sqrt_le_q' (by norm_num) (by norm_num [coneR_R4])
  linarith

private lemma piece1_N2_le :
    p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
      (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((331.5 : ℝ) - 253) / coneFam.Lrel)) ≤ 547 / 1000 := by
  have hp : p32 ((331.5 : ℝ) / coneFam.Lrel) ≤ ((331.5 : ℝ) / 50) * (257488 / 100000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p32_le' (by norm_num) (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hs : √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤ 1253 / 1000 := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact sqrt_le_q' (by norm_num) (by norm_num)
  have hnn1 : 0 ≤ √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
        √(((331.5 : ℝ) - 253) / coneFam.Lrel) := by unfold coneFam devC sq1; positivity
  have h1 : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
        √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤
      (100191 / 100000) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * (1253 / 1000) := by
    have := sm14_sq1_le
    unfold coneFam devC at *
    gcongr
  have h2 : p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 ≤
      ((331.5 : ℝ) / 50 * (257488 / 100000)) * sq1 (0.10032 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  calc _ ≤ ((331.5 : ℝ) / 50 * (257488 / 100000)) * sq1 (0.10032 : ℝ) ^ 2 *
          ((100191 / 100000) * (coneFam.n3 + devC.d3) +
            3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * (1253 / 1000)) :=
        mul_le_mul h2 h1 hnn1 (by unfold sq1; positivity)
    _ ≤ 547 / 1000 := by norm_num [sq1, coneFam, devC]

private lemma piece2_N2_le :
    p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
      (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((379.5 : ℝ) - 331.5) / coneFam.Lrel)) ≤ 654 / 1000 := by
  have hp : p32 ((379.5 : ℝ) / coneFam.Lrel) ≤ ((379.5 : ℝ) / 50) * (2755 / 1000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p32_le' (by norm_num) (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hs : √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤ 9798 / 10000 := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact sqrt_le_q' (by norm_num) (by norm_num)
  have hnn1 : 0 ≤ √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
        √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) := by unfold coneFam devC sq1; positivity
  have h1 : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
        √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤
      (100191 / 100000) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * (9798 / 10000) := by
    have := sm14_sq1_le
    unfold coneFam devC at *
    gcongr
  have h2 : p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 ≤
      ((379.5 : ℝ) / 50 * (2755 / 1000)) * sq1 (0.10032 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  calc _ ≤ ((379.5 : ℝ) / 50 * (2755 / 1000)) * sq1 (0.10032 : ℝ) ^ 2 *
          ((100191 / 100000) * (coneFam.n3 + devC.d3) +
            3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * (9798 / 10000)) :=
        mul_le_mul h2 h1 hnn1 (by unfold sq1; positivity)
    _ ≤ 654 / 1000 := by norm_num [sq1, coneFam, devC]

private lemma piece1_alpha_le :
    p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
      √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) ≤ 1163 / 10 := by
  have hp1 : p52 ((331.5 : ℝ) / coneFam.Lrel) ≤ ((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p52_le (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hp2 := p52_Fb_le
  have hp3 := sm14_le
  have hnn1 : 0 ≤ p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) :=
    mul_nonneg (p52_nonneg' (by norm_num [coneFam])) (p52_nonneg' (by positivity))
  calc p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
        √(√(1 + (coneFam.s0 + devC.d1) ^ 2))
      ≤ (((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000)) *
          ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) * (100191 / 100000) := by
        refine mul_le_mul (mul_le_mul hp1 hp2 (p52_nonneg' (by positivity)) (by positivity)) hp3
          (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 1163 / 10 := by norm_num

private lemma piece1_beta_le :
    p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
        (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
          15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
            √(((331.5 : ℝ) - 253) / coneFam.Lrel)) +
      3 * (p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
        (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
          3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
            √(((331.5 : ℝ) - 253) / coneFam.Lrel))) +
      ((367 / 1000 : ℝ) + pExp ^ 3 * Uprof alpha1 (331.5 : ℝ)) * √(Real.log ((331.5 : ℝ) / 253)) ≤
    235 / 100 := by
  have hp1 : p52 ((331.5 : ℝ) / coneFam.Lrel) ≤ ((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p52_le (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hs : √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤ 1253 / 1000 := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact sqrt_le_q' (by norm_num) (by norm_num)
  have hsln : √(Real.log ((331.5 : ℝ) / 253)) ≤ 51985 / 100000 :=
    (Real.sqrt_le_sqrt log_253_331').trans (sqrt_le_q' (by norm_num) (by norm_num))
  have hp2 := p52_Fb_le
  have hp3 := sm14_le
  have hU := uprof_331'
  have hN2 := piece1_N2_le
  have hU0 : 0 ≤ Uprof alpha1 (331.5 : ℝ) := by unfold Uprof cU alpha1; positivity
  have hlog0 : 0 ≤ √(Real.log ((331.5 : ℝ) / 253)) := Real.sqrt_nonneg _
  have hp52_prod : p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) ≤
      ((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) :=
    mul_le_mul hp1 hp2 (p52_nonneg' (by positivity)) (by positivity)
  have ht1_nn : 0 ≤ 10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
      √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
    15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
      √(((331.5 : ℝ) - 253) / coneFam.Lrel) := by unfold coneFam devC; positivity
  have ht1_in : 10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
        √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
      15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
        √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤
      10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
        (100191 / 100000) * (coneFam.n3 + devC.d3) +
      15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (1253 / 1000) := by
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by unfold coneFam devC; positivity))
        (by unfold coneFam devC; positivity)
    · exact mul_le_mul_of_nonneg_left hs (by unfold coneFam devC; positivity)
  have ht1 : p52 ((331.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) * _ ≤
      ((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) *
        (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
          (100191 / 100000) * (coneFam.n3 + devC.d3) +
        15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (1253 / 1000)) :=
    mul_le_mul hp52_prod ht1_in ht1_nn (by positivity)
  have ht3 : ((367 / 1000 : ℝ) + pExp ^ 3 * Uprof alpha1 (331.5 : ℝ)) * √(Real.log ((331.5 : ℝ) / 253)) ≤
      ((367 / 1000 : ℝ) + pExp ^ 3 * (75 / 1000)) * (51985 / 100000) := by
    have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (pow_nonneg hp 3))) hsln hlog0
      (by norm_num [pExp])
  calc _ ≤ ((331.5 : ℝ) / 50) ^ 2 * (257488 / 100000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) *
          (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            (100191 / 100000) * (coneFam.n3 + devC.d3) +
          15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (1253 / 1000)) +
        3 * (547 / 1000 : ℝ) + ((367 / 1000 : ℝ) + pExp ^ 3 * (75 / 1000)) * (51985 / 100000) :=
        add_le_add (add_le_add ht1 (mul_le_mul_of_nonneg_left hN2 (by norm_num))) ht3
    _ ≤ 235 / 100 := by norm_num [coneFam, devC, pExp]

private lemma piece2_alpha_le :
    p52 ((379.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
      √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) ≤ 1631 / 10 := by
  have hp1 : p52 ((379.5 : ℝ) / coneFam.Lrel) ≤ ((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p52_le (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hp2 := p52_Fb_le
  have hp3 := sm14_le
  calc p52 ((379.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
        √(√(1 + (coneFam.s0 + devC.d1) ^ 2))
      ≤ (((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000)) *
          ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) * (100191 / 100000) := by
        refine mul_le_mul (mul_le_mul hp1 hp2 (p52_nonneg' (by positivity)) (by positivity)) hp3
          (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 1631 / 10 := by norm_num

private lemma piece2_beta_le :
    p52 ((379.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) *
        (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
          15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
            √(((379.5 : ℝ) - 331.5) / coneFam.Lrel)) +
      3 * (p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
        (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
          3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
            √(((379.5 : ℝ) - 331.5) / coneFam.Lrel))) +
      ((0.42016 : ℝ) + pExp ^ 3 * Uprof alpha1 (379.5 : ℝ)) * √(Real.log ((379.5 : ℝ) / 331.5)) ≤
    278 / 100 := by
  have hp1 : p52 ((379.5 : ℝ) / coneFam.Lrel) ≤ ((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000) := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact p52_le (by norm_num) (sqrt_le_q' (by norm_num) (by norm_num))
  have hs : √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤ 9798 / 10000 := by
    rw [show (coneFam.Lrel : ℝ) = 50 by norm_num [coneFam]]
    exact sqrt_le_q' (by norm_num) (by norm_num)
  have hsln : √(Real.log ((379.5 : ℝ) / 331.5)) ≤ 36774 / 100000 :=
    (Real.sqrt_le_sqrt log_331_379').trans (sqrt_le_q' (by norm_num) (by norm_num))
  have hp2 := p52_Fb_le
  have hp3 := sm14_le
  have hU := uprof_379'
  have hN2 := piece2_N2_le
  have hU0 : 0 ≤ Uprof alpha1 (379.5 : ℝ) := by unfold Uprof cU alpha1; positivity
  have hlog0 : 0 ≤ √(Real.log ((379.5 : ℝ) / 331.5)) := Real.sqrt_nonneg _
  have hp52_prod : p52 ((379.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) ≤
      ((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) :=
    mul_le_mul hp1 hp2 (p52_nonneg' (by positivity)) (by positivity)
  have ht1_nn : 0 ≤ 10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
      √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
    15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
      √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) := by unfold coneFam devC; positivity
  have ht1_in : 10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
        √(√(1 + (coneFam.s0 + devC.d1) ^ 2)) * (coneFam.n3 + devC.d3) +
      15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 *
        √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤
      10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
        (100191 / 100000) * (coneFam.n3 + devC.d3) +
      15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (9798 / 10000) := by
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by unfold coneFam devC; positivity))
        (by unfold coneFam devC; positivity)
    · exact mul_le_mul_of_nonneg_left hs (by unfold coneFam devC; positivity)
  have ht1 : p52 ((379.5 : ℝ) / coneFam.Lrel) * p52 (1 + (0.10032 : ℝ) ^ 2) * _ ≤
      ((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) *
        (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
          (100191 / 100000) * (coneFam.n3 + devC.d3) +
        15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (9798 / 10000)) :=
    mul_le_mul hp52_prod ht1_in ht1_nn (by positivity)
  have ht3 : ((0.42016 : ℝ) + pExp ^ 3 * Uprof alpha1 (379.5 : ℝ)) * √(Real.log ((379.5 : ℝ) / 331.5)) ≤
      ((0.42016 : ℝ) + pExp ^ 3 * (861 / 10000)) * (36774 / 100000) := by
    have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (pow_nonneg hp 3))) hsln hlog0
      (by norm_num [pExp])
  calc _ ≤ ((379.5 : ℝ) / 50) ^ 2 * (2755 / 1000) * ((1 + (0.10032 : ℝ) ^ 2) ^ 2 * (100502 / 100000)) *
          (10 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) *
            (100191 / 100000) * (coneFam.n3 + devC.d3) +
          15 * (0.10032 + (coneFam.s0 + devC.d1)) ^ 2 * (coneFam.m2 + devC.d2) ^ 3 * (9798 / 10000)) +
        3 * (654 / 1000 : ℝ) + ((0.42016 : ℝ) + pExp ^ 3 * (861 / 10000)) * (36774 / 100000) :=
        add_le_add (add_le_add ht1 (mul_le_mul_of_nonneg_left hN2 (by norm_num))) ht3
    _ ≤ 278 / 100 := by norm_num [coneFam, devC, pExp]

private lemma ramp_k012_numeric :
    ((1385 / 100000 : ℝ) ^ 2 * (270239 / 1000000) +
        (0.014306 : ℝ) ^ 2 * (135227 / 1000000) ≤ LemmaU.rampN2 0) ∧
    (((367 / 1000 : ℝ) + pExp * (75 / 1000)) ^ 2 * (270239 / 1000000) +
        ((0.42016 : ℝ) + pExp * (861 / 10000)) ^ 2 * (135227 / 1000000) ≤ LemmaU.rampN2 1) ∧
    ((547 / 1000 + ((367 / 1000 : ℝ) + pExp ^ 2 * (75 / 1000)) * (51985 / 100000)) ^ 2 +
        (654 / 1000 + ((0.42016 : ℝ) + pExp ^ 2 * (861 / 10000)) * (36774 / 100000)) ^ 2 ≤
      LemmaU.rampN2 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [LemmaU.rampN2, pExp]

private lemma ramp_k3_numeric :
    (((1163 / 10 : ℝ) * (775 / 1000) + 235 / 100) ^ 2 +
        ((1631 / 10 : ℝ) * (775 / 1000) + 278 / 100) ^ 2) *
      ((1 - 4 * SA.abar) / (1 - 4 / 1000000)) ≤ LemmaU.rampN2 3 := by
  norm_num [LemmaU.rampN2, SA.abar]

/-! ### Section 5: `LemmaU.rampNorms_input` assembly (`U8`) -/

private lemma vexp_sDer_intervalIntegrable' {B : BSData} {σ τ : ℝ} (hsm : LemmaU.smooth_input B σ)
    (hτ : τ ∈ Icc B.τ₁ σ) (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ) (hlτ_le : B.lam τ ≤ B.lam1) (k : ℕ) :
    IntervalIntegrable (fun s => sDer k (B.v τ) s ^ 2) volume
      (Real.log (rChi * B.lam1 / B.lam τ)) (Real.log (379.5 * B.lam1 / B.lam τ)) := by
  have hYgt : (14 : ℝ) < B.Ymax τ := by
    unfold BSData.Ymax
    calc (14 : ℝ) < 700 := by norm_num
      _ ≤ 700 * (B.lam1 / B.lam τ) := le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
      _ = 700 * B.lam1 / B.lam τ := by ring
  have hbig : Real.log 14 < Real.log (B.Ymax τ) := Real.log_lt_log (by norm_num) hYgt
  have hUbig : UniqueDiffOn ℝ (Icc (Real.log 14) (Real.log (B.Ymax τ))) := uniqueDiffOn_Icc hbig
  have hv : ContDiffOn ℝ ∞ (fun s => B.v τ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax τ))) :=
    Zone3V2.ZG.vexp_contDiffOn hsm hτ hlτ hl1
  have hlo : Real.log 14 < Real.log (rChi * B.lam1 / B.lam τ) := by
    apply Real.log_lt_log (by norm_num)
    rw [show rChi = (253 : ℝ) from rfl]
    calc (14 : ℝ) < 253 := by norm_num
      _ ≤ 253 * (B.lam1 / B.lam τ) := le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
      _ = 253 * B.lam1 / B.lam τ := by ring
  have hhi : Real.log (379.5 * B.lam1 / B.lam τ) < Real.log (B.Ymax τ) := by
    apply Real.log_lt_log (div_pos (mul_pos (by norm_num) hl1) hlτ)
    unfold BSData.Ymax
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) hl1) hlτ
  have hsub : Icc (Real.log (rChi * B.lam1 / B.lam τ)) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆
      Ioo (Real.log 14) (Real.log (B.Ymax τ)) := fun s hs =>
    ⟨lt_of_lt_of_le hlo hs.1, lt_of_le_of_lt hs.2 hhi⟩
  have hsubI : Icc (Real.log (rChi * B.lam1 / B.lam τ)) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆
      Icc (Real.log 14) (Real.log (B.Ymax τ)) := hsub.trans Ioo_subset_Icc_self
  have heq : EqOn (fun s => sDer k (B.v τ) s ^ 2)
      (fun s => iteratedDerivWithin k (fun s' => B.v τ (Real.exp s')) (Icc (Real.log 14) (Real.log (B.Ymax τ))) s ^ 2)
      (Icc (Real.log (rChi * B.lam1 / B.lam τ)) (Real.log (379.5 * B.lam1 / B.lam τ))) := by
    intro s hs
    have hsO := hsub hs
    have hnh := Icc_mem_nhds hsO.1 hsO.2
    have hEq : iteratedDerivWithin k (fun s' => B.v τ (Real.exp s')) (Icc (Real.log 14) (Real.log (B.Ymax τ))) s =
        iteratedDeriv k (fun s' => B.v τ (Real.exp s')) s :=
      iteratedDerivWithin_eq_iteratedDeriv hUbig
        ((hv.contDiffAt hnh).of_le (WithTop.coe_le_coe.2 le_top)) (Ioo_subset_Icc_self hsO)
    show sDer k (B.v τ) s ^ 2 = _
    dsimp only [sDer]
    rw [hEq]
  have hc : ContinuousOn (fun s => iteratedDerivWithin k (fun s' => B.v τ (Real.exp s'))
        (Icc (Real.log 14) (Real.log (B.Ymax τ))) s ^ 2)
      (Icc (Real.log (rChi * B.lam1 / B.lam τ)) (Real.log (379.5 * B.lam1 / B.lam τ))) :=
    ((hv.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hUbig).mono hsubI).pow 2
  have hlog_ab : Real.log (rChi * B.lam1 / B.lam τ) ≤ Real.log (379.5 * B.lam1 / B.lam τ) :=
    Real.log_le_log (div_pos (mul_pos (by norm_num [rChi]) hl1) hlτ)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num [rChi]) hl1.le) hlτ.le)
  exact (hc.congr heq).intervalIntegrable_of_Icc hlog_ab

/-- Outer-ramp `k ≤ 2` bounds (`U8`) for all `τ ∈ [τ₁, σ]`. -/
theorem rampNorms_k012_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hα1 : |B.alpha B.τ₁| ≤ alpha1) (hBox : LemmaU.zoneIIIBox_input B σ) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ k ≤ 2,
      ∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer k (B.v τ) s ^ 2 ≤
        LemmaU.rampN2 k := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  intro τ hτ k hk
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  set p1 := rChi * B.lam1 / B.lam τ
  set pm := 331.5 * B.lam1 / B.lam τ
  set p2 := 379.5 * B.lam1 / B.lam τ
  have hp1_pos : 0 < p1 := by unfold p1 rChi; positivity
  have hp1_yG0 : yG0 ≤ p1 := by
    have h1 : (253 : ℝ) ≤ p1 := by
      rw [show p1 = 253 * (B.lam1 / B.lam τ) by unfold p1 rChi; ring]
      exact le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
    unfold yG0; linarith
  have hpm_yG0 : yG0 ≤ pm := by
    have h1 : (331.5 : ℝ) ≤ pm := by
      rw [show pm = 331.5 * (B.lam1 / B.lam τ) by ring]
      exact le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
    unfold yG0; linarith
  have hpm_Ym : pm ≤ B.Ymax τ := by
    unfold BSData.Ymax
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le
  have hp2_Ym : p2 ≤ B.Ymax τ := by
    unfold BSData.Ymax
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le
  have hp1m : p1 < pm := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num [rChi]) hl1) hlτ
  have hpm2 : pm < p2 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) hl1) hlτ
  have hsplit : (∫ s in Real.log p1..Real.log p2, sDer k (B.v τ) s ^ 2) =
      (∫ s in Real.log p1..Real.log pm, sDer k (B.v τ) s ^ 2) +
      ∫ s in Real.log pm..Real.log p2, sDer k (B.v τ) s ^ 2 :=
    integral_split_at' (Real.log_le_log hp1_pos hp1m.le)
      (Real.log_le_log (hp1_pos.trans hp1m) hpm2.le)
      (vexp_sDer_intervalIntegrable' hsm hτ hl1 hlτ hlτ_le k)
  have hbox1 : ∀ y ∈ Icc p1 pm, |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 367 / 1000 ∧ |B.v τ y| ≤ 1385 / 100000 := by
    intro y hy
    have hlo : rChi * B.lam1 ≤ B.lam τ * y := by
      have := mul_le_mul_of_nonneg_left hy.1 hlτ.le
      rwa [show B.lam τ * p1 = rChi * B.lam1 by simp only [p1]; field_simp [hlτ.ne']] at this
    have hhi : B.lam τ * y / B.lam1 ≤ 331.5 := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
      rwa [show B.lam τ * pm / B.lam1 = 331.5 by simp only [pm]; field_simp [hl1.ne', hlτ.ne']] at this
    exact piece1_sharp_box hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hτ hlo hhi
  have hbox2 : ∀ y ∈ Icc pm p2, |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.42016 ∧ |B.v τ y| ≤ 0.014306 := by
    intro y hy
    have hlo : rChi * B.lam1 ≤ B.lam τ * y := by
      have := mul_le_mul_of_nonneg_left ((hp1m.le).trans hy.1) hlτ.le
      rwa [show B.lam τ * p1 = rChi * B.lam1 by simp only [p1]; field_simp [hlτ.ne']] at this
    have hhi : B.lam τ * y ≤ 379.5 * B.lam1 := by
      have := mul_le_mul_of_nonneg_left hy.2 hlτ.le
      rwa [show B.lam τ * p2 = 379.5 * B.lam1 by simp only [p2]; field_simp [hlτ.ne']] at this
    exact hBox τ hτ y hlo hhi
  have hcov1 : ∀ y ∈ Icc p1 pm, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam 300 0.00227 devC (B.ϑ (τ, y)) := by
    intro y hy
    have hlo : 253 ≤ B.lam τ * y / B.lam1 := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le
      rwa [show B.lam τ * p1 / B.lam1 = 253 by simp only [p1, rChi]; field_simp [hl1.ne', hlτ.ne']] at this
    have hhi : B.lam τ * y / B.lam1 ≤ 331.5 := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
      rwa [show B.lam τ * pm / B.lam1 = 331.5 by simp only [pm]; field_simp [hl1.ne', hlτ.ne']] at this
    exact cov_cone300 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ ⟨hp1_yG0.trans hy.1, hy.2.trans hpm_Ym⟩ hlo hhi
  have hcov2 : ∀ y ∈ Icc pm p2, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam 380 0.00227 devC (B.ϑ (τ, y)) := by
    intro y hy
    have hlo : 331.5 ≤ B.lam τ * y / B.lam1 := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le
      rwa [show B.lam τ * pm / B.lam1 = 331.5 by simp only [pm]; field_simp [hl1.ne', hlτ.ne']] at this
    have hhi : B.lam τ * y / B.lam1 ≤ 379.5 := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
      rwa [show B.lam τ * p2 / B.lam1 = 379.5 by simp only [p2]; field_simp [hl1.ne', hlτ.ne']] at this
    exact cov_cone380 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ ⟨hpm_yG0.trans hy.1, hy.2.trans hp2_Ym⟩ hlo hhi
  have hq_eq1 : Real.log (pm / p1) = Real.log ((331.5 : ℝ) / 253) := by
    have e : pm / p1 = 331.5 / 253 := by simp only [p1, pm, rChi]; field_simp [hl1.ne', hlτ.ne']
    rw [e]
  have hq_eq2 : Real.log (p2 / pm) = Real.log ((379.5 : ℝ) / 331.5) := by
    have e : p2 / pm = 379.5 / 331.5 := by simp only [pm, p2]; field_simp [hl1.ne', hlτ.ne']
    rw [e]
  have hp_eq1 : B.lam τ * p1 / B.lam1 = 253 := by simp only [p1, rChi]; field_simp [hl1.ne', hlτ.ne']
  have hpm_eq : B.lam τ * pm / B.lam1 = 331.5 := by simp only [pm]; field_simp [hl1.ne', hlτ.ne']
  have hp2_eq : B.lam τ * p2 / B.lam1 = 379.5 := by simp only [p2]; field_simp [hl1.ne', hlτ.ne']
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt2
  · -- `k = 2`
    have hk2_1 := piece_l2_k2_const hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hα1 hτ hp1m hp1_yG0 hpm_Ym
      hp_eq1.ge hpm_eq.le (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
      (by norm_num [coneFam, devC]) (by norm_num [coneFam]) (by norm_num [devC]) (by norm_num [devC])
      (by norm_num [coneFam]) (by norm_num [devC]) ⟨by norm_num [yG0], by norm_num⟩
      ((axis_300_le hax).trans (by norm_num [AX300, AX700]))
      (by norm_num) (by norm_num) (fun y hy => (hbox1 y hy).1) (by norm_num) (fun y hy => (hbox1 y hy).2.1) hcov1
    have hk2_2 := piece_l2_k2_const hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hα1 hτ hpm2 hpm_yG0 hp2_Ym
      hpm_eq.ge hp2_eq.le (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
      (by norm_num [coneFam, devC]) (by norm_num [coneFam]) (by norm_num [devC]) (by norm_num [devC])
      (by norm_num [coneFam]) (by norm_num [devC]) ⟨by norm_num [yG0], by norm_num⟩
      ((axis_380_le hax).trans (by norm_num [AXcone, AX700]))
      (by norm_num) (by norm_num) (fun y hy => (hbox2 y hy).1) (by norm_num) (fun y hy => (hbox2 y hy).2.1) hcov2
    rw [hq_eq1] at hk2_1
    rw [hq_eq2] at hk2_2
    have hsln1 : √(Real.log ((331.5 : ℝ) / 253)) ≤ 51985 / 100000 :=
      (Real.sqrt_le_sqrt log_253_331').trans (sqrt_le_q' (by norm_num) (by norm_num))
    have hsln2 : √(Real.log ((379.5 : ℝ) / 331.5)) ≤ 36774 / 100000 :=
      (Real.sqrt_le_sqrt log_331_379').trans (sqrt_le_q' (by norm_num) (by norm_num))
    have hi1 : ∫ s in Real.log p1..Real.log pm, sDer 2 (B.v τ) s ^ 2 ≤
        (547 / 1000 + ((367 / 1000 : ℝ) + pExp ^ 2 * (75 / 1000)) * (51985 / 100000)) ^ 2 := by
      have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
      have hU0 : 0 ≤ Uprof alpha1 (331.5 : ℝ) := by unfold Uprof cU alpha1; positivity
      have hs0 : 0 ≤ √(Real.log ((331.5 : ℝ) / 253)) := Real.sqrt_nonneg _
      have hA0 : 0 ≤ p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
          (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
            3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
              √(((331.5 : ℝ) - 253) / coneFam.Lrel)) := by
        have := p32_nonneg' (by norm_num [coneFam] : 0 ≤ (331.5 : ℝ) / coneFam.Lrel)
        unfold coneFam devC sq1; positivity
      have h1 := piece1_N2_le
      have h2 := uprof_331'
      refine hk2_1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      gcongr
    have hi2 : ∫ s in Real.log pm..Real.log p2, sDer 2 (B.v τ) s ^ 2 ≤
        (654 / 1000 + ((0.42016 : ℝ) + pExp ^ 2 * (861 / 10000)) * (36774 / 100000)) ^ 2 := by
      have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
      have hU0 : 0 ≤ Uprof alpha1 (379.5 : ℝ) := by unfold Uprof cU alpha1; positivity
      have hs0 : 0 ≤ √(Real.log ((379.5 : ℝ) / 331.5)) := Real.sqrt_nonneg _
      have hA0 : 0 ≤ p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
          (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
            3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
              √(((379.5 : ℝ) - 331.5) / coneFam.Lrel)) := by
        have := p32_nonneg' (by norm_num [coneFam] : 0 ≤ (379.5 : ℝ) / coneFam.Lrel)
        unfold coneFam devC sq1; positivity
      have h1 := piece2_N2_le
      have h2 := uprof_379'
      refine hk2_2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      gcongr
    rw [hsplit]
    exact (add_le_add hi1 hi2).trans ramp_k012_numeric.2.2
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt2) with rfl | hlt1
    · -- `k = 1`
      have hk1_1 := piece_l2_k1 hsm hτ hl1 hlτ hα1 hp1m hp1_yG0 hpm_Ym hpm_eq.le (by norm_num)
        (fun y hy => (hbox1 y hy).2.1)
      have hk1_2 := piece_l2_k1 hsm hτ hl1 hlτ hα1 hpm2 hpm_yG0 hp2_Ym hp2_eq.le (by norm_num)
        (fun y hy => (hbox2 y hy).2.1)
      rw [hq_eq1] at hk1_1
      rw [hq_eq2] at hk1_2
      have hi1 : ∫ s in Real.log p1..Real.log pm, sDer 1 (B.v τ) s ^ 2 ≤
          ((367 / 1000 : ℝ) + pExp * (75 / 1000)) ^ 2 * (270239 / 1000000) := by
        have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
        have hU0 : 0 ≤ Uprof alpha1 (331.5 : ℝ) := by unfold Uprof cU alpha1; positivity
        have hl0 : 0 ≤ Real.log ((331.5 : ℝ) / 253) := Real.log_nonneg (by norm_num)
        have h1 := uprof_331'
        have h2 := log_253_331'
        refine hk1_1.trans ?_
        gcongr
      have hi2 : ∫ s in Real.log pm..Real.log p2, sDer 1 (B.v τ) s ^ 2 ≤
          ((0.42016 : ℝ) + pExp * (861 / 10000)) ^ 2 * (135227 / 1000000) := by
        have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
        have hU0 : 0 ≤ Uprof alpha1 (379.5 : ℝ) := by unfold Uprof cU alpha1; positivity
        have hl0 : 0 ≤ Real.log ((379.5 : ℝ) / 331.5) := Real.log_nonneg (by norm_num)
        have h1 := uprof_379'
        have h2 := log_331_379'
        refine hk1_2.trans ?_
        gcongr
      rw [hsplit]
      exact (add_le_add hi1 hi2).trans ramp_k012_numeric.2.1
    · -- `k = 0`
      have hk0_eq : k = 0 := by omega
      subst hk0_eq
      have hk0_1 := piece_l2_k0 hsm hτ hl1 hlτ hp1m.le hp1_yG0 hpm_Ym (by norm_num)
        (fun y hy => (hbox1 y hy).2.2)
      have hk0_2 := piece_l2_k0 hsm hτ hl1 hlτ hpm2.le hpm_yG0 hp2_Ym (by norm_num)
        (fun y hy => (hbox2 y hy).2.2)
      rw [hq_eq1] at hk0_1
      rw [hq_eq2] at hk0_2
      have hi1 := hk0_1.trans (mul_le_mul_of_nonneg_left log_253_331' (by positivity))
      have hi2 := hk0_2.trans (mul_le_mul_of_nonneg_left log_331_379' (by positivity))
      rw [hsplit]
      exact (add_le_add hi1 hi2).trans ramp_k012_numeric.1

/-- **Zone-III outer-ramp norms (`U8`)**: `LemmaU.rampNorms_input B σ`. -/
theorem rampNorms_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hα1 : |B.alpha B.τ₁| ≤ alpha1) (hBox : LemmaU.zoneIIIBox_input B σ) :
    LemmaU.rampNorms_input B σ := by
  refine ⟨rampNorms_k012_of_bs hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hsm hϑc hPD hax hα1 hBox, ?_⟩
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, _, _, hhor⟩ := frame_bounds hστ hFL hlam hF2
  let J1 : ℝ → ℝ := fun τ =>
    ∫ s in Real.log (253 * B.lam1 / B.lam τ)..Real.log (331.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2
  let J2 : ℝ → ℝ := fun τ =>
    ∫ s in Real.log (331.5 * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2
  have hJ1c : ContinuousOn J1 (Icc B.τ₁ σ) :=
    ramp_k3_piece_continuousOn hid H hστ hFL hlam hBS hsm (a := 253) (b := 331.5) (by norm_num) le_rfl (by norm_num)
  have hJ2c : ContinuousOn J2 (Icc B.τ₁ σ) :=
    ramp_k3_piece_continuousOn hid H hστ hFL hlam hBS hsm (a := 331.5) (b := 379.5) (by norm_num) (by norm_num) le_rfl
  have hlam_c : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hsplit_τ : ∀ τ ∈ Icc B.τ₁ σ,
      (∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2) =
        J1 τ + J2 τ := by
    intro τ hτ
    have hlτ : 0 < B.lam τ := hlam τ hτ
    have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
    have hp1_pos : 0 < 253 * B.lam1 / B.lam τ := by positivity
    have hpm_pos : 0 < 331.5 * B.lam1 / B.lam τ := by positivity
    have h1m : 253 * B.lam1 / B.lam τ ≤ 331.5 * B.lam1 / B.lam τ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le
    have hm2 : 331.5 * B.lam1 / B.lam τ ≤ 379.5 * B.lam1 / B.lam τ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le
    rw [show rChi = (253 : ℝ) from rfl]
    exact integral_split_at' (Real.log_le_log hp1_pos h1m) (Real.log_le_log hpm_pos hm2)
      (by simpa [rChi] using vexp_sDer_intervalIntegrable' hsm hτ hl1 hlτ hlτ_le 3)
  have hcongr_τ : (∫ τ in B.τ₁..σ, B.lam τ ^ 4 *
        ∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2) =
      (∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J1 τ) + ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J2 τ := by
    have e : EqOn (fun τ => B.lam τ ^ 4 *
          ∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2)
        (fun τ => B.lam τ ^ 4 * J1 τ + B.lam τ ^ 4 * J2 τ) (uIcc B.τ₁ σ) := by
      intro τ hτ
      rw [uIcc_of_le hστ] at hτ
      dsimp only
      rw [hsplit_τ τ hτ, mul_add]
    rw [intervalIntegral.integral_congr e]
    exact intervalIntegral.integral_add
      (((hlam_c.pow 4).mul hJ1c).intervalIntegrable_of_Icc hστ)
      (((hlam_c.pow 4).mul hJ2c).intervalIntegrable_of_Icc hστ)
  have ht1 : ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J1 τ ≤
      (1163 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 235 / 100) ^ 2 * ((B.P σ).t - B.t1) := by
    refine piece_time_k3 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hPD hsm hα1
      (a := 253) (b := 331.5) (yc := 300) (Fb := 0.10032) (D1 := 367 / 1000)
      (α := 1163 / 10) (β := 235 / 100) (by norm_num) le_rfl (by norm_num)
      ⟨by norm_num [yG0], by norm_num⟩ ((axis_300_le hax).trans (by norm_num [AX300, AX700]))
      (by norm_num) (by norm_num) (by norm_num)
      (fun τ hτ y hy => by
        have hlτ : 0 < B.lam τ := hlam τ hτ
        have hlo : rChi * B.lam1 ≤ B.lam τ * y := by
          have := mul_le_mul_of_nonneg_left hy.1 hlτ.le
          rwa [show B.lam τ * (253 * B.lam1 / B.lam τ) = rChi * B.lam1 by simp [rChi]; field_simp [hlτ.ne']] at this
        have hhi : B.lam τ * y / B.lam1 ≤ 331.5 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
          rwa [show B.lam τ * (331.5 * B.lam1 / B.lam τ) / B.lam1 = 331.5 by field_simp [hl1.ne', hlτ.ne']] at this
        have hb := piece1_sharp_box hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hτ hlo hhi
        exact ⟨hb.1, hb.2.1⟩)
      (fun τ hτ y hy => by
        have hlτ : 0 < B.lam τ := hlam τ hτ
        have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
        have hlo : 253 ≤ B.lam τ * y / B.lam1 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le
          rwa [show B.lam τ * (253 * B.lam1 / B.lam τ) / B.lam1 = 253 by field_simp [hl1.ne', hlτ.ne']] at this
        have hhi : B.lam τ * y / B.lam1 ≤ 331.5 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
          rwa [show B.lam τ * (331.5 * B.lam1 / B.lam τ) / B.lam1 = 331.5 by field_simp [hl1.ne', hlτ.ne']] at this
        have hy_big : y ∈ Icc yG0 (B.Ymax τ) := by
          refine ⟨?_, ?_⟩
          · have h1 : (253 : ℝ) ≤ 253 * B.lam1 / B.lam τ := by
              rw [show (253 : ℝ) * B.lam1 / B.lam τ = 253 * (B.lam1 / B.lam τ) by ring]
              exact le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
            unfold yG0; linarith [hy.1]
          · unfold BSData.Ymax
            exact hy.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le)
        exact cov_cone300 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hy_big hlo hhi)
      (by norm_num) (by norm_num) piece1_alpha_le piece1_beta_le
  have ht2 : ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J2 τ ≤
      (1631 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 278 / 100) ^ 2 * ((B.P σ).t - B.t1) := by
    refine piece_time_k3 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hPD hsm hα1
      (a := 331.5) (b := 379.5) (yc := 380) (Fb := 0.10032) (D1 := 0.42016)
      (α := 1631 / 10) (β := 278 / 100) (by norm_num) (by norm_num) le_rfl
      ⟨by norm_num [yG0], by norm_num⟩ ((axis_380_le hax).trans (by norm_num [AXcone, AX700]))
      (by norm_num) (by norm_num) (by norm_num)
      (fun τ hτ y hy => by
        have hlτ : 0 < B.lam τ := hlam τ hτ
        have hlo : rChi * B.lam1 ≤ B.lam τ * y := by
          have := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by norm_num [rChi] : rChi ≤ 331.5) hl1.le) hlτ.le).trans hy.1) hlτ.le
          rwa [show B.lam τ * (rChi * B.lam1 / B.lam τ) = rChi * B.lam1 by field_simp [hlτ.ne']] at this
        have hhi : B.lam τ * y ≤ 379.5 * B.lam1 := by
          have := mul_le_mul_of_nonneg_left hy.2 hlτ.le
          rwa [show B.lam τ * (379.5 * B.lam1 / B.lam τ) = 379.5 * B.lam1 by field_simp [hlτ.ne']] at this
        have hb := hBox τ hτ y hlo hhi
        exact ⟨hb.1, hb.2.1⟩)
      (fun τ hτ y hy => by
        have hlτ : 0 < B.lam τ := hlam τ hτ
        have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
        have hlo : 331.5 ≤ B.lam τ * y / B.lam1 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le
          rwa [show B.lam τ * (331.5 * B.lam1 / B.lam τ) / B.lam1 = 331.5 by field_simp [hl1.ne', hlτ.ne']] at this
        have hhi : B.lam τ * y / B.lam1 ≤ 379.5 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le
          rwa [show B.lam τ * (379.5 * B.lam1 / B.lam τ) / B.lam1 = 379.5 by field_simp [hl1.ne', hlτ.ne']] at this
        have hy_big : y ∈ Icc yG0 (B.Ymax τ) := by
          refine ⟨?_, ?_⟩
          · have h1 : (331.5 : ℝ) ≤ 331.5 * B.lam1 / B.lam τ := by
              rw [show (331.5 : ℝ) * B.lam1 / B.lam τ = 331.5 * (B.lam1 / B.lam τ) by ring]
              exact le_mul_of_one_le_right (by norm_num) ((one_le_div hlτ).2 hlτ_le)
            unfold yG0; linarith [hy.1]
          · unfold BSData.Ymax
            exact hy.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hl1.le) hlτ.le)
        exact cov_cone380 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hy_big hlo hhi)
      (by norm_num) (by norm_num) piece2_alpha_le piece2_beta_le
  have hdt0 : 0 ≤ (B.P σ).t - B.t1 := sub_nonneg.2 (htm σ ⟨hστ, le_rfl⟩).1
  have hC_le : ((1163 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 235 / 100) ^ 2 +
        (1631 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 278 / 100) ^ 2) ≤
      (((1163 / 10 : ℝ) * (775 / 1000) + 235 / 100) ^ 2 +
        ((1631 / 10 : ℝ) * (775 / 1000) + 278 / 100) ^ 2) := by
    have hkap := kap4_cone_le
    have hk0 : 0 ≤ √2 * (3 / 25 : ℝ) + √coneR_R4 := by positivity
    gcongr
  have hdt_qU : (B.P σ).t - B.t1 ≤ B.lam1 ^ 4 * LemmaU.qU * ((1 - 4 * SA.abar) / (1 - 4 / 1000000)) := by
    have h1 : (B.P σ).t - B.t1 ≤ B.lam1 ^ 4 / (1 - 4 / 1000000) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have habar_ne : (1 - 4 * SA.abar : ℝ) ≠ 0 := by norm_num [SA.abar]
    have e : B.lam1 ^ 4 / (1 - 4 / 1000000 : ℝ) =
        B.lam1 ^ 4 * LemmaU.qU * ((1 - 4 * SA.abar) / (1 - 4 / 1000000)) := by
      unfold LemmaU.qU
      field_simp [habar_ne]
    rwa [← e]
  rw [hcongr_τ]
  calc (∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J1 τ) + ∫ τ in B.τ₁..σ, B.lam τ ^ 4 * J2 τ
      ≤ ((1163 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 235 / 100) ^ 2 +
          (1631 / 10 * (√2 * (3 / 25 : ℝ) + √coneR_R4) + 278 / 100) ^ 2) * ((B.P σ).t - B.t1) := by
        linarith [ht1, ht2]
    _ ≤ (((1163 / 10 : ℝ) * (775 / 1000) + 235 / 100) ^ 2 +
          ((1631 / 10 : ℝ) * (775 / 1000) + 278 / 100) ^ 2) *
          (B.lam1 ^ 4 * LemmaU.qU * ((1 - 4 * SA.abar) / (1 - 4 / 1000000))) :=
        mul_le_mul hC_le hdt_qU hdt0 (by positivity)
    _ = B.lam1 ^ 4 * LemmaU.qU *
          ((((1163 / 10 : ℝ) * (775 / 1000) + 235 / 100) ^ 2 +
              ((1631 / 10 : ℝ) * (775 / 1000) + 278 / 100) ^ 2) *
            ((1 - 4 * SA.abar) / (1 - 4 / 1000000))) := by ring
    _ ≤ B.lam1 ^ 4 * LemmaU.qU * LemmaU.rampN2 3 := by
        have hlq : 0 ≤ B.lam1 ^ 4 * LemmaU.qU := by
          have : 0 ≤ LemmaU.qU := by unfold LemmaU.qU SA.abar; norm_num
          positivity
        exact mul_le_mul_of_nonneg_left ramp_k3_numeric hlq

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.rampNorms_k012_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampNorms_k012_of_bs

/-- info: 'CWFlow.Hairclip.Glue.Z3D.rampNorms_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampNorms_of_bs

end CWFlow.Hairclip.Glue.Z3D
