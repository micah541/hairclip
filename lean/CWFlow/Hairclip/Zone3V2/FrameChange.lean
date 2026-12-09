import CWFlow.Hairclip.Zone3V2.Statements
import CWFlow.Hairclip.Zone3V2.FrameChangeL2

/-!
# Z0 / (A1): proof of `frameChange_statement` (v2b form)

Unit Z0P (`TAKEOVER/Z0P/`). `FC.frame_change_core` is the statement for a graph `G` over `[p, q]` and a graph `g`
related by `X(y) = A + λ(c y − s G y)`, `g(X y) = B + λ(s y + c G y)`, `c² + s² = 1`; `frameChange_statement`
follows by reading off these two relations from `cpt C x (g_c x) = cpt M (x_m x) (g_m (x_m x))`
(`c + i s = e_C ē_M`, `λ = L_C/L_M`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

namespace FC

/-- **Frame change, real-variable form.** -/
theorem frame_change_core {G X g : ℝ → ℝ} {p q A B c s lam β sm sc kc n : ℝ}
    (hpq : p < q) (hG : ContDiffOn ℝ 3 G (Icc p q)) (hg : ∀ x ∈ Icc p q, ContDiffAt ℝ 3 g (X x))
    (hXc : ContinuousOn X (Icc p q)) (hmono : StrictMonoOn X (Icc p q))
    (hmap : MapsTo X (Icc p q) (Icc (-1) 1))
    (hX : ∀ y ∈ Icc p q, X y = A + lam * (c * y - s * G y))
    (hgX : ∀ y ∈ Icc p q, g (X y) = B + lam * (s * y + c * G y))
    (hcs : c ^ 2 + s ^ 2 = 1) (hlam : 0 < lam) (hβ : 0 ≤ β) (hsm : 0 ≤ sm) (hn : 0 ≤ n)
    (hlt : Real.arctan sm + β < π / 2) (hc : Real.cos β ≤ c) (hs : |s| ≤ Real.sin β)
    (hu : ∀ x ∈ Icc p q, |deriv g (X x)| ≤ sm) :
    (∀ x ∈ Icc p q, |derivWithin G (Icc p q) x| ≤ Real.tan (Real.arctan sm + β)) ∧
    (∀ x ∈ Icc p q, iteratedDerivWithin 2 G (Icc p q) x / (1 + derivWithin G (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) =
        lam * (iteratedDeriv 2 g (X x) / (1 + deriv g (X x) ^ 2) ^ ((3 : ℝ) / 2))) ∧
    ((∀ x ∈ Icc p q, |derivWithin G (Icc p q) x| ≤ sc) →
      (∀ x ∈ Icc p q,
        |iteratedDerivWithin 2 G (Icc p q) x| / (1 + derivWithin G (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc) →
      (∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 3 g x) →
      ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 g x ^ 2 ≤ n ^ 2 →
      √(∫ x in p..q, iteratedDerivWithin 3 G (Icc p q) x ^ 2) ≤
        (1 + sc ^ 2) ^ 2 * (√(√(1 + sm ^ 2)) * (lam * √lam) * n + 3 * (sc + sm) * kc ^ 2 * √(q - p))) := by
  have hS : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have J := frame_jets hS hG hg hX hgX hcs hlam.ne'
  have hDpos : ∀ x ∈ Icc p q, 0 < c + s * deriv g (X x) := fun x hx =>
    (slope_bound hβ hsm hlt hc hs (hu x hx)).1
  have hg1eq : ∀ x ∈ Icc p q, derivWithin G (Icc p q) x = (c * deriv g (X x) - s) / (c + s * deriv g (X x)) :=
    fun x hx => eq_div_of_mul_eq (hDpos x hx).ne' (J x hx).2.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun hsc hk hg1 hint => ?_⟩
  · rw [hg1eq x hx, abs_div, abs_of_pos (hDpos x hx)]
    exact (slope_bound hβ hsm hlt hc hs (hu x hx)).2
  · exact curv_id (hDpos x hx) rfl hcs (J x hx).2.1 (J x hx).2.2.2.1
  -- the L² part
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hkc : 0 ≤ kc := le_trans (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)) (hk p hp)
  have hsc0 : 0 ≤ sc := (abs_nonneg _).trans (hsc p hp)
  have hk' : ∀ x ∈ Icc p q, iteratedDerivWithin 2 G (Icc p q) x ^ 2 ≤
      kc ^ 2 * (1 + derivWithin G (Icc p q) x ^ 2) ^ 3 := by
    intro x hx
    set Q := 1 + derivWithin G (Icc p q) x ^ 2
    have hQ : 0 < Q := by positivity
    have h1 := hk x hx
    rw [rpow32 hQ.le, div_le_iff₀ (by positivity)] at h1
    have h2 : iteratedDerivWithin 2 G (Icc p q) x ^ 2 ≤ (kc * (Q * √Q)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e : (kc * (Q * √Q)) ^ 2 = kc ^ 2 * Q ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ.le]; ring
    linarith
  set T := iteratedDeriv 3 g
  have hTc : ContinuousOn T (Icc (-1) 1) := fun y hy => (at_derivs (hg1 y hy)).2.2.2.continuousWithinAt
  set K1 := (1 + sc ^ 2) ^ 2 * lam ^ 2
  set K0 := (1 + sc ^ 2) ^ 2 * (3 * (sc + sm) * kc ^ 2)
  set M := √(1 + sm ^ 2) / lam
  have hpt : ∀ x ∈ Icc p q, |iteratedDerivWithin 3 G (Icc p q) x| ≤ K1 * |T (X x)| + K0 := by
    intro x hx
    have h := g3_bound (hDpos x hx) rfl hcs (J x hx).2.1 (J x hx).2.2.2.1 (J x hx).2.2.2.2 (hsc x hx)
      (hu x hx) (hk' x hx)
    calc _ ≤ _ := h
      _ = K1 * |T (X x)| + K0 := by simp only [K1, K0, T]; ring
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
    have hepos : 0 < c - s * derivWithin G (Icc p q) x := by
      by_contra hcon; nlinarith [not_lt.mp hcon]
    have e : M * (lam * (c - s * derivWithin G (Icc p q) x)) = √(1 + sm ^ 2) * (c - s * derivWithin G (Icc p q) x) := by
      simp only [M]; field_simp
    rw [e]; nlinarith
  have hcov := cov_bound hpq hXc (fun x hx => (J x hx).1) hX'c hmap
    (hmono hp ⟨hpq.le, le_rfl⟩ hpq).le hTc (by positivity) hM hint
  set Na := (1 + sc ^ 2) ^ 2 * √(√(1 + sm ^ 2)) * (lam * √lam) * n
  have hA : ∫ x in p..q, (K1 * |T (X x)|) ^ 2 ≤ Na ^ 2 := by
    have e : ∀ x, (K1 * |T (X x)|) ^ 2 = K1 ^ 2 * T (X x) ^ 2 := fun x => by rw [mul_pow, sq_abs]
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    have hK : K1 ^ 2 * M = ((1 + sc ^ 2) ^ 2 * √(√(1 + sm ^ 2)) * (lam * √lam)) ^ 2 := by
      have hl : (lam * √lam) ^ 2 = lam ^ 3 := by rw [mul_pow, Real.sq_sqrt hlam.le]; ring
      have hs2 : (√(√(1 + sm ^ 2))) ^ 2 = √(1 + sm ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [show ((1 + sc ^ 2) ^ 2 * √(√(1 + sm ^ 2)) * (lam * √lam)) ^ 2 =
        ((1 + sc ^ 2) ^ 2) ^ 2 * (√(√(1 + sm ^ 2))) ^ 2 * (lam * √lam) ^ 2 by ring, hl, hs2]
      simp only [K1, M]
      field_simp
    calc K1 ^ 2 * ∫ x in p..q, T (X x) ^ 2 ≤ K1 ^ 2 * (M * n ^ 2) :=
          mul_le_mul_of_nonneg_left hcov (sq_nonneg _)
      _ = Na ^ 2 := by rw [← mul_assoc, hK]; simp only [Na]; ring
  have hTX : ContinuousOn (fun x => T (X x)) (Icc p q) := hTc.comp hXc hmap
  have h := l2_add_const hpq.le (hG.continuousOn_iteratedDerivWithin (by norm_num) hS)
    (continuousOn_const.mul hTX.abs) (by positivity) (by positivity) hpt hA
  calc _ ≤ Na + K0 * √(q - p) := h
    _ = _ := by simp only [Na, K0]; ring

end FC

open CWFlow.Curve Step3 H6
open Gauge (Cyl)

/-- `e ē = 1` for a unit complex number. -/
theorem mul_conj_unit {e : ℂ} (he : ‖e‖ = 1) : e * conj e = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num

/-- **Z0 / (A1): `frameChange_statement` holds.** -/
theorem frameChange_holds : frameChange_statement := by
  intro C M gc gm xm p q β sm sc kc n hpq hgc hgm hxmc hmono hmap hpt hβ hsm hn hlt hcos hsin hder
  set w := C.e * conj M.e with hw
  have hMe := mul_conj_unit M.norm_e
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, C.norm_e, M.norm_e, one_mul]
  have hcs : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hwn, Complex.normSq_apply] at h; linarith
  have hML := M.L_pos
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = (C.z0 - M.z0) * conj M.e := ⟨_, rfl⟩
  have key : ∀ y ∈ Icc p q, R + w * ((C.L : ℂ) * ((y : ℂ) + (gc y : ℂ) * Complex.I)) =
      (M.L : ℂ) * ((xm y : ℂ) + (gm (xm y) : ℂ) * Complex.I) := by
    intro y hy
    have h := hpt y hy
    simp only [cpt, cylPt] at h
    rw [hw, hR]
    linear_combination (conj M.e) * h + ((M.L : ℂ) * ((xm y : ℂ) + (gm (xm y) : ℂ) * Complex.I)) * hMe
  have hX : ∀ y ∈ Icc p q, xm y = R.re / M.L + C.L / M.L * (w.re * y - w.im * gc y) := by
    intro y hy
    have h := congrArg Complex.re (key y hy)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.add_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at h
    field_simp
    linarith
  have hgX : ∀ y ∈ Icc p q, gm (xm y) =
      R.im / M.L + C.L / M.L * (w.im * y + w.re * gc y) := by
    intro y hy
    have h := congrArg Complex.im (key y hy)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.add_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at h
    field_simp
    linarith
  have hlam : 0 < C.L / M.L := div_pos C.L_pos hML
  obtain ⟨h1, h2, h3⟩ := FC.frame_change_core hpq hgc hgm hxmc hmono hmap hX hgX hcs hlam hβ hsm hn hlt hcos
    hsin hder
  refine ⟨h1, h2, fun hsc hk hg1 hint => ?_⟩
  refine (h3 hsc hk hg1 hint).trans (le_of_eq ?_)
  simp only [piece, sq1, p32, add_zero, mul_div_cancel_left₀ _ C.L_pos.ne']

/-- info: 'CWFlow.Hairclip.Zone3V2.frameChange_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frameChange_holds

/-- info: 'CWFlow.Hairclip.Zone3V2.FC.frame_change_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FC.frame_change_core

end CWFlow.Hairclip.Zone3V2
