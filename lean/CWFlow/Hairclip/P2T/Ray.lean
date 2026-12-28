import CWFlow.Hairclip.P2T.UJets
import CWFlow.Hairclip.HandOff
import CWFlow.Hairclip.U1P.RayFamily

/-!
# P2T 6: the ray chart (T6 of `P2NEW/PROOF_v2.md`) and the shells

One curve, one direction `β` with `e^{iβ} = S.rayDir`. If on `[X₀, X₁]` the arc makes an angle with positive cosine with the ray, and the ray
coordinate is `≤ 14` at `X₀`, `≥ 700` at `X₁`, then it is a graph over the ray on `[14, 700]` (`IsRayChart`, a conclusion), and the
`s = ln y` derivatives of `f − U` are explicit in the angle jets at the point with `y = e^s` (`rayZ`).
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Hairclip Step3

/-- `∂_s^j (f − U(α, ·))` at `y = e^s` from `h^{(i)}`, `1 ≤ i ≤ 4`. -/
def rayZ (α y : ℝ) (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => H 1 - cU * α * y ^ pExp
  | 1 => y * H 2 - pExp * (cU * α * y ^ pExp)
  | 2 => y * H 2 + y ^ 2 * H 3 - pExp ^ 2 * (cU * α * y ^ pExp)
  | _ => y * H 2 + 3 * y ^ 2 * H 3 + y ^ 3 * H 4 - pExp ^ 3 * (cU * α * y ^ pExp)

/-- `C¹` regularity along a reparametrisation. -/
theorem cd_along {a b : ℝ} (hab : a < b) {m m' G G1 G2 h : ℝ → ℝ}
    (hm : ∀ x ∈ Icc a b, HasDerivAt m (m' x) x) (hc : ContinuousOn m' (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < m' x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (G1 x * m' x) x) (hG1 : ∀ x ∈ Icc a b, HasDerivAt G1 (G2 x * m' x) x)
    (h0 : ∀ x ∈ Icc a b, h (m x) = G x) : ContDiffOn ℝ 1 h (Icc (m a) (m b)) := by
  have hlt : m a < m b := mono_of_pos hm hp (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hU := uniqueDiffOn_Icc hlt
  have h1 : ∀ x ∈ Icc a b, HasDerivWithinAt h (G1 x) (Icc (m a) (m b)) (m x) := fun x hx => derivWithin_along hm hc hp hG h0 hx
  have himg : ∀ y ∈ Icc (m a) (m b), ∃ x ∈ Icc a b, m x = y := fun y hy => image_of_pos hab.le hm hp hy
  have hmem : ∀ x ∈ Icc a b, m x ∈ Icc (m a) (m b) := fun x hx =>
    ⟨(mono_of_pos hm hp).monotoneOn (left_mem_Icc.2 hab.le) hx hx.1, (mono_of_pos hm hp).monotoneOn hx (right_mem_Icc.2 hab.le) hx.2⟩
  have h2 : ∀ x ∈ Icc a b, HasDerivWithinAt (derivWithin h (Icc (m a) (m b))) (G2 x) (Icc (m a) (m b)) (m x) := fun x hx =>
    derivWithin_along hm hc hp hG1 (fun x hx => (h1 x hx).derivWithin (hU _ (hmem x hx))) hx
  have h3 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) h (Icc (m a) (m b)) := by
    refine (contDiffOn_succ_iff_derivWithin hU).2 ⟨fun y hy => ?_, fun h => absurd h (by simp), contDiffOn_zero.2 fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := himg y hy; exact (h1 x hx).differentiableWithinAt
    · obtain ⟨x, hx, rfl⟩ := himg y hy; exact (h2 x hx).continuousWithinAt
  simpa using h3

/-- **T6.** -/
theorem rayArc {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) {β : ℝ}
    (hβ : S.rayDir = Complex.exp ((β : ℂ) * Complex.I)) {X0 X1 : ℝ} (hX : X0 ≤ X1) (hcos : ∀ x ∈ Icc X0 X1, 0 < cos (φ 0 x - β))
    (h0 : S.rayY (c (P X0)) ≤ 14) (h1 : 700 ≤ S.rayY (c (P X1))) :
    ∃ h Xf : ℝ → ℝ, IsRayChart S c yG0 700 h (fun y => P (Xf y)) ∧ StrictMonoOn Xf (Icc 14 700) ∧
      (∀ y ∈ Icc (14 : ℝ) 700, Xf y ∈ Icc X0 X1 ∧ S.rayY (c (P (Xf y))) = y) ∧
      (∀ y ∈ Icc (14 : ℝ) 700, HasDerivWithinAt Xf (v * cos (φ 0 (Xf y) - β))⁻¹ (Icc 14 700) y) ∧
      ∀ α : ℝ, ∀ s ∈ Ioo (Real.log 14) (Real.log 700), ∀ j ≤ 3, sDer j (fun y => slopeOf 700 h y - Uprof α y) s
        = rayZ α (Real.exp s) (fun i => Hj φ v β i (Xf (Real.exp s))) j := by
  have hv := A.v_pos
  have hYe : ∀ x, S.rayY (c (P x)) = Arc.xi c P β 0 x := fun x => by simp only [Shrinker.rayY, Arc.xi, sub_zero, hβ, mul_comm]
  have hHe : ∀ x, S.rayH (c (P x)) = Arc.eta c P β 0 x := fun x => by simp only [Shrinker.rayH, Arc.eta, sub_zero, hβ, mul_comm]
  set Y := Arc.xi c P β 0 with hY
  rw [hYe] at h0 h1
  have hYd := A.xi_deriv β 0
  have hYc : ContinuousOn Y (Icc X0 X1) := fun x _ => (hYd x).continuousAt.continuousWithinAt
  obtain ⟨xa, ha, ha'⟩ := intermediate_value_Icc hX hYc (show (14 : ℝ) ∈ Icc _ _ from ⟨h0, by linarith⟩)
  obtain ⟨xb, hb, hb'⟩ := intermediate_value_Icc hX hYc (show (700 : ℝ) ∈ Icc _ _ from ⟨by linarith, h1⟩)
  have hm0 : StrictMonoOn Y (Icc X0 X1) := mono_of_pos (fun x _ => hYd x) fun x hx => mul_pos hv (hcos x hx)
  have hab : xa < xb := (hm0.lt_iff_lt ha hb).1 (by rw [ha', hb']; norm_num)
  have hsub : ∀ x ∈ Icc xa xb, x ∈ Icc X0 X1 := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hp : ∀ x ∈ Icc xa xb, 0 < v * cos (φ 0 x - β) := fun x hx => mul_pos hv (hcos x (hsub x hx))
  have hcn : ∀ x ∈ Icc xa xb, cos (φ 0 x - β) ≠ 0 := fun x hx => (hcos x (hsub x hx)).ne'
  have hc : ContinuousOn (fun x => v * cos (φ 0 x - β)) (Icc xa xb) :=
    (continuous_const.mul (Real.continuous_cos.comp ((A.cont 0).sub continuous_const))).continuousOn
  have hm := mono_of_pos (fun x _ => hYd x) hp
  choose! Xf hXf hYX using fun y (hy : y ∈ Icc (Y xa) (Y xb)) => image_of_pos hab.le (fun x _ => hYd x) hp hy
  rw [ha', hb'] at hXf hYX
  have haX : Arc.xi c P β 0 xa = 14 := ha'
  have hbX : Arc.xi c P β 0 xb = 700 := hb'
  have hYX' : ∀ y ∈ Icc (14 : ℝ) 700, Arc.xi c P β 0 (Xf y) = y := hYX
  have hmem : ∀ x ∈ Icc xa xb, Y x ∈ Icc (14 : ℝ) 700 := fun x hx => by
    rw [← ha', ← hb']
    exact ⟨hm.monotoneOn (left_mem_Icc.2 hab.le) hx hx.1, hm.monotoneOn hx (right_mem_Icc.2 hab.le) hx.2⟩
  have hXY : ∀ x ∈ Icc xa xb, Xf (Y x) = x := fun x hx => hm.injOn (hXf _ (hmem x hx)) hx (hYX _ (hmem x hx))
  have hXm : StrictMonoOn Xf (Icc 14 700) := fun y hy z hz hyz => (hm.lt_iff_lt (hXf y hy) (hXf z hz)).1 (by rw [hYX y hy, hYX z hz]; exact hyz)
  -- the jets
  have hη : ∀ x ∈ Icc xa xb, HasDerivAt (Arc.eta c P β 0) (Hj φ v β 1 x * (v * cos (φ 0 x - β))) x := fun x hx =>
    (A.eta_deriv β 0 x).congr_deriv (by have := hcn x hx; simp only [Hj, Hpoly, Real.tan_eq_sin_div_cos]; field_simp)
  have hHd : ∀ j, 1 ≤ j → j < 5 → ∀ x ∈ Icc xa xb, HasDerivAt (Hj φ v β j) (Hj φ v β (j + 1) x * (v * cos (φ 0 x - β))) x :=
    fun j h1 h5 x hx => Hj_deriv A.jet hv.ne' (hcn x hx) h1 h5
  set h : ℝ → ℝ := fun y => Arc.eta c P β 0 (Xf y) with hh
  have hhY : ∀ x ∈ Icc xa xb, h (Y x) = Arc.eta c P β 0 x := fun x hx => by simp only [hh, hXY x hx]
  have hPd : ∀ x, HasDerivAt P (deriv P x) x := fun x => (A.Ps.differentiable (by simp) x).hasDerivAt
  have hP2 : ∀ x, HasDerivAt (deriv P) (deriv (deriv P) x) x := fun x =>
    (((contDiff_infty_iff_deriv.1 A.Ps).2).differentiable (by simp) x).hasDerivAt
  have hray : IsRayChart S c yG0 700 h (fun y => P (Xf y)) := by
    refine ⟨?_, ?_, fun y hy z hz hyz => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have := cd_along hab (fun x _ => hYd x) hc hp hη (hHd 1 le_rfl (by norm_num)) hhY
      rw [haX, hbX] at this; exact this
    · have := cd_along (G := P) (h := fun y => P (Xf y)) (G1 := fun x => deriv P x / (v * cos (φ 0 x - β)))
        (G2 := fun x => (deriv (deriv P) x * (v * cos (φ 0 x - β)) - deriv P x * (v * (-sin (φ 0 x - β) * φ 1 x))) / (v * cos (φ 0 x - β)) ^ 2
          / (v * cos (φ 0 x - β))) hab (fun x _ => hYd x) hc hp
        (fun x hx => (hPd x).congr_deriv (div_mul_cancel₀ _ (hp x hx).ne').symm)
        (fun x hx => by
          have hne := (hp x hx).ne'
          have hd : HasDerivAt (fun x => v * cos (φ 0 x - β)) (v * (-sin (φ 0 x - β) * φ 1 x)) x :=
            ((Real.hasDerivAt_cos _).comp x ((A.jet 0 x).sub_const β)).const_mul v
          refine ((hP2 x).div hd hne).congr_deriv ?_
          rw [div_mul_cancel₀ _ hne])
        (fun x hx => congrArg P (hXY x hx))
      rw [haX, hbX] at this; exact this
    · have e := A.P_inj hyz
      have := congrArg (Arc.xi c P β 0) e
      rwa [hYX' y hy, hYX' z hz] at this
    · have hx := hXf y hy
      have hd := derivWithin_along (G := P) (h := fun y => P (Xf y)) (G' := fun x => deriv P x / (v * cos (φ 0 x - β))) (fun x _ => hYd x) hc hp
        (fun x hx => (hPd x).congr_deriv (div_mul_cancel₀ _ (hp x hx).ne').symm) (fun x hx => congrArg P (hXY x hx)) hx
      rw [haX, hbX, hYX' y hy] at hd
      rw [show derivWithin (fun y => P (Xf y)) (Icc yG0 700) y = _ from hd.derivWithin (uniqueDiffOn_Icc (by norm_num) y hy)]
      exact div_ne_zero (A.Pne _) (hp _ hx).ne'
    · have h2 := U1P.rayPt_rayY_rayH S (c (P (Xf y)))
      rw [hYe, hHe, show Y (Xf y) = y from hYX y hy] at h2
      exact h2.symm
  refine ⟨h, Xf, hray, hXm, fun y hy => ⟨hsub _ (hXf y hy), by rw [hYe]; exact hYX y hy⟩, fun y hy => ?_, fun α s hs j hj => ?_⟩
  · have hx := hXf y hy
    have hd := derivWithin_along (G := fun x => x) (h := Xf) (G' := fun x => (v * cos (φ 0 x - β))⁻¹) (fun x _ => hYd x) hc hp
      (fun x hx => (hasDerivAt_id' x).congr_deriv (inv_mul_cancel₀ (hp x hx).ne').symm) hXY hx
    rwa [haX, hbX, hYX' y hy] at hd
  -- shells
  have hexp : ∀ s ∈ Ioo (Real.log 14) (Real.log 700), Real.exp s ∈ Ioo (14 : ℝ) 700 := fun s hs =>
    ⟨(Real.log_lt_iff_lt_exp (by norm_num)).1 hs.1, (Real.lt_log_iff_exp_lt (by norm_num)).1 hs.2⟩
  have hsl : ∀ y ∈ Icc (14 : ℝ) 700, slopeOf 700 h y = Hj φ v β 1 (Xf y) := fun y hy => by
    have hx := hXf y hy
    have hd := derivWithin_along (fun x _ => hYd x) hc hp hη hhY hx
    rw [haX, hbX, hYX' y hy] at hd
    exact hd.derivWithin (uniqueDiffOn_Icc (by norm_num) y hy)
  have hHy : ∀ j, 1 ≤ j → j < 5 → ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
      HasDerivAt (fun s => Hj φ v β j (Xf (Real.exp s))) (Real.exp s * Hj φ v β (j + 1) (Xf (Real.exp s))) s := fun j h1 h5 s hs => by
    have hy := hexp s hs
    have hx := hXf _ (Ioo_subset_Icc_self hy)
    have hd := derivWithin_along (h := fun y => Hj φ v β j (Xf y)) (fun x _ => hYd x) hc hp (hHd j h1 h5) (fun x hx => congrArg (Hj φ v β j) (hXY x hx)) hx
    rw [haX, hbX, hYX' _ (Ioo_subset_Icc_self hy)] at hd
    exact ((hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)).comp s (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hy1 : ∀ s, HasDerivAt (fun s => Real.exp s) (Real.exp s) s := Real.hasDerivAt_exp
  have hyp : ∀ s, HasDerivAt (fun s => Real.exp s ^ pExp) (pExp * Real.exp s ^ pExp) s := fun s => by
    have h1 := (Real.hasDerivAt_exp s).rpow_const (p := pExp) (Or.inl (Real.exp_pos s).ne')
    refine h1.congr_deriv ?_
    rw [Real.rpow_sub_one (Real.exp_pos s).ne']
    have := (Real.exp_pos s).ne'
    field_simp
  have key := iter_of_jets isOpen_Ioo (f := fun j s => rayZ α (Real.exp s) (fun i => Hj φ v β i (Xf (Real.exp s))) j) (n := 3)
    (O := Ioo (Real.log 14) (Real.log 700)) (fun j hj s hs => by
      have d1 := hHy 1 le_rfl (by norm_num) s hs
      have d2 := hHy 2 (by norm_num) (by norm_num) s hs
      have d3 := hHy 3 (by norm_num) (by norm_num) s hs
      have e1 := hy1 s
      have ep := (hyp s).const_mul (cU * α)
      interval_cases j
      · exact (d1.sub ep).congr_deriv (by simp only [rayZ]; ring)
      · exact ((e1.mul d2).sub (ep.const_mul pExp)).congr_deriv (by simp only [rayZ]; ring)
      · exact (((e1.mul d2).add ((e1.pow 2).mul d3)).sub (ep.const_mul (pExp ^ 2))).congr_deriv (by
          simp only [rayZ, Pi.pow_apply]; push_cast; ring)) j hj s hs
  rw [← key]
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with s hs
  simp only [rayZ, Uprof, hsl _ (Ioo_subset_Icc_self (hexp s hs))]

/-- A shell energy from a pointwise majorant in `s = ln y`. -/
theorem shell_le {f : ℝ → ℝ} {j : ℕ} {y0 y1 : ℝ} (h0 : 0 < y0) (h01 : y0 ≤ y1) {M : ℝ → ℝ}
    (hM : IntervalIntegrable M MeasureTheory.volume (Real.log y0) (Real.log y1))
    (h : ∀ s ∈ Ioo (Real.log y0) (Real.log y1), 28 / Real.exp s * sDer j f s ^ 2 ≤ M s) :
    shellE f j y0 y1 ≤ ∫ s in Real.log y0..Real.log y1, M s :=
  integral_le_of_bound (Real.log_le_log h0 h01) hM (fun s _ => by positivity) h

/-- Minkowski from the weighted squares. -/
theorem mink_eps {E A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ ε > 0, E ≤ (1 + ε) * A ^ 2 + (1 + 1 / ε) * B ^ 2) : E ≤ (A + B) ^ 2 := by
  have key : ∀ η ∈ Ioi (0 : ℝ), E ≤ (A + B + 2 * η) ^ 2 := fun η hη => by
    have hη' : 0 < η := hη
    have a : 0 < A + η := by linarith
    have b : 0 < B + η := by linarith
    have h1 := h ((B + η) / (A + η)) (div_pos b a)
    have e : (1 + (B + η) / (A + η)) * (A + η) ^ 2 + (1 + 1 / ((B + η) / (A + η))) * (B + η) ^ 2 = (A + B + 2 * η) ^ 2 := by
      field_simp; ring
    rw [← e]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (by linarith) 2) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (by linarith) 2) (by positivity)))
  have hc : Continuous fun η : ℝ => (A + B + 2 * η) ^ 2 := by fun_prop
  have h1 : Tendsto (fun η : ℝ => (A + B + 2 * η) ^ 2) (𝓝[>] 0) (𝓝 ((A + B + 2 * 0) ^ 2)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)
  simpa using h2

/-- **A shell energy with an `L²` remainder** along the change of variables `x = X(s)`. -/
theorem shell_mink {f : ℝ → ℝ} {j : ℕ} {y0 y1 XB C n : ℝ} (h0 : 0 < y0) (h01 : y0 ≤ y1) {M X X' g : ℝ → ℝ}
    (hM : IntervalIntegrable M MeasureTheory.volume (Real.log y0) (Real.log y1)) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (cX : ContinuousOn X (Icc (Real.log y0) (Real.log y1))) (dX : ∀ s ∈ Ioo (Real.log y0) (Real.log y1), HasDerivAt X (X' s) s)
    (cX' : ContinuousOn X' (Icc (Real.log y0) (Real.log y1))) (mX : MapsTo X (Icc (Real.log y0) (Real.log y1)) (Icc 0 XB))
    (hXm : X (Real.log y0) ≤ X (Real.log y1)) (cg : ContinuousOn g (Icc 0 XB)) (g0 : ∀ x ∈ Icc 0 XB, 0 ≤ g x) (hg : ∫ x in (0 : ℝ)..XB, g x ≤ n ^ 2)
    (h : ∀ s ∈ Ioo (Real.log y0) (Real.log y1), ∃ z e : ℝ, sDer j f s = z + e ∧ 28 / Real.exp s * z ^ 2 ≤ M s ∧
      28 / Real.exp s * e ^ 2 ≤ C ^ 2 * (g (X s) * X' s)) :
    shellE f j y0 y1 ≤ (√(∫ s in Real.log y0..Real.log y1, M s) + C * n) ^ 2 := by
  have hl : Real.log y0 ≤ Real.log y1 := Real.log_le_log h0 h01
  have hu : uIcc (Real.log y0) (Real.log y1) = Icc (Real.log y0) (Real.log y1) := uIcc_of_le hl
  have hM0 : 0 ≤ ∫ s in Real.log y0..Real.log y1, M s := by
    have h1 := integral_le_of_bound (f := fun _ => (0 : ℝ)) hl hM (fun _ _ => le_rfl) fun s hs => by
      obtain ⟨z, e, -, h1, -⟩ := h s hs
      exact le_trans (by positivity) h1
    simpa using h1
  have ml := mX (left_mem_Icc.2 hl)
  have mr := mX (right_mem_Icc.2 hl)
  have cc : ContinuousOn (fun s => g (X s) * X' s) (Icc (Real.log y0) (Real.log y1)) := (cg.comp cX mX).mul cX'
  have ic : IntervalIntegrable (fun s => g (X s) * X' s) MeasureTheory.volume (Real.log y0) (Real.log y1) :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact cc)
  have hsub : ∫ s in Real.log y0..Real.log y1, g (X s) * X' s = ∫ x in X (Real.log y0)..X (Real.log y1), g x := by
    refine intervalIntegral.integral_comp_mul_deriv'' (f := X) (f' := X') (g := g) (by rw [hu]; exact cX) (fun s hs => ?_) (by rw [hu]; exact cX')
      (cg.mono (by rw [hu]; exact mX.image_subset))
    rw [min_eq_left hl, max_eq_right hl] at hs
    exact (dX s hs).hasDerivWithinAt
  have hB : ∫ s in Real.log y0..Real.log y1, g (X s) * X' s ≤ n ^ 2 := by
    rw [hsub]
    refine le_trans (intervalIntegral.integral_mono_interval ml.1 hXm mr.2 ?_ ?_) hg
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => g0 x (Ioc_subset_Icc_self hx))
    · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (ml.1.trans ml.2)]; exact cg)
  refine mink_eps (Real.sqrt_nonneg _) (mul_nonneg hC hn) fun ε hε => ?_
  rw [Real.sq_sqrt hM0]
  have i1 := (hM.const_mul (1 + ε)).add (ic.const_mul ((1 + 1 / ε) * C ^ 2))
  have h1 : shellE f j y0 y1 ≤ ∫ s in Real.log y0..Real.log y1, ((1 + ε) * M s + (1 + 1 / ε) * C ^ 2 * (g (X s) * X' s)) := by
    refine integral_le_of_bound hl i1 (fun s _ => by positivity) fun s hs => ?_
    obtain ⟨z, e, h1, h2, h3⟩ := h s hs
    have h4 : (z + e) ^ 2 ≤ (1 + ε) * z ^ 2 + (1 + 1 / ε) * e ^ 2 := by
      have h5 : (1 + ε) * z ^ 2 + (1 + 1 / ε) * e ^ 2 - (z + e) ^ 2 = (ε * z - e) ^ 2 / ε := by field_simp; ring
      have h6 : 0 ≤ (ε * z - e) ^ 2 / ε := by positivity
      linarith
    have hy : 0 ≤ 28 / Real.exp s := by positivity
    show 28 / Real.exp s * sDer j f s ^ 2 ≤ _
    rw [h1]
    calc 28 / Real.exp s * (z + e) ^ 2 ≤ 28 / Real.exp s * ((1 + ε) * z ^ 2 + (1 + 1 / ε) * e ^ 2) := mul_le_mul_of_nonneg_left h4 hy
      _ = (1 + ε) * (28 / Real.exp s * z ^ 2) + (1 + 1 / ε) * (28 / Real.exp s * e ^ 2) := by ring
      _ ≤ (1 + ε) * M s + (1 + 1 / ε) * (C ^ 2 * (g (X s) * X' s)) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_add (hM.const_mul _) (ic.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_pow,
    mul_assoc (1 + 1 / ε)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg C)) (by positivity))

/-- info: 'CWFlow.Hairclip.P2T.rayArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayArc
/-- info: 'CWFlow.Hairclip.P2T.shell_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shell_le

end CWFlow.Hairclip.P2T
