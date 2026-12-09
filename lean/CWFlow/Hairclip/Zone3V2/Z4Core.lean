import CWFlow.Hairclip.Zone3V2.Z4Jet
import CWFlow.Hairclip.Zone3V2.Z4L2
import CWFlow.Hairclip.Zone3V2.Strip
import CWFlow.Hairclip.LemmaU.WindowSob

/-!
# Z4 (v2c), step 6: the strip bounds for one cylinder slice (analytic core)

Unit Z4P. `strip_core`: a cylinder slice `G` on the base `[−X, X]` that is, through
`X(x) = A₀ + λ(c x − s G(x))`, `g(X(x)) = B₀ + λ(s x + c G(x))`, the graph of the ray graph `g`
(`c² + s² = 1`, `|s| ≤ AX_cone |c|`, `λ = 50κ`), with the window facts of `g` on `[145κ, 253κ]`
(split at `(253/1.5)κ`) and the `s`-energies, satisfies on the strip set `Str` (where `X ∈ [Y_a, Y_b] ⊂ (145κ, 253κ)`)
`|G′| ≤ s_S`, `|G″| ≤ k_S` and `∫ 1_Str G‴² ≤ n_S²`.
The `L²` step uses the one-dimensional change of variables on the measurable set
`P = {x ∈ [−X, X] : X(x) ∈ [Y_a, Y_b]}` (`integral_image_eq_integral_abs_deriv_smul`), so no interval structure of `P`
is needed.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z4

open CWFlow.Hairclip Step3 H6

/-- `nWin` scales like `κ^{−3/2}`. -/
theorem nWin_scale {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ) (U F0 D1 sS : ℝ) :
    nWin (a * κ) (b * κ) U F0 D1 sS = nWin a b U F0 D1 sS / (κ * √κ) := by
  unfold nWin
  have hk3 : √(κ ^ 3) = κ * √κ := by
    rw [show κ ^ 3 = κ ^ 2 * κ by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le]
  have e2 : (1 / (a * κ) ^ 3 - 1 / (b * κ) ^ 3) / 3 = (1 / a ^ 3 - 1 / b ^ 3) / 3 / κ ^ 3 := by
    field_simp
  have e3 : √((1 / a ^ 3 - 1 / b ^ 3) / 3 / κ ^ 3) = √((1 / a ^ 3 - 1 / b ^ 3) / 3) / (κ * √κ) := by
    rw [Real.sqrt_div' _ (pow_nonneg hκ.le 3), hk3]
  rw [e2, e3, Real.sqrt_mul ha.le]
  have hs : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  field_simp

/-- The pointwise bound of `ψ = |g‴| + 3(|g′| + s)g″²` by the window data. -/
theorem psi_pt {g z1 z2 : ℝ → ℝ} {q U F0 D1 sS y : ℝ} (hsS : 0 ≤ sS) (hy : 0 < y)
    (hF : |deriv g y| ≤ F0) (hD : |y * iteratedDeriv 2 g y| ≤ D1)
    (h3 : |y ^ 2 * iteratedDeriv 3 g y| ≤ |z2 (Real.log y)| + |z1 (Real.log y)| + q * U) :
    |iteratedDeriv 3 g y| + 3 * (|deriv g y| + sS) * iteratedDeriv 2 g y ^ 2 ≤
      |z2 (Real.log y)| / y ^ 2 + |z1 (Real.log y)| / y ^ 2 + (q * U + 3 * (F0 + sS) * D1 ^ 2) / y ^ 2 := by
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  set A := |z2 (Real.log y)|
  set B := |z1 (Real.log y)|
  set t2 := iteratedDeriv 2 g y
  set t3 := iteratedDeriv 3 g y
  have a1 : |t3| * y ^ 2 ≤ A + B + q * U := by
    rw [abs_mul, abs_of_pos hy2] at h3; linarith
  have a2 : t2 ^ 2 * y ^ 2 ≤ D1 ^ 2 := by
    have : (y * t2) ^ 2 ≤ D1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    nlinarith
  have hF0 : 0 ≤ F0 := (abs_nonneg _).trans hF
  have a3 : 3 * (|deriv g y| + sS) * t2 ^ 2 * y ^ 2 ≤ 3 * (F0 + sS) * D1 ^ 2 := by
    have h1 : 3 * (|deriv g y| + sS) ≤ 3 * (F0 + sS) := by linarith
    have h2 : 0 ≤ t2 ^ 2 * y ^ 2 := by positivity
    calc 3 * (|deriv g y| + sS) * t2 ^ 2 * y ^ 2 = 3 * (|deriv g y| + sS) * (t2 ^ 2 * y ^ 2) := by ring
      _ ≤ 3 * (F0 + sS) * (t2 ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 3 * (F0 + sS) * D1 ^ 2 := mul_le_mul_of_nonneg_left a2 (by positivity)
  have key : (|t3| + 3 * (|deriv g y| + sS) * t2 ^ 2) * y ^ 2 ≤ A + B + (q * U + 3 * (F0 + sS) * D1 ^ 2) := by
    nlinarith
  have e : A / y ^ 2 + B / y ^ 2 + (q * U + 3 * (F0 + sS) * D1 ^ 2) / y ^ 2 =
      (A + B + (q * U + 3 * (F0 + sS) * D1 ^ 2)) / y ^ 2 := by ring
  rw [e, le_div_iff₀ hy2]
  exact key

/-- **Pointwise jets at a point of the good region** (`X(x)` strictly inside `(lo, hi)`, on which `g` is `C³` with
`|g′| ≤ F₀`). -/
theorem pt_jets {G g : ℝ → ℝ} {Xc A0 B0 c s lamr lo hi x : ℝ}
    (hXc : 0 < Xc) (hlam : 0 < lamr)
    (hG : ContDiffOn ℝ 3 G (Icc (-Xc) Xc))
    (hgX : ∀ x ∈ Icc (-Xc) Xc, g (A0 + lamr * (c * x - s * G x)) = B0 + lamr * (s * x + c * G x))
    (hcs : c ^ 2 + s ^ 2 = 1) (hsA : |s| ≤ AXcone * |c|)
    (hgood : ∀ y ∈ Icc lo hi, ContDiffAt ℝ 3 g y ∧ |deriv g y| ≤ F0s)
    (hx : x ∈ Icc (-Xc) Xc) (hXx : A0 + lamr * (c * x - s * G x) ∈ Ioo lo hi) :
    |iteratedDerivWithin 1 G (Icc (-Xc) Xc) x| ≤ sSLit ∧
      |iteratedDerivWithin 2 G (Icc (-Xc) Xc) x| ≤
        (1 + sSLit ^ 2) * √(1 + sSLit ^ 2) * (lamr * |iteratedDeriv 2 g (A0 + lamr * (c * x - s * G x))|) ∧
      |iteratedDerivWithin 3 G (Icc (-Xc) Xc) x| ≤ (1 + sSLit ^ 2) ^ 2 * (lamr ^ 2 *
        (|iteratedDeriv 3 g (A0 + lamr * (c * x - s * G x))| +
          3 * (|deriv g (A0 + lamr * (c * x - s * G x))| + sSLit) *
            iteratedDeriv 2 g (A0 + lamr * (c * x - s * G x)) ^ 2)) ∧
      1 ≤ √(1 + F0s ^ 2) / lamr * |lamr * (c - s * derivWithin G (Icc (-Xc) Xc) x)| := by
  set T := Icc (-Xc) Xc
  set Xf : ℝ → ℝ := fun x => A0 + lamr * (c * x - s * G x) with hXf
  have hXcont : ContinuousOn Xf T := continuousOn_const.add (continuousOn_const.mul
    ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hG.continuousOn)))
  set m := min (Xf x - lo) (hi - Xf x) with hm
  have hm0 : 0 < m := lt_min (by linarith [hXx.1]) (by linarith [hXx.2])
  obtain ⟨δ, hδ, hδX⟩ := Metric.continuousWithinAt_iff.1 (hXcont x hx) m hm0
  have hg : ∀ y ∈ T, |y - x| ≤ δ / 2 → ContDiffAt ℝ 3 g (Xf y) := by
    intro y hy hyx
    have hd : dist (Xf y) (Xf x) < m := hδX hy (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at hd
    have h1 := min_le_left (Xf x - lo) (hi - Xf x)
    have h2 := min_le_right (Xf x - lo) (hi - Xf x)
    exact (hgood (Xf y) ⟨by linarith [(abs_lt.1 hd).1], by linarith [(abs_lt.1 hd).2]⟩).1
  have J := jets_base hXc hx (half_pos hδ) hG hg (fun y _ => rfl) hgX hcs hlam.ne'
  have hu := (hgood (Xf x) ⟨hXx.1.le, hXx.2.le⟩).2
  have hFA : F0s * AXcone < 1 := by norm_num [F0s, AXcone]
  have hsSeq : (F0s + AXcone) / (1 - F0s * AXcone) ≤ sSLit := by
    rw [← stripSS_eq (by norm_num [F0s, AXcone])]; exact stripSS_le
  have Bd := jets_bounds rfl hcs J.1 J.2.2.1 J.2.2.2 hlam (by norm_num [F0s]) (by norm_num [AXcone])
    hu hsA hFA hsSeq
  rw [iteratedDerivWithin_one]
  refine ⟨Bd.1, Bd.2.1, Bd.2.2.1, ?_⟩
  set D := c + s * deriv g (Xf x)
  have hD := Bd.2.2.2.2
  have hD2 : D ^ 2 ≤ 1 + F0s ^ 2 := by
    have : deriv g (Xf x) ^ 2 ≤ F0s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    linarith [Bd.2.2.2.1]
  have hDabs : |D| ≤ √(1 + F0s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hD2
  have hprod : |c - s * derivWithin G T x| * |D| = 1 := by rw [← abs_mul, J.2.1, abs_one]
  rw [abs_mul, abs_of_pos hlam]
  have : √(1 + F0s ^ 2) / lamr * (lamr * |c - s * derivWithin G T x|) =
      √(1 + F0s ^ 2) * |c - s * derivWithin G T x| := by field_simp
  rw [this]
  calc (1 : ℝ) = |c - s * derivWithin G T x| * |D| := hprod.symm
    _ ≤ |c - s * derivWithin G T x| * √(1 + F0s ^ 2) := mul_le_mul_of_nonneg_left hDabs (abs_nonneg _)
    _ = √(1 + F0s ^ 2) * |c - s * derivWithin G T x| := mul_comm _ _

/-- **The `L²` change of variables on the strip** (measure-theoretic, no interval structure needed). -/
theorem l2_change {F3 Xf Xd gK : ℝ → ℝ} {Xc Ya Yb M : ℝ} {Str : Set ℝ} (hXc : 0 < Xc) (hYab : Ya ≤ Yb)
    (hF3 : ContinuousOn F3 (Icc (-Xc) Xc)) (hXf : ContinuousOn Xf (Icc (-Xc) Xc))
    (hStr : ∀ x ∈ Str, x ∈ Icc (-Xc) Xc ∧ Xf x ∈ Icc Ya Yb)
    (hd : ∀ x ∈ Icc (-Xc) Xc, HasDerivWithinAt Xf (Xd x) (Icc (-Xc) Xc) x)
    (hinj : InjOn Xf (Icc (-Xc) Xc))
    (hgK : ContinuousOn gK (Icc Ya Yb)) (hgK0 : ∀ y ∈ Icc Ya Yb, 0 ≤ gK y) (hM0 : 0 ≤ M)
    (hpt : ∀ x ∈ Icc (-Xc) Xc, Xf x ∈ Icc Ya Yb → F3 x ^ 2 ≤ M * (|Xd x| * gK (Xf x))) :
    ∫ x in (-Xc)..Xc, Str.indicator (fun x => F3 x ^ 2) x ≤ M * ∫ y in Ya..Yb, gK y := by
  set T := Icc (-Xc) Xc
  set P : Set ℝ := T ∩ Xf ⁻¹' Icc Ya Yb with hP
  have hPm : MeasurableSet P := (hXf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).measurableSet
  have hPT : P ⊆ T := inter_subset_left
  have hStrP : Str ⊆ P := fun x hx => ⟨(hStr x hx).1, (hStr x hx).2⟩
  have hint : IntegrableOn (fun x => F3 x ^ 2) T := (hF3.pow 2).integrableOn_Icc
  have hgKi : IntegrableOn gK (Icc Ya Yb) := hgK.integrableOn_Icc
  have himgP : Xf '' P ⊆ Icc Ya Yb := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hderiv : ∀ x ∈ P, HasDerivWithinAt Xf (Xd x) P x := fun x hx => (hd x (hPT hx)).mono hPT
  have hinjP : InjOn Xf P := hinj.mono hPT
  have h1 : ∫ x in (-Xc)..Xc, Str.indicator (fun x => F3 x ^ 2) x ≤ ∫ x in P, F3 x ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hIoc : IntegrableOn (fun x => F3 x ^ 2) (Ioc (-Xc) Xc) := hint.mono_set Ioc_subset_Icc_self
    calc ∫ x in Ioc (-Xc) Xc, Str.indicator (fun x => F3 x ^ 2) x
        ≤ ∫ x in Ioc (-Xc) Xc, P.indicator (fun x => F3 x ^ 2) x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hIoc.indicator hPm)
            (ae_of_all _ fun x => ?_)
          · exact indicator_nonneg (fun _ _ => sq_nonneg _) x
          · exact indicator_le_indicator_of_subset hStrP (fun _ => sq_nonneg _) x
      _ = ∫ x in Ioc (-Xc) Xc ∩ P, F3 x ^ 2 := setIntegral_indicator hPm
      _ ≤ ∫ x in P, F3 x ^ 2 :=
          setIntegral_mono_set (hint.mono_set hPT) (ae_of_all _ fun _ => sq_nonneg _)
            (inter_subset_right.eventuallyLE)
  have hRint : IntegrableOn (fun x => |Xd x| • gK (Xf x)) P :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hPm hderiv hinjP gK).1 (hgKi.mono_set himgP)
  have h2 : ∫ x in P, F3 x ^ 2 ≤ M * ∫ x in Xf '' P, gK x := by
    rw [integral_image_eq_integral_abs_deriv_smul hPm hderiv hinjP gK, ← MeasureTheory.integral_const_mul]
    have hR2 : IntegrableOn (fun x => M * (|Xd x| • gK (Xf x))) P := hRint.const_mul M
    refine setIntegral_mono_on (hint.mono_set hPT) hR2 hPm fun x hx => ?_
    simpa [smul_eq_mul] using hpt x (hPT hx) hx.2
  have h3 : ∫ x in Xf '' P, gK x ≤ ∫ y in Ya..Yb, gK y := by
    rw [intervalIntegral.integral_of_le hYab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hgKi ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hgK0))
      himgP.eventuallyLE
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hM0))

/-- **The final algebra of the `L²` bound.** -/
theorem fin_alg {κ I1 I2 : ℝ} (hκ0 : 0 < κ)
    (hI1 : I1 ≤ (nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit / (κ * √κ)) ^ 2)
    (hI2 : I2 ≤ (nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit / (κ * √κ)) ^ 2) :
    √(1 + F0s ^ 2) / (50 * κ) * (((1 + sSLit ^ 2) ^ 2 * (50 * κ) ^ 2) ^ 2 * (I1 + I2)) ≤ nSLit ^ 2 := by
  set n1 := nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit
  set n2 := nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit
  have hnS := stripNS_le
  have hNS0 : 0 ≤ stripNS sSLit F0s n1 n2 := by
    unfold stripNS sq1 p32; positivity
  have hNS2 : stripNS sSLit F0s n1 n2 ^ 2 ≤ nSLit ^ 2 := pow_le_pow_left₀ hNS0 hnS 2
  have hsq4 : √(√(sq1 F0s)) ^ 2 = √(sq1 F0s) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hp50 : p32 50 ^ 2 = 50 ^ 3 := by unfold p32; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hn12 : √(n1 ^ 2 + n2 ^ 2) ^ 2 = n1 ^ 2 + n2 ^ 2 := Real.sq_sqrt (by positivity)
  have hNSeq : stripNS sSLit F0s n1 n2 ^ 2 = sq1 sSLit ^ 4 * √(sq1 F0s) * 50 ^ 3 * (n1 ^ 2 + n2 ^ 2) := by
    unfold stripNS
    rw [show (sq1 sSLit ^ 2 * √(√(sq1 F0s)) * p32 50 * √(n1 ^ 2 + n2 ^ 2)) ^ 2 =
      sq1 sSLit ^ 4 * √(√(sq1 F0s)) ^ 2 * p32 50 ^ 2 * √(n1 ^ 2 + n2 ^ 2) ^ 2 by ring, hsq4, hp50, hn12]
  have hk3sq : (κ * √κ) ^ 2 = κ ^ 3 := by rw [mul_pow, Real.sq_sqrt hκ0.le]; ring
  have hM0 : 0 ≤ √(1 + F0s ^ 2) / (50 * κ) * ((1 + sSLit ^ 2) ^ 2 * (50 * κ) ^ 2) ^ 2 := by positivity
  have hle : √(1 + F0s ^ 2) / (50 * κ) * (((1 + sSLit ^ 2) ^ 2 * (50 * κ) ^ 2) ^ 2 * (I1 + I2)) ≤
      √(1 + F0s ^ 2) / (50 * κ) * (((1 + sSLit ^ 2) ^ 2 * (50 * κ) ^ 2) ^ 2 *
        ((n1 / (κ * √κ)) ^ 2 + (n2 / (κ * √κ)) ^ 2)) := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) hM0
  have hfin : √(1 + F0s ^ 2) / (50 * κ) * (((1 + sSLit ^ 2) ^ 2 * (50 * κ) ^ 2) ^ 2 *
      ((n1 / (κ * √κ)) ^ 2 + (n2 / (κ * √κ)) ^ 2)) = sq1 sSLit ^ 4 * √(sq1 F0s) * 50 ^ 3 * (n1 ^ 2 + n2 ^ 2) := by
    rw [div_pow, div_pow, hk3sq]
    unfold sq1
    field_simp
  calc _ ≤ _ := hle
    _ = _ := hfin
    _ = stripNS sSLit F0s n1 n2 ^ 2 := hNSeq.symm
    _ ≤ nSLit ^ 2 := hNS2

/-- **The analytic core of Z4 on one slice.** -/
theorem strip_core {G g z1 z2 : ℝ → ℝ} {Xc A0 B0 c s lamr κ Ya Yb : ℝ} {Str : Set ℝ}
    (hXc : 0 < Xc) (hκ : 1 ≤ κ) (hlamr : lamr = 50 * κ)
    (hG : ContDiffOn ℝ 3 G (Icc (-Xc) Xc))
    (hgX : ∀ x ∈ Icc (-Xc) Xc, g (A0 + lamr * (c * x - s * G x)) = B0 + lamr * (s * x + c * G x))
    (hinj : InjOn (fun x => A0 + lamr * (c * x - s * G x)) (Icc (-Xc) Xc))
    (hcs : c ^ 2 + s ^ 2 = 1) (hsA : |s| ≤ AXcone * |c|)
    (hYa : 145 * κ < Ya) (hYam : Ya ≤ 253 / (3 / 2) * κ) (hYmb : 253 / (3 / 2) * κ ≤ Yb) (hYb : Yb < 253 * κ)
    (hStr : ∀ x ∈ Str, x ∈ Icc (-Xc) Xc ∧ A0 + lamr * (c * x - s * G x) ∈ Icc Ya Yb)
    (hW1 : ∀ y ∈ Icc (145 * κ) (253 / (3 / 2) * κ), ContDiffAt ℝ 3 g y ∧ |deriv g y| ≤ U225 + S0s ∧
      |y * iteratedDeriv 2 g y| ≤ D1w1 ∧
      |y ^ 2 * iteratedDeriv 3 g y| ≤ |z2 (Real.log y)| + |z1 (Real.log y)| + (pExp ^ 2 - pExp) * U225)
    (hW2 : ∀ y ∈ Icc (253 / (3 / 2) * κ) (253 * κ), ContDiffAt ℝ 3 g y ∧ |deriv g y| ≤ U253 + S0s ∧
      |y * iteratedDeriv 2 g y| ≤ D1w2 ∧
      |y ^ 2 * iteratedDeriv 3 g y| ≤ |z2 (Real.log y)| + |z1 (Real.log y)| + (pExp ^ 2 - pExp) * U253)
    (hz1 : ContinuousOn z1 (Icc (Real.log (145 * κ)) (Real.log (253 * κ))))
    (hz2 : ContinuousOn z2 (Icc (Real.log (145 * κ)) (Real.log (253 * κ))))
    (hE1 : ∫ s in Real.log Ya..Real.log (253 / (3 / 2) * κ), z1 s ^ 2 ≤ Bf 1 / wminExt)
    (hE1' : ∫ s in Real.log Ya..Real.log (253 / (3 / 2) * κ), z2 s ^ 2 ≤ Bf 2 / wminExt)
    (hE2 : ∫ s in Real.log (253 / (3 / 2) * κ)..Real.log Yb, z1 s ^ 2 ≤ Bf 1 / wminExt)
    (hE2' : ∫ s in Real.log (253 / (3 / 2) * κ)..Real.log Yb, z2 s ^ 2 ≤ Bf 2 / wminExt) :
    (∀ x ∈ Str, |iteratedDerivWithin 1 G (Icc (-Xc) Xc) x| ≤ sSLit ∧
      |iteratedDerivWithin 2 G (Icc (-Xc) Xc) x| ≤ kSLit) ∧
    ∫ x in (-Xc)..Xc, Str.indicator (fun x => iteratedDerivWithin 3 G (Icc (-Xc) Xc) x ^ 2) x ≤ nSLit ^ 2 := by
  set T := Icc (-Xc) Xc with hT
  set Xf : ℝ → ℝ := fun x => A0 + lamr * (c * x - s * G x) with hXf
  have hκ0 : 0 < κ := by linarith
  have hlam : 0 < lamr := by rw [hlamr]; positivity
  set Ym := 253 / (3 / 2) * κ with hYm
  have hgood : ∀ y ∈ Icc (145 * κ) (253 * κ), ContDiffAt ℝ 3 g y ∧ |deriv g y| ≤ F0s := by
    intro y hy
    rcases le_total y Ym with h | h
    · obtain ⟨a, b, -, -⟩ := hW1 y ⟨hy.1, h⟩; exact ⟨a, b.trans F0_le.1⟩
    · obtain ⟨a, b, -, -⟩ := hW2 y ⟨h, hy.2⟩; exact ⟨a, b.trans F0_le.2⟩
  have hin : ∀ x ∈ Str, Xf x ∈ Ioo (145 * κ) (253 * κ) := fun x hx =>
    ⟨by linarith [(hStr x hx).2.1], by linarith [(hStr x hx).2.2]⟩
  have hinP : ∀ x ∈ T, Xf x ∈ Icc Ya Yb → Xf x ∈ Ioo (145 * κ) (253 * κ) := fun x _ h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · -- sup bounds on the strip
    obtain ⟨hxT, hXx⟩ := hStr x hx
    obtain ⟨b1, b2, -, -⟩ := pt_jets hXc hlam hG hgX hcs hsA hgood hxT (hin x hx)
    refine ⟨b1, b2.trans ?_⟩
    have hy0 : 0 < Xf x := by linarith [hXx.1]
    have hk : lamr * |iteratedDeriv 2 g (Xf x)| ≤ max (50 * D1w1 / Rlo) (50 * D1w2 / (253 / (3 / 2))) := by
      have e : lamr * |iteratedDeriv 2 g (Xf x)| = 50 * κ * |Xf x * iteratedDeriv 2 g (Xf x)| / Xf x := by
        rw [hlamr, abs_mul, abs_of_pos hy0]; field_simp
      rw [e]
      rcases le_total (Xf x) Ym with h | h
      · have hd := (hW1 (Xf x) ⟨by linarith [hXx.1], h⟩).2.2.1
        refine le_max_of_le_left ?_
        rw [div_le_div_iff₀ hy0 (by norm_num [Rlo])]
        have : 145 * κ ≤ Xf x := by linarith [hXx.1]
        unfold Rlo
        nlinarith [abs_nonneg (Xf x * iteratedDeriv 2 g (Xf x))]
      · have hd := (hW2 (Xf x) ⟨h, by linarith [hXx.2]⟩).2.2.1
        refine le_max_of_le_right ?_
        rw [div_le_div_iff₀ hy0 (by norm_num)]
        nlinarith [abs_nonneg (Xf x * iteratedDeriv 2 g (Xf x))]
    calc (1 + sSLit ^ 2) * √(1 + sSLit ^ 2) * (lamr * |iteratedDeriv 2 g (Xf x)|)
        ≤ (1 + sSLit ^ 2) * √(1 + sSLit ^ 2) * max (50 * D1w1 / Rlo) (50 * D1w2 / (253 / (3 / 2))) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = stripKS sSLit D1w1 D1w2 := rfl
      _ ≤ kSLit := stripKS_le
  · -- the `L²` bound
    set ψ : ℝ → ℝ := fun y =>
      |iteratedDeriv 3 g y| + 3 * (|deriv g y| + sSLit) * iteratedDeriv 2 g y ^ 2 with hψ
    set Kc : ℝ := (1 + sSLit ^ 2) ^ 2 * lamr ^ 2 with hKc
    have hTu : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by linarith)
    have hcd : ∀ y ∈ Icc (145 * κ) (253 * κ), ∀ k ≤ 3, ContinuousAt (iteratedDeriv k g) y := by
      intro y hy k hk
      have h := LemmaU.contDiffAt_iteratedDeriv_aux k 0 g y
        (((hgood y hy).1).of_le (by exact_mod_cast (show 0 + k ≤ 3 by omega)))
      exact h.continuousAt
    have hψc : ContinuousOn ψ (Icc (145 * κ) (253 * κ)) := by
      intro y hy
      have h1 := hcd y hy 1 (by norm_num)
      rw [iteratedDeriv_one] at h1
      exact (((hcd y hy 3 le_rfl).abs.add ((continuousAt_const.mul
        (h1.abs.add continuousAt_const)).mul ((hcd y hy 2 (by norm_num)).pow 2)))).continuousWithinAt
    have hsubY : Icc Ya Yb ⊆ Icc (145 * κ) (253 * κ) := Icc_subset_Icc (by linarith) (by linarith)
    have hXcont : ContinuousOn Xf T := continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hG.continuousOn)))
    have hderiv : ∀ x ∈ T, HasDerivWithinAt Xf (lamr * (c - s * derivWithin G T x)) T x := by
      intro x hx
      have hGd : HasDerivWithinAt G (derivWithin G T x) T x :=
        ((hG.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      have h := ((((hasDerivWithinAt_id x T).const_mul c).sub (hGd.const_mul s)).const_mul lamr).const_add A0
      refine h.congr_deriv ?_
      simp
    have hL := l2_change (F3 := fun x => iteratedDerivWithin 3 G T x) (Xf := Xf)
      (Xd := fun x => lamr * (c - s * derivWithin G T x)) (gK := fun y => (Kc * ψ y) ^ 2)
      (M := √(1 + F0s ^ 2) / lamr) (Str := Str) hXc (by linarith)
      (hG.continuousOn_iteratedDerivWithin (by norm_num) hTu) hXcont hStr hderiv hinj
      ((continuousOn_const.mul (hψc.mono hsubY)).pow 2) (fun _ _ => sq_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) hlam.le) (fun x hx hXx => by
        obtain ⟨-, -, b3, b4⟩ := pt_jets hXc hlam hG hgX hcs hsA hgood hx (hinP x hx hXx)
        have hb : |iteratedDerivWithin 3 G T x| ≤ Kc * ψ (Xf x) := by
          refine b3.trans (le_of_eq ?_); simp only [hKc, hψ]; ring
        have hsq : iteratedDerivWithin 3 G T x ^ 2 ≤ (Kc * ψ (Xf x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        calc iteratedDerivWithin 3 G T x ^ 2 ≤ (Kc * ψ (Xf x)) ^ 2 := hsq
          _ ≤ (√(1 + F0s ^ 2) / lamr * |lamr * (c - s * derivWithin G T x)|) * (Kc * ψ (Xf x)) ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) b4
          _ = _ := by ring)
    -- the two ray windows
    have hψint : ∀ a b, Icc a b ⊆ Icc (145 * κ) (253 * κ) → a ≤ b →
        IntervalIntegrable (fun y => ψ y ^ 2) volume a b := fun a b hab hle =>
      ((hψc.mono hab).pow 2).intervalIntegrable_of_Icc hle
    have hsplit : ∫ y in Ya..Yb, (Kc * ψ y) ^ 2 =
        Kc ^ 2 * ((∫ y in Ya..Ym, ψ y ^ 2) + ∫ y in Ym..Yb, ψ y ^ 2) := by
      have e : (fun y => (Kc * ψ y) ^ 2) = fun y => Kc ^ 2 * ψ y ^ 2 := by funext y; ring
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add_adjacent_intervals
          (hψint Ya Ym (Icc_subset_Icc (by linarith) (by linarith)) hYam)
          (hψint Ym Yb (Icc_subset_Icc (by linarith) (by linarith)) hYmb)]
    have hlog : ∀ {a b : ℝ}, 145 * κ ≤ a → a ≤ b → b ≤ 253 * κ →
        Icc (Real.log a) (Real.log b) ⊆ Icc (Real.log (145 * κ)) (Real.log (253 * κ)) :=
      fun ha hab hb => Icc_subset_Icc (Real.log_le_log (by linarith) ha)
        (Real.log_le_log (by linarith [hab]) hb)
    have hs0' : (0 : ℝ) ≤ sSLit := by norm_num [sSLit]
    have hψpt : ∀ {U F0 D1 : ℝ}, ∀ y, 0 < y → |deriv g y| ≤ F0 → |y * iteratedDeriv 2 g y| ≤ D1 →
        |y ^ 2 * iteratedDeriv 3 g y| ≤ |z2 (Real.log y)| + |z1 (Real.log y)| + (pExp ^ 2 - pExp) * U →
        |ψ y| ≤ |z2 (Real.log y)| / y ^ 2 + |z1 (Real.log y)| / y ^ 2 +
          ((pExp ^ 2 - pExp) * U + 3 * (F0 + sSLit) * D1 ^ 2) / y ^ 2 := by
      intro U F0 D1 y hy hF hD h3
      have hψ0 : 0 ≤ ψ y := add_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) hs0')) (sq_nonneg _))
      rw [abs_of_nonneg hψ0]
      exact psi_pt hs0' hy hF hD h3
    have hw1 := ywin_bound (y0 := 145 * κ) (y1 := Ym) (c := Ya) (d := Ym) (ψ := ψ) (z1 := z1) (z2 := z2)
      (K := (pExp ^ 2 - pExp) * U225 + 3 * (U225 + S0s + sSLit) * D1w1 ^ 2)
      (E1 := Bf 1 / wminExt) (E2 := Bf 2 / wminExt) (by linarith) hYa.le hYam le_rfl
      (by norm_num [U225, S0s, sSLit, D1w1, pExp])
      (hψc.mono (Icc_subset_Icc hYa.le (by linarith)))
      (hz1.mono (hlog hYa.le hYam (by linarith))) (hz2.mono (hlog hYa.le hYam (by linarith)))
      (fun y hy => by
        obtain ⟨-, a, b, c'⟩ := hW1 y ⟨by linarith [hy.1], hy.2⟩
        exact hψpt y (by linarith [hy.1]) a b c') hE1 hE1'
    have hw2 := ywin_bound (y0 := Ym) (y1 := 253 * κ) (c := Ym) (d := Yb) (ψ := ψ) (z1 := z1) (z2 := z2)
      (K := (pExp ^ 2 - pExp) * U253 + 3 * (U253 + S0s + sSLit) * D1w2 ^ 2)
      (E1 := Bf 1 / wminExt) (E2 := Bf 2 / wminExt) (by rw [hYm]; linarith) le_rfl hYmb hYb.le
      (by norm_num [U253, S0s, sSLit, D1w2, pExp])
      (hψc.mono (Icc_subset_Icc (by linarith) hYb.le))
      (hz1.mono (hlog (by linarith) hYmb hYb.le)) (hz2.mono (hlog (by linarith) hYmb hYb.le))
      (fun y hy => by
        obtain ⟨-, a, b, c'⟩ := hW2 y ⟨hy.1, by linarith [hy.2]⟩
        exact hψpt y (by linarith [hy.1]) a b c') hE2 hE2'
    have hN1 : √(∫ y in Ya..Ym, ψ y ^ 2) ≤
        nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit / (κ * √κ) := by
      refine hw1.trans (le_of_eq ?_)
      rw [hYm, ← nWin_scale (by norm_num) (by norm_num) hκ0]; unfold nWin; ring
    have hN2 : √(∫ y in Ym..Yb, ψ y ^ 2) ≤
        nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit / (κ * √κ) := by
      refine hw2.trans (le_of_eq ?_)
      rw [hYm, ← nWin_scale (by norm_num) (by norm_num) hκ0]; unfold nWin; ring
    have hI : ∀ {I N : ℝ}, 0 ≤ I → √I ≤ N → I ≤ N ^ 2 := by
      intro I N hI0 h
      calc I = √I ^ 2 := (Real.sq_sqrt hI0).symm
        _ ≤ N ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg I) h 2
    have hI1 := hI (intervalIntegral.integral_nonneg hYam fun _ _ => sq_nonneg _) hN1
    have hI2 := hI (intervalIntegral.integral_nonneg hYmb fun _ _ => sq_nonneg _) hN2
    have hfa := fin_alg hκ0 hI1 hI2
    rw [hsplit] at hL
    rw [hlamr] at hL hKc
    refine hL.trans (le_of_eq_of_le ?_ hfa)
    rw [hKc]

/-- info: 'CWFlow.Hairclip.Zone3V2.Z4.strip_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strip_core

end CWFlow.Hairclip.Zone3V2.Z4
