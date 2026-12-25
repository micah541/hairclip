import CWFlow.Hairclip.P2T.UJets
import CWFlow.Hairclip.U1P.Misc

/-!
# P2T 7: the hand-off frame by contraction (T5 of `P2NEW/PROOF_v3.md`)

Fixed time. `q = (x_c, L, α)`. `frame_exists`: if `q ↦ u_q(σ)` is given by the tubes of Lemma T for all `q` in the box `|q − q₀| ≤ R`, if the
derivative of `u_q(σ)` in `q` lies pointwise within `e(σ)` of explicit functions `d_k(σ)` and `u_{q₀}(σ)` within `w_e(σ)` of an explicit function, and if
two inequalities between explicit integrals hold, there is `q` in the box with the three constraints. No frame of the base is assumed to exist and
no derivative under the integral sign is used (mean value theorem at fixed `σ`).
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Hairclip Step3 MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- `-∂u` for the frame velocity `(a, b)` of `(x_c, L)` at the point `z` over `σ`, with `t = tan d`. -/
def duF (S : Shrinker) (σ L t : ℝ) (z : ℂ) (a b : ℝ) : ℝ :=
  t * ⟪((a : ℂ) + z * (b : ℂ)) / (L : ℂ), S.T σ⟫ - ⟪((a : ℂ) + z * (b : ℂ)) / (L : ℂ), S.nu σ⟫

theorem duF_lin (S : Shrinker) (σ L t : ℝ) (z : ℂ) (a b : ℝ) : duF S σ L t z a b = a * duF S σ L t z 1 0 + b * duF S σ L t z 0 1 := by
  have h : ((a : ℂ) + z * (b : ℂ)) / (L : ℂ) = a • (((1 : ℝ) : ℂ) + z * ((0 : ℝ) : ℂ)) / (L : ℂ) + b • (((0 : ℝ) : ℂ) + z * ((1 : ℝ) : ℂ)) / (L : ℂ) := by
    simp only [Complex.real_smul]; push_cast; ring
  have h' : ((a : ℂ) + z * (b : ℂ)) / (L : ℂ) = a • ((((1 : ℝ) : ℂ) + z * ((0 : ℝ) : ℂ)) / (L : ℂ)) + b • ((((0 : ℝ) : ℂ) + z * ((1 : ℝ) : ℂ)) / (L : ℂ)) := by
    rw [h, smul_div_assoc, smul_div_assoc]
  unfold duF
  rw [h', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- **The derivative of `u_q(σ)` along a segment of frames, at fixed `σ`.** -/
theorem u_path {S : Shrinker} {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c v P φ) {σ X L a b r δ : ℝ} {y : ℝ → ℝ}
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, 0 < L + s * b)
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, |y s - r| < 2 * δ * (L + s * b))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ⟪(c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) - S.Γ σ, S.T σ⟫ = 0)
    (hun : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, |x - r| ≤ 2 * δ * (L + s * b) →
      ⟪(c (P x) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) - S.Γ σ, S.T σ⟫ = 0 → x = y s)
    (hcos : ∀ s ∈ Icc (0 : ℝ) 1, cos (φ 0 (y s) - thS S σ) ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => ⟪(c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) - S.Γ σ, S.nu σ⟫)
      (duF S σ (L + s * b) (Real.tan (φ 0 (y s) - thS S σ)) ((c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ)) a b) (Icc 0 1) s := by
  have hLs := hL s hs
  have hLc : ((L + s * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLs.ne'
  set F : ℝ × ℝ → ℝ := fun q => ⟪(c (P q.2) - ((X + q.1 * a : ℝ) : ℂ)) / ((L + q.1 * b : ℝ) : ℂ) - S.Γ σ, S.T σ⟫ with hF
  set O : Set (ℝ × ℝ) := {q | 0 < L + q.1 * b} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hre : ∀ (e f : ℝ), ContDiff ℝ ∞ fun q : ℝ × ℝ => ((e + q.1 * f : ℝ) : ℂ) := fun e f =>
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_fst.mul contDiff_const))
  have hFs : ContDiffOn ℝ ∞ F O := by
    have e : F = fun q => ⟪(L + q.1 * b)⁻¹ • (c (P q.2) - ((X + q.1 * a : ℝ) : ℂ)) - S.Γ σ, S.T σ⟫ := by
      funext q; simp only [hF, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (L + q.1 * b)⁻¹) O :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).contDiffOn.inv fun q hq => ne_of_gt hq
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => c (P q.2) - ((X + q.1 * a : ℝ) : ℂ)) O :=
      ((A.z_smooth.comp contDiff_snd).sub (hre X a)).contDiffOn
    rw [e]
    exact ContDiffOn.inner ℝ ((h1.smul h2).sub contDiffOn_const) contDiffOn_const
  have hmemO : (s, y s) ∈ O := hLs
  -- derivative in `x`
  have hz : ∀ x, HasDerivAt (fun x => (c (P x) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ))
      (((v / (L + s * b) : ℝ) : ℂ) * Complex.exp ((φ 0 x : ℂ) * Complex.I)) x := fun x =>
    (((A.tan x).sub_const _).div_const _).congr_deriv (by push_cast; ring)
  have hpz : Lift.pz F (s, y s) ≠ 0 := by
    have h1 := Lift.hasDerivAt_slice ((hFs.contDiffAt (hOo.mem_nhds hmemO)).differentiableAt (by simp))
    have h2 := ((hz (y s)).sub_const (S.Γ σ)).inner ℝ (hasDerivAt_const (y s) (S.T σ))
    rw [inner_zero_right, zero_add, inner_T] at h2
    rw [h1.unique h2]
    exact mul_ne_zero (div_pos A.v_pos hLs).ne' (hcos s hs)
  obtain ⟨ψ, hψs, hψ0, hψ⟩ := Lift.exists_implicit_E hOo hFs hmemO hpz
  rw [show F (s, y s) = 0 from h0 s hs] at hψ
  have hwin : ∀ᶠ p in 𝓝 s, |ψ p - r| < 2 * δ * (L + p * b) := by
    have h1 : ContinuousAt (fun p => |ψ p - r|) s := (hψs.continuousAt.sub continuousAt_const).abs
    refine h1.eventually_lt (by fun_prop) ?_
    rw [hψ0]; exact hy s hs
  have heq : y =ᶠ[𝓝[Icc 0 1] s] ψ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hψ, mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with p h1 h2 hp
    exact (hun p hp _ h2.le h1).symm
  have hψd : HasDerivAt ψ (deriv ψ s) s := (hψs.differentiableAt (by simp)).hasDerivAt
  have hyd : HasDerivWithinAt y (deriv ψ s) (Icc 0 1) s := hψd.hasDerivWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hs)
  set y' := deriv ψ s
  set z := (c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) with hzd
  have hc1 : HasDerivWithinAt (fun s => c (P (y s))) (y' • ((v : ℂ) * Complex.exp ((φ 0 (y s) : ℂ) * Complex.I))) (Icc 0 1) s :=
    (A.tan (y s)).scomp_hasDerivWithinAt s hyd
  have hlin : ∀ e f : ℝ, HasDerivWithinAt (fun s : ℝ => ((e + s * f : ℝ) : ℂ)) (f : ℂ) (Icc 0 1) s := fun e f => by
    have : HasDerivAt (fun s : ℝ => e + s * f) f s := by simpa using ((hasDerivAt_id s).mul_const f).const_add e
    exact this.ofReal_comp.hasDerivWithinAt
  have hzz : HasDerivWithinAt (fun s => (c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) - S.Γ σ)
      ((y' * (v / (L + s * b))) • Complex.exp ((φ 0 (y s) : ℂ) * Complex.I) - ((a : ℂ) + z * (b : ℂ)) / ((L + s * b : ℝ) : ℂ)) (Icc 0 1) s := by
    refine (((hc1.sub (hlin X a)).div (hlin L b) hLc).sub_const (S.Γ σ)).congr_deriv ?_
    simp only [Complex.real_smul, hzd, Pi.sub_apply]
    push_cast at hLc ⊢
    field_simp
    ring
  have hU : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc one_pos s hs
  have e1 := hzz.inner ℝ (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (S.T σ))
  have e2 := hzz.inner ℝ (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (S.nu σ))
  have e0 : HasDerivWithinAt (fun s => ⟪(c (P (y s)) - ((X + s * a : ℝ) : ℂ)) / ((L + s * b : ℝ) : ℂ) - S.Γ σ, S.T σ⟫) 0 (Icc 0 1) s :=
    (hasDerivWithinAt_const s _ (0 : ℝ)).congr_of_mem (fun p hp => h0 p hp) hs
  have h3 := hU.eq_deriv _ e1 e0
  have iT := inner_T S 1 (φ 0 (y s)) σ
  have iN := inner_nu S 1 (φ 0 (y s)) σ
  simp only [Complex.ofReal_one, one_mul] at iT iN
  rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, iT] at h3
  refine e2.congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, iN]
  unfold duF
  have hcs := hcos s hs
  rw [Real.tan_eq_sin_div_cos, ← sub_eq_zero.1 h3]
  field_simp

/-! ### The contraction -/

/-- `Σ_j A_ij χ f_j`: the weight of the `i`-th component of `A G`. -/
def FA (S : Shrinker) (D : SlowData) (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (σ : ℝ) : ℝ :=
  rho σ * S.chi σ * (A i 0 * f1 S σ + A i 1 * f2 S σ + A i 2 * D.f3 σ)

/-- **The explicit inequalities of the contraction.** `q₀` = centre, `R` = half width, `A` = approximate inverse of the Jacobian;
`d k`, `e` = value and error of `∂u/∂(x_c, L)`; `wc`, `we` = value and error of `w` in the frame `q₀`. -/
structure FrameNum (S : Shrinker) (D : SlowData) (A : Matrix (Fin 3) (Fin 3) ℝ) (α₀ R : ℝ) (d0 d1 e wc we : ℝ → ℝ) : Prop where
  R_pos : 0 < R
  det : A.det ≠ 0
  id0 : IntervalIntegrable d0 volume 0 S.xChi1
  id1 : IntervalIntegrable d1 volume 0 S.xChi1
  ie : IntervalIntegrable e volume 0 S.xChi1
  iwc : IntervalIntegrable wc volume 0 S.xChi1
  iwe : IntervalIntegrable we volume 0 S.xChi1
  contr : ∀ i, |(if i = 0 then 1 else 0) - ∫ σ in (0 : ℝ)..S.xChi1, FA S D A i σ * d0 σ|
      + |(if i = 1 then 1 else 0) - ∫ σ in (0 : ℝ)..S.xChi1, FA S D A i σ * d1 σ|
      + |(if i = 2 then 1 else 0) - ∫ σ in (0 : ℝ)..S.xChi1, FA S D A i σ * (-D.psi3 σ - 2 * α₀ * D.h2 σ)|
      + ∫ σ in (0 : ℝ)..S.xChi1, |FA S D A i σ| * (e σ + 2 * R * |D.h2 σ|) ≤ 1 / 2
  start : ∀ i, |∫ σ in (0 : ℝ)..S.xChi1, FA S D A i σ * wc σ| + ∫ σ in (0 : ℝ)..S.xChi1, |FA S D A i σ| * we σ ≤ R / 2

theorem frame_exists {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) (hx : 0 ≤ S.xChi1) {A : Matrix (Fin 3) (Fin 3) ℝ} {q₀ : Fin 3 → ℝ} {R : ℝ}
    {d0 d1 e wc we : ℝ → ℝ} (N : FrameNum S D A (q₀ 2) R d0 d1 e wc we) {u : (Fin 3 → ℝ) → ℝ → ℝ}
    (hcont : ∀ q ∈ Metric.closedBall q₀ R, ContinuousOn (u q) (Icc 0 S.xChi1))
    (hdiff : ∀ q ∈ Metric.closedBall q₀ R, ∀ q' ∈ Metric.closedBall q₀ R, ∀ σ ∈ Icc 0 S.xChi1,
      |u q' σ - u q σ - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ)| ≤ e σ * dist q' q)
    (hstart : ∀ σ ∈ Icc 0 S.xChi1, |u q₀ σ - q₀ 2 * D.psi3 σ - q₀ 2 ^ 2 * D.h2 σ - wc σ| ≤ we σ) :
    ∃ q ∈ Metric.closedBall q₀ R, Constraints S D (wOf D (q 2) (u q)) := by
  obtain ⟨hR, hdet, id0, id1, ie, iwc, iwe, hcontr, hst⟩ := N
  have cr : Continuous rho := EI.continuous_rho
  have cchi : Continuous S.chi := (EI.contDiff_chi S).continuous
  have cψ : Continuous D.psi3 := D.psi3_contDiff.continuous
  have ch : Continuous D.h2 := D.h2_contDiff.continuous
  have cp : Continuous S.p := continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_p S x).continuousAt
  have cν : Continuous S.nu := continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_nu S x).continuousAt
  have cψ2 : Continuous (psi2 S) := by unfold psi2; fun_prop
  have cf1 : Continuous (f1 S) := cchi.mul cp
  have cf2 : Continuous (f2 S) := cchi.mul cψ2
  have cF : ∀ i, Continuous (FA S D A i) := fun i => by unfold FA; fun_prop
  set b := S.xChi1
  have hu : uIcc 0 b = Icc 0 b := uIcc_of_le hx
  have mulI : ∀ {f g : ℝ → ℝ}, Continuous f → IntervalIntegrable g volume 0 b → IntervalIntegrable (fun σ => f σ * g σ) volume 0 b :=
    fun hf hg => hg.continuousOn_mul hf.continuousOn
  set w : (Fin 3 → ℝ) → ℝ → ℝ := fun q σ => u q σ - q 2 * D.psi3 σ - q 2 ^ 2 * D.h2 σ with hw
  have cw : ∀ q ∈ Metric.closedBall q₀ R, ContinuousOn (w q) (Icc 0 b) := fun q hq =>
    ((hcont q hq).sub (continuous_const.mul cψ).continuousOn).sub (continuous_const.mul ch).continuousOn
  have iw : ∀ q ∈ Metric.closedBall q₀ R, IntervalIntegrable (w q) volume 0 b := fun q hq =>
    ContinuousOn.intervalIntegrable (by rw [hu]; exact cw q hq)
  set Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun q i => q i - ∫ σ in (0 : ℝ)..b, FA S D A i σ * w q σ with hΦ
  have hdk : ∀ (q q' : Fin 3 → ℝ) (i : Fin 3), |q' i - q i| ≤ dist q' q := fun q q' i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist q' q i
  -- contraction estimate
  have hC : ∀ q ∈ Metric.closedBall q₀ R, ∀ q' ∈ Metric.closedBall q₀ R, dist (Φ q') (Φ q) ≤ 1 / 2 * dist q' q := by
    intro q hq q' hq'
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [Real.dist_eq]
    set dd := dist q' q with hdd
    have hdd0 : 0 ≤ dd := dist_nonneg
    set d2 : ℝ → ℝ := fun σ => -D.psi3 σ - 2 * q₀ 2 * D.h2 σ with hd2
    have cd2 : Continuous d2 := by fun_prop
    have id2 : IntervalIntegrable d2 volume 0 b := cd2.intervalIntegrable _ _
    have i0 := mulI (cF i) id0
    have i1 := mulI (cF i) id1
    have i2 := mulI (cF i) id2
    set E : ℝ → ℝ := fun σ => w q' σ - w q σ - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ + (q' 2 - q 2) * d2 σ) with hE
    have hEb : ∀ σ ∈ Icc 0 b, |E σ| ≤ (e σ + 2 * R * |D.h2 σ|) * dd := fun σ hσ => by
      have h1 := hdiff q hq q' hq' σ hσ
      have h2 : E σ = (u q' σ - u q σ - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ)) - (q' 2 - q 2) * ((q' 2 - q₀ 2) + (q 2 - q₀ 2)) * D.h2 σ := by
        simp only [hE, hw, hd2]; ring
      have h3 : |(q' 2 - q₀ 2) + (q 2 - q₀ 2)| ≤ 2 * R := by
        have a1 := (hdk q₀ q' 2).trans (Metric.mem_closedBall.1 hq')
        have a2 := (hdk q₀ q 2).trans (Metric.mem_closedBall.1 hq)
        linarith [abs_add_le (q' 2 - q₀ 2) (q 2 - q₀ 2)]
      have h4 : |(q' 2 - q 2) * ((q' 2 - q₀ 2) + (q 2 - q₀ 2)) * D.h2 σ| ≤ dd * (2 * R) * |D.h2 σ| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hdk q q' 2) h3 (abs_nonneg _) hdd0) (abs_nonneg _)
      rw [h2]
      refine (abs_sub _ _).trans ?_
      linarith
    have iE : IntervalIntegrable E volume 0 b :=
      ((iw q' hq').sub (iw q hq)).sub (((id0.const_mul _).add (id1.const_mul _)).add (id2.const_mul _))
    have iFE := mulI (cF i) iE
    have ib : IntervalIntegrable (fun σ => |FA S D A i σ| * (e σ + 2 * R * |D.h2 σ|)) volume 0 b :=
      mulI (cF i).abs (ie.add ((by fun_prop : Continuous fun σ => 2 * R * |D.h2 σ|).intervalIntegrable _ _))
    have hbE : |∫ σ in (0 : ℝ)..b, FA S D A i σ * E σ| ≤ (∫ σ in (0 : ℝ)..b, |FA S D A i σ| * (e σ + 2 * R * |D.h2 σ|)) * dd := by
      rw [← intervalIntegral.integral_mul_const]
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans (intervalIntegral.integral_mono_on hx iFE.abs (ib.mul_const dd) fun σ hσ => ?_)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hEb σ hσ) (abs_nonneg _)
    have hsplit : (∫ σ in (0 : ℝ)..b, FA S D A i σ * w q' σ) - ∫ σ in (0 : ℝ)..b, FA S D A i σ * w q σ
        = (q' 0 - q 0) * (∫ σ in (0 : ℝ)..b, FA S D A i σ * d0 σ) + (q' 1 - q 1) * (∫ σ in (0 : ℝ)..b, FA S D A i σ * d1 σ)
          + (q' 2 - q 2) * (∫ σ in (0 : ℝ)..b, FA S D A i σ * d2 σ) + ∫ σ in (0 : ℝ)..b, FA S D A i σ * E σ := by
      rw [← intervalIntegral.integral_sub (mulI (cF i) (iw q' hq')) (mulI (cF i) (iw q hq)), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
        ← intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _)) (i2.const_mul _),
        ← intervalIntegral.integral_add (((i0.const_mul _).add (i1.const_mul _)).add (i2.const_mul _)) iFE]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      simp only [hE]; ring
    set K0 := ∫ σ in (0 : ℝ)..b, FA S D A i σ * d0 σ
    set K1 := ∫ σ in (0 : ℝ)..b, FA S D A i σ * d1 σ
    set K2 := ∫ σ in (0 : ℝ)..b, FA S D A i σ * d2 σ
    set KE := ∫ σ in (0 : ℝ)..b, FA S D A i σ * E σ
    have hi := hcontr i
    have hid : q' i - q i = (if i = 0 then 1 else 0) * (q' 0 - q 0) + (if i = 1 then 1 else 0) * (q' 1 - q 1) + (if i = 2 then 1 else 0) * (q' 2 - q 2) := by
      fin_cases i <;> simp
    have h5 : Φ q' i - Φ q i = ((if i = 0 then 1 else 0) - K0) * (q' 0 - q 0) + ((if i = 1 then 1 else 0) - K1) * (q' 1 - q 1)
        + ((if i = 2 then 1 else 0) - K2) * (q' 2 - q 2) - KE := by
      simp only [hΦ]; linear_combination hid - hsplit
    rw [h5]
    have m : ∀ (x : ℝ) (k : Fin 3), |x * (q' k - q k)| ≤ |x| * dd := fun x k => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdk q q' k) (abs_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (m _ 0) (m _ 1))) (m _ 2))) hbE).trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hi hdd0
  have hq0 : q₀ ∈ Metric.closedBall q₀ R := Metric.mem_closedBall_self hR.le
  have hS : dist (Φ q₀) q₀ ≤ R / 2 := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [Real.dist_eq]
    simp only [hΦ]
    rw [sub_sub_cancel_left, abs_neg]
    have iE : IntervalIntegrable (fun σ => w q₀ σ - wc σ) volume 0 b := (iw q₀ hq0).sub iwc
    have h1 : ∫ σ in (0 : ℝ)..b, FA S D A i σ * w q₀ σ = (∫ σ in (0 : ℝ)..b, FA S D A i σ * wc σ) + ∫ σ in (0 : ℝ)..b, FA S D A i σ * (w q₀ σ - wc σ) := by
      rw [← intervalIntegral.integral_add (mulI (cF i) iwc) (mulI (cF i) iE)]
      exact intervalIntegral.integral_congr fun σ _ => by ring
    have h2 : |∫ σ in (0 : ℝ)..b, FA S D A i σ * (w q₀ σ - wc σ)| ≤ ∫ σ in (0 : ℝ)..b, |FA S D A i σ| * we σ := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
        (intervalIntegral.integral_mono_on hx (mulI (cF i) iE).abs (mulI (cF i).abs iwe) fun σ hσ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hstart σ hσ) (abs_nonneg _)
    rw [h1]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl h2).trans (hst i))
  have hmaps : MapsTo Φ (Metric.closedBall q₀ R) (Metric.closedBall q₀ R) := fun q hq => by
    have h1 := hC q₀ hq0 q hq
    have h2 := Metric.mem_closedBall.1 hq
    refine Metric.mem_closedBall.2 ((dist_triangle _ (Φ q₀) _).trans ?_)
    linarith
  have hctr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hC y.1 y.2 x.1 x.2
    have e : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [e]; exact this
  obtain ⟨q, hq, hfix, -⟩ := hctr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hq0 (edist_ne_top _ _)
  refine ⟨q, hq, ?_⟩
  -- the constraints
  have iwq := iw q hq
  set G : Fin 3 → ℝ := ![ipRho S (wTilde S (w q)) (f1 S), ipRho S (wTilde S (w q)) (f2 S), ipRho S (wTilde S (w q)) D.f3] with hG
  have hI : ∀ (f : ℝ → ℝ), Continuous f → IntervalIntegrable (fun σ => rho σ * wTilde S (w q) σ * f σ) volume 0 b := fun f hf => by
    have := mulI ((cr.mul cchi).mul hf) iwq
    refine this.congr (fun σ _ => ?_)
    simp only [wTilde, Pi.mul_apply]; ring
  have hAG : A.mulVec G = 0 := by
    funext i
    have h1 := congrFun hfix i
    simp only [hΦ] at h1
    have h2 : ∫ σ in (0 : ℝ)..b, FA S D A i σ * w q σ = 0 := by linarith
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [hG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, Matrix.cons_val]
    rw [← h2]
    unfold ipRho
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hI _ cf1).const_mul _) ((hI _ cf2).const_mul _),
      ← intervalIntegral.integral_add (((hI _ cf1).const_mul _).add ((hI _ cf2).const_mul _)) ((hI _ hf3).const_mul _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [FA, wTilde]; ring
  have hG0 : G = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hAG
  exact ⟨congrFun hG0 0, congrFun hG0 1, congrFun hG0 2⟩

/-- info: 'CWFlow.Hairclip.P2T.u_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u_path
/-- info: 'CWFlow.Hairclip.P2T.frame_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_exists

end CWFlow.Hairclip.P2T
