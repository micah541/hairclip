import CWFlow.Hairclip.LemmaU.PUOuterTime
import CWFlow.Hairclip.LemmaU.WindowSob
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge
import CWFlow.Hairclip.Toolkit2.WindowSobolev

/-!
# Lemma U, unit M7 (3/3): Step 8 pointwise, `OuterPtSpec` at `puTerms`, `Sd.o = oPU`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M7/`. `LU:n` = `lemmaU_v44.tex` line `n`.

At each `t ∈ (τρ, σ)`: `qO j t + rOut j t + oT j t ≤ oPU j t`, from

* the premise `OuterCoefPt B ρ t j` (G-K content; `PUOuterDefs`);
* the kernel step: at the frame point `p = (s, ln(253λ₁/ρ), gU, ln(λ₁/λ)) ∈ OuterDom` (`outerDom_of_frame`),
  `ε = ε_e·decO`, `Θφ = ThPhiOut ≤ DP` (R_QHO F-2(a)), so `εΘφ(kS(cs) + Y|ρ̂|) = ε_eΘφ·kKO cs Y p ≤ ε_e·DP·T_KO cs Y`
  (`le_supOn_of_pwLe` with the `QLinkOuter` conjunct); the diagonal classes absorb the `Y_{j+1}|ρ̂|` term of `rOut`
  (same `Y = lit_Ynext_j` as `K^o_jj`), the `C_ξ` term uses `kCxi`, the foot uses `decO ≤ 1`;
* the fold `|z₀| ≤ b_z`, `|z₁| ≤ z₁` (premise `box`, from `zoneIIIBox_input` + `uBox_zone3_Z1R`), shares `1` or `½`
  exactly as `QOuterDelta.KfO*`;
* Lemma S with `Ξ = 1` on the ramp (length `ℓ₁`): `|z₂| ≤ sob(t)` (`Toolkit2.sq_le_of_energy`), and Cauchy–Schwarz
  `∫|z₂||z₃| ≤ √Z₂√Z₃`;
* the qO part over `[ln 28, outLo]` vanishes (`chiSqJ_of_le`); if the `qO` integrand is not integrable, `qO = 0` and the
  bound still holds (the class sum is `≥ 0`), so no integrability premise is needed for `qO`;
* Lemma T(iv): `e^{−s} ≤ λ/(253λ₁)` on the outer ramp, `|(χ²)′| ≤ 2 sup|χ′|` (R_QHO F-2(b), `abs_deriv_chiC_le`),
  `(χ²)′ = 0` for `s ≤ outLo`, `η² ≤ 1`, `Θφ ≤ DP`;
* `DP ≥ 1` (the double count of `DeltaOTrue`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

/-! ### Kernel regularity -/

theorem ThPhiOut_gU_eq (w v : ℝ) : ThPhiOut w gU v = ThPhi (Real.log 253 + v - w) := by
  funext s
  unfold ThPhiOut ThPhi
  rw [DUg_gU, show s - (Real.log 253 + v) + w = s - (Real.log 253 + v - w) by ring]

theorem contDiff_ThPhiOut (w v : ℝ) : ContDiff ℝ ∞ (ThPhiOut w gU v) := by
  rw [ThPhiOut_gU_eq]; exact contDiff_ThPhi _

theorem contDiff_XiOut (w v : ℝ) : ContDiff ℝ ∞ (XiOut w gU v) := by
  show ContDiff ℝ ∞ (fun s => Real.exp (-(4 * s)) * ThPhiOut w gU v s)
  exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-(4 * s))).mul (contDiff_ThPhiOut w v)

theorem XiOut_pos (w v s : ℝ) : 0 < XiOut w gU v s := mul_pos (Real.exp_pos _) (thPhiOut_pos w v s)

theorem continuous_LOut (w v : ℝ) : Continuous (LOut w gU v) := by
  have h := contDiff_XiOut w v
  show Continuous fun s => deriv (XiOut w gU v) s / XiOut w gU v s
  exact (h.continuous_deriv (by simp)).div h.continuous fun s => (XiOut_pos w v s).ne'

theorem contDiff_chiO (v : ℝ) : ContDiff ℝ ∞ (chiO v) := by
  show ContDiff ℝ ∞ (fun s => 1 - uS ((s - Real.log 253 - v) / ell1))
  unfold uS; fun_prop

theorem contDiff_chiSqO (v : ℝ) : ContDiff ℝ ∞ (chiSqO v) := by
  show ContDiff ℝ ∞ (fun s => chiO v s ^ 2)
  exact (contDiff_chiO v).pow 2

theorem continuous_rhoOut (w v : ℝ) : Continuous (rhoOut w gU v) := by
  have h := contDiff_chiSqO v
  show Continuous fun s => (iteratedDeriv 2 (chiSqO v) s + 2 * LOut w gU v s * deriv (chiSqO v) s) / 2
  exact ((h.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.2 le_top)).add
    ((continuous_const.mul (continuous_LOut w v)).mul (h.continuous_deriv (by simp)))).div_const 2

theorem continuous_cxiOut (w v : ℝ) : Continuous (cxiOut w gU v) := by
  have h := contDiff_chiO v
  show Continuous fun s => LOut w gU v s * chiO v s * deriv (chiO v) s + deriv (chiO v) s ^ 2
    + chiO v s * iteratedDeriv 2 (chiO v) s
  have d := h.continuous_deriv (by simp)
  exact (((continuous_LOut w v).mul h.continuous).mul d).add (d.pow 2) |>.add
    (h.continuous.mul (h.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.2 le_top)))

theorem continuous_thPhi (B : BSData) (ρ t : ℝ) : Continuous (thPhi B ρ t) :=
  (contDiff_ThPhi (Real.log (ρ / B.lam t))).continuous

theorem DPO_ge_one : 1 ≤ DPO := by
  unfold DPO DU phiU
  have h1 : 1 ≤ 1 + gU * Real.exp (-(4 * Real.log 253)) := by
    have : 0 ≤ gU * Real.exp (-(4 * Real.log 253)) := by unfold gU; positivity
    linarith
  have h2 : 1 ≤ Real.exp (Kb * Real.exp (-Real.log 253)) :=
    Real.one_le_exp (by unfold Kb; positivity)
  nlinarith

/-! ### The frame point -/

/-- The trajectory facts at one time `t` used by the pointwise step. -/
structure OuterPtHyp (B : BSData) (ρ t : ℝ) : Prop where
  h1 : 0 < B.lam1
  hl : 0 < B.lam t
  hle : B.lam t ≤ B.lam1
  hρ : 0 < ρ
  hρ253 : ρ ≤ 253 * B.lam1
  /-- smoothness of the slice on the support (from `smooth_input`). -/
  hv : ∀ s ∈ Icc (Real.log 28) (supTop B t), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s
  /-- the zone-III box on the outer ramp (`zoneIIIBox_input`, `uBox_zone3_Z1R`). -/
  box : ∀ s ∈ Icc (outLo B t) (supTop B t), |zU B 0 t s| ≤ bzP ∧ |zU B 1 t s| ≤ z1P

section pt

variable {B : BSData} {ρ t : ℝ}

theorem OuterPtHyp.frame (H : OuterPtHyp B ρ t) : OuterFrame B.lam1 (B.lam t) ρ gU :=
  ⟨H.hl, H.hle, H.hρ, H.hρ253, by norm_num [gU]⟩

theorem OuterPtHyp.outLo_eq (H : OuterPtHyp B ρ t) : outLo B t = Real.log 253 + vSh B t :=
  log_253_eq H.h1 H.hl

theorem OuterPtHyp.supTop_eq (H : OuterPtHyp B ρ t) : supTop B t = Real.log 253 + vSh B t + ell1 :=
  log_3795_eq H.h1 H.hl

theorem OuterPtHyp.log28_le (H : OuterPtHyp B ρ t) : Real.log 28 ≤ outLo B t :=
  (log56_lt_253 H.h1 H.hl H.hle).le.trans' (Real.log_le_log (by norm_num) (by norm_num))

theorem OuterPtHyp.lo_lt (H : OuterPtHyp B ρ t) : outLo B t < supTop B t := by
  rw [H.outLo_eq, H.supTop_eq]; linarith [ell1_pos]

theorem OuterPtHyp.vSh_nonneg (H : OuterPtHyp B ρ t) : 0 ≤ vSh B t :=
  Real.log_nonneg ((one_le_div H.hl).2 H.hle)

theorem OuterPtHyp.thPhi_eq (H : OuterPtHyp B ρ t) (s : ℝ) :
    thPhi B ρ t s = ThPhiOut (wO B ρ) gU (vSh B t) s :=
  congrFun (ThPhi_eq_ThPhiOut H.h1 H.hl H.hρ) s

theorem OuterPtHyp.eps_split (H : OuterPtHyp B ρ t) (s : ℝ) :
    epsU s = epsE B t * decO (vSh B t) s := by
  have hx : 0 < B.lam t / (253 * B.lam1) := by have := H.h1; have := H.hl; positivity
  have hlog : Real.log (B.lam t / (253 * B.lam1)) = -(Real.log 253 + vSh B t) := by
    unfold vSh
    rw [Real.log_div H.hl.ne' (by have := H.h1; positivity), Real.log_mul (by norm_num) H.h1.ne',
      Real.log_div H.h1.ne' H.hl.ne']
    ring
  have hE : epsE B t = Real.exp (-(4 * (Real.log 253 + vSh B t))) := by
    unfold epsE
    rw [← Real.exp_log hx, ← Real.exp_nat_mul, hlog]
    push_cast; ring_nf
  unfold epsU decO
  rw [hE, ← Real.exp_add]; ring_nf

theorem OuterPtHyp.decO_le_one (H : OuterPtHyp B ρ t) {s : ℝ} (hs : outLo B t ≤ s) : decO (vSh B t) s ≤ 1 := by
  rw [H.outLo_eq] at hs
  unfold decO; exact Real.exp_le_one_iff.2 (by linarith)

theorem OuterPtHyp.log253_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : outLo B t ≤ s) : Real.log 253 ≤ s := by
  rw [H.outLo_eq] at hs; linarith [H.vSh_nonneg]

/-- **Kernel step**: `εΘφ(kS cs + Y|ρ̂|) ≤ ε_e·DP·T_KO cs Y` at the frame point. -/
theorem kterm_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : s ∈ Icc (outLo B t) (supTop B t)) {cs : UComps} {Y Q : ℝ}
    (hpw : PwLe (kKO cs Y) OuterDom Q) (hT : 0 ≤ T_KO cs Y) :
    epsU s * thPhi B ρ t s * (kS cs (wO B ρ) gU (vSh B t) s + Y * |rhoOut (wO B ρ) gU (vSh B t) s|)
      ≤ epsE B t * DPO * T_KO cs Y := by
  have hp : (s, wO B ρ, gU, vSh B t) ∈ OuterDom := outerDom_of_frame H.frame hs.1 hs.2
  have hk : kKO cs Y (s, wO B ρ, gU, vSh B t) ≤ T_KO cs Y := le_supOn_of_pwLe hpw hp
  have hΘ0 := thPhiOut_pos (wO B ρ) (vSh B t) s
  have hΘle := thPhiOut_le_DPO (wO B ρ) (vSh B t) (H.log253_le hs.1)
  have hE := epsE_nonneg (B := B) t
  have e : epsU s * thPhi B ρ t s * (kS cs (wO B ρ) gU (vSh B t) s + Y * |rhoOut (wO B ρ) gU (vSh B t) s|)
      = epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * kKO cs Y (s, wO B ρ, gU, vSh B t) := by
    simp only [kKO, kerKO, kS]
    rw [H.eps_split, H.thPhi_eq]; ring
  rw [e]
  calc epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * kKO cs Y (s, wO B ρ, gU, vSh B t)
      ≤ epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * T_KO cs Y :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg hE hΘ0.le)
    _ ≤ epsE B t * DPO * T_KO cs Y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘle hE) hT

theorem kterm0_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : s ∈ Icc (outLo B t) (supTop B t)) {cs : UComps} {Q : ℝ}
    (hpw : PwLe (kKO cs 0) OuterDom Q) (hT : 0 ≤ T_KO cs 0) :
    epsU s * thPhi B ρ t s * kS cs (wO B ρ) gU (vSh B t) s ≤ epsE B t * DPO * T_KO cs 0 := by
  have := kterm_le H hs hpw hT
  simpa using this

theorem cxi_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : s ∈ Icc (outLo B t) (supTop B t)) (hO : QLinkOuter QoHair) :
    epsU s * thPhi B ρ t s * |cxiOut (wO B ρ) gU (vSh B t) s| ≤ epsE B t * DPO * QoTrue.CXI := by
  have hp : (s, wO B ρ, gU, vSh B t) ∈ OuterDom := outerDom_of_frame H.frame hs.1 hs.2
  have hk : kCxi (s, wO B ρ, gU, vSh B t) ≤ T_CXI := le_supOn_of_pwLe hO.CXI hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hT, -⟩⟩ := qoTrue_bounds hO
  have hΘ0 := thPhiOut_pos (wO B ρ) (vSh B t) s
  have hΘle := thPhiOut_le_DPO (wO B ρ) (vSh B t) (H.log253_le hs.1)
  have hE := epsE_nonneg (B := B) t
  have e : epsU s * thPhi B ρ t s * |cxiOut (wO B ρ) gU (vSh B t) s|
      = epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * kCxi (s, wO B ρ, gU, vSh B t) := by
    simp only [kCxi]; rw [H.eps_split, H.thPhi_eq]; ring
  rw [e]
  calc epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * kCxi (s, wO B ρ, gU, vSh B t)
      ≤ epsE B t * ThPhiOut (wO B ρ) gU (vSh B t) s * QoTrue.CXI :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg hE hΘ0.le)
    _ ≤ epsE B t * DPO * QoTrue.CXI := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘle hE) hT

theorem foot_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : s ∈ Icc (outLo B t) (supTop B t)) :
    epsU s * thPhi B ρ t s ≤ epsE B t * DPO := by
  have hΘ0 := thPhiOut_pos (wO B ρ) (vSh B t) s
  have hΘle := thPhiOut_le_DPO (wO B ρ) (vSh B t) (H.log253_le hs.1)
  have hE := epsE_nonneg (B := B) t
  have hd := H.decO_le_one hs.1
  have hd0 : 0 ≤ decO (vSh B t) s := (Real.exp_pos _).le
  rw [H.eps_split, H.thPhi_eq]
  calc epsE B t * decO (vSh B t) s * ThPhiOut (wO B ρ) gU (vSh B t) s
      ≤ epsE B t * 1 * DPO := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hd hE) hΘle hΘ0.le (by linarith)
    _ = epsE B t * DPO := by ring

/-! ### Folding -/

theorem fold3 {x y w c : ℝ} (hx : |x| ≤ c) : |x| * |y| * |w| ≤ c * (y ^ 2 + w ^ 2) / 2 := by
  have h1 : |y| * |w| ≤ (y ^ 2 + w ^ 2) / 2 := by
    nlinarith [sq_nonneg (|y| - |w|), sq_abs y, sq_abs w]
  have h0 : 0 ≤ |y| * |w| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc : 0 ≤ c := (abs_nonneg x).trans hx
  calc |x| * |y| * |w| = |x| * (|y| * |w|) := by ring
    _ ≤ c * ((y ^ 2 + w ^ 2) / 2) := mul_le_mul hx h1 h0 hc
    _ = c * (y ^ 2 + w ^ 2) / 2 := by ring

theorem fold2 {x y c : ℝ} (hx : |x| ≤ c) : |x| * y ^ 2 ≤ c * y ^ 2 :=
  mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- `X ≤ Y` times `Q ≥ 0` times `M ≥ 0`, in the product shape used below. -/
theorem qm_le {A Q M M' : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q) (h : M ≤ M') : A * Q * M ≤ A * Q * M' :=
  mul_le_mul_of_nonneg_left h (mul_nonneg hA hQ)

/-! ### Abstract per-level algebra -/

theorem alg0 {eθ ED Y r z0 z1 k00 k01 Q00 Q01 : ℝ}
    (h00 : eθ * (k00 + Y * r) ≤ ED * Q00) (h01 : eθ * (k01 + 0 * r) ≤ ED * Q01) :
    eθ * (k00 * z0 ^ 2 + k01 * z1 ^ 2) + Y * (eθ * r * z0 ^ 2) ≤ ED * (Q00 * z0 ^ 2 + Q01 * z1 ^ 2) := by
  have a := mul_le_mul_of_nonneg_right h00 (sq_nonneg z0)
  have b := mul_le_mul_of_nonneg_right h01 (sq_nonneg z1)
  nlinarith [a, b]

theorem alg1 {eθ ED Y r F z0 z1 z2 z3 k10 k11 k12 k012 k112 k113 k122 Q10 Q11 Q12 Q012 Q112 Q113 Q122 bz zz : ℝ}
    (hED : 0 ≤ ED) (hF : 0 ≤ F) (p012 : 0 ≤ Q012) (p112 : 0 ≤ Q112) (p113 : 0 ≤ Q113) (p122 : 0 ≤ Q122)
    (h10 : eθ * (k10 + 0 * r) ≤ ED * Q10) (h11 : eθ * (k11 + Y * r) ≤ ED * Q11) (h12 : eθ * (k12 + 0 * r) ≤ ED * Q12)
    (h012 : eθ * (k012 + 0 * r) ≤ ED * Q012) (h112 : eθ * (k112 + 0 * r) ≤ ED * Q112)
    (h113 : eθ * (k113 + 0 * r) ≤ ED * Q113) (h122 : eθ * (k122 + 0 * r) ≤ ED * Q122)
    (hf : eθ ≤ ED) (hb : |z0| ≤ bz) (hz : |z1| ≤ zz) :
    eθ * (k10 * z0 ^ 2 + k11 * z1 ^ 2 + k12 * z2 ^ 2 + k012 * (|z0| * |z1| * |z2|) + k112 * (|z1| * |z1| * |z2|)
        + k113 * (|z1| * |z1| * |z3|) + k122 * (|z1| * z2 ^ 2)) + Y * (eθ * r * z1 ^ 2) + F * (eθ * z2 ^ 2)
      ≤ ED * (Q10 * z0 ^ 2 + (Q11 + bz * Q012 / 2 + zz * Q112 / 2 + zz * Q113 / 2) * z1 ^ 2
        + (Q12 + bz * Q012 / 2 + zz * Q112 / 2 + zz * Q122 + F) * z2 ^ 2 + zz * Q113 / 2 * z3 ^ 2) := by
  have m012 : 0 ≤ |z0| * |z1| * |z2| := by positivity
  have m112 : 0 ≤ |z1| * |z1| * |z2| := by positivity
  have m113 : 0 ≤ |z1| * |z1| * |z3| := by positivity
  have m122 : 0 ≤ |z1| * z2 ^ 2 := by positivity
  have a10 := mul_le_mul_of_nonneg_right h10 (sq_nonneg z0)
  have a11 := mul_le_mul_of_nonneg_right h11 (sq_nonneg z1)
  have a12 := mul_le_mul_of_nonneg_right h12 (sq_nonneg z2)
  have a012 := mul_le_mul_of_nonneg_right h012 m012
  have a112 := mul_le_mul_of_nonneg_right h112 m112
  have a113 := mul_le_mul_of_nonneg_right h113 m113
  have a122 := mul_le_mul_of_nonneg_right h122 m122
  have f012 := qm_le hED p012 (fold3 (y := z1) (w := z2) hb)
  have f112 := qm_le hED p112 (fold3 (y := z1) (w := z2) hz)
  have f113 := qm_le hED p113 (fold3 (y := z1) (w := z3) hz)
  have f122 := qm_le hED p122 (fold2 (y := z2) hz)
  have ff := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (sq_nonneg z2)) hF
  nlinarith [a10, a11, a12, a012, a112, a113, a122, f012, f112, f113, f122, ff]

theorem alg2 {eθ ED Y r F W c z0 z1 z2 z3 k20 k21 k22 k23 k022 k023 k122 k123 k133 k222 k223
    Q20 Q21 Q22 Q23 Q022 Q023 Q122 Q123 Q133 Q222 Q223 C bz zz : ℝ}
    (hED : 0 ≤ ED) (hF : 0 ≤ F) (hW : 0 ≤ W) (p022 : 0 ≤ Q022) (p023 : 0 ≤ Q023) (p122 : 0 ≤ Q122)
    (p123 : 0 ≤ Q123) (p133 : 0 ≤ Q133)
    (h20 : eθ * (k20 + 0 * r) ≤ ED * Q20) (h21 : eθ * (k21 + 0 * r) ≤ ED * Q21) (h22 : eθ * (k22 + Y * r) ≤ ED * Q22)
    (h23 : eθ * (k23 + 0 * r) ≤ ED * Q23) (h022 : eθ * (k022 + 0 * r) ≤ ED * Q022)
    (h023 : eθ * (k023 + 0 * r) ≤ ED * Q023) (h122 : eθ * (k122 + 0 * r) ≤ ED * Q122)
    (h123 : eθ * (k123 + 0 * r) ≤ ED * Q123) (h133 : eθ * (k133 + 0 * r) ≤ ED * Q133)
    (h222 : eθ * (k222 + 0 * r) ≤ ED * Q222) (h223 : eθ * (k223 + 0 * r) ≤ ED * Q223)
    (hc : eθ * c ≤ ED * C) (hf : eθ ≤ ED) (hb : |z0| ≤ bz) (hz : |z1| ≤ zz) :
    eθ * (k20 * z0 ^ 2 + k21 * z1 ^ 2 + k22 * z2 ^ 2 + k23 * z3 ^ 2 + k022 * (|z0| * z2 ^ 2)
        + k023 * (|z0| * |z2| * |z3|) + k122 * (|z1| * z2 ^ 2) + k123 * (|z1| * |z2| * |z3|)
        + k133 * (|z1| * z3 ^ 2) + k222 * (|z2| * z2 ^ 2) + k223 * (|z2| * |z2| * |z3|))
      + Y * (eθ * r * z2 ^ 2) + F * (eθ * z2 ^ 2) + W * (eθ * c * (|z2| * z2 ^ 2))
      ≤ ED * (Q20 * z0 ^ 2 + Q21 * z1 ^ 2
        + (Q22 + bz * Q022 + bz * Q023 / 2 + zz * Q122 + zz * Q123 / 2 + F) * z2 ^ 2
        + (Q23 + bz * Q023 / 2 + zz * Q123 / 2 + zz * Q133) * z3 ^ 2
        + (Q222 + W * C) * (|z2| * z2 ^ 2) + Q223 * (|z2| * |z2| * |z3|)) := by
  have m022 : 0 ≤ |z0| * z2 ^ 2 := by positivity
  have m023 : 0 ≤ |z0| * |z2| * |z3| := by positivity
  have m122 : 0 ≤ |z1| * z2 ^ 2 := by positivity
  have m123 : 0 ≤ |z1| * |z2| * |z3| := by positivity
  have m133 : 0 ≤ |z1| * z3 ^ 2 := by positivity
  have m222 : 0 ≤ |z2| * z2 ^ 2 := by positivity
  have m223 : 0 ≤ |z2| * |z2| * |z3| := by positivity
  have a20 := mul_le_mul_of_nonneg_right h20 (sq_nonneg z0)
  have a21 := mul_le_mul_of_nonneg_right h21 (sq_nonneg z1)
  have a22 := mul_le_mul_of_nonneg_right h22 (sq_nonneg z2)
  have a23 := mul_le_mul_of_nonneg_right h23 (sq_nonneg z3)
  have a022 := mul_le_mul_of_nonneg_right h022 m022
  have a023 := mul_le_mul_of_nonneg_right h023 m023
  have a122 := mul_le_mul_of_nonneg_right h122 m122
  have a123 := mul_le_mul_of_nonneg_right h123 m123
  have a133 := mul_le_mul_of_nonneg_right h133 m133
  have a222 := mul_le_mul_of_nonneg_right h222 m222
  have a223 := mul_le_mul_of_nonneg_right h223 m223
  have f022 := qm_le hED p022 (fold2 (y := z2) hb)
  have f023 := qm_le hED p023 (fold3 (y := z2) (w := z3) hb)
  have f122 := qm_le hED p122 (fold2 (y := z2) hz)
  have f123 := qm_le hED p123 (fold3 (y := z2) (w := z3) hz)
  have f133 := qm_le hED p133 (fold2 (y := z3) hz)
  have ff := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (sq_nonneg z2)) hF
  have fc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc m222) hW
  linarith [a20, a21, a22, a23, a022, a023, a122, a123, a133, a222, a223, f022, f023, f122, f123, f133, ff, fc]

/-! ### The pointwise majorant and the `rOut` integrands -/

/-- The pointwise majorant `G` of level `j`. -/
def Gpt (j : ℕ) (B : BSData) (t s : ℝ) : ℝ :=
  epsE B t * DPO * (cfO j 0 * zU B 0 t s ^ 2 + cfO j 1 * zU B 1 t s ^ 2 + cfO j 2 * zU B 2 t s ^ 2
    + cfO j 3 * zU B 3 t s ^ 2 + cfO j 4 * (|zU B 2 t s| * zU B 2 t s ^ 2)
    + cfO j 5 * (|zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|))

/-- The three `rOut` integrands. -/
def f1O (B : BSData) (ρ : ℝ) (j : ℕ) (t s : ℝ) : ℝ :=
  epsU s * thPhi B ρ t s * |rhoOut (wO B ρ) gU (vSh B t) s| * zU B j t s ^ 2
def f2O (B : BSData) (ρ t s : ℝ) : ℝ := epsU s * thPhi B ρ t s * zU B 2 t s ^ 2
def f3O (B : BSData) (ρ t s : ℝ) : ℝ :=
  epsU s * thPhi B ρ t s * |cxiOut (wO B ρ) gU (vSh B t) s| * |zU B 2 t s| ^ 3

/-- The `S33` multiplier of `rOut` (`0` at levels 0, 1). -/
def wmO : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => W33Out / 3

theorem rOutPU_eq {j : ℕ} (hj : j < 3) :
    rOutPU B ρ j t = YnL j * (∫ s in outLo B t..supTop B t, f1O B ρ j t s)
      + footwOutL j * (∫ s in outLo B t..supTop B t, f2O B ρ t s)
      + wmO j * (∫ s in outLo B t..supTop B t, f3O B ρ t s) := by
  interval_cases j <;> simp [rOutPU, f1O, f2O, f3O, wmO, wO]

/-- **Main pointwise algebra** (no premise used): class sum plus the `rOut` integrands `≤ G`. -/
theorem alg_le (H : OuterPtHyp B ρ t) (hQ : QLink QHair) (hO : QLinkOuter QoHair) {j : ℕ} (hj : j < 3)
    {s : ℝ} (hs : s ∈ Icc (outLo B t) (supTop B t)) :
    epsU s * thPhi B ρ t s * coefRhs j B ρ t s + YnL j * f1O B ρ j t s + footwOutL j * f2O B ρ t s
      + wmO j * f3O B ρ t s ≤ Gpt j B t s := by
  obtain ⟨⟨q00, -⟩, ⟨q01, -⟩, ⟨q10, -⟩, ⟨q11, -⟩, ⟨q12, -⟩, ⟨q012, -⟩, ⟨q112, -⟩, ⟨q113, -⟩, ⟨q122, -⟩,
    ⟨q20, -⟩, ⟨q21, -⟩, ⟨q22, -⟩, ⟨q23, -⟩, ⟨q022, -⟩, ⟨q023, -⟩, ⟨q122', -⟩, ⟨q123, -⟩, ⟨q133, -⟩, ⟨q222, -⟩,
    ⟨q223, -⟩, ⟨qcx, -⟩⟩ := qoTrue_bounds hO
  obtain ⟨hb0, hb1⟩ := H.box s hs
  have hE := epsE_nonneg (B := B) t
  have hD : 0 ≤ DPO := le_trans zero_le_one DPO_ge_one
  have hED : 0 ≤ epsE B t * DPO := mul_nonneg hE hD
  have hf := foot_le H hs
  have hc := cxi_le H hs hO
  have hz2 : |zU B 2 t s| ^ 3 = |zU B 2 t s| * zU B 2 t s ^ 2 := by rw [← sq_abs (zU B 2 t s)]; ring
  have K := fun (cs : UComps) (Y Q : ℝ) (hpw : PwLe (kKO cs Y) OuterDom Q) (hT : 0 ≤ T_KO cs Y) =>
    kterm_le H hs hpw hT
  interval_cases j
  · have := alg0 (z0 := zU B 0 t s) (z1 := zU B 1 t s) (K _ _ _ hO.Ko_00 q00) (K _ _ _ hO.Ko_01 q01)
    simp only [coefRhs, YnL, footwOutL, wmO, Gpt, cfO, f1O, f2O, f3O, QoTrue] at this ⊢
    linarith
  · have := alg1 (z0 := zU B 0 t s) (z1 := zU B 1 t s) (z2 := zU B 2 t s) (z3 := zU B 3 t s)
      (F := footwOut1) hED (footwOut1_nonneg hQ) q012 q112 q113 q122
      (K _ _ _ hO.Ko_10 q10) (K _ _ _ hO.Ko_11 q11) (K _ _ _ hO.Ko_12 q12) (K _ _ _ hO.Kzo_1_012 q012)
      (K _ _ _ hO.Kzo_1_112 q112) (K _ _ _ hO.Kzo_1_113 q113) (K _ _ _ hO.Kzo_1_122 q122) hf hb0 hb1
    simp only [coefRhs, YnL, footwOutL, wmO, Gpt, cfO, f1O, f2O, f3O, KfO11, KfO12, KfO13, QoTrue] at this ⊢
    linarith
  · have := alg2 (z0 := zU B 0 t s) (z1 := zU B 1 t s) (z2 := zU B 2 t s) (z3 := zU B 3 t s)
      (F := footwOut2) (W := W33Out / 3) hED (footwOut2_nonneg hQ) (by have := W33Out_nonneg hQ; positivity)
      q022 q023 q122' q123 q133
      (K _ _ _ hO.Ko_20 q20) (K _ _ _ hO.Ko_21 q21) (K _ _ _ hO.Ko_22 q22) (K _ _ _ hO.Ko_23 q23)
      (K _ _ _ hO.Kzo_2_022 q022) (K _ _ _ hO.Kzo_2_023 q023) (K _ _ _ hO.Kzo_2_122 q122')
      (K _ _ _ hO.Kzo_2_123 q123) (K _ _ _ hO.Kzo_2_133 q133) (K _ _ _ hO.Kzo_2_222 q222)
      (K _ _ _ hO.Kzo_2_223 q223) hc hf hb0 hb1
    simp only [coefRhs, YnL, footwOutL, wmO, Gpt, cfO, f1O, f2O, f3O, KfO22, KfO23, QoTrue] at this ⊢
    rw [hz2]
    linarith

/-! ### Integration on the ramp -/

theorem czSum_zero {j : ℕ} {e : ℝ} {X : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {z : ℕ → ℝ} (hX : ∀ m ≤ 3, X m = 0) :
    czSum j e X a z = 0 := by
  have h0 := hX 0 (by norm_num); have h1 := hX 1 (by norm_num); have h2 := hX 2 (by norm_num)
  have h3 := hX 3 (by norm_num)
  rcases j with _ | _ | j <;>
    simp only [czSum, SA.D1.Div.CZ_0_0, SA.D1.Div.CZ_0_1, SA.D1.Div.CZ_0_2, SA.D1.Div.CZ_1_0,
      SA.D1.Div.CZ_1_1, SA.D1.Div.CZ_1_2, SA.D1.Div.CZ_2_0, SA.D1.Div.CZ_2_1, SA.D1.Div.CZ_2_2, h0, h1, h2, h3] <;>
    ring

theorem XOut_zero_of_le (H : OuterPtHyp B ρ t) {s : ℝ} (hs : s ≤ outLo B t) : ∀ m ≤ 3, XOut B ρ t m s = 0 := by
  intro m hm
  rw [H.outLo_eq] at hs
  unfold XOut remChiJ
  rw [sum_Icc_zero_of hm fun l hl1 hl3 => by rw [(chiSqJ_of_le hs).2 l hl1 hl3]; ring, mul_zero]

theorem kS_nonneg {cs : UComps} (hc : ∀ mc ∈ cs, 0 ≤ mc.2) (w g v s : ℝ) : 0 ≤ kS cs w g v s := by
  unfold kS
  exact sum_comps_nonneg hc (fun m => |remOut m w g v s|) fun _ => abs_nonneg _

theorem coefRhs_nonneg {j : ℕ} (hj : j < 3) (s : ℝ) : 0 ≤ coefRhs j B ρ t s := by
  have hk : ∀ cs, (∀ mc ∈ cs, 0 ≤ mc.2) → 0 ≤ kS cs (wO B ρ) gU (vSh B t) s :=
    fun _ hc => kS_nonneg hc _ _ _ _
  interval_cases j <;> simp only [coefRhs]
  · exact add_nonneg (mul_nonneg (hk _ comps_Ko_00_nonneg) (sq_nonneg _))
      (mul_nonneg (hk _ comps_Ko_01_nonneg) (sq_nonneg _))
  · refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
      refine mul_nonneg (hk _ ?_) (by positivity)
    · exact comps_Ko_10_nonneg
    · exact comps_Ko_11_nonneg
    · exact comps_Ko_12_nonneg
    · exact comps_Kzo_1_012_nonneg
    · exact comps_Kzo_1_112_nonneg
    · exact comps_Kzo_1_113_nonneg
    · exact comps_Kzo_1_122_nonneg
  · refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      refine mul_nonneg (hk _ ?_) (by positivity)
    · exact comps_Ko_20_nonneg
    · exact comps_Ko_21_nonneg
    · exact comps_Ko_22_nonneg
    · exact comps_Ko_23_nonneg
    · exact comps_Kzo_2_022_nonneg
    · exact comps_Kzo_2_023_nonneg
    · exact comps_Kzo_2_122_nonneg
    · exact comps_Kzo_2_123_nonneg
    · exact comps_Kzo_2_133_nonneg
    · exact comps_Kzo_2_222_nonneg
    · exact comps_Kzo_2_223_nonneg

theorem continuous_epsU : Continuous epsU := by
  show Continuous fun s : ℝ => Real.exp (-(4 * s)); fun_prop

theorem OuterPtHyp.zcont (H : OuterPtHyp B ρ t) {k : ℕ} (hk : k ≤ 3) :
    ContinuousOn (zU B k t) (Icc (Real.log 28) (supTop B t)) :=
  fun s hs => (sDer_continuousAt (k := k) hk (H.hv s hs)).continuousWithinAt

theorem OuterPtHyp.sub (H : OuterPtHyp B ρ t) : Icc (outLo B t) (supTop B t) ⊆ Icc (Real.log 28) (supTop B t) :=
  Icc_subset_Icc H.log28_le le_rfl

/-- **Lemma S on the outer ramp** (`Ξ = 1`, length `ℓ₁`): `|z₂| ≤ sob(t)`. -/
theorem z2_le_sob (H : OuterPtHyp B ρ t) {x : ℝ} (hx : x ∈ Icc (outLo B t) (supTop B t)) :
    |zU B 2 t x| ≤ sobT B t := by
  have dG : ∀ z ∈ Ioo (outLo B t) (supTop B t), HasDerivAt (zU B 2 t) (zU B 3 t z) z := fun z hz =>
    sDer_hasDerivAt (k := 2) (by norm_num) (H.hv z (H.sub (Ioo_subset_Icc_self hz)))
  have h := Toolkit2.sq_le_of_energy (G := zU B 2 t) (G1 := zU B 3 t) (B0 := Zo B 2 t) (B1 := Zo B 3 t) H.lo_lt
    ((H.zcont (by norm_num)).mono H.sub) ((H.zcont (by norm_num)).mono H.sub) dG le_rfl le_rfl x hx
  have hl : supTop B t - outLo B t = ell1 := by rw [H.outLo_eq, H.supTop_eq]; ring
  rw [hl, Real.sqrt_mul (Zo_nonneg H.h1 H.hl 2)] at h
  unfold sobT
  exact Real.abs_le_sqrt (by linarith)

/-- `∫_ramp G ≤ ε_e·DP·bracketM(Z, Z₂ sob, √Z₂ sob √Z₃)`. -/
theorem int_Gpt_le (H : OuterPtHyp B ρ t) (hQ : QLink QHair) (hO : QLinkOuter QoHair) {j : ℕ} :
    ∫ s in outLo B t..supTop B t, Gpt j B t s ≤ epsE B t * DPO * bracketM j (fun k => Zo B k t)
      (Zo B 2 t * sobT B t) (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) := by
  set a := outLo B t
  set b := supTop B t
  have hab := H.lo_lt.le
  have cz : ∀ k ≤ 3, ContinuousOn (zU B k t) (Icc a b) := fun k hk => (H.zcont hk).mono H.sub
  have i : ∀ k ≤ 3, IntervalIntegrable (fun s => zU B k t s ^ 2) volume a b :=
    fun k hk => ((cz k hk).pow 2).intervalIntegrable_of_Icc hab
  have c2 := cz 2 (by norm_num)
  have c3 := cz 3 (by norm_num)
  have a2 : ContinuousOn (fun s => |zU B 2 t s|) (Icc a b) := continuous_abs.comp_continuousOn c2
  have a3 : ContinuousOn (fun s => |zU B 3 t s|) (Icc a b) := continuous_abs.comp_continuousOn c3
  have i4 : IntervalIntegrable (fun s => |zU B 2 t s| * zU B 2 t s ^ 2) volume a b :=
    (a2.mul (c2.pow 2)).intervalIntegrable_of_Icc hab
  have i5 : IntervalIntegrable (fun s => |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|) volume a b :=
    ((a2.mul a2).mul a3).intervalIntegrable_of_Icc hab
  have hS := sobT_nonneg (B := B) t
  -- cubic integrals
  have I4 : ∫ s in a..b, |zU B 2 t s| * zU B 2 t s ^ 2 ≤ Zo B 2 t * sobT B t := by
    calc ∫ s in a..b, |zU B 2 t s| * zU B 2 t s ^ 2 ≤ ∫ s in a..b, sobT B t * zU B 2 t s ^ 2 :=
          intervalIntegral.integral_mono_on hab i4 ((i 2 (by norm_num)).const_mul _) fun s hs =>
            mul_le_mul_of_nonneg_right (z2_le_sob H hs) (sq_nonneg _)
      _ = Zo B 2 t * sobT B t := by rw [intervalIntegral.integral_const_mul]; unfold Zo; ring
  have I5 : ∫ s in a..b, |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s| ≤ √(Zo B 2 t) * sobT B t * √(Zo B 3 t) := by
    have hcs := int_cs hab (W := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun s _ => abs_nonneg (zU B 2 t s))
      (fun s _ => abs_nonneg (zU B 3 t s)) continuousOn_const a2 a3
    have e2 : ∀ k, ∫ s in a..b, (fun _ => (1 : ℝ)) s * |zU B k t s| ^ 2 = Zo B k t := fun k => by
      unfold Zo; simp only [a, b, one_mul, sq_abs]
    rw [e2, e2] at hcs
    have i23 : IntervalIntegrable (fun s => (fun _ => (1 : ℝ)) s * |zU B 2 t s| * |zU B 3 t s|) volume a b :=
      ((continuousOn_const.mul a2).mul a3).intervalIntegrable_of_Icc hab
    calc ∫ s in a..b, |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|
        ≤ ∫ s in a..b, sobT B t * ((fun _ => (1 : ℝ)) s * |zU B 2 t s| * |zU B 3 t s|) :=
          intervalIntegral.integral_mono_on hab i5 (i23.const_mul _) fun s hs => by
            have := z2_le_sob H hs
            have h23 : 0 ≤ |zU B 2 t s| * |zU B 3 t s| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            simp only [one_mul]
            nlinarith
      _ = sobT B t * ∫ s in a..b, (fun _ => (1 : ℝ)) s * |zU B 2 t s| * |zU B 3 t s| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ sobT B t * (√(Zo B 2 t) * √(Zo B 3 t)) := mul_le_mul_of_nonneg_left hcs hS
      _ = √(Zo B 2 t) * sobT B t * √(Zo B 3 t) := by ring
  -- linearity
  have cf := cfO_nonneg hQ hO j
  unfold Gpt
  rw [intervalIntegral.integral_const_mul]
  have j0 := (i 0 (by norm_num)).const_mul (cfO j 0)
  have j1 := (i 1 (by norm_num)).const_mul (cfO j 1)
  have j2 := (i 2 (by norm_num)).const_mul (cfO j 2)
  have j3 := (i 3 (by norm_num)).const_mul (cfO j 3)
  have j4 := i4.const_mul (cfO j 4)
  have j5 := i5.const_mul (cfO j 5)
  rw [intervalIntegral.integral_add ((((j0.add j1).add j2).add j3).add j4) j5,
    intervalIntegral.integral_add (((j0.add j1).add j2).add j3) j4,
    intervalIntegral.integral_add ((j0.add j1).add j2) j3, intervalIntegral.integral_add (j0.add j1) j2,
    intervalIntegral.integral_add j0 j1]
  simp only [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (epsE_nonneg t) (le_trans zero_le_one DPO_ge_one))
  unfold bracketM
  have b4 := mul_le_mul_of_nonneg_left I4 (cf 4)
  have b5 := mul_le_mul_of_nonneg_left I5 (cf 5)
  unfold Zo at b4 b5 ⊢
  linarith

/-- **`qO + rOut ≤ ∫_ramp G`** (premise `OuterCoefPt`; no integrability premise on the `qO` integrand). -/
theorem qO_rOut_le (H : OuterPtHyp B ρ t) (hQ : QLink QHair) (hO : QLinkOuter QoHair) {j : ℕ} (hj : j < 3)
    (hC : OuterCoefPt B ρ t j) :
    qGen B j t (XOut B ρ t) + rOutPU B ρ j t ≤ ∫ s in outLo B t..supTop B t, Gpt j B t s := by
  set l := Real.log 28
  set a := outLo B t
  set b := supTop B t
  have hla := H.log28_le
  have hab := H.lo_lt.le
  set C := fun s => czSum j (epsU s) (fun m => XOut B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
  have cz : ∀ k ≤ 3, ContinuousOn (zU B k t) (Icc a b) := fun k hk => (H.zcont hk).mono H.sub
  have cT : ContinuousOn (fun s => epsU s * thPhi B ρ t s) (Icc a b) :=
    (continuous_epsU.mul (continuous_thPhi B ρ t)).continuousOn
  have i1 : IntervalIntegrable (f1O B ρ j t) volume a b :=
    ((cT.mul (continuous_abs.comp (continuous_rhoOut _ _)).continuousOn).mul ((cz j (by omega)).pow 2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (f2O B ρ t) volume a b :=
    (cT.mul ((cz 2 (by norm_num)).pow 2)).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (f3O B ρ t) volume a b :=
    ((cT.mul (continuous_abs.comp (continuous_cxiOut _ _)).continuousOn).mul
      ((continuous_abs.comp_continuousOn (cz 2 (by norm_num))).pow 3)).intervalIntegrable_of_Icc hab
  have iG : IntervalIntegrable (Gpt j B t) volume a b := by
    unfold Gpt
    have c2 := cz 2 (by norm_num)
    have a2 : ContinuousOn (fun s => |zU B 2 t s|) (Icc a b) := continuous_abs.comp_continuousOn c2
    have a3 : ContinuousOn (fun s => |zU B 3 t s|) (Icc a b) :=
      continuous_abs.comp_continuousOn (cz 3 (by norm_num))
    exact (continuousOn_const.mul ((((((continuousOn_const.mul ((cz 0 (by norm_num)).pow 2)).add
      (continuousOn_const.mul ((cz 1 (by norm_num)).pow 2))).add (continuousOn_const.mul (c2.pow 2))).add
      (continuousOn_const.mul ((cz 3 (by norm_num)).pow 2))).add (continuousOn_const.mul (a2.mul (c2.pow 2)))).add
      (continuousOn_const.mul ((a2.mul a2).mul a3)))).intervalIntegrable_of_Icc hab
  have iR : IntervalIntegrable (fun s => YnL j * f1O B ρ j t s + footwOutL j * f2O B ρ t s
      + wmO j * f3O B ρ t s) volume a b := ((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)
  have eR : rOutPU B ρ j t = ∫ s in a..b, (YnL j * f1O B ρ j t s + footwOutL j * f2O B ρ t s
      + wmO j * f3O B ρ t s) := by
    rw [rOutPU_eq hj, intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hnn : ∀ s ∈ Icc a b, 0 ≤ epsU s * thPhi B ρ t s * coefRhs j B ρ t s := fun s hs =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by rw [H.thPhi_eq]; exact (thPhiOut_pos _ _ _).le))
      (coefRhs_nonneg hj s)
  have hq : qGen B j t (XOut B ρ t) = ∫ s in l..b, C s := rfl
  rw [eR, hq]
  by_cases hI : IntervalIntegrable C volume l b
  · have hIla : IntervalIntegrable C volume l a := hI.mono_set (by
      rw [uIcc_of_le hla, uIcc_of_le (hla.trans hab)]; exact Icc_subset_Icc le_rfl hab)
    have hIab : IntervalIntegrable C volume a b := hI.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (hla.trans hab)]; exact Icc_subset_Icc hla le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hIla hIab]
    have z0 : ∫ s in l..a, C s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
        rw [uIcc_of_le hla] at hs
        exact czSum_zero (XOut_zero_of_le H hs.2)]
      simp
    rw [z0, zero_add, ← intervalIntegral.integral_add hIab iR]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab (hIab.add iR) iG fun s hs => ?_
    have h1 := hC s hs
    have h2 := alg_le H hQ hO hj (Ioo_subset_Icc_self hs)
    simp only [C]
    linarith
  · rw [intervalIntegral.integral_undef hI, zero_add]
    refine intervalIntegral.integral_mono_on hab iR iG fun s hs => ?_
    have h2 := alg_le H hQ hO hj hs
    have h3 := hnn s hs
    linarith

/-- **Lemma T(iv), pointwise in time**: `oT ≤ (2b̄ sup|χ′|/253)(λ/λ₁)·DP·Z_j`. -/
theorem oT_le (H : OuterPtHyp B ρ t) (j : ℕ) (hj : j < 3) :
    oTPU B ρ j t ≤ kTO * (B.lam t / B.lam1) * DPO * Zo B j t := by
  set l := Real.log 28
  set a := outLo B t
  set b := supTop B t
  set v := vSh B t
  have hla := H.log28_le
  have hab := H.lo_lt.le
  have hfun : (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) = fun s' => chiC v s' ^ 2 :=
    funext fun s' => by rw [chiU_exp_eq_chiC H.h1 H.hl]; rfl
  set arg := fun s : ℝ => (s - Real.log 253 - v) / ell1
  have hd : ∀ s, deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s
      = 2 * chiC v s * (-(LemmaO.sstep1 (arg s) / ell1)) := fun s => by
    have h2 := ((hasDerivAt_chiC v s).pow 2).deriv
    change deriv (fun s' => chiC v s' ^ 2) s = _ at h2
    rw [hfun, h2]; simp only [arg]; ring
  have hchi : ∀ s, 0 ≤ chiC v s ∧ chiC v s ≤ 1 := fun s => by
    unfold chiC
    have := LemmaO.sstep_nonneg ((s - Real.log 253 - v) / ell1)
    have := LemmaO.sstep_le_one ((s - Real.log 253 - v) / ell1)
    constructor <;> linarith
  have hD1 : ∀ s, LemmaO.sstep1 (arg s) / ell1 ≤ chipO := fun s => by
    have := abs_deriv_chiC_le v s
    rw [(hasDerivAt_chiC v s).deriv, abs_neg, abs_of_nonneg (div_nonneg (LemmaO.sstep1_nonneg _) ell1_pos.le)]
      at this
    exact this
  have hdb : ∀ s, |deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s| ≤ 2 * chipO := fun s => by
    rw [hd, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (LemmaO.sstep1_nonneg _) ell1_pos.le),
      abs_of_nonneg (hchi s).1]
    have h0 : 0 ≤ LemmaO.sstep1 (arg s) / ell1 := div_nonneg (LemmaO.sstep1_nonneg _) ell1_pos.le
    have := hD1 s
    have := hchi s
    norm_num
    nlinarith
  have hd0 : ∀ s ≤ a, deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s = 0 := fun s hs => by
    rw [hd]
    have h : arg s ≤ 0 := by
      simp only [arg]; change s ≤ outLo B t at hs; rw [H.outLo_eq] at hs
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ell1_pos.le
    have : LemmaO.sstep1 (arg s) = 0 := by
      unfold LemmaO.sstep1 LemmaO.clamp01
      rw [min_eq_left (by linarith), max_eq_left h]
      norm_num [LemmaO.sPoly1]
    rw [this]; ring
  set O := fun s => Real.exp (-s) * |deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s|
      * etaU (Real.exp s) ^ 2 * thPhi B ρ t s * zU B j t s ^ 2
  -- continuity of `O` on `[ln 28, supTop]`
  have cchi : Continuous (chiC v) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_chiC v s).continuousAt
  have cd : Continuous fun s => deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s := by
    simp_rw [hd]
    exact (continuous_const.mul cchi).mul ((LemmaO.continuous_sstep1.comp (by fun_prop)).div_const _).neg
  have csstep : Continuous LemmaO.sstep :=
    continuous_iff_continuousAt.2 fun s => (LemmaO.hasDerivAt_sstep s).continuousAt
  have ceta : Continuous fun s => etaU (Real.exp s) := by
    simp_rw [etaU_exp]; exact csstep.comp (by fun_prop)
  have cO : ContinuousOn O (Icc l b) :=
    (((((by fun_prop : Continuous fun s : ℝ => Real.exp (-s)).mul (continuous_abs.comp cd)).mul
      (ceta.pow 2)).mul (continuous_thPhi B ρ t)).continuousOn).mul ((H.zcont (by omega)).pow 2)
  have iO1 : IntervalIntegrable O volume l a :=
    (cO.mono (Icc_subset_Icc le_rfl hab)).intervalIntegrable_of_Icc hla
  have iO2 : IntervalIntegrable O volume a b := (cO.mono H.sub).intervalIntegrable_of_Icc hab
  have hO1 : ∫ s in l..a, O s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [uIcc_of_le hla] at hs
      simp only [O, hd0 s hs.2, abs_zero]; ring]
    simp
  have hX : Real.exp (-a) = B.lam t / B.lam1 / 253 := by
    simp only [a, outLo]
    rw [Real.exp_neg, Real.exp_log (by have := H.h1; have := H.hl; positivity)]
    field_simp
  have hO2 : ∫ s in a..b, O s ≤ ∫ s in a..b, (B.lam t / B.lam1 / 253 * (2 * chipO) * DPO) * zU B j t s ^ 2 := by
    refine intervalIntegral.integral_mono_on hab iO2
      (((H.zcont (by omega)).mono H.sub |>.pow 2).intervalIntegrable_of_Icc hab |>.const_mul _) fun s hs => ?_
    have e1 : Real.exp (-s) ≤ B.lam t / B.lam1 / 253 := hX ▸ Real.exp_le_exp.2 (by linarith [hs.1])
    have e0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have d1 := hdb s
    have d0 := abs_nonneg (deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s)
    have h1 := etaU_sq_le (Real.exp s)
    have h0 := sq_nonneg (etaU (Real.exp s))
    have t1 : thPhi B ρ t s ≤ DPO := by rw [H.thPhi_eq]; exact thPhiOut_le_DPO _ _ (H.log253_le hs.1)
    have t0 : 0 ≤ thPhi B ρ t s := by rw [H.thPhi_eq]; exact (thPhiOut_pos _ _ _).le
    have z0 := sq_nonneg (zU B j t s)
    have p1 := mul_le_mul e1 d1 d0 (by have := H.h1; have := H.hl; positivity)
    have p2 := mul_le_mul p1 h1 h0 (by have : 0 ≤ chipO := by unfold chipO; have := ell1_pos; positivity
                                       have := H.h1; have := H.hl; positivity)
    have p3 := mul_le_mul p2 t1 t0 (by have : 0 ≤ chipO := by unfold chipO; have := ell1_pos; positivity
                                       have := H.h1; have := H.hl; positivity)
    have p4 := mul_le_mul_of_nonneg_right p3 z0
    simp only [O]
    linarith
  have hab0 : (0 : ℝ) ≤ SA.abar := by norm_num [SA.abar]
  have eT : oTPU B ρ j t = SA.abar * ∫ s in l..b, O s := rfl
  rw [eT, ← intervalIntegral.integral_add_adjacent_intervals iO1 iO2, hO1, zero_add]
  calc SA.abar * ∫ s in a..b, O s
      ≤ SA.abar * ∫ s in a..b, (B.lam t / B.lam1 / 253 * (2 * chipO) * DPO) * zU B j t s ^ 2 :=
        mul_le_mul_of_nonneg_left hO2 hab0
    _ = kTO * (B.lam t / B.lam1) * DPO * Zo B j t := by
        rw [intervalIntegral.integral_const_mul]; unfold kTO Zo; ring

/-- **`OuterPtSpec` at one time.** -/
theorem outerPt_le (H : OuterPtHyp B ρ t) (hQ : QLink QHair) (hO : QLinkOuter QoHair) {j : ℕ} (hj : j < 3)
    (hC : OuterCoefPt B ρ t j) (P : PUConsts) (cθ : ℝ) :
    (puTerms P B ρ cθ).qO j t + (puTerms P B ρ cθ).rOut j t + (puTerms P B ρ cθ).oT j t ≤ oPU B j t := by
  have h1 := qO_rOut_le H hQ hO hj hC
  have h2 := int_Gpt_le H hQ hO (j := j)
  have h3 := oT_le H j hj
  have hb : 0 ≤ epsE B t * DPO * bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) := by
    have cf := cfO_nonneg hQ hO j
    have nZ := fun k => Zo_nonneg H.h1 H.hl k (B := B)
    have hS := sobT_nonneg (B := B) t
    have r2 := Real.sqrt_nonneg (Zo B 2 t); have r3 := Real.sqrt_nonneg (Zo B 3 t)
    refine mul_nonneg (mul_nonneg (epsE_nonneg t) (le_trans zero_le_one DPO_ge_one)) ?_
    unfold bracketM
    have p0 := mul_nonneg (cf 0) (nZ 0); have p1 := mul_nonneg (cf 1) (nZ 1)
    have p2 := mul_nonneg (cf 2) (nZ 2); have p3 := mul_nonneg (cf 3) (nZ 3)
    have p4 := mul_nonneg (cf 4) (mul_nonneg (nZ 2) hS)
    have p5 := mul_nonneg (cf 5) (mul_nonneg (mul_nonneg r2 hS) r3)
    linarith
  have hD := DPO_ge_one
  have hDD : epsE B t * DPO * bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) ≤ epsE B t * DPO * bracketM j (fun k => Zo B k t)
      (Zo B 2 t * sobT B t) (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) * DPO := le_mul_of_one_le_right hb hD
  show qGen B j t (XOut B ρ t) + rOutPU B ρ j t + oTPU B ρ j t ≤ oPU B j t
  unfold oPU
  linarith

end pt

/-- The per-time hypotheses of `OuterPtSpec` on `(τρ, σ)`. -/
def OuterPtHyps (B : BSData) (ρ τρ σ : ℝ) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, OuterPtHyp B ρ t ∧ OuterCoefPt B ρ t j

/-- **`OuterPtSpec` (M7, Step 8 pointwise)** at `puTerms` with `Sd.o = oPU`. -/
theorem outerPtSpec_puTerms {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} {j : ℕ} (hj : j < 3)
    (hQ : QLink QHair) (hO : QLinkOuter QoHair) (hSd : ∀ j t, Sd.o j t = oPU B j t)
    (H : OuterPtHyps B ρ τρ σ j) (P : PUConsts) (cθ : ℝ) :
    OuterPtSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j := by
  intro t ht
  rw [hSd]
  exact outerPt_le (H t ht).1 hQ hO hj (H t ht).2 P cθ

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.outerPtSpec_puTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerPtSpec_puTerms
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.outerPt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerPt_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.alg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alg_le

end CWFlow.Hairclip.Step3.LemmaU.PU
