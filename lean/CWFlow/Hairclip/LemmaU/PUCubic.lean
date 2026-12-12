import CWFlow.Hairclip.LemmaU.PUCubicTime
import CWFlow.Hairclip.LemmaU.ConvGeom
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge
import CWFlow.Hairclip.EI.SupsCalc

/-!
# Lemma U, M6a (CubicSpec, 3/3): `CubicSpec` (Step 4, Lemma S on the inner ramp)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_CUBIC/` (`LOG.md` has the premise table). `LU:n` = `lemmaU_v44.tex`.

Application of Lemma S (`LU:329`) on `I = [ln 28, ln 56]`, `ℓ = ln 2`, `Ξ = εΘφ` (`XiT`, `= XiIn w gU` with
`w = ln(ρ/λ) − ln 56 ≥ 0`), `u = z₂`:
* `|Ξ′| ≤ L_max Ξ` and `Ξ(s) ≤ R Ξ(x)` from `QLink QHair` (`L_max`, `R_ratio` conjuncts);
* `A = ∫_I Ξz₂² ≤ R Ξ(x)∫_I z₂² ≤ R Ξ(x)·2∫_I ωz₂² ≤ 2R·D(28)φ(28)·E^k_2·Ξ(x) = P₂ Ξ(x)` (`P_bound`; `ω = 28/eˢ ≥ ½`,
  `D28pL ≥ 1` conservative as in the text);
* pointwise `dS33 ≤ √P₂(A/√ℓ + √2 √A √(√A√B₁))` (`cubic_pt`) and
  `dT223 ≤ √(∫Ξz₂⁴) √C ≤ √(P₂(A/ℓ + 2√(AB₁))) √C` (weighted Cauchy–Schwarz, `quartic_pt`), `C = dRamp 3`;
* time: `time_s33`, `time_t223` with `∫A ≤ J_F` (`ConvSpec.rampE`, `k = 2`), `∫C ≤ 𝒳₃` (`ConvSpec.ramp3X`) and
  `2𝒳₃ + (L²/2)J_F = J_G`.

`cubicSpec_of` takes `QLink QHair`, `U.P = puLit`, `UReg` (continuity of `dRamp₂, dRamp₃, dS33, dT223`), `ConvSpec`
and the per-time premises `CubicHyp` (frame `0 < λ`, `56λ ≤ ρ`; `C³` of the slice on `I`; the shell bound
`∫_I ωz₂² ≤ E^k_2`). `cubicHyp_of_inputs` produces `CubicHyp` from the `Spec` inputs (`frame_input`, `lamPos_input`,
`modAB_input`, `smooth_input`), the (A) data `E^A_2 ≤ Ê_2`, `T_deltaU 2 ≤ δU_2`, and `56λ(τρ) ≤ ρ`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.Cubic

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU NumUHair WJ

/-! ### The weight `Ξ = εΘφ` on the inner ramp -/

/-- `Ξ_t(s) = ε(s)Θφ(t, s)`. -/
def XiT (B : BSData) (ρ t s : ℝ) : ℝ := epsU s * thPhi B ρ t s

theorem XiT_eq (B : BSData) (ρ t : ℝ) : XiT B ρ t = XiIn (Real.log (ρ / B.lam t) - Real.log 56) gU := by
  funext s
  show epsU s * ThPhi (Real.log (ρ / B.lam t)) s
    = Real.exp (-(4 * s)) * ThPhiIn (Real.log (ρ / B.lam t) - Real.log 56) gU s
  rw [← ThPhi_eq_ThPhiIn]; rfl

theorem XiT_pos (B : BSData) (ρ t s : ℝ) : 0 < XiT B ρ t s :=
  mul_pos (Real.exp_pos _) (ThPhi_pos _ _)

theorem XiT_contDiff (B : BSData) (ρ t : ℝ) : ContDiff ℝ 1 (XiT B ρ t) := by
  have h : ContDiff ℝ ∞ (fun s => Real.exp (-(4 * s)) * ThPhi (Real.log (ρ / B.lam t)) s) :=
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-(4 * s))).mul (contDiff_ThPhi _)
  exact h.of_le (by exact_mod_cast le_top)

theorem w_nonneg {B : BSData} {ρ t : ℝ} (hl : 0 < B.lam t) (h56 : 56 * B.lam t ≤ ρ) :
    0 ≤ Real.log (ρ / B.lam t) - Real.log 56 := by
  have : (56 : ℝ) ≤ ρ / B.lam t := by rw [le_div_iff₀ hl]; linarith
  linarith [Real.log_le_log (by norm_num) this]

theorem XiIn_pos' (w s : ℝ) : 0 < XiIn w gU s := by
  show 0 < Real.exp (-(4 * s)) * ThPhiIn w gU s
  rw [show ThPhiIn w gU = ThPhi (w + Real.log 56) by rw [ThPhi_eq_ThPhiIn, add_sub_cancel_right]]
  exact mul_pos (Real.exp_pos _) (ThPhi_pos _ _)

theorem XiT_L {B : BSData} {ρ t : ℝ} (hl : 0 < B.lam t) (h56 : 56 * B.lam t ≤ ρ) (hQ : QLink QHair) :
    ∀ s ∈ Icc (Real.log 28) (Real.log 56), |deriv (XiT B ρ t) s| ≤ QHair.L_max * XiT B ρ t s := by
  intro s hs
  have h := hQ.L_max (s, Real.log (ρ / B.lam t) - Real.log 56) ⟨hs, w_nonneg hl h56⟩
  simp only [kLmax, LIn] at h
  rw [XiT_eq]
  have hp := XiIn_pos' (Real.log (ρ / B.lam t) - Real.log 56) s
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  exact h

theorem XiT_ratio {B : BSData} {ρ t : ℝ} (hl : 0 < B.lam t) (h56 : 56 * B.lam t ≤ ρ) (hQ : QLink QHair)
    {s x : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) (hx : x ∈ Icc (Real.log 28) (Real.log 56)) :
    XiT B ρ t s ≤ QHair.R_ratio * XiT B ρ t x := by
  have h := hQ.R_ratio (Real.log (ρ / B.lam t) - Real.log 56, s, x) ⟨w_nonneg hl h56, hs, hx⟩
  simp only [kRatio] at h
  rw [XiT_eq]
  rw [div_le_iff₀ (XiIn_pos' _ x)] at h
  exact h

theorem log56_sub_log28 : Real.log 56 - Real.log 28 = Real.log 2 := by
  rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num

theorem log28_lt_log56 : Real.log 28 < Real.log 56 := Real.log_lt_log (by norm_num) (by norm_num)

theorem R_ratio_eq : QHair.R_ratio = 1.07868e1 := rfl

theorem D28pL_ge_one : (1 : ℝ) ≤ D28pL := by unfold D28pL; norm_num

/-! ### The slice -/

theorem z_cont {B : BSData} {t : ℝ}
    (hv : ∀ s ∈ Icc (Real.log 28) (Real.log 56), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s) {k : ℕ}
    (hk : k ≤ 3) : ContinuousOn (zU B k t) (Icc (Real.log 28) (Real.log 56)) :=
  EI.continuousOn_iteratedDeriv_of_forall (n := 3) (fun x hx => by exact_mod_cast hv x hx) hk

theorem z_deriv {B : BSData} {t : ℝ}
    (hv : ∀ s ∈ Icc (Real.log 28) (Real.log 56), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s) :
    ∀ x ∈ Ioo (Real.log 28) (Real.log 56), HasDerivAt (zU B 2 t) (zU B 3 t x) x := fun x hx =>
  EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 3) (m := 2) (by exact_mod_cast hv x (Ioo_subset_Icc_self hx))
    (by norm_num)

/-! ### The `P`-bound `A ≤ P₂ Ξ(x)` -/

theorem P_bound {B : BSData} {ρ t Ek : ℝ} (hl : 0 < B.lam t) (h56 : 56 * B.lam t ≤ ρ) (hQ : QLink QHair)
    (hz : ContinuousOn (zU B 2 t) (Icc (Real.log 28) (Real.log 56)))
    (hsh : (∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * zU B 2 t s ^ 2) ≤ Ek) :
    ∀ x ∈ Icc (Real.log 28) (Real.log 56),
      (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2)
        ≤ 2 * QHair.R_ratio * D28pL * Ek * XiT B ρ t x := by
  intro x hx
  have hab := log28_lt_log56.le
  have hR0 : (0 : ℝ) ≤ QHair.R_ratio := by rw [R_ratio_eq]; norm_num
  have hXx := XiT_pos B ρ t x
  have hωc : ContinuousOn (fun s : ℝ => 28 / Real.exp s) (Icc (Real.log 28) (Real.log 56)) :=
    (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne').continuousOn
  have i1 : IntervalIntegrable (fun s => XiT B ρ t s * zU B 2 t s ^ 2) volume (Real.log 28) (Real.log 56) :=
    ((XiT_contDiff B ρ t).continuous.continuousOn.mul (hz.pow 2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun s => 28 / Real.exp s * zU B 2 t s ^ 2) volume (Real.log 28) (Real.log 56) :=
    (hωc.mul (hz.pow 2)).intervalIntegrable_of_Icc hab
  have hEk0 : 0 ≤ Ek := le_trans (intervalIntegral.integral_nonneg hab fun s _ =>
    mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) hsh
  have hpt : ∀ s ∈ Icc (Real.log 28) (Real.log 56),
      XiT B ρ t s * zU B 2 t s ^ 2 ≤ (2 * QHair.R_ratio * XiT B ρ t x) * (28 / Real.exp s * zU B 2 t s ^ 2) := by
    intro s hs
    have hr := XiT_ratio hl h56 hQ hs hx
    have hes : Real.exp s ≤ 56 := by
      rw [← Real.exp_log (show (0 : ℝ) < 56 by norm_num)]; exact Real.exp_le_exp.mpr hs.2
    have hω : (1 : ℝ) / 2 ≤ 28 / Real.exp s := by
      rw [le_div_iff₀ (Real.exp_pos s)]; linarith
    have hz2 := sq_nonneg (zU B 2 t s)
    have h1 : XiT B ρ t s * zU B 2 t s ^ 2 ≤ QHair.R_ratio * XiT B ρ t x * zU B 2 t s ^ 2 :=
      mul_le_mul_of_nonneg_right hr hz2
    have h2 : zU B 2 t s ^ 2 ≤ 2 * (28 / Real.exp s * zU B 2 t s ^ 2) := by nlinarith
    have h3 : 0 ≤ QHair.R_ratio * XiT B ρ t x := mul_nonneg hR0 hXx.le
    calc XiT B ρ t s * zU B 2 t s ^ 2 ≤ QHair.R_ratio * XiT B ρ t x * zU B 2 t s ^ 2 := h1
      _ ≤ QHair.R_ratio * XiT B ρ t x * (2 * (28 / Real.exp s * zU B 2 t s ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = (2 * QHair.R_ratio * XiT B ρ t x) * (28 / Real.exp s * zU B 2 t s ^ 2) := by ring
  have hc : 0 ≤ 2 * QHair.R_ratio * XiT B ρ t x := mul_nonneg (mul_nonneg zero_le_two hR0) hXx.le
  calc (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2)
      ≤ ∫ s in Real.log 28..Real.log 56, (2 * QHair.R_ratio * XiT B ρ t x) * (28 / Real.exp s * zU B 2 t s ^ 2) :=
        intervalIntegral.integral_mono_on hab i1 (i2.const_mul _) hpt
    _ = (2 * QHair.R_ratio * XiT B ρ t x) * ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * zU B 2 t s ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * QHair.R_ratio * XiT B ρ t x) * Ek := mul_le_mul_of_nonneg_left hsh hc
    _ ≤ 2 * QHair.R_ratio * D28pL * Ek * XiT B ρ t x := by
        have := D28pL_ge_one
        have h4 : 0 ≤ 2 * QHair.R_ratio * XiT B ρ t x * Ek := mul_nonneg hc hEk0
        nlinarith

/-! ### Pointwise bounds at one time -/

/-- The per-time hypotheses of `pt_s33`, `pt_t223`. -/
structure PtHyp (B : BSData) (ρ t Ek : ℝ) : Prop where
  hl : 0 < B.lam t
  h56 : 56 * B.lam t ≤ ρ
  hv : ∀ s ∈ Icc (Real.log 28) (Real.log 56), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s
  shell : (∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * zU B 2 t s ^ 2) ≤ Ek

theorem Ek_nonneg_of {B : BSData} {ρ t Ek : ℝ} (H : PtHyp B ρ t Ek) : 0 ≤ Ek :=
  le_trans (intervalIntegral.integral_nonneg log28_lt_log56.le fun s _ =>
    mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) H.shell

/-- **`(2,2,2)` at one time**. -/
theorem pt_s33 {B : BSData} {ρ t Ek : ℝ} (H : PtHyp B ρ t Ek) (hQ : QLink QHair) :
    dS33 B ρ t ≤ √(2 * QHair.R_ratio * D28pL * Ek)
      * (dRamp B ρ 2 t / √(Real.log 2) + √2 * (√(dRamp B ρ 2 t)
        * √(√(dRamp B ρ 2 t) * √(2 * dRamp B ρ 3 t + QHair.L_max ^ 2 / 2 * dRamp B ρ 2 t)))) := by
  have hR0 : (0 : ℝ) ≤ QHair.R_ratio := by rw [R_ratio_eq]; norm_num
  have hP0 : 0 ≤ 2 * QHair.R_ratio * D28pL * Ek := by
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR0) (le_trans zero_le_one D28pL_ge_one))
      (Ek_nonneg_of H)
  have h := cubic_pt (Ξ := XiT B ρ t) (u := zU B 2 t) (u1 := zU B 3 t) (L := QHair.L_max)
    log28_lt_log56 (fun x _ => XiT_pos B ρ t x) (XiT_contDiff B ρ t) (XiT_L H.hl H.h56 hQ)
    (z_cont H.hv (by norm_num)) (z_cont H.hv (by norm_num)) (z_deriv H.hv)
    (P_bound H.hl H.h56 hQ (z_cont H.hv (by norm_num)) H.shell) hP0
  rw [log56_sub_log28] at h
  exact h

/-- **`(2,2,3)` at one time** (weighted Cauchy–Schwarz, then the quartic form of Lemma S). -/
theorem pt_t223 {B : BSData} {ρ t Ek : ℝ} (H : PtHyp B ρ t Ek) (hQ : QLink QHair) :
    dT223 B ρ t ≤ √(2 * QHair.R_ratio * D28pL * Ek
        * (dRamp B ρ 2 t / Real.log 2
          + 2 * √(dRamp B ρ 2 t * (2 * dRamp B ρ 3 t + QHair.L_max ^ 2 / 2 * dRamp B ρ 2 t))))
      * √(dRamp B ρ 3 t) := by
  have hab := log28_lt_log56.le
  have hz2 := z_cont H.hv (k := 2) (by norm_num)
  have hz3 := z_cont H.hv (k := 3) (by norm_num)
  have hXc : ContinuousOn (XiT B ρ t) (Icc (Real.log 28) (Real.log 56)) :=
    (XiT_contDiff B ρ t).continuous.continuousOn
  have eA : (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2) = dRamp B ρ 2 t := rfl
  have eC : (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 3 t s ^ 2) = dRamp B ρ 3 t := rfl
  have h4 : (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 4)
      ≤ 2 * QHair.R_ratio * D28pL * Ek
        * ((∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2) / (Real.log 56 - Real.log 28)
          + 2 * √((∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2)
            * (2 * (∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 3 t s ^ 2)
              + QHair.L_max ^ 2 / 2 * ∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 2))) :=
    quartic_pt log28_lt_log56 (fun x _ => XiT_pos B ρ t x) (XiT_contDiff B ρ t) (XiT_L H.hl H.h56 hQ)
      hz2 hz3 (z_deriv H.hv) (P_bound H.hl H.h56 hQ hz2 H.shell)
  rw [log56_sub_log28, eA, eC] at h4
  have i1 : IntervalIntegrable (fun x => XiT B ρ t x * (zU B 2 t x ^ 2) ^ 2) volume (Real.log 28) (Real.log 56) :=
    (hXc.mul ((hz2.pow 2).pow 2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => XiT B ρ t x * zU B 3 t x ^ 2) volume (Real.log 28) (Real.log 56) :=
    (hXc.mul (hz3.pow 2)).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun x => XiT B ρ t x * |zU B 2 t x ^ 2 * zU B 3 t x|) volume
      (Real.log 28) (Real.log 56) :=
    (hXc.mul ((hz2.pow 2).mul hz3).abs).intervalIntegrable_of_Icc hab
  have hcs : (∫ x in Real.log 28..Real.log 56, XiT B ρ t x * |zU B 2 t x ^ 2 * zU B 3 t x|)
      ≤ K6.wl2 (XiT B ρ t) (Real.log 28) (Real.log 56) (fun s => zU B 2 t s ^ 2)
        * K6.wl2 (XiT B ρ t) (Real.log 28) (Real.log 56) (zU B 3 t) :=
    Toolkit.integral_W_abs_mul_le_of_ii hab (fun x _ => (XiT_pos B ρ t x).le) i1 i2 i3
  have eL : dT223 B ρ t = ∫ x in Real.log 28..Real.log 56, XiT B ρ t x * |zU B 2 t x ^ 2 * zU B 3 t x| := by
    unfold dT223
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [XiT, abs_mul, abs_of_nonneg (sq_nonneg (zU B 2 t x))]
  have e4 : K6.wl2 (XiT B ρ t) (Real.log 28) (Real.log 56) (fun s => zU B 2 t s ^ 2)
      = √(∫ s in Real.log 28..Real.log 56, XiT B ρ t s * zU B 2 t s ^ 4) := by
    unfold K6.wl2
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only; ring
  have e3 : K6.wl2 (XiT B ρ t) (Real.log 28) (Real.log 56) (zU B 3 t) = √(dRamp B ρ 3 t) := by
    unfold K6.wl2; rw [eC]
  rw [eL]
  refine hcs.trans ?_
  rw [e4, e3]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)


/-! ### `CubicSpec` -/

/-- **The per-time premises of `CubicSpec`** on `[τρ, σ]` (owed trajectory facts; `cubicHyp_of_inputs` discharges
them from the `Spec` inputs). -/
structure CubicHyp (U : UData) (B : BSData) (ρ τρ σ : ℝ) : Prop where
  frame : ∀ t ∈ Icc τρ σ, 0 < B.lam t ∧ 56 * B.lam t ≤ ρ
  hv : ∀ t ∈ Icc τρ σ, ∀ s ∈ Icc (Real.log 28) (Real.log 56), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s
  shell : ∀ t ∈ Icc τρ σ, (∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * zU B 2 t s ^ 2) ≤ U.Ek 2

theorem ptHyp_of {U : UData} {B : BSData} {ρ τρ σ : ℝ} (H : CubicHyp U B ρ τρ σ) {t : ℝ} (ht : t ∈ Icc τρ σ) :
    PtHyp B ρ t (U.Ek 2) :=
  ⟨(H.frame t ht).1, (H.frame t ht).2, H.hv t ht, H.shell t ht⟩

/-- **Step 4, Lemma S** (`LU:329`): `CubicSpec`. -/
theorem cubicSpec_of {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (hQ : QLink QHair) (hU : U.P = puLit)
    (hR : UReg B ρ τρ σ Sd) (hC : ConvSpec U B ρ τρ σ) (H : CubicHyp U B ρ τρ σ) : CubicSpec U B ρ τρ σ := by
  have hLm : U.P.Lmax = QHair.L_max := by rw [hU]; rfl
  have hRr : U.P.R = QHair.R_ratio := by rw [hU]; rfl
  have hP2 : U.P2 = 2 * QHair.R_ratio * D28pL * U.Ek 2 := by
    show 2 * U.P.R * D28pL * U.Ek 2 = _; rw [hRr]
  have hR0 : (0 : ℝ) ≤ QHair.R_ratio := by rw [R_ratio_eq]; norm_num
  have hEk0 : 0 ≤ U.Ek 2 := Ek_nonneg_of (ptHyp_of H ⟨le_rfl, hR.le⟩)
  have hP0 : 0 ≤ U.P2 := by
    rw [hP2]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR0) (le_trans zero_le_one D28pL_ge_one)) hEk0
  have hJG : 2 * U.X3 + QHair.L_max ^ 2 / 2 * U.JF ≤ U.JG := by
    show _ ≤ 2 * (U.X3 + U.P.Lmax ^ 2 * U.JF / 4); rw [hLm]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : ∀ τ ∈ Icc τρ σ, Icc τρ τ ⊆ Icc τρ σ := fun τ hτ => Icc_subset_Icc le_rfl hτ.2
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · refine time_s33 (A := dRamp B ρ 2) (C := dRamp B ρ 3) (d := dS33 B ρ) (L := QHair.L_max) hτ.1
      ((hR.ramp_cont 2 (by norm_num)).mono (hsub τ hτ)) ((hR.ramp_cont 3 (by norm_num)).mono (hsub τ hτ))
      (hR.s33_cont.mono (hsub τ hτ))
      (fun t ht => hR.ramp_nonneg 2 (by norm_num) t (hsub τ hτ ht))
      (fun t ht => hR.ramp_nonneg 3 (by norm_num) t (hsub τ hτ ht)) hP0 hl2
      (hC.rampE τ hτ 2 (by norm_num)) (hC.ramp3X τ hτ) hJG (fun t ht => ?_)
    rw [hP2]
    exact pt_s33 (ptHyp_of H (hsub τ hτ ht)) hQ
  · refine time_t223 (A := dRamp B ρ 2) (C := dRamp B ρ 3) (d := dT223 B ρ) (L := QHair.L_max) hτ.1
      ((hR.ramp_cont 2 (by norm_num)).mono (hsub τ hτ)) ((hR.ramp_cont 3 (by norm_num)).mono (hsub τ hτ))
      (hR.t223_cont.mono (hsub τ hτ))
      (fun t ht => hR.ramp_nonneg 2 (by norm_num) t (hsub τ hτ ht))
      (fun t ht => hR.ramp_nonneg 3 (by norm_num) t (hsub τ hτ ht)) hP0 hl2
      (hC.rampE τ hτ 2 (by norm_num)) (hC.ramp3X τ hτ) hJG (fun t ht => ?_)
    have h := pt_t223 (ptHyp_of H (hsub τ hτ ht)) hQ
    rw [← hP2] at h
    exact h

/-! ### Discharging `CubicHyp` from the `Spec` inputs -/

/-- `CubicHyp` from the `Spec` inputs on `[τ₁, σ]`, the (A) bound `E^A_2 ≤ Ê_2`, `T_deltaU 2 ≤ δU_2`, and the launch
geometry `56λ(τρ) ≤ ρ` (`λ` is antitone, `Spec.lam_antitoneOn`). -/
theorem cubicHyp_of_inputs {U : UData} {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) (hτρ : B.τ₁ ≤ τρ) (h56 : 56 * B.lam τρ ≤ ρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, energyA (B.vA t) 2 ≤ U.Eh 2) (hdU : T_deltaU 2 ≤ U.P.dU 2) :
    CubicHyp U B ρ τρ σ := by
  have hmem : ∀ t ∈ Icc τρ σ, t ∈ Icc B.τ₁ σ := fun t ht => ⟨hτρ.trans ht.1, ht.2⟩
  refine ⟨fun t ht => ⟨hpos t (hmem t ht), ?_⟩, fun t ht s hs => ?_, fun t ht => ?_⟩
  · have hle : B.lam t ≤ B.lam τρ :=
      lam_antitoneOn hF hpos hab ⟨hτρ, ht.1.trans ht.2⟩ (hmem t ht) ht.1
    linarith
  · have htB := hmem t ht
    have hl := hpos t htB
    have hle := lam_le_lam1 hF hpos hab htB
    have hYm : 700 ≤ B.Ymax t := by
      unfold BSData.Ymax
      rw [le_div_iff₀ hl]
      linarith
    have hsI : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) :=
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
       lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by linarith))⟩
    have key : ∀ k : ℕ, ContDiffAt ℝ k (fun s => B.v t (Real.exp s)) s := fun k =>
      ((PUE.vsl_contDiffOn hpos hsm htB).contDiffAt (isOpen_Ioo.mem_nhds hsI)).of_le (by exact_mod_cast le_top)
    exact_mod_cast key 3
  · exact ConvGeom.shell_v_le_Ek hF hpos hab hαm hsm (hmem t ht) (hEh t (hmem t ht)) hdU

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.cubicSpec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubicSpec_of
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Cubic.cubicHyp_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubicHyp_of_inputs

end CWFlow.Hairclip.Step3.LemmaU.PU.Cubic
