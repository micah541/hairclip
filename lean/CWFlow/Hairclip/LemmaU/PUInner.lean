import CWFlow.Hairclip.LemmaU.PUInnerPt
import CWFlow.Hairclip.LemmaU.PUOuterPt

/-!
# Lemma U, M6a (3/3): `InnerSpec` at `puTerms` (`PUInner`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_W3/`. Steps 3–5 (`LU:320–331`) integrated over the inner ramp:
`qI_j + rIn_j ≤ colD_j + footD_j + cubD_j` at every time of `(τρ, σ)`, from the pointwise `OC.innerPt_le`.

* `XIn ≡ 0` for `s ≥ ln 56` (`(η²)^{(l)} = 0`, `l ≥ 1`), so `qI` lives on `[ln 28, ln 56]`; if the `qI` integrand is
  not integrable, `qI = 0` and the bound still holds (the `max(·, 0)` form of `innerPt_le`).
* `colD + cubD = ∫_{ln28}^{ln56} εΘφ·innerRhs_j` at `U.P = puLit`; the foot term of `rIn` is `footD` (`P.footw = U.P.footw`).

Per-time hypotheses `InnerPtHyp`: frame (`0 < λ₁`, `0 < λ ≤ λ₁`, `56λ ≤ ρ`), `C³` of the slice on `[ln 28, ln 56]`, and the
inner box at each `s ∈ (ln 28, ln 56)` (`V` smooth near `s`, `|V| ≤ 11/100`, `|V'| ≤ 52/100`, `|U₁| ≤ 1/80`,
`|z₀| ≤ 11/100`, `|z₁| ≤ 267/500`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.OC

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

/-- The per-time hypotheses of the inner step. -/
structure InnerPtHyp (B : BSData) (ρ t : ℝ) : Prop where
  h1 : 0 < B.lam1
  hl : 0 < B.lam t
  hle : B.lam t ≤ B.lam1
  hρ56 : 56 * B.lam t ≤ ρ
  hv : ∀ s ∈ Icc (Real.log 28) (Real.log 56), ContDiffAt ℝ 3 (fun s => B.v t (Real.exp s)) s
  box : ∀ s ∈ Ioo (Real.log 28) (Real.log 56), ∃ I : Set ℝ, IsOpen I ∧ s ∈ I ∧
    ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I ∧ |SA.D1.Vsl B t s| ≤ 11 / 100 ∧ |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100 ∧
    |U1s B t s| ≤ 1 / 80 ∧ |zU B 0 t s| ≤ 11 / 100 ∧ |zU B 1 t s| ≤ 267 / 500

/-! ### Kernel regularity on the inner ramp -/

theorem contDiff_etaP : ContDiff ℝ ∞ etaP := by
  show ContDiff ℝ ∞ (fun s => uS ((s - Real.log 28) / Real.log 2)); unfold uS; fun_prop

theorem ThPhiIn_eq (w : ℝ) : ThPhiIn w gU = ThPhi (w + Real.log 56) := by
  rw [ThPhi_eq_ThPhiIn, add_sub_cancel_right]

theorem contDiff_XiIn (w : ℝ) : ContDiff ℝ ∞ (XiIn w gU) := by
  show ContDiff ℝ ∞ (fun s => Real.exp (-(4 * s)) * ThPhiIn w gU s)
  rw [ThPhiIn_eq]
  exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-(4 * s))).mul (contDiff_ThPhi _)

theorem XiIn_pos (w s : ℝ) : 0 < XiIn w gU s := by
  show 0 < Real.exp (-(4 * s)) * ThPhiIn w gU s
  rw [ThPhiIn_eq]; exact mul_pos (Real.exp_pos _) (ThPhi_pos _ _)

theorem continuous_LIn (w : ℝ) : Continuous (LIn w gU) := by
  have h := contDiff_XiIn w
  show Continuous fun s => deriv (XiIn w gU) s / XiIn w gU s
  exact (h.continuous_deriv (by simp)).div h.continuous fun s => (XiIn_pos w s).ne'

theorem continuous_rhoIn (w : ℝ) : Continuous (rhoIn w gU) := by
  have h : ContDiff ℝ ∞ etaSqP := by
    show ContDiff ℝ ∞ (fun s => etaP s ^ 2); exact contDiff_etaP.pow 2
  show Continuous fun s => (iteratedDeriv 2 etaSqP s + 2 * LIn w gU s * deriv etaSqP s) / 2
  exact ((h.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.2 le_top)).add
    ((continuous_const.mul (continuous_LIn w)).mul (h.continuous_deriv (by simp)))).div_const 2

theorem continuous_cetaIn (w : ℝ) : Continuous (cetaIn w gU) := by
  have h := contDiff_etaP
  show Continuous fun s => LIn w gU s * etaP s * deriv etaP s + deriv etaP s ^ 2 + etaP s * iteratedDeriv 2 etaP s
  have d := h.continuous_deriv (by simp)
  exact (((continuous_LIn w).mul h.continuous).mul d).add (d.pow 2) |>.add
    (h.continuous.mul (h.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.2 le_top)))

/-! ### Support of `XIn` and the `rIn` integrands -/

theorem XIn_zero_of_ge {B : BSData} {ρ t s : ℝ} (hs : Real.log 56 ≤ s) : ∀ m ≤ 3, XIn B ρ t m s = 0 := by
  intro m hm
  unfold XIn remEtaJ
  rw [sum_Icc_zero_of hm fun l hl1 hl3 => by rw [(etaSqJ_of_ge56 hs).2 l hl1 hl3]; ring, mul_zero]

/-- `rIn` integrand 1: `εΘφ|ρ̂_in|z_j²`. -/
def f1I (B : BSData) (ρ : ℝ) (j : ℕ) (t s : ℝ) : ℝ :=
  epsU s * thPhi B ρ t s * |rhoIn (sRho B ρ t - Real.log 56) gU s| * zU B j t s ^ 2

/-- `rIn` integrand 3: `εΘφ|c_η||z₂|³`. -/
def f3I (B : BSData) (ρ t s : ℝ) : ℝ :=
  epsU s * thPhi B ρ t s * |cetaIn (sRho B ρ t - Real.log 56) gU s| * |zU B 2 t s| ^ 3

theorem rInPU_eq (P : PUConsts) (B : BSData) (ρ t : ℝ) {j : ℕ} (hj : j < 3) :
    rInPU P B ρ j t = YnL j * (∫ s in Real.log 28..Real.log 56, f1I B ρ j t s) + P.footw j * dRamp B ρ 2 t
      + wmI j * (∫ s in Real.log 28..Real.log 56, f3I B ρ t s) := by
  interval_cases j <;> simp [rInPU, wmI, f1I, f3I]

/-! ### The inner step at one time -/

theorem innerPart_le {U : UData} {B : BSData} {ρ t : ℝ} {j : ℕ} (hj : j < 3) (H : InnerPtHyp B ρ t)
    (hQ : QLink QHair) (hN : NumUHair QHair) (hU : U.P = puLit) (P : PUConsts) (hPf : P.footw = U.P.footw) :
    qGen B j t (XIn B ρ t) + rInPU P B ρ j t ≤ colD U B ρ j t + footD U B ρ j t + cubD U B ρ j t := by
  have hlm : Real.log 28 < Real.log 56 := Real.log_lt_log (by norm_num) (by norm_num)
  have hmb : Real.log 56 ≤ supTop B t := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ H.hl]; nlinarith [H.hle, H.hl]
  have hlb : Real.log 28 ≤ supTop B t := hlm.le.trans hmb
  have cz : ∀ k ≤ 3, ContinuousOn (zU B k t) (Icc (Real.log 28) (Real.log 56)) := fun k hk s hs =>
    (sDer_continuousAt hk (H.hv s hs)).continuousWithinAt
  have cT : ContinuousOn (fun s => epsU s * thPhi B ρ t s) (Icc (Real.log 28) (Real.log 56)) :=
    (continuous_epsU.mul (continuous_thPhi B ρ t)).continuousOn
  have g : ∀ k ≤ 3, IntervalIntegrable (fun s => epsU s * thPhi B ρ t s * zU B k t s ^ 2) volume (Real.log 28) (Real.log 56) :=
    fun k hk => (cT.mul ((cz k hk).pow 2)).intervalIntegrable_of_Icc hlm.le
  have a2 : ContinuousOn (fun s => |zU B 2 t s|) (Icc (Real.log 28) (Real.log 56)) := continuous_abs.comp_continuousOn (cz 2 (by norm_num))
  have a3 : ContinuousOn (fun s => |zU B 3 t s|) (Icc (Real.log 28) (Real.log 56)) := continuous_abs.comp_continuousOn (cz 3 (by norm_num))
  have g3 : IntervalIntegrable (fun s => epsU s * thPhi B ρ t s * |zU B 2 t s| ^ 3) volume (Real.log 28) (Real.log 56) :=
    (cT.mul (a2.pow 3)).intervalIntegrable_of_Icc hlm.le
  have g23 : IntervalIntegrable (fun s => epsU s * thPhi B ρ t s * (zU B 2 t s ^ 2 * |zU B 3 t s|)) volume (Real.log 28) (Real.log 56) :=
    (cT.mul (((cz 2 (by norm_num)).pow 2).mul a3)).intervalIntegrable_of_Icc hlm.le
  have i1 : IntervalIntegrable (f1I B ρ j t) volume (Real.log 28) (Real.log 56) :=
    ((cT.mul (continuous_abs.comp (continuous_rhoIn _)).continuousOn).mul
      ((cz j (by omega)).pow 2)).intervalIntegrable_of_Icc hlm.le
  have i3 : IntervalIntegrable (f3I B ρ t) volume (Real.log 28) (Real.log 56) :=
    ((cT.mul (continuous_abs.comp (continuous_cetaIn _)).continuousOn).mul (a2.pow 3)).intervalIntegrable_of_Icc hlm.le
  set F := fun s => epsU s * thPhi B ρ t s * innerRhs j B t s with hF
  -- the right-hand side as one integral
  have hR : colD U B ρ j t + cubD U B ρ j t = ∫ s in (Real.log 28)..(Real.log 56), F s := by
    interval_cases j
    · have e : F = fun s => lit_K_00 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_01 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2) := by
        funext s; simp only [hF, innerRhs]; ring
      rw [e, intervalIntegral.integral_add ((g 0 (by norm_num)).const_mul _) ((g 1 (by norm_num)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp [colD, cubD, hU, puLit, dRamp]
    · have e : F = fun s => lit_K_10 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_11 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2)
          + lit_K_12 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2)
          + lit_K_13 * (epsU s * thPhi B ρ t s * zU B 3 t s ^ 2) := by
        funext s; simp only [hF, innerRhs]; ring
      rw [e, intervalIntegral.integral_add (((g 0 (by norm_num)).const_mul _).add ((g 1 (by norm_num)).const_mul _)
          |>.add ((g 2 (by norm_num)).const_mul _)) ((g 3 (by norm_num)).const_mul _),
        intervalIntegral.integral_add (((g 0 (by norm_num)).const_mul _).add ((g 1 (by norm_num)).const_mul _))
          ((g 2 (by norm_num)).const_mul _),
        intervalIntegral.integral_add ((g 0 (by norm_num)).const_mul _) ((g 1 (by norm_num)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp [colD, cubD, hU, puLit, dRamp]
    · have e : F = fun s => lit_K_20 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_21 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2)
          + lit_K_22 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2)
          + lit_K_23 * (epsU s * thPhi B ρ t s * zU B 3 t s ^ 2)
          + lit_c33 * (epsU s * thPhi B ρ t s * |zU B 2 t s| ^ 3)
          + lit_c223 * (epsU s * thPhi B ρ t s * (zU B 2 t s ^ 2 * |zU B 3 t s|)) := by
        funext s; simp only [hF, innerRhs]; ring
      have j0 := (g 0 (by norm_num)).const_mul lit_K_20
      have j1 := (g 1 (by norm_num)).const_mul lit_K_21
      have j2 := (g 2 (by norm_num)).const_mul lit_K_22
      have j3 := (g 3 (by norm_num)).const_mul lit_K_23
      have j4 := g3.const_mul lit_c33
      have j5 := g23.const_mul lit_c223
      rw [e, intervalIntegral.integral_add ((((j0.add j1).add j2).add j3).add j4) j5,
        intervalIntegral.integral_add (((j0.add j1).add j2).add j3) j4,
        intervalIntegral.integral_add ((j0.add j1).add j2) j3,
        intervalIntegral.integral_add (j0.add j1) j2, intervalIntegral.integral_add j0 j1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp [colD, cubD, hU, puLit, dRamp, dS33, dT223]
      ring
  have hFt : footD U B ρ j t = P.footw j * dRamp B ρ 2 t := by
    rw [hPf]
    rcases j with _ | j
    · simp [footD, hU, puLit]
    · rfl
  have iF : IntervalIntegrable F volume (Real.log 28) (Real.log 56) := by
    interval_cases j
    · have : F = fun s => lit_K_00 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_01 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2) := by
        funext s; simp only [hF, innerRhs]; ring
      rw [this]; exact ((g 0 (by norm_num)).const_mul _).add ((g 1 (by norm_num)).const_mul _)
    · have : F = fun s => lit_K_10 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_11 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2)
          + lit_K_12 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2)
          + lit_K_13 * (epsU s * thPhi B ρ t s * zU B 3 t s ^ 2) := by
        funext s; simp only [hF, innerRhs]; ring
      rw [this]; exact ((((g 0 (by norm_num)).const_mul _).add ((g 1 (by norm_num)).const_mul _)).add
        ((g 2 (by norm_num)).const_mul _)).add ((g 3 (by norm_num)).const_mul _)
    · have : F = fun s => lit_K_20 * (epsU s * thPhi B ρ t s * zU B 0 t s ^ 2)
          + lit_K_21 * (epsU s * thPhi B ρ t s * zU B 1 t s ^ 2)
          + lit_K_22 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2)
          + lit_K_23 * (epsU s * thPhi B ρ t s * zU B 3 t s ^ 2)
          + lit_c33 * (epsU s * thPhi B ρ t s * |zU B 2 t s| ^ 3)
          + lit_c223 * (epsU s * thPhi B ρ t s * (zU B 2 t s ^ 2 * |zU B 3 t s|)) := by
        funext s; simp only [hF, innerRhs]; ring
      rw [this]; exact (((((((g 0 (by norm_num)).const_mul _).add ((g 1 (by norm_num)).const_mul _)).add
        ((g 2 (by norm_num)).const_mul _)).add ((g 3 (by norm_num)).const_mul _)).add (g3.const_mul _)).add
        (g23.const_mul _))
  have iR : IntervalIntegrable (fun s => YnL j * f1I B ρ j t s + wmI j * f3I B ρ t s) volume (Real.log 28) (Real.log 56) :=
    (i1.const_mul _).add (i3.const_mul _)
  have eR : YnL j * (∫ s in (Real.log 28)..(Real.log 56), f1I B ρ j t s) + wmI j * (∫ s in (Real.log 28)..(Real.log 56), f3I B ρ t s)
      = ∫ s in (Real.log 28)..(Real.log 56), (YnL j * f1I B ρ j t s + wmI j * f3I B ρ t s) := by
    rw [intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  set C := fun s => czSum j (epsU s) (fun m => XIn B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
    with hC
  have pt : ∀ s ∈ Ioo (Real.log 28) (Real.log 56), max (C s) 0 + (YnL j * f1I B ρ j t s + wmI j * f3I B ρ t s) ≤ F s := by
    intro s hs
    obtain ⟨I, hI, hsI, hV, hV0, hV1, hU0, hz0, hz1⟩ := H.box s hs
    have := innerPt_le hj H.h1 H.hl H.hle H.hρ56 hQ hN hs hI hsI hV hV0 hV1 hU0 hz0 hz1
    simp only [hC, hF, f1I, f3I]
    linarith
  have hq : qGen B j t (XIn B ρ t) = ∫ s in (Real.log 28)..(supTop B t), C s := rfl
  rw [rInPU_eq P B ρ t hj, hq, hFt]
  suffices h : (∫ s in (Real.log 28)..(supTop B t), C s) + (YnL j * (∫ s in (Real.log 28)..(Real.log 56), f1I B ρ j t s) + wmI j * (∫ s in (Real.log 28)..(Real.log 56), f3I B ρ t s))
      ≤ ∫ s in (Real.log 28)..(Real.log 56), F s by linarith [hR]
  rw [eR]
  by_cases hI : IntervalIntegrable C volume (Real.log 28) (supTop B t)
  · have hIlm : IntervalIntegrable C volume (Real.log 28) (Real.log 56) := hI.mono_set (by
      rw [uIcc_of_le hlm.le, uIcc_of_le hlb]; exact Icc_subset_Icc le_rfl hmb)
    have hImb : IntervalIntegrable C volume (Real.log 56) (supTop B t) := hI.mono_set (by
      rw [uIcc_of_le hmb, uIcc_of_le hlb]; exact Icc_subset_Icc hlm.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hIlm hImb]
    have z0 : ∫ s in (Real.log 56)..(supTop B t), C s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
        rw [uIcc_of_le hmb] at hs
        exact czSum_zero (XIn_zero_of_ge hs.1)]
      simp
    rw [z0, add_zero, ← intervalIntegral.integral_add hIlm iR]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hlm.le (hIlm.add iR) iF fun s hs => ?_
    have := pt s hs
    have := le_max_left (C s) 0
    linarith
  · rw [intervalIntegral.integral_undef hI, zero_add]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hlm.le iR iF fun s hs => ?_
    have := pt s hs
    have := le_max_right (C s) 0
    linarith

/-- The per-time hypotheses on `(τρ, σ)`. -/
def InnerHyps (B : BSData) (ρ τρ σ : ℝ) : Prop := ∀ t ∈ Ioo τρ σ, InnerPtHyp B ρ t

/-- **`InnerSpec` (M6a, Steps 3–5)** at `puTerms`, for `U.P = puLit` and `P.footw = U.P.footw`. -/
theorem innerSpec_puTerms {U : UData} {B : BSData} {ρ τρ σ : ℝ} {j : ℕ} (hj : j < 3)
    (hQ : QLink QHair) (hN : NumUHair QHair) (hU : U.P = puLit) (P : PUConsts) (hPf : P.footw = U.P.footw)
    (H : InnerHyps B ρ τρ σ) (cθ : ℝ) : InnerSpec U B ρ τρ σ (puTerms P B ρ cθ) j :=
  fun t ht => innerPart_le hj (H t ht) hQ hN hU P hPf

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.OC.innerSpec_puTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms innerSpec_puTerms

end CWFlow.Hairclip.Step3.LemmaU.PU.OC
