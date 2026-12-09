import CWFlow.Hairclip.Flux3.K0
import CWFlow.Hairclip.EI2.NlowD
import CWFlow.Hairclip.EI2.Common

/-!
# W1C F6: flux lemma v2 (b), one time — `k2_of_pt : k2_of_pt_statement`

`flux2_lemma_v44.tex` Lemma `F:lem:flux` (b) and Table `F:tab:X` (`flux2_coef.py:342–350`), no integration by
parts: `|K₂^OR| ≤ ‖D₂v‖_W ‖X₂‖_W` (Cauchy–Schwarz), `X₂ = orRest + ζN_low′`.

* `‖D₂v‖_W ≤ N₄ + 𝔞₃N₃ + 𝔞₂N₂ + 𝔞₁N₁ + 𝔞₀N₀` from `D₂v = ζg⁗ + Σ coefD2 i · g^{(i)}` (Leibniz, off `B`) and `ζ ≤ 1`.
* `|X₂| ≤ Xrow` off `B`, pointwise, row by row of Table `F:tab:X`: `orRest = JK₄ + J′K₃ + k²K₂ + C_eff ζ′g + ζEw`
  (`K0.Qf_identity`'s ingredients), `N_low′ = NlowD` (`EI2.hasDerivAt_NlowD`, 12 monomials), `|g′| ≤ s₁`,
  `|g″| ≤ s₂ = s2OR`, `|E₀c| ≤ B₀|w| + B₁|g|` (`EI2.abs_E0c_le`). Grouped by `|g‴|, |g″|, |g′|, |g|, |w|` the
  coefficients are exactly `x3form` and the rows of `Xform`, plus `d₁₁₀s₂|g″|`.
* Integrability: every integrand is a.e.-strongly measurable on `OR` and bounded off the finite set `B`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Flux2 CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6.NumK6

namespace K2

open K0

/-! ### Generic integrability and norm tools on `OR` -/

/-- A function a.e.-strongly measurable on `OR` and bounded there off a finite set is interval integrable. -/
theorem ii_of_aesm_bdd {h : ℝ → ℝ} {M : ℝ} (hm : AEStronglyMeasurable h (volume.restrict IOR)) (Bs : Finset ℝ)
    (hb : ∀ x ∈ IOR, x ∉ Bs → |h x| ≤ M) : IntervalIntegrable h volume xOR0 xOR1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOR]
  have hB : ∀ᵐ x ∂(volume.restrict IOR), x ∉ (Bs : Set ℝ) :=
    ae_restrict_of_ae (Bs.finite_toSet.countable.ae_notMem volume)
  refine ⟨hm, HasFiniteIntegral.restrict_of_bounded (C := M) measure_Icc_lt_top ?_⟩
  filter_upwards [hB, ae_restrict_mem measurableSet_Icc] with x hxB hx
  rw [Real.norm_eq_abs]
  exact hb x hx (by simpa using hxB)

theorem aesm_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f IOR) : AEStronglyMeasurable f (volume.restrict IOR) :=
  hf.aestronglyMeasurable measurableSet_Icc

/-- `‖f‖_W ≤ ‖g‖_W` from `|f| ≤ |g|` on `OR` off a finite set. -/
theorem wl2_le_of_abs_le_off {f g : ℝ → ℝ} (Bs : Finset ℝ) (hfg : ∀ x ∈ IOR, x ∉ Bs → |f x| ≤ |g x|)
    (hf : IntervalIntegrable (fun x => wW x * f x ^ 2) volume xOR0 xOR1)
    (hg : IntervalIntegrable (fun x => wW x * g x ^ 2) volume xOR0 xOR1) :
    wl2 wW xOR0 xOR1 f ≤ wl2 wW xOR0 xOR1 g := by
  unfold wl2
  refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_ae_restrict hOR hf hg ?_)
  have hB : ∀ᵐ x ∂(volume.restrict IOR), x ∉ (Bs : Set ℝ) :=
    ae_restrict_of_ae (Bs.finite_toSet.countable.ae_notMem volume)
  filter_upwards [hB, ae_restrict_mem measurableSet_Icc] with x hxB hx
  have h1 := hfg x hx (by simpa using hxB)
  have h2 : f x ^ 2 ≤ g x ^ 2 := by
    rw [← sq_abs (f x), ← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_left h2 (wW_pos x).le

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {FC : Flux2Consts} {α a b : ℝ} {w : ℝ → ℝ}

/-! ### `s₂` -/

theorem s2_props (hr : EIReg D B w) :
    (∀ x ∈ IOR, |gj w 2 x| ≤ U1P.s2OR w) ∧ 0 ≤ U1P.s2OR w := by
  have c := (cont_gj hr (j := 2) (by norm_num)).abs
  have hbdd : BddAbove ((fun x => |gj w 2 x|) '' IOR) := (isCompact_Icc.image_of_continuousOn c).bddAbove
  have h1 : ∀ x ∈ IOR, |gj w 2 x| ≤ U1P.s2OR w := fun x hx =>
    le_csSup hbdd (mem_image_of_mem _ hx)
  exact ⟨h1, (abs_nonneg _).trans (h1 xOR0 ⟨le_rfl, hOR⟩)⟩

/-! ### `orRest` in `J`-form, and its row bound -/

theorem orRest_eq (x : ℝ) :
    orRest S D α a b w x
      = Jf S D α w x * K4 w x + Jpf S D α w x * K3 w x
        + S.k x ^ 2 * (2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x)
        + Cef S D α a b w x * zj 1 x * gj w 0 x + zeta x * Ef S D α a b w x * w x := by
  unfold orRest commG commL1 K3 K4 Jf Jpf Cef Ef
  ring

/-- The row majorant of `orRest` (Table `F:tab:X`, the non-`N_low` rows). -/
def Orow (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + FSL.t_c) * 4 * FSL.z1 * |gj w 3 x| + (1 + FSL.t_c) * 6 * FSL.z2 * |gj w 2 x|
    + (1 + FSL.t_c) * 4 * FSL.z3 * |gj w 1 x| + FSL.X0lin * |gj w 0 x|
    + c1F * (3 * FSL.z1 * |gj w 2 x| + 3 * FSL.z2 * |gj w 1 x| + FSL.z3 * |gj w 0 x|)
    + FSL.k2 * (2 * FSL.z1 * |gj w 1 x| + FSL.z2 * |gj w 0 x|)
    + (FSL.c0p + 2 * 1e-6 * FSL.t_EA1) * |w x|

theorem lits2_nonneg : 0 ≤ FSL.t_c ∧ 0 ≤ FSL.z1 ∧ 0 ≤ FSL.z2 ∧ 0 ≤ FSL.z3 ∧ 0 ≤ FSL.X0lin ∧ 0 ≤ c1F ∧
    0 ≤ FSL.k2 ∧ 0 ≤ FSL.fa0 ∧ 0 ≤ FSL.fa1 ∧ 0 ≤ FSL.fa2 ∧ 0 ≤ FSL.fa3 ∧
    0 ≤ FSL.t_d010_a ∧ 0 ≤ FSL.t_d010_b ∧ 0 ≤ FSL.t_d100_a ∧ 0 ≤ FSL.t_d100_b ∧ 0 ≤ FSL.t_d200_a ∧
    0 ≤ FSL.t_d200_b ∧ 0 ≤ FSL.t_d110_a ∧ 0 ≤ FSL.t_d110_b ∧ 0 ≤ FSL.t_d300_a ∧ 0 ≤ FSL.t_d300_b ∧
    0 ≤ FSL.t_B0 ∧ 0 ≤ FSL.t_B1 := by
  unfold FSL.t_c FSL.z1 FSL.z2 FSL.z3 FSL.X0lin c1F FSL.t_c_a FSL.t_c_b s1F FSL.k2 FSL.fa0 FSL.fa1 FSL.fa2 FSL.fa3
    FSL.t_d010_a FSL.t_d010_b FSL.t_d100_a FSL.t_d100_b FSL.t_d200_a FSL.t_d200_b FSL.t_d110_a FSL.t_d110_b
    FSL.t_d300_a FSL.t_d300_b FSL.t_B0 FSL.t_B1
  norm_num

theorem orRest_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |orRest S D α a b w x| ≤ Orow S w x := by
  obtain ⟨hJ1, hJp⟩ := J_range hS hP hx
  obtain ⟨htc, hz1n, hz2n, hz3n, -, hc1n, hk2n, -⟩ := lits2_nonneg
  have hJ : |Jf S D α w x| ≤ 1 + FSL.t_c := by
    have := abs_add_le (Jf S D α w x - 1) 1; simp at this; linarith
  have hJ0 : (0 : ℝ) ≤ 1 + FSL.t_c := by linarith
  have z1 := hS.z1 x hx; have z2 := hS.z2 x hx; have z3 := hS.z3 x hx
  have hk := hS.k2 x hx
  have hX := hS.X0lin x hx _ (mT_bound hS hP hx)
  have hE : |Ef S D α a b w x| ≤ FSL.c0p + 2 * 1e-6 * FSL.t_EA1 := by
    unfold Ef
    have h1 : |c0x' S x| ≤ FSL.c0p := by rw [EI.c0x'_eq]; exact hS.c0p x hx
    exact (abs_add_le _ _).trans (add_le_add h1 (EAB_bound hS hP hx))
  have hzeta := EIMod.abs_zeta_le x
  have e : orRest S D α a b w x
      = Jf S D α w x * (4 * zj 1 x * gj w 3 x) + Jf S D α w x * (6 * zj 2 x * gj w 2 x)
        + Jf S D α w x * (4 * zj 3 x * gj w 1 x)
        + (Jf S D α w x * zj 4 x + (ccH S x - (a * Qu S D α w x + b * Cu S D α w x)) * zj 1 x) * gj w 0 x
        + Jpf S D α w x * (3 * zj 1 x * gj w 2 x + 3 * zj 2 x * gj w 1 x + zj 3 x * gj w 0 x)
        + S.k x ^ 2 * (2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x) + zeta x * Ef S D α a b w x * w x := by
    rw [orRest_eq]; unfold K4 K3 Cef; ring
  rw [e]
  have t1 : |Jf S D α w x * (4 * zj 1 x * gj w 3 x)| ≤ (1 + FSL.t_c) * 4 * FSL.z1 * |gj w 3 x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := mul_le_mul hJ (mul_le_mul_of_nonneg_left z1 (by norm_num : (0:ℝ) ≤ 4)) (by positivity) hJ0
    nlinarith [abs_nonneg (gj w 3 x)]
  have t2 : |Jf S D α w x * (6 * zj 2 x * gj w 2 x)| ≤ (1 + FSL.t_c) * 6 * FSL.z2 * |gj w 2 x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := mul_le_mul hJ (mul_le_mul_of_nonneg_left z2 (by norm_num : (0:ℝ) ≤ 6)) (by positivity) hJ0
    nlinarith [abs_nonneg (gj w 2 x)]
  have t3 : |Jf S D α w x * (4 * zj 3 x * gj w 1 x)| ≤ (1 + FSL.t_c) * 4 * FSL.z3 * |gj w 1 x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := mul_le_mul hJ (mul_le_mul_of_nonneg_left z3 (by norm_num : (0:ℝ) ≤ 4)) (by positivity) hJ0
    nlinarith [abs_nonneg (gj w 1 x)]
  have t4 : |(Jf S D α w x * zj 4 x + (ccH S x - (a * Qu S D α w x + b * Cu S D α w x)) * zj 1 x) * gj w 0 x|
      ≤ FSL.X0lin * |gj w 0 x| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |Jf S D α w x * zj 4 x + (ccH S x - (a * Qu S D α w x + b * Cu S D α w x)) * zj 1 x|
        ≤ |Jf S D α w x| * |zj 4 x| + |(ccH S x - (a * Qu S D α w x + b * Cu S D α w x)) * zj 1 x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + FSL.t_c) * |zj 4 x| + |(ccH S x - (a * Qu S D α w x + b * Cu S D α w x)) * zj 1 x| := by
          gcongr
      _ ≤ FSL.X0lin := hX
  have t5 : |Jpf S D α w x * (3 * zj 1 x * gj w 2 x + 3 * zj 2 x * gj w 1 x + zj 3 x * gj w 0 x)|
      ≤ c1F * (3 * FSL.z1 * |gj w 2 x| + 3 * FSL.z2 * |gj w 1 x| + FSL.z3 * |gj w 0 x|) := by
    rw [abs_mul]
    refine mul_le_mul hJp ?_ (abs_nonneg _) hc1n
    have s1 := abs_add_le (3 * zj 1 x * gj w 2 x + 3 * zj 2 x * gj w 1 x) (zj 3 x * gj w 0 x)
    have s2 := abs_add_le (3 * zj 1 x * gj w 2 x) (3 * zj 2 x * gj w 1 x)
    have e1 : |3 * zj 1 x * gj w 2 x| = 3 * |zj 1 x| * |gj w 2 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have e2 : |3 * zj 2 x * gj w 1 x| = 3 * |zj 2 x| * |gj w 1 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have e3 : |zj 3 x * gj w 0 x| = |zj 3 x| * |gj w 0 x| := abs_mul _ _
    have b1 : 3 * |zj 1 x| * |gj w 2 x| ≤ 3 * FSL.z1 * |gj w 2 x| := by gcongr
    have b2 : 3 * |zj 2 x| * |gj w 1 x| ≤ 3 * FSL.z2 * |gj w 1 x| := by gcongr
    have b3 : |zj 3 x| * |gj w 0 x| ≤ FSL.z3 * |gj w 0 x| := by gcongr
    linarith
  have t6 : |S.k x ^ 2 * (2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x)|
      ≤ FSL.k2 * (2 * FSL.z1 * |gj w 1 x| + FSL.z2 * |gj w 0 x|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul hk ?_ (abs_nonneg _) hk2n
    have s1 := abs_add_le (2 * zj 1 x * gj w 1 x) (zj 2 x * gj w 0 x)
    have e1 : |2 * zj 1 x * gj w 1 x| = 2 * |zj 1 x| * |gj w 1 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have e2 : |zj 2 x * gj w 0 x| = |zj 2 x| * |gj w 0 x| := abs_mul _ _
    have b1 : 2 * |zj 1 x| * |gj w 1 x| ≤ 2 * FSL.z1 * |gj w 1 x| := by gcongr
    have b2 : |zj 2 x| * |gj w 0 x| ≤ FSL.z2 * |gj w 0 x| := by gcongr
    linarith
  have t7 : |zeta x * Ef S D α a b w x * w x| ≤ (FSL.c0p + 2 * 1e-6 * FSL.t_EA1) * |w x| := by
    rw [abs_mul, abs_mul]
    calc |zeta x| * |Ef S D α a b w x| * |w x| ≤ 1 * (FSL.c0p + 2 * 1e-6 * FSL.t_EA1) * |w x| := by gcongr
      _ = _ := by ring
  unfold Orow
  refine abs_le.2 ⟨?_, ?_⟩
  · have a1 := (abs_le.1 t1).1; have a2 := (abs_le.1 t2).1; have a3 := (abs_le.1 t3).1
    have a4 := (abs_le.1 t4).1; have a5 := (abs_le.1 t5).1; have a6 := (abs_le.1 t6).1
    have a7 := (abs_le.1 t7).1
    linarith
  · have a1 := (abs_le.1 t1).2; have a2 := (abs_le.1 t2).2; have a3 := (abs_le.1 t3).2
    have a4 := (abs_le.1 t4).2; have a5 := (abs_le.1 t5).2; have a6 := (abs_le.1 t6).2
    have a7 := (abs_le.1 t7).2
    linarith

/-! ### `N_low′` row bound -/

theorem tA {Da Db w2 w3 a b s : ℝ} (ha : |Da| ≤ a) (hb : |Db| ≤ b) (hs : |w2| ≤ s) (hb0 : 0 ≤ b) :
    |(Da + Db * w2) * w3| ≤ (a + b * s) * |w3| := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |Da + Db * w2| ≤ |Da| + |Db| * |w2| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ a + b * s := add_le_add ha (mul_le_mul hb hs (abs_nonneg _) hb0)

theorem tAB_nonneg {Da Db w2 a b s : ℝ} (ha : |Da| ≤ a) (hb : |Db| ≤ b) (hs : |w2| ≤ s) (hb0 : 0 ≤ b) :
    0 ≤ a + b * s :=
  add_nonneg ((abs_nonneg _).trans ha) (mul_nonneg hb0 ((abs_nonneg _).trans hs))

/-- The row majorant of `N_low′` (Table `F:tab:X`, the `d_•`, `D(d₀₀₀)` rows). -/
def Nrow (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (FSL.t_d010_a + FSL.t_d010_b * s1F) * |gj w 2 x| + FSL.t_d010 * |gj w 3 x|
    + ((FSL.t_d100_a + FSL.t_d100_b * s1F) * |gj w 1 x| + FSL.t_d100 * |gj w 2 x|)
    + ((FSL.t_d200_a + FSL.t_d200_b * s1F) * s1F * |gj w 1 x| + 2 * FSL.t_d200 * s1F * |gj w 2 x|)
    + ((FSL.t_d110_a + FSL.t_d110_b * s1F) * s1F * |gj w 2 x|
      + (FSL.t_d110 * U1P.s2OR w * |gj w 2 x| + FSL.t_d110 * s1F * |gj w 3 x|))
    + ((FSL.t_d300_a + FSL.t_d300_b * s1F) * s1F ^ 2 * |gj w 1 x| + 3 * FSL.t_d300 * s1F ^ 2 * |gj w 2 x|)
    + (FSL.t_A1 * |gj w 1 x| + (FSL.t_B0 * |w x| + FSL.t_B1 * |gj w 0 x|))

/-- The `N_low′` row bound as a statement about real numbers (the 12 monomials of `EI2.NlowD`). -/
theorem nlowD_abs_le {a010 b010 c010 a100 b100 c100 a200 b200 c200 a110 b110 c110 a300 b300 c300 cA1 E0
    w2 w3 w4 s s2 t010a t010b t010 t100a t100b t100 t200a t200b t200 t110a t110b t110 t300a t300b t300 tA1 eb : ℝ}
    (h010a : |a010| ≤ t010a) (h010b : |b010| ≤ t010b) (h010 : |c010| ≤ t010)
    (h100a : |a100| ≤ t100a) (h100b : |b100| ≤ t100b) (h100 : |c100| ≤ t100)
    (h200a : |a200| ≤ t200a) (h200b : |b200| ≤ t200b) (h200 : |c200| ≤ t200)
    (h110a : |a110| ≤ t110a) (h110b : |b110| ≤ t110b) (h110 : |c110| ≤ t110)
    (h300a : |a300| ≤ t300a) (h300b : |b300| ≤ t300b) (h300 : |c300| ≤ t300)
    (hA1 : |cA1| ≤ tA1) (hE : |E0| ≤ eb) (hs : |w2| ≤ s) (hs2 : |w3| ≤ s2)
    (n010 : 0 ≤ t010b) (n100 : 0 ≤ t100b) (n200 : 0 ≤ t200b) (n110 : 0 ≤ t110b) (n300 : 0 ≤ t300b) :
    |(a010 + b010 * w2) * w3 + c010 * w4 + ((a100 + b100 * w2) * w2 + c100 * w3)
        + ((a200 + b200 * w2) * w2 ^ 2 + c200 * (2 * w2 * w3))
        + ((a110 + b110 * w2) * (w2 * w3) + c110 * (w3 * w3 + w2 * w4))
        + ((a300 + b300 * w2) * w2 ^ 3 + c300 * (3 * w2 ^ 2 * w3)) + (cA1 * w2 + E0)|
      ≤ (t010a + t010b * s) * |w3| + t010 * |w4| + ((t100a + t100b * s) * |w2| + t100 * |w3|)
        + ((t200a + t200b * s) * s * |w2| + 2 * t200 * s * |w3|)
        + ((t110a + t110b * s) * s * |w3| + (t110 * s2 * |w3| + t110 * s * |w4|))
        + ((t300a + t300b * s) * s ^ 2 * |w2| + 3 * t300 * s ^ 2 * |w3|) + (tA1 * |w2| + eb) := by
  have s0 : 0 ≤ s := (abs_nonneg _).trans hs
  have c010n : 0 ≤ t010 := (abs_nonneg _).trans h010
  have c100n : 0 ≤ t100 := (abs_nonneg _).trans h100
  have c200n : 0 ≤ t200 := (abs_nonneg _).trans h200
  have c110n : 0 ≤ t110 := (abs_nonneg _).trans h110
  have c300n : 0 ≤ t300 := (abs_nonneg _).trans h300
  have p2 : |w2| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have t1 := tA h010a h010b hs n010 (w3 := w3)
  have t2 : |c010 * w4| ≤ t010 * |w4| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h010 (abs_nonneg _)
  have t3 := tA h100a h100b hs n100 (w3 := w2)
  have t4 : |c100 * w3| ≤ t100 * |w3| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h100 (abs_nonneg _)
  have q200 := tAB_nonneg h200a h200b hs n200
  have t5 : |(a200 + b200 * w2) * w2 ^ 2| ≤ (t200a + t200b * s) * s * |w2| := by
    have h := tA h200a h200b hs n200 (w3 := w2 ^ 2)
    rw [abs_pow] at h
    have h' : |w2| ^ 2 ≤ s * |w2| := by rw [sq]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    calc _ ≤ (t200a + t200b * s) * |w2| ^ 2 := h
      _ ≤ (t200a + t200b * s) * (s * |w2|) := mul_le_mul_of_nonneg_left h' q200
      _ = _ := by ring
  have t6 : |c200 * (2 * w2 * w3)| ≤ 2 * t200 * s * |w3| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc |c200| * (2 * |w2| * |w3|) ≤ t200 * (2 * s * |w3|) := by
          refine mul_le_mul h200 ?_ (by positivity) c200n
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  have q110 := tAB_nonneg h110a h110b hs n110
  have t7 : |(a110 + b110 * w2) * (w2 * w3)| ≤ (t110a + t110b * s) * s * |w3| := by
    have h := tA h110a h110b hs n110 (w3 := w2 * w3)
    rw [abs_mul w2 w3] at h
    calc _ ≤ (t110a + t110b * s) * (|w2| * |w3|) := h
      _ ≤ (t110a + t110b * s) * (s * |w3|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) q110
      _ = _ := by ring
  have t8 : |c110 * (w3 * w3 + w2 * w4)| ≤ t110 * s2 * |w3| + t110 * s * |w4| := by
    rw [abs_mul]
    have h1 : |w3 * w3 + w2 * w4| ≤ s2 * |w3| + s * |w4| := by
      calc |w3 * w3 + w2 * w4| ≤ |w3| * |w3| + |w2| * |w4| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ s2 * |w3| + s * |w4| := add_le_add (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    calc |c110| * |w3 * w3 + w2 * w4| ≤ t110 * (s2 * |w3| + s * |w4|) :=
          mul_le_mul h110 h1 (abs_nonneg _) c110n
      _ = _ := by ring
  have q300 := tAB_nonneg h300a h300b hs n300
  have t9 : |(a300 + b300 * w2) * w2 ^ 3| ≤ (t300a + t300b * s) * s ^ 2 * |w2| := by
    have h := tA h300a h300b hs n300 (w3 := w2 ^ 3)
    rw [abs_pow] at h
    have h' : |w2| ^ 3 ≤ s ^ 2 * |w2| := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right p2 (abs_nonneg _)
    calc _ ≤ (t300a + t300b * s) * |w2| ^ 3 := h
      _ ≤ (t300a + t300b * s) * (s ^ 2 * |w2|) := mul_le_mul_of_nonneg_left h' q300
      _ = _ := by ring
  have t10 : |c300 * (3 * w2 ^ 2 * w3)| ≤ 3 * t300 * s ^ 2 * |w3| := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc |c300| * (3 * |w2| ^ 2 * |w3|) ≤ t300 * (3 * s ^ 2 * |w3|) := by
          refine mul_le_mul h300 ?_ (by positivity) c300n
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p2 (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  have t11 : |cA1 * w2| ≤ tA1 * |w2| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
  refine abs_le.2 ⟨?_, ?_⟩
  · have := (abs_le.1 t1).1; have := (abs_le.1 t2).1; have := (abs_le.1 t3).1; have := (abs_le.1 t4).1
    have := (abs_le.1 t5).1; have := (abs_le.1 t6).1; have := (abs_le.1 t7).1; have := (abs_le.1 t8).1
    have := (abs_le.1 t9).1; have := (abs_le.1 t10).1; have := (abs_le.1 t11).1; have := (abs_le.1 hE).1
    linarith
  · have := (abs_le.1 t1).2; have := (abs_le.1 t2).2; have := (abs_le.1 t3).2; have := (abs_le.1 t4).2
    have := (abs_le.1 t5).2; have := (abs_le.1 t6).2; have := (abs_le.1 t7).2; have := (abs_le.1 t8).2
    have := (abs_le.1 t9).2; have := (abs_le.1 t10).2; have := (abs_le.1 t11).2; have := (abs_le.1 hE).2
    linarith

theorem NlowD_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR)
    (hB : x ∉ B) : |EI2.NlowD S D α w x| ≤ Nrow w x := by
  have hr := hP.reg
  have bx := bF hP hx
  obtain ⟨hs2, -⟩ := s2_props hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h010b, -, h100b, -, h200b, -, h110b, -, h300b, -, -⟩ :=
    lits2_nonneg
  have hE0 := EI2.abs_E0c_le (k := S.k x) (m := S.m x) (p := S.p x) (q := S.q x) (u0 := u0d D α x 0)
    (a1 := u0d D α x 1) (a2 := u0d D α x 2) (a3 := u0d D α x 3) (a4 := u0d D α x 4) (a5 := u0d D α x 5)
    (w0 := w x) (w1 := deriv w x) (B0b := FSL.t_B0) (B1b := FSL.t_B1)
    (fun t ht => by
      have h := al_ne_OR hS hP hx ht; simpa [u0d] using h)
    (fun t ht => hS.t_B0 x hx hB α t (deriv w x) (EI.boxF_of_EIBox hP.box (IOR_sub_IR1 hx) ht le_rfl))
    (fun t ht => by
      have := hS.t_B1 x hx hB α 0 t (EI.boxF_of_EIBox hP.box (IOR_sub_IR1 hx) (by simp) ht)
      simpa [atB1] using this)
  have h := nlowD_abs_le (hS.t_d010_a x hx α _ _ bx) (hS.t_d010_b x hx α _ _ bx) (hS.t_d010 x hx α _ _ bx)
    (hS.t_d100_a x hx α _ _ bx) (hS.t_d100_b x hx α _ _ bx) (hS.t_d100 x hx α _ _ bx)
    (hS.t_d200_a x hx α _ _ bx) (hS.t_d200_b x hx α _ _ bx) (hS.t_d200 x hx α _ _ bx)
    (hS.t_d110_a x hx α _ _ bx) (hS.t_d110_b x hx α _ _ bx) (hS.t_d110 x hx α _ _ bx)
    (hS.t_d300_a x hx α _ _ bx) (hS.t_d300_b x hx α _ _ bx) (hS.t_d300 x hx α _ _ bx)
    (hS.t_A1 x hx α _ _ bx) hE0 (hP.be x hx).2 (hs2 x hx) h010b h100b h200b h110b h300b
    (w4 := iteratedDeriv 4 w x)
  have e0 : |deriv w x| = |gj w 0 x| := by simp [gj]
  rw [e0] at h
  exact h

/-- `X₂ = orRest + ζN_low′`. -/
def X2f (S : Shrinker) (D : SlowData) (α a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  orRest S D α a b w x + zeta x * deriv (NlowAt S D α w) x

/-- The full row majorant, grouped as in `x3form`, `Xform`. -/
def Xrow (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ := Orow S w x + Nrow w x

theorem X2_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR)
    (hB : x ∉ B) : |X2f S D α a b w x| ≤ Xrow S w x := by
  have hxo : x ∈ Ioo xOR0 xOR1 := by
    obtain ⟨h1, h2⟩ := hP.reg.zB.2.2
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl; exact hB h1
    · rintro rfl; exact hB h2
  have hxI : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_le_of_lt (by norm_num [xIR0, xOR0]) hxo.1, hxo.2⟩
  have hd : deriv (NlowAt S D α w) x = EI2.NlowD S D α w x := by
    refine (EI2.hasDerivAt_NlowD hP.reg hxI hB ?_ ?_).deriv
    · have := alw_ne hS hP hx; simpa [u0d, uOf] using this
    · have := al0_ne_OR hS hP hx; simpa [u0d] using this
  unfold X2f Xrow
  rw [hd]
  have h1 := orRest_bound hS hP hx
  have h2 := NlowD_bound hS hP hx hB
  have hz : |zeta x * EI2.NlowD S D α w x| ≤ Nrow w x := by
    rw [abs_mul]
    calc |zeta x| * |EI2.NlowD S D α w x| ≤ 1 * Nrow w x :=
          mul_le_mul (EIMod.abs_zeta_le x) h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add h1 hz)

/-! ### `D₂v` -/

theorem D2v_eq (hr : EIReg D B w) {x : ℝ} (hx : x ∈ IOR) (hB : x ∉ B) :
    D2v w x = zeta x * gj w 4 x + coefD2 3 x * gj w 3 x + coefD2 2 x * gj w 2 x + coefD2 1 x * gj w 1 x
      + coefD2 0 x * gj w 0 x := by
  have hO : x ∈ Ioo (-1 : ℝ) 61 := IOR_sub_O61 hx
  unfold D2v
  rw [EIJoin.v4_formula hr hO hB, EIJoin.v3_formula hr hO, EI.v2_formula hr hO]
  simp only [coefD2, psi2W, gj, zj, Nat.reduceAdd, zero_add]
  ring

/-- The row majorant of `D₂v` without the `g⁗` term. -/
def Drow (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  FSL.fa3 * |gj w 3 x| + FSL.fa2 * |gj w 2 x| + FSL.fa1 * |gj w 1 x| + FSL.fa0 * |gj w 0 x|

theorem D2v_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR)
    (hB : x ∉ B) : |D2v w x| ≤ |gj w 4 x| + Drow w x := by
  rw [D2v_eq hP.reg hx hB]
  have f3 := hS.fa3 x hx; have f2 := hS.fa2 x hx; have f1 := hS.fa1 x hx; have f0 := hS.fa0 x hx
  have hz := EIMod.abs_zeta_le x
  have t4 : |zeta x * gj w 4 x| ≤ |gj w 4 x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz
  have t3 : |coefD2 3 x * gj w 3 x| ≤ FSL.fa3 * |gj w 3 x| := by rw [abs_mul]; gcongr
  have t2 : |coefD2 2 x * gj w 2 x| ≤ FSL.fa2 * |gj w 2 x| := by rw [abs_mul]; gcongr
  have t1 : |coefD2 1 x * gj w 1 x| ≤ FSL.fa1 * |gj w 1 x| := by rw [abs_mul]; gcongr
  have t0 : |coefD2 0 x * gj w 0 x| ≤ FSL.fa0 * |gj w 0 x| := by rw [abs_mul]; gcongr
  unfold Drow
  refine abs_le.2 ⟨?_, ?_⟩
  · have := (abs_le.1 t4).1; have := (abs_le.1 t3).1; have := (abs_le.1 t2).1; have := (abs_le.1 t1).1
    have := (abs_le.1 t0).1; linarith
  · have := (abs_le.1 t4).2; have := (abs_le.1 t3).2; have := (abs_le.1 t2).2; have := (abs_le.1 t1).2
    have := (abs_le.1 t0).2; linarith

end state

/-! ### Integrability and norms -/

section state2

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {FC : Flux2Consts} {α a b : ℝ} {w : ℝ → ℝ}

theorem meas_gj (w : ℝ → ℝ) (j : ℕ) : Measurable (gj w j) := EI.measurable_iteratedDeriv_succ w j

theorem meas_zj (j : ℕ) : Measurable (zj (j + 1)) := EI.measurable_iteratedDeriv_succ zeta j
theorem meas_zj1 : Measurable (zj 1) := meas_zj 0
theorem meas_zj2 : Measurable (zj 2) := meas_zj 1
theorem meas_zj3 : Measurable (zj 3) := meas_zj 2
theorem meas_zj4 : Measurable (zj 4) := meas_zj 3

theorem g4_bdd (hr : EIReg D B w) : ∃ M, ∀ x ∈ IOR, x ∉ B → |gj w 4 x| ≤ M := by
  obtain ⟨G, hG⟩ := EI.reg_w_jet_bound hr 5 le_rfl
  exact ⟨G, fun x hx hB => hG x ⟨le_trans (by norm_num [xOR0]) hx.1, le_trans hx.2 (by norm_num [xOR1])⟩ hB⟩

theorem cont_bdd {f : ℝ → ℝ} (hf : ContinuousOn f IOR) : ∃ M, ∀ x ∈ IOR, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩

theorem cont_Orow (hr : EIReg D B w) : ContinuousOn (Orow S w) IOR := by
  have := cont_gj hr (j := 0) (by norm_num); have := cont_gj hr (j := 1) (by norm_num)
  have := cont_gj hr (j := 2) (by norm_num); have := cont_gj hr (j := 3) le_rfl; have := cont_w hr
  unfold Orow; fun_prop

theorem cont_Nrow (hr : EIReg D B w) : ContinuousOn (Nrow w) IOR := by
  have := cont_gj hr (j := 0) (by norm_num); have := cont_gj hr (j := 1) (by norm_num)
  have := cont_gj hr (j := 2) (by norm_num); have := cont_gj hr (j := 3) le_rfl; have := cont_w hr
  unfold Nrow; fun_prop

theorem cont_Drow (hr : EIReg D B w) : ContinuousOn (Drow w) IOR := by
  have := cont_gj hr (j := 0) (by norm_num); have := cont_gj hr (j := 1) (by norm_num)
  have := cont_gj hr (j := 2) (by norm_num); have := cont_gj hr (j := 3) le_rfl
  unfold Drow; fun_prop

theorem aesm_X2 (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    AEStronglyMeasurable (X2f S D α a b w) (volume.restrict IOR) := by
  have hr := hP.reg
  obtain ⟨cJ, -⟩ := cont_J hS hP
  have mJ := aesm_of_cont cJ
  have mCe := aesm_of_cont (cont_Ce hS hP)
  have mw := aesm_of_cont (cont_w hr)
  have mz := aesm_of_cont cont_zeta
  have mk : AEStronglyMeasurable (fun x => S.k x ^ 2) (volume.restrict IOR) :=
    ((EIMod.continuous_k S).pow 2).aestronglyMeasurable
  have mJp : AEStronglyMeasurable (Jpf S D α w) (volume.restrict IOR) :=
    (measurable_deriv _).neg.aestronglyMeasurable
  have mE : AEStronglyMeasurable (Ef S D α a b w) (volume.restrict IOR) := by
    have h : Measurable (Ef S D α a b w) := by
      have := (EI.continuous_c0x' S).measurable
      have := measurable_deriv (EAx S D α w); have := measurable_deriv (EBx S D α w)
      unfold Ef; fun_prop
    exact h.aestronglyMeasurable
  have mK4 : AEStronglyMeasurable (K4 w) (volume.restrict IOR) := by
    have h : Measurable (K4 w) := by
      have := meas_zj1; have := meas_zj2; have := meas_zj3; have := meas_zj4
      have := meas_gj w 0; have := meas_gj w 1; have := meas_gj w 2; have := meas_gj w 3
      show Measurable fun x => K4 w x
      unfold K4; fun_prop
    exact h.aestronglyMeasurable
  have mK3 : AEStronglyMeasurable (K3 w) (volume.restrict IOR) := by
    have h : Measurable (K3 w) := by
      have := meas_zj1; have := meas_zj2; have := meas_zj3
      have := meas_gj w 0; have := meas_gj w 1; have := meas_gj w 2
      show Measurable fun x => K3 w x
      unfold K3; fun_prop
    exact h.aestronglyMeasurable
  have mG : AEStronglyMeasurable (fun x => 2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x) (volume.restrict IOR) := by
    have h : Measurable (fun x => 2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x) := by
      have := meas_zj1; have := meas_zj2; have := meas_gj w 0; have := meas_gj w 1; fun_prop
    exact h.aestronglyMeasurable
  have mz1 : AEStronglyMeasurable (zj 1) (volume.restrict IOR) := meas_zj1.aestronglyMeasurable
  have mg0 : AEStronglyMeasurable (gj w 0) (volume.restrict IOR) := (meas_gj w 0).aestronglyMeasurable
  have mN : AEStronglyMeasurable (deriv (NlowAt S D α w)) (volume.restrict IOR) :=
    (measurable_deriv _).aestronglyMeasurable
  have hO : orRest S D α a b w = fun x => Jf S D α w x * K4 w x + Jpf S D α w x * K3 w x
      + S.k x ^ 2 * (2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x)
      + Cef S D α a b w x * zj 1 x * gj w 0 x + zeta x * Ef S D α a b w x * w x := funext fun x => orRest_eq x
  have e : X2f S D α a b w = fun x => (Jf S D α w x * K4 w x + Jpf S D α w x * K3 w x
      + S.k x ^ 2 * (2 * zj 1 x * gj w 1 x + zj 2 x * gj w 0 x)
      + Cef S D α a b w x * zj 1 x * gj w 0 x + zeta x * Ef S D α a b w x * w x)
      + zeta x * deriv (NlowAt S D α w) x := by
    funext x; unfold X2f; rw [hO]
  rw [e]
  exact (((((mJ.mul mK4).add (mJp.mul mK3)).add (mk.mul mG)).add ((mCe.mul mz1).mul mg0)).add
    ((mz.mul mE).mul mw)).add (mz.mul mN)

theorem aesm_D2v (w : ℝ → ℝ) : AEStronglyMeasurable (D2v w) (volume.restrict IOR) := by
  have h : Measurable (D2v w) := by
    have h4 : Measurable (iteratedDeriv 4 (vOf w)) := EI.measurable_iteratedDeriv_succ (vOf w) 3
    have h3 : Measurable (iteratedDeriv 3 (vOf w)) := EI.measurable_iteratedDeriv_succ (vOf w) 2
    have h2 : Measurable (iteratedDeriv 2 (vOf w)) := EI.measurable_iteratedDeriv_succ (vOf w) 1
    have := K6.continuous_dpsi.measurable; have := K6.continuous_psiP2.measurable
    show Measurable fun x => D2v w x
    unfold D2v; fun_prop
  exact h.aestronglyMeasurable

theorem bdd_X2 (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ∃ M, ∀ x ∈ IOR, x ∉ B → |X2f S D α a b w x| ≤ M := by
  obtain ⟨M, hM⟩ := cont_bdd ((cont_Orow hP.reg).add (cont_Nrow hP.reg) : ContinuousOn (Xrow S w) IOR)
  exact ⟨M, fun x hx hB => (X2_bound hS hP hx hB).trans ((le_abs_self _).trans (hM x hx))⟩

theorem bdd_D2v (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ∃ M, ∀ x ∈ IOR, x ∉ B → |D2v w x| ≤ M := by
  obtain ⟨M1, hM1⟩ := g4_bdd hP.reg
  obtain ⟨M2, hM2⟩ := cont_bdd (cont_Drow hP.reg)
  exact ⟨M1 + M2, fun x hx hB => (D2v_bound hS hP hx hB).trans
    (add_le_add (hM1 x hx hB) ((le_abs_self _).trans (hM2 x hx)))⟩

theorem W_bdd : ∃ M, ∀ x ∈ IOR, |wW x| ≤ M := cont_bdd cont_W

/-- Integrability of `W f g` for two functions a.e.-measurable on `OR` and bounded off `B`. -/
theorem ii_Wfg {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict IOR))
    (hg : AEStronglyMeasurable g (volume.restrict IOR)) {Mf Mg : ℝ}
    (hbf : ∀ x ∈ IOR, x ∉ B → |f x| ≤ Mf) (hbg : ∀ x ∈ IOR, x ∉ B → |g x| ≤ Mg) :
    IntervalIntegrable (fun x => wW x * f x * g x) volume xOR0 xOR1 := by
  obtain ⟨MW, hMW⟩ := W_bdd
  refine ii_of_aesm_bdd (M := MW * Mf * Mg) (((aesm_of_cont cont_W).mul hf).mul hg) B fun x hx hB => ?_
  rw [abs_mul, abs_mul]
  have h1 := hMW x hx; have h2 := hbf x hx hB; have h3 := hbg x hx hB
  have hW0 := (abs_nonneg (wW x)).trans h1; have hf0 := (abs_nonneg (f x)).trans h2
  have h12 := mul_le_mul h1 h2 (abs_nonneg _) hW0
  exact mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hW0 hf0)

theorem ii_Wsq {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict IOR)) {M : ℝ}
    (hb : ∀ x ∈ IOR, x ∉ B → |f x| ≤ M) :
    IntervalIntegrable (fun x => wW x * f x ^ 2) volume xOR0 xOR1 := by
  have e : (fun x => wW x * f x ^ 2) = fun x => wW x * f x * f x := by funext x; ring
  rw [e]; exact ii_Wfg hf hf hb hb


/-- The row-coefficient groups of `Xform` (multipliers of `N̄₂, N̄₁, N̄₀, w̄ω_W`). -/
def XN2c : ℝ := (1 + FSL.t_c) * 6 * FSL.z2 + c1F * 3 * FSL.z1 + (FSL.t_d010_a + FSL.t_d010_b * s1F + FSL.t_d100)
      + 2 * FSL.t_d200 * s1F + (FSL.t_d110_a + FSL.t_d110_b * s1F) * s1F + 3 * FSL.t_d300 * s1F ^ 2
def XN1c : ℝ := (1 + FSL.t_c) * 4 * FSL.z3 + c1F * 3 * FSL.z2 + FSL.k2 * 2 * FSL.z1
      + (FSL.t_d100_a + FSL.t_d100_b * s1F) + (FSL.t_d200_a + FSL.t_d200_b * s1F) * s1F
      + (FSL.t_d300_a + FSL.t_d300_b * s1F) * s1F ^ 2 + FSL.t_A1
def XN0c : ℝ := FSL.X0lin + c1F * FSL.z3 + FSL.k2 * FSL.z2 + FSL.t_B1
def Xwc : ℝ := FSL.t_B0 + FSL.c0p + 2 * 1e-6 * FSL.t_EA1

theorem xc_nonneg : 0 ≤ x3form ∧ 0 ≤ XN2c ∧ 0 ≤ XN1c ∧ 0 ≤ XN0c ∧ 0 ≤ Xwc := by
  unfold x3form XN2c XN1c XN0c Xwc c1F s1F FSL.t_c FSL.z1 FSL.z2 FSL.z3 FSL.X0lin FSL.t_c_a FSL.t_c_b FSL.k2
    FSL.t_d010 FSL.t_d010_a FSL.t_d010_b FSL.t_d100 FSL.t_d100_a FSL.t_d100_b FSL.t_d200 FSL.t_d200_a FSL.t_d200_b
    FSL.t_d110 FSL.t_d110_a FSL.t_d110_b FSL.t_d300 FSL.t_d300_a FSL.t_d300_b FSL.t_A1 FSL.t_B0 FSL.t_B1 FSL.c0p
    FSL.t_EA1
  norm_num

/-- `‖X₂‖_W ≤ 𝔛_pt + x₃N₃ + d₁₁₀N̄₂s₂`. -/
theorem wl2_X2_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K2Arith FC) :
    wl2 wW xOR0 xOR1 (X2f S D α a b w)
      ≤ FC.Xpt + (FC.x3 * U1P.NOR w 3 + FC.d110 * FC.N2bar * U1P.s2OR w) := by
  have hr := hP.reg
  obtain ⟨M, hM⟩ := bdd_X2 hS hP
  have cX : ContinuousOn (Xrow S w) IOR := (cont_Orow hr).add (cont_Nrow hr)
  have hle := wl2_le_of_abs_le_off B (fun x hx hB => (X2_bound hS hP hx hB).trans (le_abs_self _))
    (ii_Wsq (aesm_X2 hS hP) hM) (iiWsq cX)
  have g0 := cont_gj hr (j := 0) (by norm_num); have g1 := cont_gj hr (j := 1) (by norm_num)
  have g2 := cont_gj hr (j := 2) (by norm_num); have g3 := cont_gj hr (j := 3) le_rfl
  have cw := cont_w hr
  obtain ⟨-, hs20⟩ := s2_props hr
  obtain ⟨htc, hz1n, hz2n, hz3n, hX0, hc1n, hk2n, -, -, -, -, h010a, h010b, h100a, h100b, h200a, h200b, h110a, h110b,
    h300a, h300b, hB0n, hB1n⟩ := lits2_nonneg
  obtain ⟨-, -, -, -, -, h010, h100, h200, h110, h300, -, hA1n, hc0, hEA, hs1⟩ := K0.lits_nonneg
  set s2 := U1P.s2OR w
  obtain ⟨hc3, hc2, hc1, hc0, hcw⟩ := xc_nonneg
  have hd2 : 0 ≤ FSL.t_d110 * s2 := mul_nonneg h110 hs20
  have eX : Xrow S w = fun x => x3form * |gj w 3 x| + (XN2c + FSL.t_d110 * s2) * |gj w 2 x| + XN1c * |gj w 1 x|
      + XN0c * |gj w 0 x| + Xwc * |w x| := by
    funext x; simp only [Xrow, Orow, Nrow, x3form, XN2c, XN1c, XN0c, Xwc, s2]; ring
  have p3 : ContinuousOn (fun x => x3form * |gj w 3 x|) IOR := by fun_prop
  have p2 : ContinuousOn (fun x => (XN2c + FSL.t_d110 * s2) * |gj w 2 x|) IOR := by fun_prop
  have p1 : ContinuousOn (fun x => XN1c * |gj w 1 x|) IOR := by fun_prop
  have p0 : ContinuousOn (fun x => XN0c * |gj w 0 x|) IOR := by fun_prop
  have pw : ContinuousOn (fun x => Xwc * |w x|) IOR := by fun_prop
  have m1 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd (cadd (cadd p3 p2) p1) p0) pw
  have m2 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd (cadd p3 p2) p1) p0
  have m3 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd p3 p2) p1
  have m4 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W p3 p2
  rw [EI.wl2_cabs hc3, EI.wl2_cabs (add_nonneg hc2 hd2)] at m4
  rw [EI.wl2_cabs hc1] at m3; rw [EI.wl2_cabs hc0] at m2; rw [EI.wl2_cabs hcw] at m1
  have hN0 := hP.nbar.1; have hN1 := hP.nbar.2.1; have hN2 := hP.nbar.2.2
  rw [NOR_eq] at hN0 hN1 hN2
  have hw := wl2_w_le hS hP
  obtain ⟨hN0n, hN1n, hN2n, -, hXa, -, hx3a, hd110a⟩ := hA
  have N3n : 0 ≤ wl2 wW xOR0 xOR1 (gj w 3) := wl2_nonneg _ _ _ _
  have hXform : Xform FC = XN2c * FC.N2bar + XN1c * FC.N1bar + XN0c * FC.N0bar + Xwc * (1 / 2 * FSL.omW) := by
    simp only [Xform, XN2c, XN1c, XN0c, Xwc]; ring
  rw [eX] at hle
  rw [NOR_eq]
  have := mul_le_mul_of_nonneg_left hN2 (add_nonneg hc2 hd2)
  have := mul_le_mul_of_nonneg_left hN1 hc1
  have := mul_le_mul_of_nonneg_left hN0 hc0
  have := mul_le_mul_of_nonneg_left hw hcw
  have := mul_le_mul_of_nonneg_right hx3a N3n
  have := mul_le_mul_of_nonneg_right hd110a (mul_nonneg hN2n hs20)
  have := mul_le_mul_of_nonneg_left hN2 hd2
  linarith

/-- `‖D₂v‖_W ≤ 𝔇_pt + N₄ + 𝔞₃N₃`. -/
theorem wl2_D2v_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K2Arith FC) :
    wl2 wW xOR0 xOR1 (D2v w) ≤ FC.Dpt + (U1P.NOR w 4 + FC.a3 * U1P.NOR w 3) := by
  have hr := hP.reg
  obtain ⟨M, hM⟩ := bdd_D2v hS hP
  obtain ⟨M4, hM4⟩ := g4_bdd hr
  obtain ⟨MD, hMD⟩ := cont_bdd (cont_Drow hr)
  have m4 : AEStronglyMeasurable (fun x => |gj w 4 x|) (volume.restrict IOR) :=
    (continuous_abs.measurable.comp (meas_gj w 4)).aestronglyMeasurable
  have mDr := aesm_of_cont (cont_Drow hr)
  have b4 : ∀ x ∈ IOR, x ∉ B → |(fun x => |gj w 4 x|) x| ≤ M4 := fun x hx hB => by
    simpa using hM4 x hx hB
  have bD : ∀ x ∈ IOR, x ∉ B → |Drow w x| ≤ MD := fun x hx _ => hMD x hx
  have hle := wl2_le_of_abs_le_off (g := fun x => |gj w 4 x| + Drow w x) B
    (fun x hx hB => (D2v_bound hS hP hx hB).trans (le_abs_self _))
    (ii_Wsq (aesm_D2v w) hM)
    (ii_Wsq (m4.add mDr) (M := M4 + MD) fun x hx hB =>
      (abs_add_le _ _).trans (add_le_add (b4 x hx hB) (bD x hx hB)))
  have hadd := wl2_add_le hOR wW_nonneg_OR (ii_Wsq m4 b4) (ii_Wsq mDr bD) (ii_Wfg m4 mDr b4 bD)
  have g0 := cont_gj hr (j := 0) (by norm_num); have g1 := cont_gj hr (j := 1) (by norm_num)
  have g2 := cont_gj hr (j := 2) (by norm_num); have g3 := cont_gj hr (j := 3) le_rfl
  obtain ⟨-, -, -, -, -, -, -, hf0, hf1, hf2, hf3, -⟩ := lits2_nonneg
  have q3 : ContinuousOn (fun x => FSL.fa3 * |gj w 3 x|) IOR := by fun_prop
  have q2 : ContinuousOn (fun x => FSL.fa2 * |gj w 2 x|) IOR := by fun_prop
  have q1 : ContinuousOn (fun x => FSL.fa1 * |gj w 1 x|) IOR := by fun_prop
  have q0 : ContinuousOn (fun x => FSL.fa0 * |gj w 0 x|) IOR := by fun_prop
  have n1 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd (cadd q3 q2) q1) q0
  have n2 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W (cadd q3 q2) q1
  have n3 := EI.wl2_add_le_c hOR wW_nonneg_OR cont_W q3 q2
  rw [EI.wl2_cabs hf3, EI.wl2_cabs hf2] at n3; rw [EI.wl2_cabs hf1] at n2; rw [EI.wl2_cabs hf0] at n1
  have eD : Drow w = fun x => FSL.fa3 * |gj w 3 x| + FSL.fa2 * |gj w 2 x| + FSL.fa1 * |gj w 1 x|
      + FSL.fa0 * |gj w 0 x| := rfl
  have e4 : wl2 wW xOR0 xOR1 (fun x => |gj w 4 x|) = U1P.NOR w 4 := by rw [EI.wl2_abs]; rfl
  rw [eD] at hle hadd
  rw [e4] at hadd
  have hN0 := hP.nbar.1; have hN1 := hP.nbar.2.1; have hN2 := hP.nbar.2.2
  rw [NOR_eq] at hN0 hN1 hN2
  obtain ⟨-, -, -, hDa, -, ha3, -, -⟩ := hA
  have N3n : 0 ≤ wl2 wW xOR0 xOR1 (gj w 3) := wl2_nonneg _ _ _ _
  rw [NOR_eq w 3]
  have := mul_le_mul_of_nonneg_left hN2 hf2
  have := mul_le_mul_of_nonneg_left hN1 hf1
  have := mul_le_mul_of_nonneg_left hN0 hf0
  have := mul_le_mul_of_nonneg_right ha3 N3n
  unfold Dform at hDa
  linarith

theorem k2_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) (hA : K2Arith FC) :
    |K2OR S D α a b w| ≤
      (FC.Dpt + (U1P.NOR w 4 + FC.a3 * U1P.NOR w 3)) *
        (FC.Xpt + (FC.x3 * U1P.NOR w 3 + FC.d110 * FC.N2bar * U1P.s2OR w)) := by
  obtain ⟨MD, hMD⟩ := bdd_D2v hS hP
  obtain ⟨MX, hMX⟩ := bdd_X2 hS hP
  have mD := aesm_D2v w
  have mX := aesm_X2 hS hP
  have hcs := abs_integral_W_mul_le hOR wW_nonneg_OR (ii_Wsq mD hMD) (ii_Wsq mX hMX) (ii_Wfg mD mX hMD hMX)
  have e : K2OR S D α a b w = ∫ x in xOR0..xOR1, wW x * D2v w x * X2f S D α a b w x := rfl
  rw [e]
  have hD := wl2_D2v_le hS hP hA
  have hX := wl2_X2_le hS hP hA
  exact hcs.trans (mul_le_mul hD hX (wl2_nonneg _ _ _ _) ((wl2_nonneg _ _ _ _).trans hD))

end state2

end K2

/-- **Flux lemma v2 (b), one time** (DESIGN1 F6). -/
theorem k2_of_pt : k2_of_pt_statement := fun _ _ _ _ _ _ _ _ hS hP hA => K2.k2_le hS hP hA

/-- info: 'CWFlow.Hairclip.Flux3.k2_of_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k2_of_pt

end CWFlow.Hairclip.Flux3
