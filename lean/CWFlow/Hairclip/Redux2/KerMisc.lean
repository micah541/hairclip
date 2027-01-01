import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import CWFlow.Hairclip.Redux2.KerChart
import CWFlow.Hairclip.LemmaU.QHLink

/-!
# REDUX2: the other Lemma U premises (launch sups, sweep tails, `L_max`, `q_D`, `∫ W e^{−2σ}`, `c'_j`) as finite statements
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU CWFlow.Hairclip.Step3.LemmaU.NumUHair

/-! ### `L_max` -/

def LmaxTab (c : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |r1 (iP t u) (iQ t u) (iR t gU) (iF t) - 4| ≤ c

theorem kLmax_of_tab {c : ℝ} (h : LmaxTab c) : PwLe kLmax InnerDomU c := by
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  have hg0 : (0 : ℝ) ≤ gU := by unfold gU; norm_num
  obtain ⟨t, ht, u, hu, -, eP, eQ, eR, eF⟩ := inner_vals (w := w) hs hw
  have := h t ht u hu
  change |LIn w gU s| ≤ c
  rw [show LIn w gU s = r1 (wP (Real.log 56 + w) s) (wQ (Real.log 56 + w) s) (wR gU s) (wF s) - 4 from by
    unfold LIn XiIn; rw [ThPhiIn_eq]; exact xi_ratio (lsys_W (Real.log 56 + w) hg0).1 (wts_ne (Real.log 56 + w) hg0 s).1, eP, eQ, eR, eF]
  exact this

/-! ### The window as a rational function -/

/-- `W(ln z) = z⁴/(e^{−6/5} + z⁴ + e^{−4ℓ₁−6/5} z⁸)`. -/
def Wz (z : ℝ) : ℝ := z ^ 4 / (EE + z ^ 4 + BB * z ^ 8)

theorem WU_log {z : ℝ} (hz : 0 < z) : WU (Real.log z) = Wz z := by
  have h4 : Real.exp (4 * Real.log z) = z ^ 4 := by
    rw [show 4 * Real.log z = ((4 : ℕ) : ℝ) * Real.log z by norm_num, Real.exp_nat_mul, Real.exp_log hz]
  have a : Real.exp (-(4 * (Real.log z + 3 / 10))) = EE / z ^ 4 := by
    rw [← h4]; unfold EE; rw [← Real.exp_sub]; congr 1; ring
  have b : Real.exp (4 * (Real.log z - ell1 - 3 / 10)) = BB * z ^ 4 := by
    rw [← h4]; unfold BB; rw [← Real.exp_add]; congr 1; ring
  have hE : 0 < EE := Real.exp_pos _
  have hB : 0 < BB := Real.exp_pos _
  unfold WU Wz
  rw [a, b]
  have h1 : EE / z ^ 4 + 1 + BB * z ^ 4 ≠ 0 := by positivity
  have h2 : EE + z ^ 4 + BB * z ^ 8 ≠ 0 := by positivity
  rw [inv_eq_one_div, div_eq_div_iff h1 h2]; field_simp

/-- `W(ln z) ≤ e^{6/5} z⁴`. -/
theorem Wz_le {z : ℝ} (hz : 0 < z) : Wz z ≤ Real.exp (6 / 5) * z ^ 4 := by
  have hE : 0 < EE := Real.exp_pos _
  have hB : 0 < BB := Real.exp_pos _
  have e : Real.exp (6 / 5) * EE = 1 := by unfold EE; rw [← Real.exp_add]; norm_num
  unfold Wz
  rw [div_le_iff₀ (by positivity)]
  have h0 : 0 < Real.exp (6 / 5) := Real.exp_pos _
  have : 0 ≤ Real.exp (6 / 5) * z ^ 4 * (z ^ 4 + BB * z ^ 8) := by positivity
  nlinarith [show Real.exp (6 / 5) * z ^ 4 * EE = z ^ 4 from by rw [mul_right_comm, e, one_mul]]

/-! ### Sweep tails -/

theorem sweepTail_of {f : ℝ → ℝ} {YN T : ℝ} (hY : 0 < YN) (h0 : ∀ y ∈ Icc (28 : ℝ) 56, 0 ≤ f y)
    (h : ∀ y ∈ Icc (28 : ℝ) 56, f y * (Real.exp (6 / 5) * y ^ 4) ≤ T * YN ^ 4) : SweepTail f YN T := by
  intro Y hYN y hy
  have Yp : 0 < Y := lt_of_lt_of_le hY hYN
  have yp : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  rw [WU_log (div_pos yp Yp)]
  calc f y * Wz (y / Y) ≤ f y * (Real.exp (6 / 5) * (y / Y) ^ 4) := mul_le_mul_of_nonneg_left (Wz_le (div_pos yp Yp)) (h0 y hy)
    _ = f y * (Real.exp (6 / 5) * y ^ 4) / Y ^ 4 := by rw [div_pow]; ring
    _ ≤ T * YN ^ 4 / Y ^ 4 := div_le_div_of_nonneg_right (h y hy) (by positivity)
    _ = T * (YN / Y) ^ 4 := by rw [div_pow]; ring

theorem sweep_nonneg (G : ℝ) {y : ℝ} (hy : y ∈ Icc (28 : ℝ) 56) : 0 ≤ fInn y ∧ 0 ≤ fE y ∧ 0 ≤ fX y ∧ 0 ≤ fRs G y := by
  have yp : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have d := DU_pos (Real.log y)
  have p := phiU_pos (Real.log y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fInn; positivity
  · unfold fE; positivity
  · unfold fX; positivity
  · unfold fRs
    have : 0 ≤ max 0 (G * DU (Real.log y) - (1 - 4 * SA.abar) * gU) := le_max_left _ _
    positivity

/-! ### Launch constants -/

theorem c2True_le {a b c : ℝ} (hab : a ≤ b) (h : ∀ yc ∈ Icc a b, ∀ y ∈ Icc (28 : ℝ) 60, c2Fun yc y ≤ c) : c2True a b ≤ c := by
  unfold c2True
  refine csSup_le ⟨_, ⟨(a, 28), ⟨⟨le_rfl, hab⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨yc, y⟩, ⟨h1, h2⟩, rfl⟩
  exact h yc h1 y h2

/-- `sup W(ln(y/y_c))` over a cell from a bound of `W(ln z)` on `z ∈ [y₀/b, y₁/a]`. -/
theorem wSup_le {a b y0 y1 c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy0 : 0 < y0) (hy : y0 ≤ y1)
    (h : ∀ z ∈ Icc (y0 / b) (y1 / a), Wz z ≤ c) : wSup a b y0 y1 ≤ c := by
  unfold wSup
  refine csSup_le ⟨_, ⟨(a, y0), ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hy⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨yc, y⟩, ⟨h1, h2⟩, rfl⟩
  have ycp : 0 < yc := lt_of_lt_of_le ha h1.1
  have yp : 0 < y := lt_of_lt_of_le hy0 h2.1
  change WU (Real.log (y / yc)) ≤ c
  rw [WU_log (div_pos yp ycp)]
  exact h _ ⟨div_le_div₀ yp.le h2.1 ycp h1.2, div_le_div₀ (yp.le.trans h2.2) h2.2 ha h1.1⟩

/-- Data for one launch cell: five window bounds and one sum. -/
def C3Tab (a b c : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ k < 5, ∀ z ∈ Icc (yWk k / b) (3 / 2 * yWk k / a), Wz z ≤ w k) ∧
    ∑ k ∈ Finset.range 5, w k * (3 / 2 * yWk k / 28) * (1 + gU / yWk k ^ 4) * Real.exp (Kb / yWk k) ≤ c

theorem DU_log {y : ℝ} (hy : 0 < y) : DU (Real.log y) = 1 + gU / y ^ 4 ∧ phiU (Real.log y) = Real.exp (Kb / y) := by
  constructor
  · unfold DU
    rw [show -(4 * Real.log y) = -(((4 : ℕ) : ℝ) * Real.log y) by norm_num, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy, div_eq_mul_inv]
  · unfold phiU; rw [Real.exp_neg, Real.exp_log hy, div_eq_mul_inv]

theorem c3True_le {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : C3Tab a b c) : c3True a b ≤ c := by
  obtain ⟨w, hw, hs⟩ := h
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) hs
  have yk : 0 < yWk k := by unfold yWk; positivity
  unfold c3Term
  rw [(DU_log yk).1, (DU_log yk).2]
  have := wSup_le ha hab yk (show yWk k ≤ 3 / 2 * yWk k by linarith) (hw k (Finset.mem_range.1 hk))
  have g0 : 0 < gU := by unfold gU; norm_num
  gcongr

/-! ### `q_D` -/

/-- Partial sum of `n` terms plus the geometric tail. -/
theorem qDsum_le (n : ℕ) :
    ∑' i : ℕ, qDSeries i ≤ ∑ i ∈ Finset.range n, Wz (350 / 56 * (3 / 2) ^ i) +
      Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ n / (1 - 16 / 81) := by
  have e : ∀ i : ℕ, qDSeries i = Wz (350 / 56 * (3 / 2) ^ i) := fun i => by
    unfold qDSeries ell1
    rw [← WU_log (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hB : 0 < BB := Real.exp_pos _
  have hE : 0 < EE := Real.exp_pos _
  have bb : Real.exp (6 / 5) * (3 / 2) ^ 4 * BB = 1 := by
    have : ((3 : ℝ) / 2) ^ 4 = Real.exp (4 * ell1) := by
      unfold ell1; rw [show (4 : ℝ) * Real.log (3 / 2) = ((4 : ℕ) : ℝ) * Real.log (3 / 2) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    unfold BB; rw [this, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
  have up : ∀ i : ℕ, Wz (350 / 56 * (3 / 2) ^ i) ≤ Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ i := fun i => by
    set z : ℝ := 350 / 56 * (3 / 2) ^ i with hz
    have zp : 0 < z := by positivity
    have e6 : 0 < Real.exp (6 / 5) := Real.exp_pos _
    have hp : (((3 : ℝ) / 2) ^ i) ^ 4 * (16 / 81) ^ i = 1 := by
      rw [← pow_mul, mul_comm i 4, pow_mul, ← mul_pow]; norm_num
    have key : Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ i * z ^ 4 = Real.exp (6 / 5) * (3 / 2) ^ 4 := by
      rw [hz, mul_pow]; linear_combination (Real.exp (6 / 5) * (3 / 2) ^ 4) * hp
    unfold Wz
    rw [div_le_iff₀ (by positivity)]
    have k2 : Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ i * (BB * z ^ 8) = z ^ 4 := by
      linear_combination (BB * z ^ 4) * key + z ^ 4 * bb
    have k3 : 0 ≤ Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ i * (EE + z ^ 4) := by positivity
    nlinarith
  have hg : Summable fun i : ℕ => Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * ((16 : ℝ) / 81) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable fun i : ℕ => Wz (350 / 56 * (3 / 2) ^ i) :=
    Summable.of_nonneg_of_le (fun i => by unfold Wz; positivity) up hg
  rw [tsum_congr e, ← hs.sum_add_tsum_nat_add n]
  gcongr
  have hs' := (summable_nat_add_iff n).2 hs
  have hg' := (summable_nat_add_iff n).2 hg
  refine (hs'.tsum_le_tsum (fun i => up (i + n)) hg').trans (le_of_eq ?_)
  have : ∀ i : ℕ, Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * ((16 : ℝ) / 81) ^ (i + n)
      = Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ n * (16 / 81) ^ i := fun i => by rw [pow_add]; ring
  rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem qD_of {c : ℝ} (n : ℕ)
    (h : (1 + gU / 350 ^ 4) * Real.exp (Kb / 350) * (∑ i ∈ Finset.range n, Wz (350 / 56 * (3 / 2) ^ i) +
      Real.exp (6 / 5) * (56 / 350 * (3 / 2)) ^ 4 * (16 / 81) ^ n / (1 - 16 / 81)) / wminU ≤ c) : T_qD ≤ c := by
  refine le_trans ?_ h
  have w0 : 0 < wminU := by unfold wminU; norm_num
  have d := DU_log (show (0 : ℝ) < 350 by norm_num)
  have g0 : 0 < gU := by unfold gU; norm_num
  unfold T_qD
  rw [d.1, d.2]
  gcongr
  exact qDsum_le n

/-! ### `∫ W e^{−2σ}` -/

/-- The integral over `[−R, R]` plus the two exponential tails. -/
theorem intW_of {c R : ℝ} (h : (∫ σ in (-R)..R, WU σ * Real.exp (-(2 * σ))) +
      (Real.exp (6 / 5 - 2 * R) / 2 + Real.exp (4 * ell1 + 6 / 5 - 6 * R) / 6) ≤ c) (hR : 0 ≤ R) : T_int_W_em2s ≤ c := by
  set f : ℝ → ℝ := fun σ => WU σ * Real.exp (-(2 * σ)) with hf
  have hc : Continuous f := continuous_WU.mul (by fun_prop)
  have f0 : ∀ σ, 0 ≤ f σ := fun σ => by simp only [hf]; unfold WU; positivity
  have uL : ∀ σ, f σ ≤ Real.exp (6 / 5) * Real.exp (2 * σ) := fun σ => by
    have : WU σ ≤ Real.exp (4 * (σ + 3 / 10)) := by
      unfold WU
      rw [show Real.exp (4 * (σ + 3 / 10)) = (Real.exp (-(4 * (σ + 3 / 10))))⁻¹ from by rw [← Real.exp_neg, neg_neg]]
      exact inv_anti₀ (Real.exp_pos _) (by have := Real.exp_pos (4 * (σ - ell1 - 3 / 10)); linarith)
    calc f σ ≤ Real.exp (4 * (σ + 3 / 10)) * Real.exp (-(2 * σ)) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have uR : ∀ σ, f σ ≤ Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ) := fun σ => by
    have : WU σ ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) := by
      unfold WU
      rw [Real.exp_neg (4 * (σ - ell1 - 3 / 10))]
      exact inv_anti₀ (Real.exp_pos _) (by have := Real.exp_pos (-(4 * (σ + 3 / 10))); linarith)
    calc f σ ≤ Real.exp (-(4 * (σ - ell1 - 3 / 10))) * Real.exp (-(2 * σ)) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have gL : IntegrableOn (fun σ => Real.exp (6 / 5) * Real.exp (2 * σ)) (Iic (-R)) :=
    (integrableOn_exp_mul_Iic (by norm_num) (-R)).const_mul _
  have gR : IntegrableOn (fun σ => Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * σ)) (Ioi R) :=
    (integrableOn_exp_mul_Ioi (by norm_num) R).const_mul _
  have iL : IntegrableOn f (Iic (-R)) := gL.mono' hc.aestronglyMeasurable (ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 σ)]; exact uL σ)
  have iR : IntegrableOn f (Ioi R) := gR.mono' hc.aestronglyMeasurable (ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 σ)]; exact uR σ)
  have iM : IntegrableOn f (Ioi (-R)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show -R ≤ R by linarith)]
    exact (hc.integrableOn_Ioc).union iR
  have e1 : ∫ σ, f σ = (∫ σ in Iic (-R), f σ) + ∫ σ in Ioi (-R), f σ := (intervalIntegral.integral_Iic_add_Ioi iL iM).symm
  have e2 : ∫ σ in Ioi (-R), f σ = (∫ σ in (-R)..R, f σ) + ∫ σ in Ioi R, f σ :=
    (intervalIntegral.integral_interval_add_Ioi iM iR).symm
  have bL : ∫ σ in Iic (-R), f σ ≤ Real.exp (6 / 5 - 2 * R) / 2 := by
    refine (setIntegral_mono iL gL uL).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Iic (by norm_num), ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have bR : ∫ σ in Ioi R, f σ ≤ Real.exp (4 * ell1 + 6 / 5 - 6 * R) / 6 := by
    refine (setIntegral_mono iR gR uR).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    rw [show Real.exp (4 * ell1 + 6 / 5) * (-Real.exp (-6 * R) / -6) = Real.exp (4 * ell1 + 6 / 5) * Real.exp (-6 * R) / 6 by ring, ← Real.exp_add]
    congr 2; ring
  change ∫ σ, f σ ≤ c
  rw [e1, e2]
  linarith

/-! ### `c'_j`: `F_j(U)/U` is a polynomial in `t = 1/(1 + U²)` -/

/-- `Σ_{k=2}^{7} a_k t^k`. -/
def P7 (a : Fin 6 → ℝ) (t : ℝ) : ℝ := a 0 * t ^ 2 + a 1 * t ^ 3 + a 2 * t ^ 4 + a 3 * t ^ 5 + a 4 * t ^ 6 + a 5 * t ^ 7

/-- `(p U d/dU − c)` on `U·P7 a (1/(1+U²))`, for `a₇ = 0`. -/
def stp (c : ℝ) (a : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(pExp - c - 2 * pExp * 2) * a 0, (pExp - c - 2 * pExp * 3) * a 1 + 2 * pExp * 2 * a 0, (pExp - c - 2 * pExp * 4) * a 2 + 2 * pExp * 3 * a 1,
    (pExp - c - 2 * pExp * 5) * a 3 + 2 * pExp * 4 * a 2, (pExp - c - 2 * pExp * 6) * a 4 + 2 * pExp * 5 * a 3, 2 * pExp * 6 * a 4]

theorem dopSub_P7 (c : ℝ) (a : Fin 6 → ℝ) (h7 : a 5 = 0) :
    DopSub c (fun U => U * P7 a (1 / (1 + U ^ 2))) = fun U => U * P7 (stp c a) (1 / (1 + U ^ 2)) := by
  funext U
  have h1 : 1 + U ^ 2 ≠ 0 := by positivity
  have ht : HasDerivAt (fun U : ℝ => 1 / (1 + U ^ 2)) (-(2 * U) * (1 / (1 + U ^ 2)) ^ 2) U := by
    have := ((hasDerivAt_pow 2 U).const_add 1).inv h1
    simp only [one_div]
    exact this.congr_deriv (by rw [div_eq_mul_inv, inv_pow]; norm_num)
  have p : ∀ n : ℕ, HasDerivAt (fun U : ℝ => (1 / (1 + U ^ 2)) ^ n) ((n : ℝ) * (1 / (1 + U ^ 2)) ^ (n - 1) * (-(2 * U) * (1 / (1 + U ^ 2)) ^ 2)) U :=
    fun n => ht.pow n
  have hP : HasDerivAt (fun U : ℝ => P7 a (1 / (1 + U ^ 2))) _ U :=
    (((((p 2).const_mul (a 0)).add ((p 3).const_mul (a 1))).add ((p 4).const_mul (a 2))).add ((p 5).const_mul (a 3))).add
      ((p 6).const_mul (a 4)) |>.add ((p 7).const_mul (a 5))
  have hF := ((hasDerivAt_id U).mul hP).deriv
  have key : U ^ 2 * (1 / (1 + U ^ 2)) = 1 - 1 / (1 + U ^ 2) := by field_simp; ring
  unfold DopSub
  rw [show deriv (fun U => U * P7 a (1 / (1 + U ^ 2))) U = _ from hF]
  simp only [id, stp]
  generalize 1 / (1 + U ^ 2) = t at key ⊢
  simp only [P7, h7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  norm_num
  linear_combination (-(2 * pExp) * U * (2 * a 0 * t ^ 2 + 3 * a 1 * t ^ 3 + 4 * a 2 * t ^ 4 + 5 * a 3 * t ^ 5 + 6 * a 4 * t ^ 6)) * key

def cp0 : Fin 6 → ℝ := ![pExp ^ 2 - pExp - 3 * pExp ^ 2, 3 * pExp ^ 2, 0, 0, 0, 0]

theorem PhiF_eq : PhiF = fun U => U * P7 cp0 (1 / (1 + U ^ 2)) := by
  funext U
  have h1 : 1 + U ^ 2 ≠ 0 := by positivity
  simp only [PhiF, LemmaO.coefA, LemmaO.coefB, P7, cp0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

def cpC : ℕ → Fin 6 → ℝ
  | 0 => stp 2 (stp 3 cp0)
  | n + 1 => stp 4 (cpC n)

theorem cpF_eq {j : ℕ} (hj : j ≤ 2) : cpF j = fun U => U * P7 (cpC j) (1 / (1 + U ^ 2)) := by
  have h0 : DopSub 2 (DopSub 3 PhiF) = fun U => U * P7 (cpC 0) (1 / (1 + U ^ 2)) := by
    rw [PhiF_eq, dopSub_P7 3 cp0 (by simp [cp0]), dopSub_P7 2 _ (by simp [stp, cp0])]; rfl
  unfold cpF
  interval_cases j
  · simpa using h0
  · simp only [Function.iterate_one, h0]
    rw [dopSub_P7 4 _ (by simp [cpC, stp, cp0])]; rfl
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, h0]
    rw [dopSub_P7 4 _ (by simp [cpC, stp, cp0]), dopSub_P7 4 _ (by simp [cpC, stp, cp0])]; rfl

theorem kCprime_of {j : ℕ} (hj : j ≤ 2) {c : ℝ} (h : ∀ t ∈ Icc (100 / 101 : ℝ) 1, |P7 (cpC j) t| ≤ c) :
    PwLe (kCprime j) (Ioc 0 (1 / 10)) c := by
  intro U hU
  have := h (1 / (1 + U ^ 2)) ⟨by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hU.1, hU.2], by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg U]⟩
  unfold kCprime
  rw [cpF_eq hj, abs_mul, abs_of_pos hU.1, mul_div_cancel_left₀ _ hU.1.ne']
  exact this

/-- info: 'CWFlow.Hairclip.Redux2.kCprime_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kCprime_of
/-- info: 'CWFlow.Hairclip.Redux2.intW_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intW_of
end CWFlow.Hairclip.Redux2
