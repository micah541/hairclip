import CWFlow.Hairclip.Redux.LamSmooth

/-!
# REDUX, review R_LEAN23 F-2: `NumNl0.lin0–2`, `off`, `sl0–2` from finite data

Data for one component `i` on `[a, b]`: a partition `t`, cell bounds `½|∂²_αΛ_i(β, x)| ≤ M_j` (`|β| ≤ 5·10⁻⁴`, `x` in cell `j`
off the finite set `Bad`), the integral of `L_i²/ρ` (of `|L_i|`, of `L₀L₁/ρ`), `L_i = ∂_αΛ_i(0, ·)`, and the finite sum
`Σ M_j² ∫_cell 1/ρ`. All integrability is derived from `NumNlInt` (proved from regularity, `numNlInt_of`).
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.ModM

variable {S : Shrinker} {D : SlowData}

theorem stepF_nonneg {t M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i) : ∀ (n : ℕ) (x : ℝ), 0 ≤ stepF t M n x
  | 0, _ => hM 0
  | n + 1, x => by unfold stepF; split_ifs; exacts [stepF_nonneg hM n x, hM _]

/-- The cell bounds of the second `α`-derivative of `Λ_i` on `[a, b]`. -/
structure LamCells (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (i : Fin 3) (t M : ℕ → ℝ) (n : ℕ) (a b : ℝ) : Prop where
  mono : Monotone t
  left : t 0 = a
  right : t (n + 1) = b
  nonneg : ∀ j, 0 ≤ M j
  bound : ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j + 1)), x ∉ Bad S B Bf → ∀ β, |β| ≤ 5e-4 →
    |iteratedDeriv 2 (fun a => ModM.Lam S D (PsiI S D i) a x) β| ≤ 2 * M j

section meas

variable {F : ℝ → ℝ → ℝ} {L m w : ℝ → ℝ} {a b A : ℝ}

/-- `L` is measurable as the limit of `F(α_n, ·)/α_n`. -/
theorem aesm_of_expand (hA : 0 < A) (hF : ∀ α, |α| ≤ A → AEStronglyMeasurable (F α) (volume.restrict (Ioc a b)))
    (hx : ∀ α, |α| ≤ A → ∀ᵐ x, x ∈ Ioc a b → ∃ r, F α x = α * (L x + r) ∧ |r| ≤ |α| * m x) :
    AEStronglyMeasurable L (volume.restrict (Ioc a b)) := by
  set s : ℕ → ℝ := fun n => A * (1 / ((n : ℝ) + 1)) with hs
  have sp : ∀ n, 0 < s n := fun n => by simp only [hs]; positivity
  have sA : ∀ n, |s n| ≤ A := fun n => by
    rw [abs_of_pos (sp n)]
    refine mul_le_of_le_one_right hA.le ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have s0 : Tendsto s atTop (𝓝 0) := by simpa [hs] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => (s n)⁻¹ * F (s n) x)
    (fun n => (hF _ (sA n)).const_mul _) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_all_iff.2 fun n => hx (s n) (sA n)] with x hxx hxm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (g := fun n => s n * m x) (by simpa using s0.mul_const (m x))
  obtain ⟨r, e, hr⟩ := hxx n hxm
  rw [e, ← mul_assoc, inv_mul_cancel₀ (sp n).ne', one_mul, add_sub_cancel_left, Real.norm_eq_abs]
  rwa [abs_of_pos (sp n)] at hr

theorem intervalIntegrable_of_le {f g : ℝ → ℝ} (hab : a ≤ b) (hm : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hg : IntervalIntegrable g volume a b) (h : ∀ᵐ x, x ∈ Ioc a b → |f x| ≤ g x) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  exact Integrable.mono' hg hm ((ae_restrict_iff' measurableSet_Ioc).2 (by simpa [Real.norm_eq_abs] using h))

theorem intervalIntegrable_aesm {f : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf).aestronglyMeasurable

end meas

/-- The expansion with `|r| ≤ |α| m` from the cells. -/
theorem LamCells.expand {C : E02C} {B Bf : Finset ℝ} {i : Fin 3} {t M : ℕ → ℝ} {n : ℕ} {a b : ℝ}
    (h : LamCells S D B Bf i t M n a b) (hlo : -2.25 ≤ S.sigmaTip) (hsm : SlowSm D B) (hf : F3Reg D Bf)
    (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) (ha : 0 ≤ a) (hb : b ≤ S.xChi1) {α : ℝ} (hα : |α| ≤ 5e-4) :
    ∀ᵐ x, x ∈ Ioc a b → ∃ r, ModM.Lam S D (PsiI S D i) α x = α * (LamL S D (PsiI S D i) x + r) ∧ |r| ≤ |α| * stepF t M n x := by
  have hm : ∀ x ∈ Icc a b, x ∉ Bad S B Bf → ∀ β, |β| ≤ 5e-4 →
      |iteratedDeriv 2 (fun a => ModM.Lam S D (PsiI S D i) a x) β| ≤ 2 * stepF t M n x := by
    intro x hx hB β hβ
    obtain ⟨j, hj, hxj, e⟩ := stepF_cell (M := M) h.mono n (by rw [h.left, h.right]; exact hx)
    rw [e]; exact h.bound j hj x hxj hB β hβ
  filter_upwards [ae_good (S := S) (B := B) (Bf := Bf) (a := a) (b := b)] with x hx hxm
  obtain ⟨hbad, -⟩ := hx hxm
  have hbad' := hbad
  simp only [Bad, Finset.mem_insert, Finset.mem_union, not_or] at hbad
  obtain ⟨b0, b1, b2, b3⟩ := hbad
  have hx1 : x ≤ S.xChi1 := hxm.2.trans hb
  have hX : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  have hx0 : 0 < x := lt_of_le_of_lt ha hxm.1
  exact lam_expand (abs_nonneg α) (cd_PsiI hf i ⟨by linarith, by linarith⟩ b3 b0 b1)
    (fun β hβ => ⟨by simpa using al_state S D hT hag ⟨hx0.le, hx1⟩ (hβ.trans hα) (z := 0) (by norm_num), hsm x b2⟩)
    (fun β hβ => hm x (Ioc_subset_Icc_self hxm) hbad' β (hβ.trans hα)) le_rfl

/-- Standing (proved or structural) hypotheses. -/
structure LamStd (S : Shrinker) (D : SlowData) (C : E02C) (B Bf : Finset ℝ) : Prop where
  hlo : -2.25 ≤ S.sigmaTip
  hhi : S.sigmaTip ≤ -2.249
  hsm : SlowSm D B
  hf : F3Reg D Bf
  hT : NumE0T S D C
  hag : 6 * (1 - C.AG_MIN) < 1
  hI : NumNlInt S D

theorem LamStd.int {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) (i : Fin 3) {α : ℝ} (hα : |α| ≤ 5e-4) :
    NlIntPsi S D (PsiI S D i) α := by
  fin_cases i
  exacts [h.hI.p0 α hα, h.hI.p1 α hα, h.hI.p2 α hα]

theorem LamStd.x0 {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) : 0 ≤ S.xChi0 := by
  have := h.hhi; unfold Shrinker.xChi0; linarith
theorem LamStd.x01 {C : E02C} {B Bf : Finset ℝ} (_ : LamStd S D C B Bf) : S.xChi0 ≤ S.xChi1 := by
  unfold Shrinker.xChi0 Shrinker.xChi1; linarith

theorem rho_inv_ii (a b : ℝ) : IntervalIntegrable (fun x => 1 / rho x) volume a b :=
  (continuous_const.div (contDiff_rhoX.continuous) fun x => (rho_pos x).ne').intervalIntegrable _ _

/-- The core facts of one component: measurability and integrability of `L`, `L²/ρ`, `m²/ρ`. -/
theorem core_facts {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) {i : Fin 3} {t M : ℕ → ℝ} {n : ℕ}
    (hc : LamCells S D B Bf i t M n 0 S.xChi0) :
    AEStronglyMeasurable (LamL S D (PsiI S D i)) (volume.restrict (Ioc 0 S.xChi0)) ∧
      IntervalIntegrable (fun x => 1 / rho x * LamL S D (PsiI S D i) x ^ 2) volume 0 S.xChi0 ∧
      IntervalIntegrable (fun x => 1 / rho x * stepF t M n x ^ 2) volume 0 S.xChi0 ∧
      (∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * stepF t M n x ^ 2)
        = ∑ j ∈ Finset.range (n + 1), M j ^ 2 * ∫ x in (t j)..(t (j + 1)), 1 / rho x := by
  have hx := fun α (hα : |α| ≤ 5e-4) => hc.expand h.hlo h.hsm h.hf h.hT h.hag le_rfl h.x01 hα
  have hm := aesm_of_expand (by norm_num : (0 : ℝ) < 5e-4)
    (fun α hα => intervalIntegrable_aesm h.x0 ((h.int i hα).lam_core h.x0 h.x01)) hx
  obtain ⟨i1, e1⟩ := stepF_integral (M := M) hc.mono (· ^ 2) n (rho_inv_ii _ _)
  rw [hc.left, hc.right] at i1 e1
  refine ⟨hm, ?_, i1, e1⟩
  have hA : |(5e-4 : ℝ)| ≤ 5e-4 := by norm_num
  have iF := (h.int i hA).lamSq
  refine intervalIntegrable_of_le h.x0 ?_ ((iF.const_mul (2 * (5e-4 ^ 2)⁻¹)).add (i1.const_mul (2 * 5e-4 ^ 2))) ?_
  · exact ((intervalIntegrable_aesm h.x0 (rho_inv_ii 0 S.xChi0)).mul (hm.pow 2))
  filter_upwards [hx 5e-4 hA] with x hxx hxm
  obtain ⟨r, e, hr⟩ := hxx hxm
  have hρ := rho_pos x
  have hr2 : r ^ 2 ≤ 5e-4 ^ 2 * stepF t M n x ^ 2 := by
    rw [← sq_abs r, ← mul_pow]
    have : |(5e-4 : ℝ)| = 5e-4 := by norm_num
    rw [this] at hr
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [e, abs_of_nonneg (by positivity)]
  set l := LamL S D (PsiI S D i) x
  have h1 : l ^ 2 ≤ 2 * (l + r) ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (l + 2 * r)]
  calc 1 / rho x * l ^ 2 ≤ 1 / rho x * (2 * (l + r) ^ 2 + 2 * (5e-4 ^ 2 * stepF t M n x ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

/-- **`NumNl0.lin_i`.** -/
theorem lin_of_cells {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) {i : Fin 3} {t M : ℕ → ℝ} {n : ℕ} {N1 N2 c : ℝ}
    (hc : LamCells S D B Bf i t M n 0 S.xChi0) (h1 : 0 < N1) (h2 : 0 < N2)
    (eL : ∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * LamL S D (PsiI S D i) x ^ 2 ≤ N1 ^ 2)
    (eM : ∑ j ∈ Finset.range (n + 1), M j ^ 2 * ∫ x in (t j)..(t (j + 1)), 1 / rho x ≤ N2 ^ 2) (hC : N1 + 5e-4 * N2 ≤ c) :
    ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, ModM.Lam S D (PsiI S D i) α x ^ 2 / rho x ≤ (c * α) ^ 2 := by
  intro α hα
  obtain ⟨-, iL, iM, e⟩ := core_facts h hc
  have := l2_env (w := fun x => 1 / rho x) (F := ModM.Lam S D (PsiI S D i) α) (α := α) (A := 5e-4) h.x0
    (fun x _ => by have := rho_pos x; positivity) (by norm_num) h1 h2 ?_ (fun x _ => stepF_nonneg hc.nonneg n x) iL iM eL
    (e.le.trans eM) hC
  · simpa only [one_div_mul_eq_div] using this
  · filter_upwards [hc.expand h.hlo h.hsm h.hf h.hT h.hag le_rfl h.x01 hα] with x hx hxm
    obtain ⟨r, e, hr⟩ := hx hxm
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg α)
    have := mul_le_mul_of_nonneg_right hα (stepF_nonneg hc.nonneg n x (t := t)); linarith

/-- **`NumNl0.sl_i`.** -/
theorem sl_of_cells {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) {i : Fin 3} {t M : ℕ → ℝ} {n : ℕ} {I1 I2 c : ℝ}
    (hc : LamCells S D B Bf i t M n S.xChi0 S.xChi1)
    (eL : ∫ x in S.xChi0..S.xChi1, |LamL S D (PsiI S D i) x| ≤ I1)
    (eM : ∑ j ∈ Finset.range (n + 1), M j * (t (j + 1) - t j) ≤ I2) (hC : I1 + 5e-4 * I2 ≤ c) :
    ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |ModM.Lam S D (PsiI S D i) α x| ≤ c * |α| := by
  have hx := fun α (hα : |α| ≤ 5e-4) => hc.expand h.hlo h.hsm h.hf h.hT h.hag h.x0 le_rfl hα
  have iF := fun α (hα : |α| ≤ 5e-4) => (h.int i hα).lam_strip h.x0 h.x01
  have hm := aesm_of_expand (by norm_num : (0 : ℝ) < 5e-4) (fun α hα => intervalIntegrable_aesm h.x01 (iF α hα)) hx
  obtain ⟨i1, e1⟩ := stepF_integral (M := M) hc.mono id n (intervalIntegrable_const (c := (1 : ℝ)))
  rw [hc.left, hc.right] at i1 e1
  simp only [one_mul, id, intervalIntegral.integral_const, smul_eq_mul, mul_one] at i1 e1
  have hA : |(5e-4 : ℝ)| ≤ 5e-4 := by norm_num
  have iL : IntervalIntegrable (LamL S D (PsiI S D i)) volume S.xChi0 S.xChi1 := by
    refine intervalIntegrable_of_le h.x01 hm (((iF _ hA).abs.const_mul (5e-4)⁻¹).add (i1.const_mul 5e-4)) ?_
    filter_upwards [hx 5e-4 hA] with x hxx hxm
    obtain ⟨r, e, hr⟩ := hxx hxm
    rw [e, abs_mul]
    have h5 : |(5e-4 : ℝ)| = 5e-4 := by norm_num
    rw [h5] at hr ⊢
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
    have := abs_sub (LamL S D (PsiI S D i) x + r) r
    rw [add_sub_cancel_right] at this; linarith
  intro α hα
  refine l1_env h.x01 (by norm_num) ?_ (fun x _ => stepF_nonneg hc.nonneg n x) iL i1 eL (e1.le.trans eM) hC
  filter_upwards [hx α hα] with x hxx hxm
  obtain ⟨r, e, hr⟩ := hxx hxm
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg α)
  have := mul_le_mul_of_nonneg_right hα (stepF_nonneg hc.nonneg n x (t := t)); linarith

/-- **`NumNl0.off`.** -/
theorem off_of_cells {C : E02C} {B Bf : Finset ℝ} (h : LamStd S D C B Bf) {t M t' M' : ℕ → ℝ} {n n' : ℕ}
    {N1 N2 N1' N2' I c : ℝ} (hc : LamCells S D B Bf 0 t M n 0 S.xChi0) (hc' : LamCells S D B Bf 1 t' M' n' 0 S.xChi0)
    (h1 : 0 < N1) (h2 : 0 < N2) (h1' : 0 < N1') (h2' : 0 < N2')
    (eL : ∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * LamL S D (PsiI S D 0) x ^ 2 ≤ N1 ^ 2)
    (eL' : ∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * LamL S D (PsiI S D 1) x ^ 2 ≤ N1' ^ 2)
    (eM : ∑ j ∈ Finset.range (n + 1), M j ^ 2 * ∫ x in (t j)..(t (j + 1)), 1 / rho x ≤ N2 ^ 2)
    (eM' : ∑ j ∈ Finset.range (n' + 1), M' j ^ 2 * ∫ x in (t' j)..(t' (j + 1)), 1 / rho x ≤ N2' ^ 2)
    (eP : |∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * (LamL S D (PsiI S D 0) x * LamL S D (PsiI S D 1) x)| ≤ I)
    (hC : I + (5e-4 * (N1 * N2' + N1' * N2) + 5e-4 ^ 2 * (N2 * N2')) ≤ c) :
    ∀ α : ℝ, |α| ≤ 5e-4 →
      |∫ x in (0 : ℝ)..S.xChi0, ModM.Lam S D (PsiI S D 0) α x * ModM.Lam S D (PsiI S D 1) α x / rho x| ≤ c * α ^ 2 := by
  intro α hα
  obtain ⟨mL, iL, iM, e⟩ := core_facts h hc
  obtain ⟨mL', iL', iM', e'⟩ := core_facts h hc'
  have hw : ∀ x ∈ Ioc 0 S.xChi0, 0 ≤ 1 / rho x := fun x _ => by have := rho_pos x; positivity
  have iP : IntervalIntegrable (fun x => 1 / rho x * (LamL S D (PsiI S D 0) x * LamL S D (PsiI S D 1) x)) volume 0 S.xChi0 := by
    refine intervalIntegrable_of_le h.x0 ((intervalIntegrable_aesm h.x0 (rho_inv_ii 0 S.xChi0)).mul (mL.mul mL')) (iL.add iL')
      (Eventually.of_forall fun x hx => ?_)
    rw [abs_mul, abs_of_nonneg (hw x hx), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (LamL S D (PsiI S D 0) x + LamL S D (PsiI S D 1) x),
      sq_nonneg (LamL S D (PsiI S D 0) x - LamL S D (PsiI S D 1) x), sq_nonneg (LamL S D (PsiI S D 0) x),
      sq_nonneg (LamL S D (PsiI S D 1) x)]
  -- choose the remainders
  have ex : ∀ {i : Fin 3} {t M : ℕ → ℝ} {n : ℕ}, LamCells S D B Bf i t M n 0 S.xChi0 → ∃ r : ℝ → ℝ, ∀ᵐ x, x ∈ Ioc 0 S.xChi0 →
      ModM.Lam S D (PsiI S D i) α x = α * (LamL S D (PsiI S D i) x + r x) ∧ |r x| ≤ 5e-4 * stepF t M n x := by
    intro i t M n hc
    classical
    have hx := hc.expand h.hlo h.hsm h.hf h.hT h.hag le_rfl h.x01 hα
    refine ⟨fun x => if q : ∃ r, ModM.Lam S D (PsiI S D i) α x = α * (LamL S D (PsiI S D i) x + r) ∧ |r| ≤ |α| * stepF t M n x
      then q.choose else 0, ?_⟩
    filter_upwards [hx] with x hxx hxm
    have q := hxx hxm
    simp only [dif_pos q]
    exact ⟨q.choose_spec.1, q.choose_spec.2.trans (mul_le_mul_of_nonneg_right hα (stepF_nonneg hc.nonneg n x))⟩
  obtain ⟨r, hr⟩ := ex hc
  obtain ⟨r', hr'⟩ := ex hc'
  have := prod_env (w := fun x => 1 / rho x) h.x0 hw (by norm_num) h1 h2 h1' h2' hr hr' (fun x _ => stepF_nonneg hc.nonneg n x)
    (fun x _ => stepF_nonneg hc'.nonneg n' x) iL iM iL' iM' iP eL (e.le.trans eM) eL' (e'.le.trans eM') eP hC
  simpa only [one_div_mul_eq_div] using this

/-- info: 'CWFlow.Hairclip.Redux.lin_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_of_cells
/-- info: 'CWFlow.Hairclip.Redux.sl_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sl_of_cells
/-- info: 'CWFlow.Hairclip.Redux.off_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms off_of_cells

end CWFlow.Hairclip.Redux
