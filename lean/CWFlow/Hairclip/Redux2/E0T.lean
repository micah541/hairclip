import CWFlow.Hairclip.Redux2.CfCells
import CWFlow.Hairclip.Redux2.Forms
import CWFlow.Hairclip.Redux.All

/-!
# REDUX2: `NumE0T S D e02C` and `NumE0N S D e02C` from the forms that `e02.py` and `gab.py` evaluate

`c3s`: only the sorted third partials (`i ≤ j ≤ l`) are premises; the other orders follow from Schwarz' theorem.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.E02S.NlJ
open CWFlow.Hairclip.Redux

variable {S : Shrinker} {D : SlowData}

/-! ### Third partials on the strip -/

/-- A bound of the sorted third partials bounds all of them. -/
theorem sorted3 {G : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (cG : ContDiffOn ℝ 4 G U)
    {T : Fin 3 → Fin 3 → Fin 3 → ℝ} (s1 : ∀ i j l, T i j l = T j i l) (s2 : ∀ i j l, T i j l = T i l j) {P : Fin 3 → Fin 3 → Fin 3 → Prop}
    (p1 : ∀ i j l, P i j l → P j i l) (p2 : ∀ i j l, P i j l → P i l j) {y : Fin 3 → ℝ} (hy : y ∈ U)
    (h : ∀ i j l, i ≤ j → j ≤ l → P i j l → |pdv l (pdv j (pdv i G)) y| ≤ T i j l) (i j l : Fin 3) (hP : P i j l) :
    |pdv l (pdv j (pdv i G)) y| ≤ T i j l := by
  have c3 : ∀ i, ContDiffOn ℝ 3 (pdv i G) U := fun i => cd_pdv (n := 3) hU cG i
  have a : ∀ i j l, pdv l (pdv j (pdv i G)) y = pdv j (pdv l (pdv i G)) y := fun i j l =>
    pdv_comm hU ((c3 i).of_le (by norm_num)) l j hy
  have b : ∀ i j l, pdv l (pdv j (pdv i G)) y = pdv l (pdv i (pdv j G)) y := fun i j l =>
    eqOn_pdv hU (pdv_comm hU (cG.of_le (by norm_num)) j i) l hy
  -- first two sorted
  have k1 : ∀ i j l, i ≤ j → P i j l → |pdv l (pdv j (pdv i G)) y| ≤ T i j l := by
    intro i j l hij hP
    rcases le_total j l with hjl | hjl
    · exact h i j l hij hjl hP
    · rw [a, s2]
      rcases le_total i l with hil | hil
      · exact h i l j hil hjl (p2 _ _ _ hP)
      · rw [b, s1]; exact h l i j hil hij (p1 _ _ _ (p2 _ _ _ hP))
  rcases le_total i j with hij | hij
  · exact k1 i j l hij hP
  · rw [b, s1]; exact k1 j i l hij (p1 _ _ _ hP)

/-- `i! j! l! · C3S`. -/
def c3T (C : E02C) (i j l : Fin 3) : ℝ :=
  let z := (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if l = 0 then 1 else 0 : ℕ)
  let o := (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if l = 1 then 1 else 0 : ℕ)
  match z, o with
  | 0, 1 => 2 * C.C3S_012
  | 0, 2 => 2 * C.C3S_021
  | 0, 3 => 6 * C.C3S_030
  | 1, 0 => 2 * C.C3S_102
  | 1, 1 => C.C3S_111
  | 1, 2 => 2 * C.C3S_120
  | 2, 0 => 2 * C.C3S_201
  | 2, 1 => 2 * C.C3S_210
  | 3, 0 => 6 * C.C3S_300
  | _, _ => 0

/-! ### The premises -/

/-- Premises replacing `NumE0T S D e02C`. -/
structure E0TNum (S : Shrinker) (D : SlowData) : Prop where
  cf : CfTab S D
  alinQ : AlinDet S D e02C.ALIN_sq
  alinAB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 0 2 + acoef S D 1 0 0 b x 2 0) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 0 2 + acoef S D 1 0 0 b x 2 0) β| ≤ e02C.ALIN_AB
  alinWB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 1 2 + acoef S D 1 0 0 b x 2 1) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 1 2 + acoef S D 1 0 0 b x 2 1) β| ≤ e02C.ALIN_W1B
  alinBB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 2 2) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 2 2) β| ≤ e02C.ALIN_BB
  cdr : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 2.5e-4 → |deriv (fun b => cdrAt S D 1 0 b x) β| ≤ e02C.C_DR_CORE
  mstrip : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ β : ℝ, |β| ≤ 2.5e-4 →
      (∀ s ∈ ({1, -1} : Set ℝ), |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 0
          + s * cdrAt S D (chiSq S 0 x) (chiSq S 1 x) b x) β| ≤ e02C.M_STRIP_00) ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 1
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 0) β| ≤ e02C.M_STRIP_01 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 2
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 0) β| ≤ e02C.M_STRIP_02 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 1) β| ≤ e02C.M_STRIP_11 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 2
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 1) β| ≤ e02C.M_STRIP_12 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 2) β| ≤ e02C.M_STRIP_22
  c3s : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ 0.02) → ∀ i j l : Fin 3,
      i ≤ j → j ≤ l → ¬(i = 2 ∧ j = 2 ∧ l = 2) →
      |pdv l (pdv j (pdv i (Gu S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x))) y| ≤ c3T e02C i j l
  drift : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      e02C.AG_MIN ≤ 1 - |S.k x| * (uMax D x 0 + 0.02) ∧
      |S.q x| * |S.k x| / (4 * (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2) ≤ e02C.CD1 ∧
      |S.q x| * uMax D x 1 * S.k x ^ 2 / (4 * (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 3) ≤ e02C.CD0 ∧
      |S.q x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ≤ e02C.CA1 ∧
      |S.q x| * uMax D x 1 * |S.k x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2 ≤ e02C.CA0 ∧
      uMax D x 1 * |S.k x| / (1 - |S.k x| * (uMax D x 0 + 0.02)) ^ 2 ≤ e02C.CB0
  strip : (∫ x in S.xChi0..S.xChi1, rho x) ≤ e02C.IR ∧ (∫ x in S.xChi0..S.xChi1, rho x ^ 2 / wW x) ≤ e02C.IRW ^ 2 ∧
      ∀ x ∈ Icc S.xChi0 S.xChi1, rho x / wW x ≤ e02C.RW ∧ Real.sqrt (rho x / wW x) ≤ e02C.SRW
  comm : (∀ x ∈ Icc S.xChi0 S.xChi1, max (comAt S comB x) 0 * (rho x / wW x) ≤ e02C.SB) ∧
    (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x) ≤ e02C.IA ∧
    2 * (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x * PhiH x) ≤ e02C.SA ∧
    ∀ x ∈ Icc S.xChi0 S.xChi1,
      |comAt S comCoef3 x| * Real.sqrt (rho x / wW x) ≤ e02C.DS0 ∧ |comAt S comCoef2 x| * Real.sqrt (rho x / wW x) ≤ e02C.DS1 ∧
      |comAt S comCoef1 x| * Real.sqrt (rho x / wW x) ≤ e02C.DS2 ∧ |comAt S comCoef0 x| * Real.sqrt (rho x / wW x) ≤ e02C.DS3

theorem agmin_eq : e02C.AG_MIN = 0.9688182656730425 := rfl

theorem c3T_sum (C : E02C) (a0 a1 a2 : ℝ) :
    ∑ i, ![a0, a1, a2] i * ∑ j, ![a0, a1, a2] j * ∑ l, ![a0, a1, a2] l * (c3T C i j l / 6)
      = C.C3S_012 * a1 * a2 ^ 2 + C.C3S_021 * a1 ^ 2 * a2 + C.C3S_030 * a1 ^ 3 + C.C3S_102 * a0 * a2 ^ 2
          + C.C3S_111 * a0 * a1 * a2 + C.C3S_120 * a0 * a1 ^ 2 + C.C3S_201 * a0 ^ 2 * a2
          + C.C3S_210 * a0 ^ 2 * a1 + C.C3S_300 * a0 ^ 3 := by
  have v2 : (![a0, a1, a2] : Fin 3 → ℝ) 2 = a2 := rfl
  have e : ∀ i j l : Fin 3, c3T C i j l = ![![![6 * C.C3S_300, 2 * C.C3S_210, 2 * C.C3S_201], ![2 * C.C3S_210, 2 * C.C3S_120, C.C3S_111],
      ![2 * C.C3S_201, C.C3S_111, 2 * C.C3S_102]], ![![2 * C.C3S_210, 2 * C.C3S_120, C.C3S_111], ![2 * C.C3S_120, 6 * C.C3S_030, 2 * C.C3S_021],
      ![C.C3S_111, 2 * C.C3S_021, 2 * C.C3S_012]], ![![2 * C.C3S_201, C.C3S_111, 2 * C.C3S_102], ![C.C3S_111, 2 * C.C3S_021, 2 * C.C3S_012],
      ![2 * C.C3S_102, 2 * C.C3S_012, 0]]] i j l := by
    intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl
  simp only [e, Fin.sum_univ_three, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem drift_tame (h : E0TNum S D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) S.xChi1) {β : ℝ} (hβ : |β| ≤ 2.5e-4) :
    |S.k x| * (|u0d D β x 0| + 0.02) < 1 := by
  have := (drift_of_max (by rw [agmin_eq]; norm_num) h.drift x hx β hβ).1
  rw [agmin_eq] at this; linarith

theorem cf_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) S.xChi0) : ∃ q : Fin 7, x ∈ Icc (cfLo q) (cfHi S q) := by
  rcases le_total x 1 with a | a; · exact ⟨0, hx.1, a⟩
  rcases le_total x 2 with b | b; · exact ⟨1, a, b⟩
  rcases le_total x 4 with c | c; · exact ⟨2, b, c⟩
  rcases le_total x 8 with d | d; · exact ⟨3, c, d⟩
  rcases le_total x 12 with e | e; · exact ⟨4, d, e⟩
  rcases le_total x 16.25 with f | f; · exact ⟨5, e, f⟩
  exact ⟨6, f, hx.2⟩

/-- **`NumE0T S D e02C`.** -/
theorem numE0T_of (hhi : S.sigmaTip ≤ -2.249) (h : E0TNum S D) : NumE0T S D e02C := by
  have x01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have x0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith [hhi]
  have tm : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 1e-3 → |S.k x * u0d D β x 0| < 1 := by
    intro x hx β hβ
    obtain ⟨q, hq⟩ : ∃ q : Fin 7, x ∈ Icc (cfLo q) (cfHi S q) := cf_cover hx
    have := h.cf.tame q x hq β hβ
    rw [abs_mul]; nlinarith [abs_nonneg (S.k x)]
  have tm2 : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ β : ℝ, |β| ≤ 2.5e-4 → |S.k x * u0d D β x 0| < 1 := fun x hx β hβ => by
    have := drift_tame h hx hβ
    rw [abs_mul]; nlinarith [abs_nonneg (S.k x)]
  have st : ∀ {x : ℝ}, x ∈ Icc S.xChi0 S.xChi1 → x ∈ Icc (0 : ℝ) S.xChi1 := fun hx => ⟨x0.trans hx.1, hx.2⟩
  refine ⟨cf_of_tab h.cf, alin_of_deriv tm (alinQ_of_det h.alinQ) h.alinAB h.alinWB h.alinBB,
    cdr_of_deriv (fun x hx β hβ => tm2 x ⟨hx.1, hx.2.trans x01⟩ β hβ) h.cdr, mstrip_of_deriv (fun x hx => tm2 x (st hx)) h.mstrip,
    c3s_of_partials (T := c3T e02C) S D rfl (fun x hx α hα => drift_tame h (st hx) hα) ?_ (fun a0 a1 a2 _ _ _ => (c3T_sum e02C a0 a1 a2).le),
    drift_of_max (by rw [agmin_eq]; norm_num) h.drift, strip_of_num h.strip, h.comm⟩
  intro x hx α hα y hy i j l hP
  have hU := isOpen_Ual S x (u0d D α x 0)
  have hm : y ∈ Ual S x (u0d D α x 0) := mem_Ual S (drift_tame h (st hx) hα) (hy 0)
  exact sorted3 hU (cdG S _ _ _ x _ _ _ (n := 4)) (P := fun i j l => ¬(i = 2 ∧ j = 2 ∧ l = 2))
    (by intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl)
    (by intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl)
    (by tauto) (by tauto) hm (h.c3s x hx α hα y hy) i j l hP

/-- Premises replacing `NumE0N S D e02C`. -/
structure E0NNum (S : Shrinker) (D : SlowData) : Prop where
  gab : GabNum S D
  nh2r : nrm S (fun x => S.chi x * D.h2 x) ≤ e02C.NH2R
  ra2 : ∀ α : ℝ, |α| ≤ 2.5e-4 → nrm S (fun x => S.chi x * (-D.h2 x + S.q x * quE S D α x)) ≤ e02C.RA2
  rb2 : ∀ α : ℝ, |α| ≤ 2.5e-4 → nrm S (fun x => S.chi x * cosTh S x * quE S D α x) ≤ e02C.RB2

theorem numE0N_of (hhi : S.sigmaTip ≤ -2.249) (h : E0TNum S D) (h' : E0NNum S D) : NumE0N S D e02C := by
  have x1 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith [hhi]
  have tm2 : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ β : ℝ, |β| ≤ 2.5e-4 → |S.k x * u0 D β x| < 1 := fun x hx β hβ => by
    have := drift_tame h hx hβ
    have e : u0d D β x 0 = u0 D β x := by simp [u0d]
    rw [abs_mul, ← e]; nlinarith [abs_nonneg (S.k x)]
  exact ⟨gabn_of_num h'.gab, h'.nh2r, ra2_of_quot x1 tm2 h'.ra2, rb2_of_quot x1 tm2 h'.rb2⟩

/-- info: 'CWFlow.Hairclip.Redux2.numE0T_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numE0T_of
/-- info: 'CWFlow.Hairclip.Redux2.numE0N_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numE0N_of
end CWFlow.Hairclip.Redux2
