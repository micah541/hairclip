import CWFlow.Hairclip.Redux2.SlowReg
import CWFlow.Hairclip.Redux.LamFields

/-!
# REDUX2: `NumNl0` (at `modC`) from cell tables

`lin`, `off`, `sl`: `Λ = α(L + r)` with `L = ∂_αΛ(0,·)` and a cell bound of `½|∂²_αΛ|`; `sm`: one number per cell for the remainder families.
`gq`, `mc`, `sg` are unchanged (copied by `REDUX2/scripts/gen_nl0.py`). The integrability facts are proved (`SlowReg`, `nlIntGam_of`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.U1 CWFlow.Hairclip.Redux CWFlow.Hairclip.ModM CWFlow.Hairclip.E02S

/-- Core table of one component: cells of `½|∂²_αΛ|`, `∫ L²/ρ ≤ N₁²`, `Σ M_j² ∫_{cell} 1/ρ ≤ N₂²`. -/
def CoreTab (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (i : Fin 3) (N1 N2 : ℝ) : Prop :=
  0 < N1 ∧ 0 < N2 ∧ ∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * LamL S D (PsiI S D i) x ^ 2 ≤ N1 ^ 2 ∧
    ∃ (t M : ℕ → ℝ) (n : ℕ), LamCells S D B Bf i t M n 0 S.xChi0 ∧
      ∑ j ∈ Finset.range (n + 1), M j ^ 2 * ∫ x in (t j)..(t (j + 1)), 1 / rho x ≤ N2 ^ 2

/-- Strip table of one component. -/
def StripTab (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (i : Fin 3) (c : ℝ) : Prop :=
  ∃ I1 I2 : ℝ, ∫ x in S.xChi0..S.xChi1, |LamL S D (PsiI S D i) x| ≤ I1 ∧ I1 + 5e-4 * I2 ≤ c ∧
    ∃ (t M : ℕ → ℝ) (n : ℕ), LamCells S D B Bf i t M n S.xChi0 S.xChi1 ∧
      ∑ j ∈ Finset.range (n + 1), M j * (t (j + 1) - t j) ≤ I2

/-- Remainder table on the strip: one triple per cell, for all `|α| ≤ 5e-4`. -/
def RemTab (S : Shrinker) (D : SlowData) (i : Fin 3) (C1 C2 C3 : ℝ) : Prop :=
  ∃ (t M1 M2 M3 : ℕ → ℝ) (n : ℕ), Grid t n S.xChi0 S.xChi1 ∧ (∀ j, 0 ≤ M1 j) ∧ (∀ j, 0 ≤ M2 j) ∧ (∀ j, 0 ≤ M3 j) ∧
    (∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j + 1)), ∀ α : ℝ, |α| ≤ 5e-4 → RemBox S D (PsiI S D i) α x (M1 j) (M2 j) (M3 j)) ∧
    ∑ j ∈ Finset.range (n + 1), M1 j * (t (j + 1) - t j) ≤ C1 ∧
    ∑ j ∈ Finset.range (n + 1), M2 j * (t (j + 1) - t j) ≤ C2 ∧
    ∑ j ∈ Finset.range (n + 1), M3 j * (t (j + 1) - t j) ≤ C3

/-- Premises replacing `NumNl0 S D modC`. -/
structure Nl0Num (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) : Prop where
  core : ∃ N1 N2 : Fin 3 → ℝ, (∀ i, CoreTab S D B Bf i (N1 i) (N2 i)) ∧
    N1 0 + 5e-4 * N2 0 ≤ modC.mI0 ∧ N1 1 + 5e-4 * N2 1 ≤ modC.mI1 ∧ N1 2 + 5e-4 * N2 2 ≤ modC.mI2 ∧
    ∃ I : ℝ, |∫ x in (0 : ℝ)..S.xChi0, 1 / rho x * (LamL S D (PsiI S D 0) x * LamL S D (PsiI S D 1) x)| ≤ I ∧
      I + (5e-4 * (N1 0 * N2 1 + N1 1 * N2 0) + 5e-4 ^ 2 * (N2 0 * N2 1)) ≤ modC.offab
  sl0 : StripTab S D B Bf 0 modC.sl0
  sl1 : StripTab S D B Bf 1 modC.sl1
  sl2 : StripTab S D B Bf 2 modC.sl2
  rm0 : RemTab S D 0 modC.sM0_1 modC.sM0_2 modC.sM0_3
  rm1 : RemTab S D 1 modC.sM1_1 modC.sM1_2 modC.sM1_3
  rm2 : RemTab S D 2 modC.sM2_1 modC.sM2_2 modC.sM2_3
  gq0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 0) α x
    (modC.gq0_00 * rho x) (modC.gq0_01 * rho x) (modC.gq0_11 * rho x) (modC.gq0_02 * rho x) (modC.gq0_12 * rho x) (modC.gq0_22 * rho x)
  gq1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 1) α x
    (modC.gq1_00 * rho x) (modC.gq1_01 * rho x) (modC.gq1_11 * rho x) (modC.gq1_02 * rho x) (modC.gq1_12 * rho x) (modC.gq1_22 * rho x)
  gq2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 2) α x
    (modC.gq2_00 * rho x) (modC.gq2_01 * rho x) (modC.gq2_11 * rho x) (modC.gq2_02 * rho x) (modC.gq2_12 * rho x) (modC.gq2_22 * rho x)
  mc0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 0) α x (modC.Mc0_1 * rho x) (modC.Mc0_2 * rho x) (modC.Mc0_3 * rho x)
  mc1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 1) α x (modC.Mc1_1 * rho x) (modC.Mc1_2 * rho x) (modC.Mc1_3 * rho x)
  mc2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 2) α x (modC.Mc2_1 * rho x) (modC.Mc2_2 * rho x) (modC.Mc2_3 * rho x)
  sg0 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 0) α x|) ≤ modC.sg0_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 0) α x|) ≤ modC.sg0_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 0) α x|) ≤ modC.sg0_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 0) α x|) ≤ modC.sg0_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 0) α x|) ≤ modC.sg0_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 0) α x|) ≤ modC.sg0_22
  sg1 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 1) α x|) ≤ modC.sg1_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 1) α x|) ≤ modC.sg1_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 1) α x|) ≤ modC.sg1_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 1) α x|) ≤ modC.sg1_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 1) α x|) ≤ modC.sg1_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 1) α x|) ≤ modC.sg1_22
  sg2 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 2) α x|) ≤ modC.sg2_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 2) α x|) ≤ modC.sg2_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 2) α x|) ≤ modC.sg2_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 2) α x|) ≤ modC.sg2_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 2) α x|) ≤ modC.sg2_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 2) α x|) ≤ modC.sg2_22

variable {S : Shrinker} {B Bf : Finset ℝ} {i : Fin 3}

theorem RemTab.rem {D : SlowData} {C1 C2 C3 : ℝ} (h : RemTab S D i C1 C2 C3) {α : ℝ} (hα : |α| ≤ 5e-4) :
    RemL1 S D (PsiI S D i) α C1 C2 C3 := by
  obtain ⟨t, M1, M2, M3, n, hG, n1, n2, n3, hP, s1, s2, s3⟩ := h
  exact remL1_of_cells hG.mono hG.left hG.right n1 n2 n3 (fun j hj x hx => hP j hj x hx α hα) s1 s2 s3

theorem StripTab.sl {D : SlowData} {C : E02C} {c : ℝ} (H : LamStd S D C B Bf) (h : StripTab S D B Bf i c) :
    ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |ModM.Lam S D (PsiI S D i) α x| ≤ c * |α| := by
  obtain ⟨I1, I2, e1, hC, t, M, n, hc, e2⟩ := h
  exact sl_of_cells H hc e1 e2 hC

theorem CoreTab.lin {D : SlowData} {C : E02C} {N1 N2 c : ℝ} (H : LamStd S D C B Bf) (h : CoreTab S D B Bf i N1 N2)
    (hC : N1 + 5e-4 * N2 ≤ c) :
    ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, ModM.Lam S D (PsiI S D i) α x ^ 2 / rho x ≤ (c * α) ^ 2 := by
  obtain ⟨h1, h2, e1, t, M, n, hc, e2⟩ := h
  exact lin_of_cells H hc h1 h2 e1 e2 hC

/-- **`NumNl0 S D modC`** from the tables, for `SlowData5` and `F3Reg`. -/
theorem numNl0_of {D : SlowData5} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf : F3Reg D.toSlowData Bf)
    (hT : NumE0T S D.toSlowData e02C) (h : Nl0Num S D.toSlowData (BU1 S) Bf) : NumNl0 S D.toSlowData modC := by
  have H : LamStd S D.toSlowData e02C (BU1 S) Bf := ⟨hlo, hhi, slowSm_of5 S D, hf, hT, six_ag_lt,
    numNlInt_of S D.toSlowData hlo hhi (s5Reg_of5 S D) hf hT six_ag_lt (nlIntGam_of S D.toSlowData hlo hhi hf hT six_ag_lt)⟩
  obtain ⟨N1, N2, hc, c0, c1, c2, I, eP, cP⟩ := h.core
  have off : ∀ α : ℝ, |α| ≤ 5e-4 →
      |∫ x in (0 : ℝ)..S.xChi0, ModM.Lam S D.toSlowData (PsiI S D.toSlowData 0) α x * ModM.Lam S D.toSlowData (PsiI S D.toSlowData 1) α x / rho x|
        ≤ modC.offab * α ^ 2 := by
    obtain ⟨p1, p2, e1, t, M, n, k, e2⟩ := hc 0
    obtain ⟨p1', p2', e1', t', M', n', k', e2'⟩ := hc 1
    exact off_of_cells H k k' p1 p2 p1' p2' e1 e1' e2 e2' eP cP
  exact {
    lin0 := (hc 0).lin H c0, lin1 := (hc 1).lin H c1, lin2 := (hc 2).lin H c2, off := off
    sl0 := h.sl0.sl H, sl1 := h.sl1.sl H, sl2 := h.sl2.sl H
    sm0 := fun _ hα => h.rm0.rem hα, sm1 := fun _ hα => h.rm1.rem hα, sm2 := fun _ hα => h.rm2.rem hα
    gq0 := h.gq0, gq1 := h.gq1, gq2 := h.gq2, mc0 := h.mc0, mc1 := h.mc1, mc2 := h.mc2, sg0 := h.sg0, sg1 := h.sg1, sg2 := h.sg2 }

/-- info: 'CWFlow.Hairclip.Redux2.numNl0_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numNl0_of
end CWFlow.Hairclip.Redux2
