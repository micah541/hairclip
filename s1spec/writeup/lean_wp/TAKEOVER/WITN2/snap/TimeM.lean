import CWFlow.Hairclip.P2W2.Wt
import CWFlow.Hairclip.P2W2.Row
import CWFlow.Hairclip.P2W2.Refl
import CWFlow.Hairclip.P2W.CertN

/-!
# P2W2 5: one time — from bounds on cells to the certificates `SupCertN`, `Cert0F`, `Cert4F`

`Grid`: cells of `[0, 1.9 l]` with values for the majorants and for the window suprema.  `TimeM`: what a program evaluates on these cells; the base enters only on
`[0, l]` (`rf, Qr, Sr, r2`), the majorants only through the numbers `u a j`, the arithmetic only through the row.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit P2K P2W P2A
open CWFlow.Hairclip.P2 hiding sg_cont

/-- Cells `[x j, x (j+1)]`, `j < N`; `x n1 = 1.02 l`.  `u a j` bounds `|u^{(a)}|`, `uR a j` the core majorant on the reflected cell, `kw m j` bounds `|th (m+1)|` on the window. -/
structure Grid where
  N : ℕ
  n1 : ℕ
  x : ℕ → ℝ
  u : ℕ → ℕ → ℝ
  uR : ℕ → ℕ → ℝ
  kw : ℕ → ℕ → ℝ

/-- Length of a cell. -/
def Grid.h (G : Grid) (j : ℕ) : ℝ := G.x (j + 1) - G.x j
/-- The defect of the reflection on a zone cell (`hhOf` for the bounds `kw + slk`). -/
def Grid.hc (G : Grid) (r : Row) (l : ℝ) (m j : ℕ) : ℝ := (2 * (G.kw m j + slk m / l ^ (m + 1)) / r.kap + if m = 0 then 2 / 1000 else 0) / √(wA rW l)
/-- Bound of `∫₀ˣ u″²` on the cell `j`. -/
def Grid.S2 (G : Grid) (j : ℕ) : ℝ := ∑ i ∈ Finset.Ico 0 (j + 1), G.u 2 i ^ 2 * G.h i

/-- **One time**: bounds on cells. -/
structure TimeM (r : Row) (G : Grid) (th thT : ℕ → ℝ → ℝ) (l lT c the theT : ℝ) : Prop where
  l0 : (r.l0 : ℝ) ≤ l
  l1 : l ≤ r.l1
  x0 : G.x 0 = 0
  xn : G.x G.n1 = 51 / 50 * l
  xN : G.x G.N = 19 / 10 * l
  nN : G.n1 ≤ G.N
  mono : ∀ j < G.N, G.x j ≤ G.x (j + 1)
  /-- majorants: end values of the weight -/
  u0 : ∀ a j, 0 ≤ G.u a j
  uc : ∀ a, 1 ≤ a → a ≤ 3 → ∀ j < G.N, CUs r.J a ≤ wA rW (G.x (j + 1)) * sg (G.x j) ^ a * √(sg (G.x j)) * G.u a j ^ 2
  uR0 : ∀ a j, 0 ≤ G.uR a j
  uz : ∀ a, 1 ≤ a → a ≤ 2 → ∀ j, G.n1 ≤ j → j < G.N →
    CUs r.J a ≤ wA rW (2 * l - G.x j) * sg (2 * l - G.x (j + 1)) ^ a * √(sg (2 * l - G.x (j + 1))) * G.uR a j ^ 2 ∧ G.uR a j + G.hc r l a j * r.Lb ≤ G.u a j
  kw : ∀ m ≤ 2, ∀ j, G.n1 ≤ j → j < G.N → ∀ y ∈ Icc (2 * l - G.x (j + 1) - 2 * (nW * l)) (2 * l - G.x j + 2 * (nW * l)), |th (m + 1) y| ≤ G.kw m j
  kap : ∀ y, |y - l| ≤ nW * l → (r.kap : ℝ) + r.uk ≤ |rf th l 1 y|
  /-- norms of the base -/
  kz : CellInt G.x G.n1 G.N (fun y => wA rW y * rf th l 1 y ^ 2) ((r.kz : ℝ) ^ 2)
  K3 : CellInt G.x 0 G.n1 (fun y => (wA rW y)⁻¹ * rf th l 4 y ^ 2) ((r.K3 : ℝ) ^ 2)
  K3z : CellInt G.x G.n1 G.N (fun y => (wA rW y)⁻¹ * rf th l 4 y ^ 2) ((r.K3z : ℝ) ^ 2)
  gk : CellInt G.x 0 G.N (fun y => wA rW y * (y * rf th l 1 y) ^ 2) ((r.gk : ℝ) ^ 2)
  kwn : CellInt G.x 0 G.N (fun y => wA rW y * rf th l 1 y ^ 2) ((r.kw : ℝ) ^ 2)
  e1 : CellInt G.x G.n1 G.N (fun y => (wA rW y * cz l y * (1 - cz l y) * (y * rf th l 1 y)) ^ 2 / wA rW (2 * l - y)) ((r.e1 : ℝ) ^ 2)
  e2 : ∃ v : ℕ → ℝ, (∀ j, G.n1 ≤ j → j < G.N → ∫ y in G.x j..G.x (j + 1), |wA rW y * cz l y * (1 - cz l y) * (y * rf th l 1 y)| ≤ v j) ∧
    ∑ j ∈ Finset.Ico G.n1 G.N, G.hc r l 0 j * v j ≤ (r.e2 : ℝ)
  H0 : ∑ j ∈ Finset.Ico G.n1 G.N, wA rW (G.x j) * G.hc r l 0 j ^ 2 * G.h j ≤ (r.H0 : ℝ) ^ 2
  H1 : ∑ j ∈ Finset.Ico G.n1 G.N, wA rW (G.x j) * G.hc r l 1 j ^ 2 * G.h j ≤ (r.H1 : ℝ) ^ 2
  H2 : ∑ j ∈ Finset.Ico G.n1 G.N, wA rW (G.x j) * G.hc r l 2 j ^ 2 * G.h j ≤ (r.H2 : ℝ) ^ 2
  km : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), |rf th l 1 y| ≤ 561 / 100
  Ak : ∀ j, G.n1 ≤ j → j < G.N → ∀ y ∈ Icc (G.x j) (G.x (j + 1)),
    |rf th l 1 y ^ 2 * cz1 l y ^ 2 + cz l y * cz1 l y * (phW y * rf th l 1 y ^ 2 + 2 * rf th l 1 y * rf th l 2 y)| ≤ (r.Ak : ℝ)
  s1 : CellInt G.x 0 G.N (fun y => wA rW y * Sr th thT l lT c the theT y ^ 2) ((r.s1 : ℝ) ^ 2)
  s2 : CellInt G.x 0 G.N (fun y => wA rW y * (phW y * Sr th thT l lT c the theT y) ^ 2) ((r.s2 : ℝ) ^ 2)
  br : ∀ y ∈ Icc (1 / 10 * l) (49 / 50 * l), y * Qf (kOf th) l / l - Qf (kOf th) y + (2 * l - y) * DD th l lT c / l ≤ -(1 / 100)
  /-- terms with the majorants -/
  m : ∀ j < G.N, G.u 1 j ≤ (r.m : ℝ)
  rm : ∃ v : ℕ → ℝ, (∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), 2 * |rf th l 2 y| * G.u 2 j + G.u 2 j ^ 2 ≤ v j) ∧ (∀ j < G.N, v j ≤ (r.dX : ℝ)) ∧
    ∑ j ∈ Finset.Ico 0 G.N, v j * G.h j ≤ (r.rm : ℝ)
  f : ∃ v : ℕ → ℝ, (∀ j < G.N, ∫ y in G.x j..G.x (j + 1), wA rW y * rf th l 1 y ^ 2 ≤ v j) ∧ ∑ j ∈ Finset.Ico 0 G.N, G.S2 j ^ 2 * v j ≤ (r.f : ℝ) ^ 2
  j2 : ∑ j ∈ Finset.Ico 0 G.N, G.u 2 j ^ 2 / wA rW (G.x (j + 1)) * G.h j ≤ (r.j2 : ℝ) ^ 2
  /-- level 4 -/
  kk2 : CellInt G.x 0 G.N (fun y => wA rW y * (tF l y ^ 4 * rf th l 3 y) ^ 2) ((r.kk2 : ℝ) ^ 2)
  gx : CellInt G.x 0 G.N (fun y => wA rW y * (tF l y ^ 4 * (y * rf th l 5 y + 4 * rf th l 4 y)) ^ 2) ((r.gx : ℝ) ^ 2)
  R2 : CellInt G.x 0 G.N (fun y => wA rW y * (tF l y ^ 4) ^ 2 * r2 th thT l lT c y ^ 2) ((r.R2 : ℝ) ^ 2)
  j1 : CellInt G.x 0 G.N (fun y => wA rW y * (2 * rf th l 2 y / wA rW y) ^ 2) ((r.j1 : ℝ) ^ 2)
  g4 : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), sg y * (|rf th l 1 y| + G.u 1 j) ^ 2 ≤ (r.g4 : ℝ)
  g3 : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), sg y * √(sg y) * ((4 * |rf th l 1 y| + 6 * G.u 1 j) * (|rf th l 2 y| + G.u 2 j)) ≤ (r.g3 : ℝ)
  g2 : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), sg y ^ 2 * (|2 * rf th l 2 y ^ 2 + 4 * rf th l 1 y * rf th l 3 y| + 4 * |rf th l 2 y| * G.u 2 j + 2 * G.u 2 j ^ 2
    + 6 * G.u 1 j * |rf th l 3 y|) ≤ (r.g2 : ℝ)
  g1 : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), sg y ^ 2 * (|4 * rf th l 2 y * rf th l 3 y + 2 * rf th l 1 y * rf th l 4 y| + 2 * |rf th l 2 y| * G.u 3 j
    + 2 * G.u 2 j * |rf th l 3 y| + 2 * G.u 2 j * G.u 3 j + G.u 1 j * |rf th l 4 y|) ≤ (r.g1 : ℝ)
  a2 : ∀ j < G.N, ∀ y ∈ Icc (G.x j) (G.x (j + 1)), sg y ^ 2 * √(sg y) * (2 * (|rf th l 2 y| + G.u 2 j) * (|rf th l 3 y| + G.u 3 j)) ≤ (r.a2 : ℝ)
  /-- damping of the base alone -/
  dI : ∀ y ∈ Icc (0 : ℝ) 16, 7 / 2 * (th 2 y ^ 2 - c) * sg y ^ 2 - 1 / 2 * (Qf (kOf th) y - c * y) * (phW y * sg y + 4 * (y / 32)) * sg y ≤ -(9 / 50) * sg y ^ 2 + 9 / 20
  dO : ∀ y ∈ Icc (16 : ℝ) (19 / 10 * l), 7 / 2 * (rf th l 2 y ^ 2 - c) * sg y ^ 2 + 1 / 2 * (c * y) * (phW y * sg y + 4 * (y / 32)) * sg y ≤ -(9 / 50) * sg y ^ 2 + 9 / 20

section
variable {r : Row} {G : Grid} {th thT : ℕ → ℝ → ℝ} {l lT c the theT : ℝ}

theorem TimeM.lpos (h : TimeM r G th thT l lT c the theT) (hr : r.OK) : 0 < l := lt_of_lt_of_le (by exact_mod_cast hr.l0pos) h.l0
theorem TimeM.l444 (h : TimeM r G th thT l lT c the theT) (hr : r.OK) : 444 ≤ l := le_trans (by exact_mod_cast hr.1.1) h.l0
theorem TimeM.x_nn (h : TimeM r G th thT l lT c the theT) : ∀ j ≤ G.N, 0 ≤ G.x j := by
  intro j
  induction j with
  | zero => intro _; exact h.x0.ge
  | succ j ih => intro hj; exact (ih (by omega)).trans (h.mono j (by omega))
theorem TimeM.x_le (h : TimeM r G th thT l lT c the theT) {i : ℕ} : ∀ j, i ≤ j → j ≤ G.N → G.x i ≤ G.x j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j _ ih => intro hj; exact (ih (by omega)).trans (h.mono j (by omega))

theorem kapR (hr : r.OK) : (0 : ℝ) < r.kap := by
  have := hr.l1pos; have h : 0 < r.kap := by unfold Row.kap; positivity
  exact_mod_cast h

theorem le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := le_of_sq_le_sq h hb

/-! ### The majorants -/

/-- `Uc` from squares. -/
theorem Uc_le_sq {J : Maj} {a : ℕ} {y u : ℝ} (hu : 0 ≤ u) (h : CUs J a ^ 2 ≤ wA rW y ^ 2 * sg y ^ (2 * a + 1) * u ^ 4) (hy : 0 ≤ y) : Uc J rW a y ≤ u := by
  have w0 := (wa_pos y).le
  have s0 := (sg_pos y).le
  refine Uc_le hy le_rfl le_rfl hu ?_
  refine le_sq' ?_ (by positivity)
  refine h.trans (le_of_eq ?_)
  have e : √(sg y) ^ 2 = sg y := Real.sq_sqrt s0
  calc wA rW y ^ 2 * sg y ^ (2 * a + 1) * u ^ 4 = wA rW y ^ 2 * (sg y ^ a) ^ 2 * (√(sg y) ^ 2) * (u ^ 2) ^ 2 := by rw [e]; ring
    _ = _ := by ring

theorem cst {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

/-- The slack, from three rational inequalities. -/
theorem slack_aux {J : Maj} {m : ℕ} {y L1 σ : ℝ} (hl : 444 ≤ l) (hL : l ≤ L1) (hy : 999 / 10000 * l ≤ y) (σ0 : 0 ≤ σ)
    (H : CUs J (m + 1) ^ 2 * 64 ^ (2 * m + 3) * L1 ^ 3 ≤ 8579398 / 100000000 * (999 / 10000) ^ (4 * m + 1) * σ ^ 4) : Uc J rW (m + 1) y ≤ σ / l ^ (m + 1) := by
  have l0 : 0 < l := by linarith
  have y16 : 16 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  refine Uc_le_sq (by positivity) ?_ y0.le
  set A := wA rW y ^ 2 with hA
  have A0 : 0 ≤ A := sq_nonneg _
  have e : A * y ^ 5 = EW := EW_eq y16
  have hs : y ^ 2 ≤ sg y * 64 := by unfold sg; linarith
  have h1 : (y ^ 2) ^ (2 * m + 3) ≤ (sg y * 64) ^ (2 * m + 3) := pow_le_pow_left₀ (sq_nonneg y) hs _
  have h2 : 8579398 / 100000000 * (999 / 10000 * l) ^ (4 * m + 1) ≤ A * (sg y) ^ (2 * m + 3) * 64 ^ (2 * m + 3) := by
    calc 8579398 / 100000000 * (999 / 10000 * l) ^ (4 * m + 1) ≤ EW * y ^ (4 * m + 1) := mul_le_mul EW_lo (pow_le_pow_left₀ (by positivity) hy _) (by positivity) (le_trans (by norm_num) EW_lo)
      _ = A * (y ^ 2) ^ (2 * m + 3) := by rw [← e, ← pow_mul, show 2 * (2 * m + 3) = 5 + (4 * m + 1) by ring, pow_add]; ring
      _ ≤ A * (sg y * 64) ^ (2 * m + 3) := mul_le_mul_of_nonneg_left h1 A0
      _ = _ := by rw [mul_pow]; ring
  have h3 : CUs J (m + 1) ^ 2 * 64 ^ (2 * m + 3) * l ^ 3 ≤ 8579398 / 100000000 * (999 / 10000) ^ (4 * m + 1) * σ ^ 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0.le hL 3) (by positivity)).trans H
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 64 ^ (2 * m + 3) by positivity)
  calc CUs J (m + 1) ^ 2 * (l ^ (m + 1)) ^ 4 * 64 ^ (2 * m + 3) = CUs J (m + 1) ^ 2 * 64 ^ (2 * m + 3) * l ^ 3 * l ^ (4 * m + 1) := by
        rw [← pow_mul, show (m + 1) * 4 = 3 + (4 * m + 1) by ring, pow_add]; ring
    _ ≤ 8579398 / 100000000 * (999 / 10000) ^ (4 * m + 1) * σ ^ 4 * l ^ (4 * m + 1) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 8579398 / 100000000 * (999 / 10000 * l) ^ (4 * m + 1) * σ ^ 4 := by rw [mul_pow]; ring
    _ ≤ A * (sg y) ^ (2 * m + 3) * 64 ^ (2 * m + 3) * σ ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem J_CU (r : Row) : CUs r.J 1 = (CU1 : ℝ) ∧ CUs r.J 2 = (CU2 : ℝ) ∧ CUs r.J 3 = (CU3 : ℝ) := by
  unfold CUs CU1 CU2 CU3; simp only [Row.J]; push_cast; norm_num

/-- `P2W.SupCertN`. -/
theorem TimeM.sup (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (H : WtCert) (hR : RB th thT l lT the theT) : SupCertN r.J rW phW th l := by
  have l4 := h.l444 hr
  have lp : 0 < l := by linarith
  have L0 : (0 : ℝ) < r.l0 := by exact_mod_cast hr.l0pos
  obtain ⟨a1, a2, a3, s1, s2, s3, a4⟩ := hr.2.2.1
  have hs := hr.1
  have mu0 : (0 : ℝ) ≤ r.mu := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Lb0 : (0 : ℝ) ≤ r.Lb := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have uk0 : (0 : ℝ) ≤ r.uk := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c1, c2, c3⟩ := J_CU r
  have ew := EW_eq (show 16 ≤ l by linarith)
  have ELo := EW_lo
  have EHi := EW_hi
  have w0 := wa_pos l
  have a1' := cst a1; have a2' := cst a2; have a3' := cst a3; have s1' := cst s1; have s2' := cst s2; have s3' := cst s3
  have a4' : ((qde + r.mu : ℚ) : ℝ) < ((r.kap * (qW / 2 * r.l0) : ℚ) : ℝ) := by exact_mod_cast a4
  push_cast [qElo, qEhi] at a1' a2' a3' s1' s2' s3' a4'
  have lb := h.l0
  have ub := h.l1
  have q0 : (0 : ℝ) ≤ qA0 := by norm_num [qA0]
  have q1 : (0 : ℝ) ≤ qA1 := by norm_num [qA1]
  have qd : (0 : ℝ) ≤ qde := by norm_num [qde]
  exact
    { wt := H.wtN l4
      μ := by
        show 2 / l * (qA0 : ℝ) ^ 2 + 2 * ((qA0 : ℝ) * qA1) ≤ wA rW l * (r.mu : ℝ) ^ 2
        refine le_sq' ?_ (by positivity)
        refine le_of_mul_le_mul_right ?_ (pow_pos lp 5)
        calc (2 / l * (qA0 : ℝ) ^ 2 + 2 * ((qA0 : ℝ) * qA1)) ^ 2 * l ^ 5 ≤ (2 / (r.l0 : ℝ) * (qA0 : ℝ) ^ 2 + 2 * ((qA0 : ℝ) * qA1)) ^ 2 * (r.l1 : ℝ) ^ 5 := by gcongr
          _ ≤ _ := a1'
          _ ≤ EW * (r.mu : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by rw [← ew]; ring
      Λ := by
        show √(wA rW l) * ((r.mu : ℝ) + 1000 * qde) ≤ r.Lb
        have sq : √(wA rW l) ^ 2 = wA rW l := Real.sq_sqrt w0.le
        refine le_sq' (le_sq' ?_ (by positivity)) Lb0
        refine le_of_mul_le_mul_right ?_ (pow_pos L0 5)
        calc ((√(wA rW l) * ((r.mu : ℝ) + 1000 * qde)) ^ 2) ^ 2 * (r.l0 : ℝ) ^ 5 = (wA rW l ^ 2 * (r.l0 : ℝ) ^ 5) * ((r.mu : ℝ) + 1000 * qde) ^ 4 := by rw [mul_pow, sq]; ring
          _ ≤ (wA rW l ^ 2 * l ^ 5) * ((r.mu : ℝ) + 1000 * qde) ^ 4 := by gcongr
          _ ≤ 8579399 / 100000000 * ((r.mu : ℝ) + 1000 * qde) ^ 4 := by rw [ew]; gcongr
          _ ≤ _ := a2'
          _ = _ := by ring
      hκ := fun y hy => by
        have hk := h.kap y (hy.trans (le_of_eq (by simp [Row.J, nW, qW]; norm_num)))
        rw [hR.rf_eq (m := 1) le_rfl (by norm_num)] at hk
        refine le_trans (add_le_add le_rfl ?_) hk
        have hy' := abs_le.1 hy
        have eW : r.J.W = (qW : ℝ) := rfl
        rw [eW] at hy'
        have qW' : (qW : ℝ) = 5 / 10 ^ 5 := by norm_num [qW]
        have y1 : (r.l0 : ℝ) * (1 - qW) ≤ y := le_trans (mul_le_mul_of_nonneg_right lb (by rw [qW']; norm_num)) (by linarith)
        have y2 : y ≤ (r.l1 : ℝ) * (1 + qW) := le_trans (by linarith) (mul_le_mul_of_nonneg_right ub (by rw [qW']; norm_num))
        have p0 : (0 : ℝ) ≤ (r.l0 : ℝ) * (1 - qW) := mul_nonneg L0.le (by rw [qW']; norm_num)
        have y16 : 16 ≤ y := by rw [qW'] at hy'; linarith
        have y0 : 0 < y := by linarith
        refine Uc_le_sq uk0 ?_ y0.le
        rw [c1]
        refine le_of_mul_le_mul_right ?_ (pow_pos y0 5)
        have sgl : 1 + ((r.l0 : ℝ) * (1 - qW)) ^ 2 / 64 ≤ sg y := by unfold sg; gcongr
        calc (CU1 : ℝ) ^ 2 * y ^ 5 ≤ (CU1 : ℝ) ^ 2 * ((r.l1 : ℝ) * (1 + qW)) ^ 5 := by gcongr
          _ ≤ _ := a3'
          _ ≤ EW * sg y ^ 3 * (r.uk : ℝ) ^ 4 := by gcongr
          _ = _ := by rw [← EW_eq y16]; ring
      slack := fun m hm y hy => by
        have eW : r.J.W = (qW : ℝ) := rfl
        have qW' : (qW : ℝ) = 5 / 10 ^ 5 := by norm_num [qW]
        have hy1 : 999 / 10000 * l ≤ y := le_trans (by rw [eW, qW']; linarith) hy.1
        refine slack_aux l4 ub hy1 (by unfold slk; split_ifs <;> norm_num) ?_
        interval_cases m
        · rw [c1]; unfold slk; norm_num at s1' ⊢; linarith
        · rw [c2]; unfold slk; norm_num at s2' ⊢; linarith
        · rw [c3]; unfold slk; norm_num at s3' ⊢; linarith
      pos := by
        show (qde : ℝ) + r.mu < r.kap * (qW / 2 * l)
        have k0 := kapR hr
        have qW' : (0 : ℝ) ≤ qW := by norm_num [qW]
        refine a4'.trans_le ?_
        gcongr }

/-! ### Cells and majorants -/

theorem TimeM.hh (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {m j : ℕ} (hm : m ≤ 2) (h1 : G.n1 ≤ j) (h2 : j < G.N) {y : ℝ}
    (hy : y ∈ Icc (G.x j) (G.x (j + 1))) : 0 ≤ hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m y ∧ hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m y ≤ G.hc r l m j := by
  have lp := h.lpos hr
  have k0 := kapR hr
  have sl0 : (0 : ℝ) ≤ slk m := by unfold slk; split_ifs <;> norm_num
  have eW : r.J.W = nW := by simp [Row.J, nW, qW]; norm_num
  have W0 : 0 < nW * l := mul_pos (by unfold nW; norm_num) lp
  have ks0 : 0 ≤ ksE r.J.W th l m y := by
    unfold ksE
    refine add_nonneg (Real.sSup_nonneg ?_) (by positivity)
    rintro _ ⟨t, -, rfl⟩; exact abs_nonneg _
  have ks1 : ksE r.J.W th l m y ≤ G.kw m j + slk m / l ^ (m + 1) := by
    unfold ksE
    refine add_le_add (csSup_le ((nonempty_Icc.2 (by norm_num)).image _) ?_) le_rfl
    rintro _ ⟨t, ht, rfl⟩
    refine h.kw m hm j h1 h2 _ ?_
    rw [eW]
    constructor
    · nlinarith [hy.2, ht.1, ht.2]
    · nlinarith [hy.1, ht.1, ht.2]
  have if0 : (0 : ℝ) ≤ if m = 0 then 2 / 1000 else 0 := by split_ifs <;> norm_num
  have sw : 0 ≤ √(wA rW l) := Real.sqrt_nonneg _
  have ek : r.J.κm = (r.kap : ℝ) := rfl
  unfold hhOf Grid.hc
  rw [ek]
  constructor
  · positivity
  · gcongr

theorem TimeM.UE_le (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {a j : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 3) (hj : j < G.N) {y : ℝ}
    (hy : y ∈ Icc (G.x j) (G.x (j + 1))) (hc : j < G.n1 → y < 51 / 50 * l) : UE r.J rW th l a y ≤ G.u a j := by
  have lp := h.lpos hr
  have p1 : Uc r.J rW a y ≤ G.u a j := Uc_le (h.x_nn j hj.le) hy.1 hy.2 (h.u0 a j) (h.uc a ha ha' j hj)
  have Lb0 : (0 : ℝ) ≤ r.Lb := by exact_mod_cast hr.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold UE
  split_ifs with hz
  · have hj1 : G.n1 ≤ j := by by_contra hn; exact absurd hz.2 (not_le.2 (hc (not_le.1 hn)))
    have a2 : a ≤ 2 := by omega
    obtain ⟨z1, z2⟩ := h.uz a ha a2 j hj1 hj
    have xt : G.x (j + 1) ≤ 19 / 10 * l := by rw [← h.xN]; exact h.x_le _ (by omega) le_rfl
    refine max_le p1 (le_trans (add_le_add (Uc_le (p := 2 * l - G.x (j + 1)) (q := 2 * l - G.x j) (by linarith) (by linarith [hy.2]) (by linarith [hy.1]) (h.uR0 a j) z1) ?_) z2)
    exact mul_le_mul_of_nonneg_right (h.hh hr hR a2 hj1 hj hy).2 Lb0
  · exact p1

theorem TimeM.UE_Ioo (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {a j : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 3) (hj : j < G.N) {y : ℝ}
    (hy : y ∈ Ioo (G.x j) (G.x (j + 1))) : UE r.J rW th l a y ≤ G.u a j :=
  h.UE_le hr hR ha ha' hj ⟨hy.1.le, hy.2.le⟩ fun hn => hy.2.trans_le (by rw [← h.xn]; exact h.x_le _ (by omega) h.nN)

theorem TimeM.cell (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {y : ℝ} (hy : y ∈ Icc 0 (19 / 10 * l)) :
    ∃ j < G.N, y ∈ Icc (G.x j) (G.x (j + 1)) ∧ ∀ a, 1 ≤ a → a ≤ 3 → UE r.J rW th l a y ≤ G.u a j := by
  have lp := h.lpos hr
  rcases lt_or_ge y (51 / 50 * l) with h1 | h1
  · obtain ⟨j, -, b, d⟩ := cell_of (x := G.x) (p := 0) (q := G.n1) (y := y) (by rw [h.x0]; exact hy.1) (by rw [h.xn]; exact h1) (Nat.zero_le _)
    have hj := lt_of_lt_of_le b h.nN
    exact ⟨j, hj, ⟨d.1, d.2.le⟩, fun a ha ha' => h.UE_le hr hR ha ha' hj ⟨d.1, d.2.le⟩ fun _ => h1⟩
  · have z : ∃ j, G.n1 ≤ j ∧ j < G.N ∧ y ∈ Icc (G.x j) (G.x (j + 1)) := by
      rcases hy.2.lt_or_eq with h2 | h2
      · obtain ⟨j, a, b, d⟩ := cell_of (x := G.x) (p := G.n1) (q := G.N) (y := y) (by rw [h.xn]; exact h1) (by rw [h.xN]; exact h2) h.nN
        exact ⟨j, a, b, d.1, d.2.le⟩
      · have ne : G.n1 ≠ G.N := fun e => by have := h.xn; rw [e, h.xN] at this; linarith
        have lt := lt_of_le_of_ne h.nN ne
        have e : G.N - 1 + 1 = G.N := by omega
        refine ⟨G.N - 1, by omega, by omega, ?_, ?_⟩
        · rw [h2, ← h.xN]; exact h.x_le _ (by omega) le_rfl
        · rw [e, h.xN, h2]
    obtain ⟨j, a, b, d⟩ := z
    exact ⟨j, b, d, fun k hk hk' => h.UE_le hr hR hk hk' b d fun hn => absurd hn (not_lt.2 a)⟩

theorem CellInt.wl2 {x : ℕ → ℝ} {p q : ℕ} {W f : ℝ → ℝ} {C : ℝ} (h : CellInt x p q (fun y => W y * f y ^ 2) (C ^ 2)) (hpq : p ≤ q) (hC : 0 ≤ C)
    (gc : Continuous fun y => W y * f y ^ 2) : wl2 W (x p) (x q) f ≤ C := wl2_le_of_sq_le hC (h.le hpq fun _ _ _ => gc.intervalIntegrable _ _)
end

end CWFlow.Hairclip.P2W2
