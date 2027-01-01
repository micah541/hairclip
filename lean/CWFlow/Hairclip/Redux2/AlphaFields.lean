import CWFlow.Hairclip.Redux2.Cells

/-!
# REDUX2: `NumEIT.NAB`, `FN`, `FNW`, `FNWd` from cell tables of `α`-derivatives

`f(0, x) = 0` and `α ↦ f(α, x)` is smooth off the finite set `B` where `1 − k u₀ ≠ 0`. The premises are, per cell, bounds of
`|∂_αf(0, x)|`, `½|∂²_αf(0, x)|`, `⅙ sup_{|β| ≤ A}|∂³_αf(β, x)|`, and three finite sums (`REDUX2/scripts/acell.py`).
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.ModM CWFlow.Hairclip.Redux

variable {S : Shrinker} {D : SlowData}

/-! ### Joint smoothness -/

theorem cd_cosTh (S : Shrinker) : ContDiff ℝ ∞ (GraphOp.cosTh S) :=
  Complex.reCLM.contDiff.comp S.contDiff_T

theorem aV_zero (x : ℝ) : aV D 0 x = 0 := by funext j; simp [aV_formula]

theorem cd_PhiF : ∀ p ∈ Ugood S D, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => PhiF S D q.1 q.2) p := by
  rintro p ⟨hal, h1, h2⟩
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.k q.2) p := (Fr.contDiff_k S).contDiffAt.comp p contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.m q.2) p := (contDiff_m (S := S)).contDiffAt.comp p contDiffAt_snd
  have hP : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.p q.2) p := (contDiff_pX S).contDiffAt.comp p contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.q q.2) p := (contDiff_q (S := S)).contDiffAt.comp p contDiffAt_snd
  have hV : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => vJ (S.k q.2) (S.m q.2) (S.p q.2) (S.q q.2) (aV D q.1 q.2)) p := by
    refine contDiffAt_pi.2 fun l => ?_
    fin_cases l
    exacts [hk, hm, hP, hq, cd_aV h1 h2 0, cd_aV h1 h2 1, cd_aV h1 h2 2, cd_aV h1 h2 3, cd_aV h1 h2 4]
  have hF := (cd_Fv (v := vJ (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2) (aV D p.1 p.2)) (by simpa [vJ] using hal)).comp p hV
  have e : (fun q : ℝ × ℝ => PhiF S D q.1 q.2) = fun q => (Fv ∘ fun q : ℝ × ℝ =>
      vJ (S.k q.2) (S.m q.2) (S.p q.2) (S.q q.2) (aV D q.1 q.2)) q - D.lamt * (q.1 * D.psi3 q.2 + 2 * q.1 ^ 2 * D.h2 q.2) := by
    funext q
    change _ = Fgr (S.k q.2) (S.m q.2) (S.p q.2) (S.q q.2) (iteratedDeriv 0 (u0 D q.1) q.2) (iteratedDeriv 1 (u0 D q.1) q.2) (iteratedDeriv 2 (u0 D q.1) q.2) (iteratedDeriv 3 (u0 D q.1) q.2) (iteratedDeriv 4 (u0 D q.1) q.2)
      - D.lamt * (q.1 * D.psi3 q.2 + 2 * q.1 ^ 2 * D.h2 q.2)
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    rfl
  rw [e]
  exact hF.sub (contDiffAt_const.mul ((contDiffAt_fst.mul (h1.comp p contDiffAt_snd)).add
    ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul (h2.comp p contDiffAt_snd))))

theorem phiF_zero (x : ℝ) : PhiF S D 0 x = 0 := by
  have a := fun j : Fin 5 => congrFun (aV_zero (D := D) x) j
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4
  simp only [aV, Pi.zero_apply] at a0 a1 a2 a3 a4
  have a0' : u0 D 0 x = 0 := by simpa using a0
  have a1' : deriv (u0 D 0) x = 0 := by simpa using a1
  have a2' : iteratedDeriv 2 (u0 D 0) x = 0 := a2
  have a3' : iteratedDeriv 3 (u0 D 0) x = 0 := a3
  have a4' : iteratedDeriv 4 (u0 D 0) x = 0 := a4
  simp [PhiF, FAt, a0', a1', a2', a3', a4', Fgr_zero]

/-- The two transport coefficients of `NAB`. -/
def a1F (S : Shrinker) (D : SlowData) (α y : ℝ) : ℝ := GraphOp.A1 (S.k y) (S.q y) (u0 D α y) (deriv (u0 D α) y)
def b1F (S : Shrinker) (D : SlowData) (α y : ℝ) : ℝ := GraphOp.B1 (S.k y) (GraphOp.cosTh S y) (u0 D α y) (deriv (u0 D α) y)

theorem cd_ab : ∀ p ∈ Ugood S D, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => a1F S D q.1 q.2) p ∧
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => b1F S D q.1 q.2) p := by
  rintro p ⟨hal, h1, h2⟩
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.k q.2) p := (Fr.contDiff_k S).contDiffAt.comp p contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.q q.2) p := (contDiff_q (S := S)).contDiffAt.comp p contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => GraphOp.cosTh S q.2) p := (cd_cosTh S).contDiffAt.comp p contDiffAt_snd
  have a0 := cd_aV (p := p) h1 h2 0
  have a1 := cd_aV (p := p) h1 h2 1
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => alG (S.k q.2) (aV D q.1 q.2 0)) p := contDiffAt_const.sub (hk.mul a0)
  have e0 : ∀ q : ℝ × ℝ, u0 D q.1 q.2 = aV D q.1 q.2 0 := fun q => by simp [aV]
  have e1 : ∀ q : ℝ × ℝ, deriv (u0 D q.1) q.2 = aV D q.1 q.2 1 := fun q => by simp [aV]
  unfold a1F b1F GraphOp.A1 GraphOp.B1
  simp only [e0, e1]
  exact ⟨a0.neg.add ((a1.mul hq).div hd hal), (a1.mul hc).div hd hal⟩

theorem ab_zero (x : ℝ) : a1F S D 0 x = 0 ∧ b1F S D 0 x = 0 := by
  have e : u0 D 0 = 0 := by funext y; simp [u0]
  simp [a1F, b1F, GraphOp.A1, GraphOp.B1, e]

/-! ### Tables -/

/-- Cell bounds of one family `f(α, x)` with orders 1, 2 at `α = 0` and 3 on `|β| ≤ A`. -/
structure AlphaCells (B : Finset ℝ) (A : ℝ) (f : ℝ → ℝ → ℝ) (t M1 M2 M3 : ℕ → ℝ) (n : ℕ) : Prop where
  o1 : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |deriv (fun β => f β x) 0| ≤ M1 i
  o2 : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → |iteratedDeriv 2 (fun β => f β x) 0| ≤ 2 * M2 i
  o3 : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i + 1)), x ∉ B → ∀ β, |β| ≤ A → |iteratedDeriv 3 (fun β => f β x) β| ≤ 6 * M3 i

/-- Table and sums for one family. -/
def AlphaTab (w : ℝ → ℝ) (B : Finset ℝ) (A a b : ℝ) (f : ℝ → ℝ → ℝ) (N1 N2 N3 : ℝ) : Prop :=
  ∃ (t M1 M2 M3 : ℕ → ℝ) (n : ℕ), Grid t n a b ∧ AlphaCells B A f t M1 M2 M3 n ∧
    sq w t M1 n ≤ N1 ^ 2 ∧ sq w t M2 n ≤ N2 ^ 2 ∧ sq w t M3 n ≤ N3 ^ 2

/-- Table and sums for a pair. -/
def AlphaTab2 (w : ℝ → ℝ) (B : Finset ℝ) (A a b : ℝ) (f g : ℝ → ℝ → ℝ) (N1 N2 N3 : ℝ) : Prop :=
  ∃ (t M1 M2 M3 M1' M2' M3' : ℕ → ℝ) (n : ℕ), Grid t n a b ∧ AlphaCells B A f t M1 M2 M3 n ∧ AlphaCells B A g t M1' M2' M3' n ∧
    sq w t M1 n + sq w t M1' n ≤ N1 ^ 2 ∧ sq w t M2 n + sq w t M2' n ≤ N2 ^ 2 ∧ sq w t M3 n + sq w t M3' n ≤ N3 ^ 2

variable {w : ℝ → ℝ} {B : Finset ℝ} {A a b N1 N2 N3 : ℝ} {f g : ℝ → ℝ → ℝ}

theorem Grid.mem {t : ℕ → ℝ} {n i : ℕ} (h : Grid t n a b) (hi : i ≤ n) {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) : x ∈ Icc a b :=
  ⟨h.left ▸ (h.mono (Nat.zero_le i)).trans hx.1, h.right ▸ hx.2.trans (h.mono (by omega))⟩

theorem AlphaTab.norm (H : AlphaTab w B A a b f N1 N2 N3) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x)
    (n1 : 0 ≤ N1) (n2 : 0 ≤ N2) (n3 : 0 ≤ N3) (h0 : ∀ x, f 0 x = 0)
    (hs : ∀ x ∈ Icc a b, x ∉ B → ∀ β, |β| ≤ A → ContDiffAt ℝ ∞ (fun β => f β x) β) {α : ℝ} (hα : |α| ≤ A) :
    √(∫ x in a..b, w x * f α x ^ 2) ≤ N1 * |α| + N2 * α ^ 2 + N3 * |α| ^ 3 := by
  obtain ⟨t, M1, M2, M3, n, hG, C, s1, s2, s3⟩ := H
  exact l2_alpha3 hG hc hw B n1 n2 n3 s1 s2 s3 fun i hi x hx hB =>
    taylorA3 (hs x (hG.mem hi hx) hB) (h0 x) (C.o1 i hi x hx hB) (C.o2 i hi x hx hB) (C.o3 i hi x hx hB) hα

theorem AlphaTab2.norm (H : AlphaTab2 w B A a b f g N1 N2 N3) (hc : Continuous w) (hw : ∀ x, 0 ≤ w x)
    (n1 : 0 ≤ N1) (n2 : 0 ≤ N2) (n3 : 0 ≤ N3) (h0 : ∀ x, f 0 x = 0 ∧ g 0 x = 0)
    (hs : ∀ x ∈ Icc a b, x ∉ B → ∀ β, |β| ≤ A → ContDiffAt ℝ ∞ (fun β => f β x) β ∧ ContDiffAt ℝ ∞ (fun β => g β x) β)
    {α : ℝ} (hα : |α| ≤ A) :
    √((∫ x in a..b, w x * f α x ^ 2) + ∫ x in a..b, w x * g α x ^ 2) ≤ N1 * |α| + N2 * α ^ 2 + N3 * |α| ^ 3 := by
  obtain ⟨t, M1, M2, M3, M1', M2', M3', n, hG, C, C', s1, s2, s3⟩ := H
  exact l2_pair3 hG hc hw B n1 n2 n3 s1 s2 s3 fun i hi x hx hB =>
    ⟨taylorA3 (fun β hβ => (hs x (hG.mem hi hx) hB β hβ).1) (h0 x).1 (C.o1 i hi x hx hB) (C.o2 i hi x hx hB) (C.o3 i hi x hx hB) hα,
      taylorA3 (fun β hβ => (hs x (hG.mem hi hx) hB β hβ).2) (h0 x).2 (C'.o1 i hi x hx hB) (C'.o2 i hi x hx hB) (C'.o3 i hi x hx hB) hα⟩

/-- Comparison of the polynomials. -/
theorem poly_le {l0 l1 l2 α : ℝ} (hα : |α| ≤ A)
    (h3 : N1 ≤ l0 + min (l1 - N2) 0 * A + min (l2 - N3) 0 * A ^ 2) :
    N1 * |α| + N2 * α ^ 2 + N3 * |α| ^ 3 ≤ l0 * |α| + l1 * α ^ 2 + l2 * |α| ^ 3 := by
  have p := abs_nonneg α
  have q : |α| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ p hα 2
  have a1 : min (l1 - N2) 0 * A ≤ (l1 - N2) * |α| :=
    (mul_le_mul_of_nonpos_left hα (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) p)
  have a2 : min (l2 - N3) 0 * A ^ 2 ≤ (l2 - N3) * |α| ^ 2 :=
    (mul_le_mul_of_nonpos_left q (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have k : 0 ≤ (l0 + (l1 - N2) * |α| + (l2 - N3) * |α| ^ 2 - N1) * |α| := mul_nonneg (by linarith) p
  have e : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
  rw [e]; nlinarith

/-! ### The premise and the four fields -/

/-- Premises replacing `NumEIT.NAB, FN, FNW, FNWd` (constants: `REDUX2/scripts/acell.py`). -/
structure AlphaNum (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
  tame : ∀ x ∈ Icc (0 : ℝ) xOR1, ∀ β : ℝ, |β| ≤ 1e-3 → S.k x * u0d D β x 0 < 1
  nab : AlphaTab2 wW B 1e-3 xIR0 xOR1 (fun α x => zeta x * deriv (a1F S D α) x) (fun α x => zeta x * deriv (b1F S D α) x) 0.2675 4 1
  fnw : AlphaTab wW B 2.5e-4 xIR0 xOR1 (PhiF S D) 5e-9 1e-8 0.17
  fnwd : AlphaTab wW B 2.5e-4 xIR0 xOR1 (fun α x => zeta x * deriv (PhiF S D α) x) 1.4e-8 5e-8 0.0013
  fn : AlphaTab rho B 2.5e-4 0 S.xChi1 (fun α x => S.chi x * PhiF S D α x) 7.9e-7 4.3e-6 11.9

theorem AlphaNum.good (h : AlphaNum S D B) (hsm : SlowSm D B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) xOR1) (hB : x ∉ B) {β : ℝ}
    (hβ : |β| ≤ 1e-3) : (β, x) ∈ Ugood S D := by
  refine ⟨?_, hsm x hB⟩
  have := h.tame x hx β hβ
  have e : aV D β x 0 = u0d D β x 0 := rfl
  show alG (S.k x) (aV D β x 0) ≠ 0
  rw [e]; unfold alG; exact ne_of_gt (by linarith)

theorem slice1 {F : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2) p) {β x : ℝ}
    (h : (β, x) ∈ U) : ContDiffAt ℝ ∞ (fun β => F β x) β ∧ ContDiffAt ℝ ∞ (fun β => deriv (F β) x) β := by
  have h0 := iterDeriv_param_slice hF 0 h
  have h1 := iterDeriv_param_slice hF 1 h
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  exact ⟨h0, h1⟩

theorem deriv_zero_fam {F : ℝ → ℝ → ℝ} (h : ∀ x, F 0 x = 0) (x : ℝ) : deriv (F 0) x = 0 := by
  rw [show F 0 = fun _ => (0 : ℝ) from funext h]; simp

theorem rho_nn (x : ℝ) : 0 ≤ rho x := (Real.exp_pos _).le

theorem eiC_alpha : eiC.FNW0 = 1.2430000000000001e-8 ∧ eiC.FNW1 = 4.028000000000001e-8 ∧ eiC.FNW2 = 0.18230000000000002 ∧ eiC.FNWd0 = 2.7010000000000005e-8 ∧ eiC.FNWd1 = 1.1560000000000002e-7 ∧ eiC.FNWd2 = 0.0026030000000000003 ∧ eiC.FN0 = 7.932501281596601e-7 ∧ eiC.FN1 = 2.7693212788311077e-6 ∧ eiC.C3 = 12.104385241866114 ∧ eiC.NAB = 0.27346707621169863 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Field `NumEIT.FNW`.** -/
theorem fnw_of (h : AlphaNum S D B) (hsm : SlowSm D B) : ∀ α : ℝ, |α| ≤ 2.5e-4 → √(∫ x in xIR0..xOR1, wW x * PhiF S D α x ^ 2)
      ≤ eiC.FNW0 * |α| + eiC.FNW1 * α ^ 2 + eiC.FNW2 * |α| ^ 3 := fun α hα =>
  (h.fnw.norm K5.continuous_wW (fun x => (wW_pos x).le) (by norm_num) (by norm_num) (by norm_num) phiF_zero
    (fun x hx hB β hβ => (slice1 cd_PhiF (h.good hsm ⟨by norm_num [xIR0] at hx ⊢; linarith [hx.1], hx.2⟩ hB (hβ.trans (by norm_num)))).1)
    hα).trans (poly_le hα (by obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := eiC_alpha; simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8]; norm_num))

/-- **Field `NumEIT.FNWd`.** -/
theorem fnwd_of (h : AlphaNum S D B) (hsm : SlowSm D B) : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    √(∫ x in xIR0..xOR1, wW x * (zeta x * deriv (PhiF S D α) x) ^ 2)
      ≤ eiC.FNWd0 * |α| + eiC.FNWd1 * α ^ 2 + eiC.FNWd2 * |α| ^ 3 := fun α hα =>
  (h.fnwd.norm K5.continuous_wW (fun x => (wW_pos x).le) (by norm_num) (by norm_num) (by norm_num)
    (fun x => by rw [deriv_zero_fam phiF_zero, mul_zero])
    (fun x hx hB β hβ => contDiffAt_const.mul
      (slice1 cd_PhiF (h.good hsm ⟨by norm_num [xIR0] at hx ⊢; linarith [hx.1], hx.2⟩ hB (hβ.trans (by norm_num)))).2)
    hα).trans (poly_le hα (by obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := eiC_alpha; simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8]; norm_num))

/-- **Field `NumEIT.FN`.** -/
theorem fn_of (h : AlphaNum S D B) (hsm : SlowSm D B) (hhi : -2.25 ≤ S.sigmaTip) : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    √(normRhoSq S (fun x => S.chi x * PhiF S D α x)) ≤ eiC.FN0 * |α| + eiC.FN1 * α ^ 2 + eiC.C3 * |α| ^ 3 := fun α hα =>
  (h.fn.norm continuous_rhoE rho_nn (by norm_num) (by norm_num) (by norm_num)
    (fun x => by rw [phiF_zero, mul_zero])
    (fun x hx hB β hβ => contDiffAt_const.mul
      (slice1 cd_PhiF (h.good hsm ⟨hx.1, hx.2.trans (by unfold Shrinker.xChi1 xOR1; linarith)⟩ hB (hβ.trans (by norm_num)))).1)
    hα).trans (poly_le hα (by obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := eiC_alpha; simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8]; norm_num))

/-- **Field `NumEIT.NAB`.** -/
theorem nab_of (h : AlphaNum S D B) (hsm : SlowSm D B) : ∀ α : ℝ, |α| ≤ 1e-3 → √((∫ x in xIR0..xOR1, wW x * (zeta x *
        deriv (fun y => GraphOp.A1 (S.k y) (S.q y) (u0 D α y) (deriv (u0 D α) y)) x) ^ 2)
      + (∫ x in xIR0..xOR1, wW x * (zeta x *
        deriv (fun y => GraphOp.B1 (S.k y) (GraphOp.cosTh S y) (u0 D α y) (deriv (u0 D α) y)) x) ^ 2)) ≤ eiC.NAB * |α| := fun α hα => by
  have k := h.nab.norm K5.continuous_wW (fun x => (wW_pos x).le) (by norm_num) (by norm_num) (by norm_num)
    (fun x => ⟨by rw [deriv_zero_fam fun x => (ab_zero x).1, mul_zero], by rw [deriv_zero_fam fun x => (ab_zero x).2, mul_zero]⟩)
    (fun x hx hB β hβ => by
      have hg := h.good hsm (x := x) ⟨by norm_num [xIR0] at hx ⊢; linarith [hx.1], hx.2⟩ hB hβ
      exact ⟨contDiffAt_const.mul (slice1 (fun p hp => (cd_ab p hp).1) hg).2, contDiffAt_const.mul (slice1 (fun p hp => (cd_ab p hp).2) hg).2⟩)
    hα
  refine (k.trans (poly_le (l0 := eiC.NAB) (l1 := 0) (l2 := 0) hα (by rw [show eiC.NAB = _ from eiC_alpha.2.2.2.2.2.2.2.2.2]; norm_num))).trans (le_of_eq (by ring))

/-- info: 'CWFlow.Hairclip.Redux2.nab_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nab_of
/-- info: 'CWFlow.Hairclip.Redux2.fn_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fn_of
/-- info: 'CWFlow.Hairclip.Redux2.fnwd_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fnwd_of
end CWFlow.Hairclip.Redux2
