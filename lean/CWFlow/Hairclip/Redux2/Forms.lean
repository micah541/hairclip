import CWFlow.Hairclip.ThetaL.R7Plug
import CWFlow.Hairclip.CertRed.Structs
import CWFlow.Hairclip.Redux.Fields

/-!
# REDUX2: quadratic forms from numbers

`theta_of_piv`: `ThetaCert` (for all `s : Fin 5 → ℝ`) from five pivots; `nrm2_of_gram`: `‖y₁f + y₂g‖ ≤ C|y|` from three integrals
(`nf12`, `gabn`); `alinQ_of_det`: the quadratic clause of `NumE0T.alin` from two determinants.
-/

open Set MeasureTheory intervalIntegral Matrix

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.ModM CWFlow.Hairclip.ThetaL
open CWFlow.Hairclip.Redux

/-! ### Pivots of a 5 × 5 form -/

def qf5 (M : Fin 5 → Fin 5 → ℝ) (y : Fin 5 → ℝ) : ℝ := ∑ i, ∑ j, M i j * (y i * y j)
/-- One elimination step. -/
def sch5 (e : Fin 5) (M : Fin 5 → Fin 5 → ℝ) : Fin 5 → Fin 5 → ℝ := fun i j => M i j - M i e * M e j / M e e

theorem sch5_symm {e : Fin 5} {M : Fin 5 → Fin 5 → ℝ} (h : ∀ i j, M i j = M j i) (i j : Fin 5) : sch5 e M i j = sch5 e M j i := by
  unfold sch5; rw [h i j, h i e, h e j]; ring
theorem sch5_le {e : Fin 5} {M : Fin 5 → Fin 5 → ℝ} (h : ∀ i j, M i j = M j i) (he : 0 < M e e) (y : Fin 5 → ℝ) :
    qf5 (sch5 e M) y ≤ qf5 M y := by
  have : qf5 M y - qf5 (sch5 e M) y = (∑ i, M i e * y i) ^ 2 / M e e := by
    unfold qf5 sch5
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [h e j]; ring
  have h2 : 0 ≤ (∑ i, M i e * y i) ^ 2 / M e e := by positivity
  linarith
theorem sch5_self {e : Fin 5} {M : Fin 5 → Fin 5 → ℝ} (he : 0 < M e e) (j : Fin 5) : sch5 e M e j = 0 := by
  unfold sch5; field_simp; ring
theorem sch5_zero {e f : Fin 5} {M : Fin 5 → Fin 5 → ℝ} (h : ∀ j, M f j = 0) (j : Fin 5) : sch5 e M f j = 0 := by
  unfold sch5; rw [h, h]; simp

/-- The five pivots in the natural order. -/
def Piv5 (M : Fin 5 → Fin 5 → ℝ) : Prop :=
  0 < M 0 0 ∧ 0 < sch5 0 M 1 1 ∧ 0 < sch5 1 (sch5 0 M) 2 2 ∧ 0 < sch5 2 (sch5 1 (sch5 0 M)) 3 3 ∧
    0 < sch5 3 (sch5 2 (sch5 1 (sch5 0 M))) 4 4

theorem Piv5.nonneg {M : Fin 5 → Fin 5 → ℝ} (h : ∀ i j, M i j = M j i) (hp : Piv5 M) (y : Fin 5 → ℝ) : 0 ≤ qf5 M y := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := hp
  have s1 := sch5_symm (e := 0) h
  have s2 := sch5_symm (e := 1) s1
  have s3 := sch5_symm (e := 2) s2
  have s4 := sch5_symm (e := 3) s3
  have l := (sch5_le s4 p4 y).trans ((sch5_le s3 p3 y).trans ((sch5_le s2 p2 y).trans ((sch5_le s1 p1 y).trans (sch5_le h p0 y))))
  refine le_trans (le_of_eq ?_) l
  have z0 := sch5_zero (e := 4) (sch5_zero (e := 3) (sch5_zero (e := 2) (sch5_zero (e := 1) (sch5_self p0))))
  have z1 := sch5_zero (e := 4) (sch5_zero (e := 3) (sch5_zero (e := 2) (sch5_self p1)))
  have z2 := sch5_zero (e := 4) (sch5_zero (e := 3) (sch5_self p2))
  have z3 := sch5_zero (e := 4) (sch5_self p3)
  have z4 := sch5_self p4
  unfold qf5
  symm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have : sch5 4 (sch5 3 (sch5 2 (sch5 1 (sch5 0 M)))) i j = 0 := by
    fin_cases i
    exacts [z0 j, z1 j, z2 j, z3 j, z4 j]
  rw [this, zero_mul]

/-- Symmetric part. -/
def symP (N : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) : ℝ := (N i j + N j i) / 2

/-- Premise replacing `ThetaCert`: five pivots at every point of the 69 cells. -/
structure ThetaPiv (S : Shrinker) (D : SlowData) : Prop where
  range : 0 ≤ S.xChi1 ∧ S.xChi1 ≤ (69 : ℕ) / 2
  cell : ∀ n : ℕ, n < 69 → ∀ x : ℝ, (n : ℝ) / 2 ≤ x → x ≤ ((n : ℝ) + 1) / 2 → x ≤ S.xChi1 →
    Piv5 (symP (Nmat S D e02C.thFM e02C.thOmega thTab n x))

theorem theta_of_piv {S : Shrinker} {D : SlowData} (h : ThetaPiv S D) : ThetaCert S D := by
  refine ⟨h.range, fun n hn x h0 h1 hx s => ?_⟩
  have p := (h.cell n hn x h0 h1 hx).nonneg (fun i j => by unfold symP; ring) s
  refine p.trans (le_of_eq ?_)
  set N := Nmat S D e02C.thFM e02C.thOmega thTab n x
  have a : s ⬝ᵥ (N *ᵥ s) = ∑ i, ∑ j, N i j * (s i * s j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have b : ∑ i, ∑ j, N j i * (s i * s j) = ∑ i, ∑ j, N i j * (s i * s j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have c : qf5 (symP N) s = (∑ i, ∑ j, N i j * (s i * s j) + ∑ i, ∑ j, N j i * (s i * s j)) / 2 := by
    unfold qf5 symP
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [c, b, a]; ring

/-! ### Two functions -/

/-- `|2 b y₁ y₂| + ...`: `a y₁² + 2 b y₁y₂ + d y₂² ≤ M (y₁² + y₂²)` from the 2×2 test. -/
theorem form2_le {a b d M : ℝ} (ha : a ≤ M) (hd : d ≤ M) (hb : b ^ 2 ≤ (M - a) * (M - d)) (x y : ℝ) :
    a * x ^ 2 + 2 * b * (x * y) + d * y ^ 2 ≤ M * (x ^ 2 + y ^ 2) := by
  have := ThetaL.psd2 (a := M - a) (b := -b) (c := M - d) (by linarith) (by linarith) (by rw [neg_sq]; exact hb) x y
  nlinarith

variable {S : Shrinker} {D : SlowData}

theorem rho_int {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => rho x * f x * g x) volume a b :=
  ((contDiff_rhoX.continuous.mul hf).mul hg).intervalIntegrable _ _

theorem nrm2_of_gram {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {A B G C : ℝ} (hC : 0 ≤ C)
    (hA : ipRho S f f ≤ A) (hB : ipRho S g g ≤ B) (hG : |ipRho S f g| ≤ G)
    (a1 : A ≤ C ^ 2) (a2 : B ≤ C ^ 2) (a3 : G ^ 2 ≤ (C ^ 2 - A) * (C ^ 2 - B)) (y1 y2 : ℝ) :
    nrm S (fun x => y1 * f x + y2 * g x) ≤ C * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
  have e : normRhoSq S (fun x => y1 * f x + y2 * g x)
      = ipRho S f f * y1 ^ 2 + 2 * ipRho S f g * (y1 * y2) + ipRho S g g * y2 ^ 2 := by
    unfold normRhoSq ipRho
    have i1 := (rho_int hf hf 0 S.xChi1).mul_const (y1 ^ 2)
    have i2 := (rho_int hf hg 0 S.xChi1).mul_const (2 * (y1 * y2))
    have i3 := (rho_int hg hg 0 S.xChi1).mul_const (y2 ^ 2)
    rw [show ∀ u v w : ℝ, u * y1 ^ 2 + 2 * v * (y1 * y2) + w * y2 ^ 2 = u * y1 ^ 2 + v * (2 * (y1 * y2)) + w * y2 ^ 2 from
      fun u v w => by ring, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have b2 : ipRho S f g ^ 2 ≤ (C ^ 2 - ipRho S f f) * (C ^ 2 - ipRho S g g) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hG 2).trans (a3.trans ?_)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k := form2_le (hA.trans a1) (hB.trans a2) b2 y1 y2
  unfold nrm
  rw [e, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt k

theorem modC_gram : modC.m00hi = 3.3456460019428195807 ∧ modC.m01lo = -1.6057234745667041676 ∧ modC.m01hi = -1.6057173061991127926 ∧ modC.m11hi = 1.4059450152632200215 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem e02C_nf : e02C.NF12 = 2.061961890736084 ∧ e02C.GABN = 8.02859849189 := ⟨rfl, rfl⟩

/-- `nf12` needs no premise of its own: the brackets of `NumModS` suffice. -/
theorem nf12_of_mod (h : NumModS S D modC) (y1 y2 : ℝ) :
    nrm S (fun x => y1 * f1 S x + y2 * f2 S x) ≤ e02C.NF12 * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
  obtain ⟨c0, c1, c2, c3⟩ := modC_gram
  have h0 := h.m00.2; have h1 := h.m01.1; have h2 := h.m01.2; have h3 := h.m11.2
  rw [c0] at h0; rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
  rw [e02C_nf.1]
  refine nrm2_of_gram (G := 1.6057234745667043) (continuous_f1 S) (continuous_f2 S) (by norm_num) h0 h3
    (abs_le.2 ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩) ?_ ?_ ?_ y1 y2
  all_goals norm_num

/-- Premise replacing `NumE0N.gabn`. -/
structure GabNum (S : Shrinker) (D : SlowData) : Prop where
  aa : ipRho S (gA S D) (gA S D) ≤ 63.769
  bb : ipRho S (gB S D) (gB S D) ≤ 1.275
  ab : |ipRho S (gA S D) (gB S D)| ≤ 6.59

theorem gabn_of_num (h : GabNum S D) (y1 y2 : ℝ) :
    nrm S (fun x => y1 * gA S D x + y2 * gB S D x) ≤ e02C.GABN * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
  rw [e02C_nf.2]
  refine nrm2_of_gram (cont_gA S D) (cont_gB S D) (by norm_num) h.aa h.bb h.ab ?_ ?_ ?_ y1 y2 <;> norm_num

/-! ### The quadratic clause of `alin` -/

/-- Premise replacing the clause `hq` of `alin_of_deriv` (`e02.py alin`, both signs). -/
def AlinDet (S : Shrinker) (D : SlowData) (M : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 1e-3 →
    |deriv (fun b => acoef S D 1 0 0 b x 0 0) β| ≤ M ∧ |deriv (fun b => acoef S D 1 0 0 b x 1 1) β| ≤ M ∧
    ∀ s ∈ ({1, -1} : Set ℝ),
      (deriv (fun b => acoef S D 1 0 0 b x 0 1) β + deriv (fun b => acoef S D 1 0 0 b x 1 0) β) ^ 2 / 4
        ≤ (M - s * deriv (fun b => acoef S D 1 0 0 b x 0 0) β) * (M - s * deriv (fun b => acoef S D 1 0 0 b x 1 1) β)

theorem alinQ_of_det {M : ℝ} (h : AlinDet S D M) : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 1e-3 → ∀ h0 h1 : ℝ,
      |deriv (fun b => acoef S D 1 0 0 b x 0 0) β * h0 ^ 2
        + (deriv (fun b => acoef S D 1 0 0 b x 0 1) β + deriv (fun b => acoef S D 1 0 0 b x 1 0) β) * (h0 * h1)
        + deriv (fun b => acoef S D 1 0 0 b x 1 1) β * h1 ^ 2| ≤ M * (h0 ^ 2 + h1 ^ 2) := by
  intro x hx β hβ h0 h1
  obtain ⟨ha, hc, hs⟩ := h x hx β hβ
  have p := hs 1 (by simp)
  have n := hs (-1) (by simp)
  rw [abs_le] at ha hc
  set a := deriv (fun b => acoef S D 1 0 0 b x 0 0) β
  set b := deriv (fun b => acoef S D 1 0 0 b x 0 1) β + deriv (fun b => acoef S D 1 0 0 b x 1 0) β
  set c := deriv (fun b => acoef S D 1 0 0 b x 1 1) β
  have k1 := form2_le (a := a) (b := b / 2) (d := c) ha.2 hc.2 (by linarith) h0 h1
  have k2 := form2_le (a := -a) (b := -(b / 2)) (d := -c) (M := M) (by linarith [ha.1]) (by linarith [hc.1])
    (by nlinarith) h0 h1
  rw [abs_le]; constructor <;> linarith

/-- info: 'CWFlow.Hairclip.Redux2.theta_of_piv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta_of_piv
/-- info: 'CWFlow.Hairclip.Redux2.nf12_of_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nf12_of_mod
/-- info: 'CWFlow.Hairclip.Redux2.alinQ_of_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alinQ_of_det
end CWFlow.Hairclip.Redux2
