import CWFlow.Hairclip.E02S.Defs
import CWFlow.Hairclip.E02S.Const
import CWFlow.Hairclip.ThetaL.Table
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# THETA: the finite certificate `ThetaCert` for the coercivity field `theta` of `NumSpectralR`

`theta` says `⟨Lv, v⟩_ρ + (1 − 1/K)‖v″‖²_ρ ≤ −ω‖v‖²_ρ` for every `v` of the test class with `v ⊥ f₁, f₂, f₃`
(`K = thFM = 9/8`, `ω = thOmega = 1/32`).  Here the same fact is reduced to a statement about explicit `5 × 5` matrices in which
no function `v` occurs.

With `r = ρ^{1/2}`, `s = (r v, r v′, z₁, z₂, z₃)`, `z_i(x) = ∫₀^x ρ v f_i`, one has `s′ = A s + r v″ e_b`
(`A = driftM`), and for a symmetric matrix function `W`
`(form of −⟨Lv,v⟩ − (1−1/K)‖v″‖² − ω‖v‖²) + (sᵀ W s)′ = K⁻¹ (r v″ + K σ·s)² + sᵀ N s`,
`N = W′ + AᵀW + WA + Q − K σσᵀ` (`Nmat`), `σ_i = W_{bi} + S_a δ_{ia} − φ′ δ_{ib}` (`sigV`).
If `N ≥ 0` on every cell and `W_aa(0) ≥ 0`, the inequality follows (`ThetaL/Core.lean`, `ThetaL/Main.lean`).
Hand proof and evaluation program: `writeup/lean_wp/TAKEOVER/THETA/LOG.md`, `scripts/theta_cells.py`.
-/

open Matrix

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- Coefficients of a piecewise polynomial symmetric matrix on the cells `[n/2, (n+1)/2]`: node values `Y n e`, interior
coefficients `C n e j`, `j = 0, …, 4`. -/
structure RTab where
  Y : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℕ → ℝ

/-- Number of the entry `(i, j)` in the lower-triangle list. -/
def eIx (i j : ℕ) : ℕ := max i j * (max i j + 1) / 2 + min i j

/-- Horner value of the interior polynomial. -/
def RTab.pI (T : RTab) (n e : ℕ) (t : ℝ) : ℝ :=
  T.C n e 0 + t * (T.C n e 1 + t * (T.C n e 2 + t * (T.C n e 3 + t * T.C n e 4)))

/-- Its derivative in `t`. -/
def RTab.dpI (T : RTab) (n e : ℕ) (t : ℝ) : ℝ :=
  T.C n e 1 + t * (2 * T.C n e 2 + t * (3 * T.C n e 3 + t * (4 * T.C n e 4)))

/-- Entry `e` of `W` on the cell `n`, `t = 2x − n`: `(1−t)Y_n + tY_{n+1} + t(1−t) Σ_j C_j t^j`. -/
def RTab.w (T : RTab) (n e : ℕ) (x : ℝ) : ℝ :=
  (1 - (2 * x - n)) * T.Y n e + (2 * x - n) * T.Y (n + 1) e
    + (2 * x - n) * (1 - (2 * x - n)) * T.pI n e (2 * x - n)

/-- The `x`-derivative of `RTab.w`. -/
def RTab.dw (T : RTab) (n e : ℕ) (x : ℝ) : ℝ :=
  2 * (T.Y (n + 1) e - T.Y n e + (1 - 2 * (2 * x - n)) * T.pI n e (2 * x - n)
    + (2 * x - n) * (1 - (2 * x - n)) * T.dpI n e (2 * x - n))

/-- `W` on the cell `n`. -/
def RTab.W (T : RTab) (n : ℕ) (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => T.w n (eIx i j) x

/-- `W′` on the cell `n`. -/
def RTab.dW (T : RTab) (n : ℕ) (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => T.dw n (eIx i j) x

/-- `r = ρ^{1/2} = e^{−φ/2}`. -/
def rh (x : ℝ) : ℝ := Real.exp (-(phi x / 2))

/-- The drift matrix `A`: `a′ = −(φ′/2)a + b`, `b′ = −(φ′/2)b (+ c)`, `z_i′ = r f_i a`. -/
def driftM (S : Shrinker) (D : SlowData) (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-(dphi x / 2), 1, 0, 0, 0;
     0, -(dphi x / 2), 0, 0, 0;
     rh x * f1 S x, 0, 0, 0, 0;
     rh x * f2 S x, 0, 0, 0, 0;
     rh x * D.f3 x, 0, 0, 0, 0]

/-- `Q`: `Q_aa = −(c₀ + ω)`, `Q_ab = Q_ba = (5km + q/4)/2`. -/
def Qm (S : Shrinker) (ω x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-(GraphOp.c0 (S.k x) (S.m x) (S.p x) + ω), l1 (S.k x) (S.m x) (S.q x) / 2, 0, 0, 0;
     l1 (S.k x) (S.m x) (S.q x) / 2, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- `σ = (row b of W) + (S_a, −φ′, 0, 0, 0)`, `S_a = (φ′² − φ″ + k²)/2`. -/
def sigV (S : Shrinker) (T : RTab) (n : ℕ) (x : ℝ) : Fin 5 → ℝ :=
  ![T.W n x 1 0 + (dphi x ^ 2 - dphi2 x + S.k x ^ 2) / 2, T.W n x 1 1 - dphi x, T.W n x 1 2, T.W n x 1 3, T.W n x 1 4]

/-- **The certified matrix** `N = W′ + AᵀW + WA + Q − K σσᵀ` on the cell `n`. -/
def Nmat (S : Shrinker) (D : SlowData) (K ω : ℝ) (T : RTab) (n : ℕ) (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  T.dW n x + ((driftM S D x)ᵀ * T.W n x + T.W n x * driftM S D x) + Qm S ω x
    - K • vecMulVec (sigV S T n x) (sigV S T n x)

/-- The certificate for a general table with `M` cells: no function `v` occurs. -/
structure ThetaCertT (S : Shrinker) (D : SlowData) (K ω : ℝ) (T : RTab) (M : ℕ) : Prop where
  /-- the cells cover `[0, 32 − σ_tip]` -/
  range : 0 ≤ S.xChi1 ∧ S.xChi1 ≤ (M : ℝ) / 2
  /-- on each cell the symmetric matrix `N(x)` is positive semidefinite -/
  cell : ∀ n < M, ∀ x : ℝ, (n : ℝ) / 2 ≤ x → x ≤ ((n : ℝ) + 1) / 2 → x ≤ S.xChi1 →
    ∀ s : Fin 5 → ℝ, 0 ≤ s ⬝ᵥ (Nmat S D K ω T n x *ᵥ s)

/-- The concrete table (`ThetaL/Table.lean`), integers over `2^30`. -/
def thTab : RTab where
  Y n e := (((thY.getD n []).getD e 0 : ℤ) : ℝ) / 2 ^ 30
  C n e j := ((((thC.getD n []).getD e []).getD j 0 : ℤ) : ℝ) / 2 ^ 30

/-- **`ThetaCert`**: the finite premise. For each of the 69 cells `[n/2, (n+1)/2]` the explicit symmetric matrix `Nmat` built from
`k, m, p, q, φ′, φ″, f₁, f₂, f₃` at `x` and the table is positive semidefinite for every `x` of the cell with
`x ≤ 32 − σ_tip`; and `0 ≤ 32 − σ_tip ≤ 69/2`. Certified by `TAKEOVER/THETA/scripts/theta_cells.py` (arb, outward). -/
def ThetaCert (S : Shrinker) (D : SlowData) : Prop :=
  ThetaCertT S D e02C.thFM e02C.thOmega thTab 69

theorem thTab_start : 0 ≤ thTab.Y 0 0 := by
  have h : ((thY.getD 0 []).getD 0 0 : ℤ) = 441717496 := by decide
  simp only [thTab, h]; positivity

/-- info: 'CWFlow.Hairclip.ThetaL.thTab_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thTab_start

end CWFlow.Hairclip.ThetaL
