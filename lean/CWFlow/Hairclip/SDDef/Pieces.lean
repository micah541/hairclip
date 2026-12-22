import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# SDDEF unit Pieces: the raw Chebyshev pieces and the far-field extension of `psi3fun.py` / `h2fun.py`

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`.

* `chebT n y`: Chebyshev polynomials (`T₀ = 1`, `T₁ = y`, `T_{n+2} = 2 y T_{n+1} − T_n`).
* `chebPiece c a b x = ∑_{k<15} c_k T_k(y)`, `y = 1 + (−2/(b − a))(x − a)` (`Piece.y`: `y = 1 + sc (x − a)`,
  `sc = −2/(b − a)`; the verifier evaluates it by Clenshaw, `clen`, which computes this sum).
* `extF LAM STIP XC C1 C2 x = C1 ∑_{j<4} AJ_j s^{A−4j} + C2 exp(−3 (s/4)^{4/3} + 3 (Xs/4)^{4/3})`, `s = x + STIP`,
  `Xs = XC + STIP`, `A = 1 − 4 LAM`, `AJ_0 = 1`, `AJ_j = AJ_{j−1}(A−4j+4)(A−4j+3)(A−4j+2)(A−4j+1)/j`
  (`psi3fun.py:16-19`, `ext_jet` order 0; `c4fun.py`, `ext_jets`). Smooth for `x > −STIP`.
-/

open Set Finset
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.SDDef

/-- Chebyshev polynomials of the first kind. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | n + 2, y => 2 * y * chebT (n + 1) y - chebT n y

theorem contDiff_chebT : ∀ n, ContDiff ℝ ∞ (chebT n)
  | 0 => by
    have : chebT 0 = fun _ => 1 := by funext y; rfl
    rw [this]; exact contDiff_const
  | 1 => by
    have : chebT 1 = fun y => y := by funext y; rfl
    rw [this]; exact contDiff_id
  | n + 2 => by
    have h1 := contDiff_chebT (n + 1)
    have h0 := contDiff_chebT n
    have : chebT (n + 2) = fun y => 2 * y * chebT (n + 1) y - chebT n y := by funext y; rfl
    rw [this]; fun_prop

/-- A raw piece `∑_{k<15} c_k T_k(1 + (−2/(b − a))(x − a))`. -/
def chebPiece (c : ℕ → ℝ) (a b : ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range 15, c k * chebT k (1 + (-2 / (b - a)) * (x - a))

theorem contDiff_chebPiece (c : ℕ → ℝ) (a b : ℝ) : ContDiff ℝ ∞ (chebPiece c a b) := by
  unfold chebPiece
  refine ContDiff.sum fun k _ => ?_
  have := contDiff_chebT k
  fun_prop

/-- The coefficients `a_j` of `g(s) = ∑_{j<4} a_j s^{A−4j}` (`psi3fun.py:19`). -/
def AJ (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => AJ A j * (A - 4 * ((j : ℝ) + 1) + 4) * (A - 4 * ((j : ℝ) + 1) + 3) * (A - 4 * ((j : ℝ) + 1) + 2)
      * (A - 4 * ((j : ℝ) + 1) + 1) / ((j : ℝ) + 1)

/-- **The far-field extension** `c1 g(s) + c2 E(s)`, `s = x + STIP`. -/
def extF (LAM STIP XC C1 C2 : ℝ) (x : ℝ) : ℝ :=
  C1 * ∑ j ∈ range 4, AJ (1 - 4 * LAM) j * (x + STIP) ^ ((1 - 4 * LAM) - 4 * (j : ℝ))
    + C2 * Real.exp (-3 * ((x + STIP) / 4) ^ ((4 : ℝ) / 3) + 3 * ((XC + STIP) / 4) ^ ((4 : ℝ) / 3))

theorem contDiffOn_extF (LAM STIP XC C1 C2 : ℝ) : ContDiffOn ℝ ∞ (extF LAM STIP XC C1 C2) (Ioi (-STIP)) := by
  intro x hx
  have hs : x + STIP ≠ 0 := by have := mem_Ioi.1 hx; linarith
  have hs4 : (x + STIP) / 4 ≠ 0 := div_ne_zero hs (by norm_num)
  refine ContDiffAt.contDiffWithinAt ?_
  unfold extF
  have h1 : ContDiffAt ℝ ∞ (fun x => x + STIP) x := by fun_prop
  have h4 : ContDiffAt ℝ ∞ (fun x => (x + STIP) / 4) x := by fun_prop
  refine ContDiffAt.add (contDiffAt_const.mul ?_) (contDiffAt_const.mul ?_)
  · exact ContDiffAt.sum fun j _ => contDiffAt_const.mul (h1.rpow_const_of_ne hs)
  · refine ContDiffAt.exp ?_
    exact (contDiffAt_const.mul (h4.rpow_const_of_ne hs4)).add contDiffAt_const

/-- info: 'CWFlow.Hairclip.SDDef.contDiff_chebPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiff_chebPiece
/-- info: 'CWFlow.Hairclip.SDDef.contDiffOn_extF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_extF

end CWFlow.Hairclip.SDDef
