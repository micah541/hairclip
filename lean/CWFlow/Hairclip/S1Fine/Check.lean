import CWFlow.Hairclip.S1Ex.Check

/-!
# S1Fine: the integer checker of the refinement (no Mathlib)

Record: `s1spec/writeup/lean_wp/TAKEOVER/S1FINE/` (`DESIGN.md`). The two polynomial runs `P⁻`, `P⁺` of `S1Ex` are kept.
With `ε = em + δ (ep − em)` the solution is `(1 − δ) P⁻ + δ P⁺ + e`; the tests below bound `e` for all `δ ∈ [0, 1]` at once.
-/

namespace CWFlow.Hairclip.S1Fine

open S1Ex

/-- `2^150 · 2^−60`: a priori bound of the error vectors -/
def sR : Int := 2 ^ 90

/-- `l1` norm of the difference of two polynomials -/
def dl (a c : Pol) : Int := l1 (padd c (smul (-1) a))

/-- defects and `l1` norms of `(1 − δ) x + δ y`, uniformly in `δ ∈ [0, 1]` -/
def mixDf (x y : Piece) : Df where
  dk := max x.2.dk y.2.dk
  dm := max x.2.dm y.2.dm
  dp := Int.add (max x.2.dp y.2.dp) (Int.mul (dl x.1.k y.1.k) (dl x.1.q y.1.q))
  dq := Int.add (max x.2.dq y.2.dq) (Int.mul (dl x.1.k y.1.k) (dl x.1.p y.1.p))
  kk := max x.2.kk y.2.kk
  mm := max x.2.mm y.2.mm
  pp := max x.2.pp y.2.pp
  qq := max x.2.qq y.2.qq

/-- one sub-step (length `1/16`) of the error recursion; as `S1Ex.stepOk` with the smaller a priori bound -/
def stepF (f : Df) (E W : V4) : Bool :=
  decide (32 * E.a + 2 * W.b + 2 * f.dk < 32 * W.a) &&
  decide (128 * E.b + 2 * W.c + 2 * f.dm < 128 * W.b) &&
  decide (32 * b * E.c + 2 * (f.qq * W.a + (f.kk + sR) * W.d) + 2 * f.dp < 32 * b * W.c) &&
  decide (32 * b * E.d + 2 * (f.pp * W.a + (f.kk + sR) * W.c) + 2 * f.dq < 32 * b * W.d) &&
  decide (0 < W.a) && decide (0 < W.b) && decide (0 < W.c) && decide (0 < W.d) &&
  decide (W.a ≤ sR) && decide (W.b ≤ sR) && decide (W.c ≤ sR) && decide (W.d ≤ sR)

def stepsF (f : Df) : V4 → List V4 → Bool
  | _, [] => true
  | E, W :: l => stepF f E W && stepsF f W l

/-- the error recursion along the pieces, four sub-steps per piece -/
def runF : List Piece → List Piece → List (List V4) → V4 → Bool
  | [], [], [], _ => true
  | x :: l, y :: l', W :: Ws, E => decide (W.length = 4) && stepsF (mixDf x y) E W && runF l l' Ws (lastW E W)
  | _, _, _, _ => false

/-- the radius `Q` covers the final error of a piece plus `(DD/2^40)` times the difference of the two runs -/
def radOk1 (DD : Int) (x y : Piece) (W Q : V4) : Bool :=
  decide (2 ^ 40 * W.a + DD * dl x.1.k y.1.k ≤ 2 ^ 40 * Q.a) &&
  decide (2 ^ 40 * W.b + DD * dl x.1.m y.1.m ≤ 2 ^ 40 * Q.b) &&
  decide (2 ^ 40 * W.c + DD * dl x.1.p y.1.p ≤ 2 ^ 40 * Q.c) &&
  decide (2 ^ 40 * W.d + DD * dl x.1.q y.1.q ≤ 2 ^ 40 * Q.d)

def radOk (DD : Int) : List Piece → List Piece → List (List V4) → List V4 → Bool
  | [], [], [], [] => true
  | x :: l, y :: l', W :: Ws, Q :: Qs => radOk1 DD x y (lastW ⟨0, 0, 0, 0⟩ W) Q && radOk DD l l' Ws Qs
  | _, _, _, _ => false

end CWFlow.Hairclip.S1Fine
