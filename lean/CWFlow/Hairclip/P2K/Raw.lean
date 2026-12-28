import Mathlib.Data.Int.Notation

/-!
# P2K: container of the integer tables

`y[n][e]`: value of entry `e` (lower-triangle number, `e = i(i+1)/2 + j`, states `r v, r v', r V, G`) at the node `x = n/2`, `n = 0..70`;
`c[n][e][j]`: interior coefficients on `[n/2, (n+1)/2]`; all integers over `2^30`.
-/

namespace CWFlow.Hairclip.P2K

structure RawT where
  y : List (List ℤ)
  c : List (List (List ℤ))

end CWFlow.Hairclip.P2K
