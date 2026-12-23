/-!
# S1Ex: the integer checker of the certificate (no imports)

Record: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_L/`; design `…/S1EX/DESIGN.md` §3. Polynomials are lists of integer
coefficients in the local variable `τ ∈ [−1, 1]`; the real coefficient is the integer divided by `2^150`.
Soundness (what `= true` means over `ℝ`) is proved in `S1Ex/Poly.lean`. This file has no imports so that the data
files, which import only this one, stay cheap.
-/

namespace CWFlow.Hairclip.S1Ex

abbrev Pol := List Int

def padd : Pol → Pol → Pol
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => Int.add x y :: padd a b

def smul (c : Int) : Pol → Pol
  | [] => []
  | x :: a => Int.mul c x :: smul c a

def pmul : Pol → Pol → Pol
  | [], _ => []
  | x :: a, b => padd (smul x b) (0 :: pmul a b)

def derAux (s : Int) : Nat → Pol → Pol
  | _, [] => []
  | n, x :: a => Int.mul (Int.mul s (Int.ofNat n)) x :: derAux s (n + 1) a

/-- `s` times the derivative -/
def der (s : Int) : Pol → Pol
  | [] => []
  | _ :: a => derAux s 1 a

/-- sum of the absolute values of the coefficients -/
def l1 : Pol → Int
  | [] => 0
  | x :: a => Int.add (Int.ofNat x.natAbs) (l1 a)

/-- value at `1` -/
def ev1 : Pol → Int
  | [] => 0
  | x :: a => Int.add x (ev1 a)

/-- value at `−1` -/
def evm : Pol → Int
  | [] => 0
  | x :: a => Int.sub x (evm a)

/-- homogeneous Horner scheme: `d · evH L = L(a/d) · d^(length L)` -/
def evH (a d : Int) : Pol → Int
  | [] => 0
  | x :: l => Int.add (Int.mul x (d ^ l.length)) (Int.mul a (evH a d l))

/-- `lo ≤ L(a/d) ≤ hi` (for `d > 0`) -/
def evB (L : Pol) (a d lo hi : Int) : Bool :=
  decide (0 < d) && decide (lo * d ^ L.length ≤ d * evH a d L) && decide (d * evH a d L ≤ hi * d ^ L.length)

/-- primitive times `D` (exact when `n + 1, n + 2, …` divide `D`; checked by `primOk`) -/
def primAux (D : Int) : Nat → Pol → Pol
  | _, [] => []
  | n, x :: a => Int.mul (Int.ediv D (Int.ofNat n)) x :: primAux D (n + 1) a

def prim (D : Int) (L : Pol) : Pol := 0 :: primAux D 1 L

def primOk (D : Int) (L : Pol) : Bool := decide (der 1 (prim D L) = smul D L)

/-- `d^(length L − 1) · L((a + c s)/d)` as a polynomial in `s` -/
def comp (a c d : Int) : Pol → Pol
  | [] => []
  | x :: l => padd [Int.mul x (d ^ l.length)] (pmul [a, c] (comp a c d l))

/-- `|L| ≤ M` on `[(a − c)/d, (a + c)/d]` -/
def compB (L : Pol) (a c d M : Int) : Bool :=
  decide (0 < d) && decide (d * l1 (comp a c d L) ≤ M * d ^ L.length)

/-- one polynomial piece `(k, m, p, q)` -/
structure Pc where
  (k m p q : Pol)

structure V4 where
  (a b c d : Int)
deriving DecidableEq

/-- certified bounds of a piece: the four defects (own scales) and the `l1` norms of `k, m, p, q` -/
structure Df where
  (dk dm dp dq kk mm pp qq : Int)

/-- the coefficient scale `2^150` -/
def b : Int := 2 ^ 150
/-- `2^150 · 2^−10` -/
def R : Int := 2 ^ 140
def b99 : Int := 99 * b

/-- `P' + F(P)` is at most the listed defects, the listed `l1` norms are right, and all are `≤ 99` -/
def defOk (x : Pc) (f : Df) : Bool :=
  decide (l1 (padd (der 8 x.k) x.m) ≤ f.dk) &&
  decide (l1 (padd (der 32 x.m) x.p) ≤ f.dm) &&
  decide (l1 (padd (der (8 * b) x.p) (smul (-1) (pmul x.k x.q))) ≤ f.dp) &&
  decide (l1 (padd (padd (der (8 * b) x.q) (pmul x.k x.p)) [b * b]) ≤ f.dq) &&
  decide (l1 x.k ≤ f.kk) && decide (l1 x.m ≤ f.mm) && decide (l1 x.p ≤ f.pp) && decide (l1 x.q ≤ f.qq) &&
  decide (f.kk ≤ b99) && decide (f.mm ≤ b99) && decide (f.pp ≤ b99) && decide (f.qq ≤ b99)

/-- one sub-step (length `1/16` in `σ`) of the error recursion -/
def stepOk (f : Df) (E W : V4) : Bool :=
  decide (32 * E.a + 2 * W.b + 2 * f.dk < 32 * W.a) &&
  decide (128 * E.b + 2 * W.c + 2 * f.dm < 128 * W.b) &&
  decide (32 * b * E.c + 2 * (f.qq * W.a + (f.kk + R) * W.d) + 2 * f.dp < 32 * b * W.c) &&
  decide (32 * b * E.d + 2 * (f.pp * W.a + (f.kk + R) * W.c) + 2 * f.dq < 32 * b * W.d) &&
  decide (0 < W.a) && decide (0 < W.b) && decide (0 < W.c) && decide (0 < W.d) &&
  decide (W.a ≤ R) && decide (W.b ≤ R) && decide (W.c ≤ R) && decide (W.d ≤ R)

def stepsOk (f : Df) : V4 → List V4 → Bool
  | _, [] => true
  | E, W :: l => stepOk f E W && stepsOk f W l

def lastW : V4 → List V4 → V4
  | E, [] => E
  | _, W :: l => lastW W l

/-- a piece with its bounds -/
abbrev Piece := Pc × Df

/-- the defects of all pieces -/
def defsOk : List Piece → Bool
  | [] => true
  | x :: l => defOk x.1 x.2 && defsOk l

/-- the error recursion along the pieces; four sub-steps per piece -/
def run : List Piece → List (List V4) → V4 → Bool
  | [], [], _ => true
  | x :: l, W :: Ws, E => decide (W.length = 4) && stepsOk x.2 E W && run l Ws (lastW E W)
  | _, _, _ => false

/-- the error after a list of pieces -/
def endW : List (List V4) → V4 → V4
  | [], E => E
  | W :: Ws, E => endW Ws (lastW E W)

def joinOk (x y : Pc) : Bool :=
  decide (ev1 x.k = evm y.k) && decide (ev1 x.m = evm y.m) && decide (ev1 x.p = evm y.p) &&
    decide (ev1 x.q = evm y.q)

/-- exact continuity from the end value `v` through a list of pieces -/
def joins : List Piece → Bool
  | [] => true
  | x :: l => (match l with | [] => true | y :: _ => joinOk x.1 y.1) && joins l

/-- on the last piece, inside the tube `W`: `1 + k p ≤ −27/10` -/
def slopeOk (x : Pc) (f : Df) (W : V4) : Bool :=
  match pmul x.k x.p with
  | [] => false
  | c :: l => decide (10 * (b * b + c + l1 l + f.kk * W.c + f.pp * W.a + W.a * W.c) ≤ -(27 * (b * b)))

/-- for the pieces with `σ ≥ 8`: `|p| ≤ P`, `|k| ≤ K`, `|q − σ| ≤ D` (`n` is the index of the first piece; the centre
of piece `i` is `(3375 − 16(2i+1))/128`, and `σ = centre − τ/8`) -/
def farOk (K P D : Int) : Nat → List Piece → Bool
  | _, [] => true
  | n, x :: l => decide (x.2.kk ≤ K) && decide (x.2.pp ≤ P) &&
      decide (l1 (padd x.1.q [-((3375 - 16 * (2 * (n : Int) + 1)) * 2 ^ 143), 2 ^ 147]) ≤ D) && farOk K P D (n + 1) l

end CWFlow.Hairclip.S1Ex
