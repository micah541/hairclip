# WITN2: C6 and C7 on cells (design only; nothing of this is in Lean)
Status of `P2W2.BaseCertM`: the clauses `fin` (C6) and `start` (C7) are taken over unchanged from `P2W.BaseCertN`. They are "for all x, g, a, q, sigma" statements; the programs get
them from cell evaluations by the steps below. Size: about 1500-2200 lines [est], above the limit of 800, so I stop here.
Notation: B' = closedBall q0 R; F q s x = <zF q (b.gt x) - S.Γ s, S.T s>, V q s x = <zF q (b.gt x) - S.Γ s, S.nu s>, ph s x = b.ft 0 x - thS S s (for x >= 0).

## A. C6 tip (c6tip.py, 1005 cells of sigma)
Why a polynomial per cell: `we`, `e` are far smaller than (cell width) x (slope of the foot point), so x and sigma cannot be boxed independently. The premise must carry the foot point
as a function of sigma: X c (degree 7, dyadic coefficients) with residual bound; the program has this Taylor polynomial (`Tip.series`).

Premise per cell c = [s0, s1] (all numbers printed; the clauses are ranges of explicit functions on the box (sigma, q) in c x B'):
```
structure TipCell (S) (b) (q₀ R) (s0 s1 : ℝ) (X V : ℝ → ℝ) (xl xh dg mc ε ε' : ℝ) (Dx Du : ℝ) (D : ℕ → ℝ) : Prop where
  rng  : ∀ s ∈ Icc s0 s1, X s ∈ Icc xl xh            -- hull, already enlarged by Dx + window
  dgb  : b.dg xh ≤ dg
  res  : ∀ s ∈ Icc s0 s1, ∀ q ∈ closedBall q₀ R, |F q s (X s)| ≤ ε ∧ |V q s (X s) - V s| ≤ ε'
  cosb : ∀ s ∈ Icc s0 s1, ∀ x ∈ Icc xl xh, 0 < mc ∧ mc ≤ cos (ph s x)
  Dx   : (dg + ε * (q₀ 1 + R)) / mc ≤ Dx
  sinb : ∀ s ∈ Icc s0 s1, ∀ x ∈ Icc xl xh, |sin (ph s x)| ≤ ms
  Du   : ε' + (dg + Dx * ms) / (q₀ 1 - R) ≤ Du
  D    : ∀ i ≤ 3, ∀ x ∈ Icc xl xh, b.U i x + K i * Dx ≤ D i ∧ |b.ft (i + 1) x| ≤ K i
```
Statements to prove:
- A1 `foot_dev`: TipCell, TipAdm S b r δ q s x g a, the window inside [xl, xh] ⟹ |x - X s| ≤ Dx. Proof: F q s has derivative cos(ph)/q 1 >= mc/q 1 on [xl, xh]; F at x differs from
  <zF q g - Γ, T> = 0 by at most dg/q 1 (`Adm.pos`, |T| = 1); mean value theorem. 60-90 lines.
- A2 `foot_val`: same hypotheses ⟹ |<zF q g - Γ s, nu s> - V s| ≤ Du and ∀ i ≤ 3, |a i - b.ft i (X s)| ≤ D i. Needs the chain ft i -> ft (i+1) of `baseOf` as `HasDerivAt`. 60-90 lines.
- A3 the clauses `dq`, `w0`, `lamE`, `lamI'` of `TipCertF`. New premise: for s in the cell, q in B', and all perturbations |p i| ≤ D i, |v| ≤ Du:
  `|duF S s (q 1) (tan (b.ft 0 (X s) + p 0 - thS S s)) ζ 1 0 - d0 s| + |.. 0 1 - d1 s| ≤ e s` with ζ replaced by its value from (0, V s + v) in the frame (T, nu) (duF uses zF only through
  these two products), `|V s + v - α ψ₃ s - α² h₂ s - wc s| ≤ we s` and `lamI S s (wJ D α s (uA S (1/q 1) s (V s + v) (fun i => b.ft i (X s) + p i))) i ≤ M i s`.
  Then the four clauses are A1 + A2 + substitution. The program evaluates these with "value + gradient x D" (mean value form): a finite evaluation. 220-330 lines.
- A4 `dist`, `ang`, `η_le`, `ku`, `du`, `r_rng`: r linear on [j/16, (j+1)/16] and Lipschitz of gt, ft 0; premise per cell: |zF q (gt (r m)) - Γ m| + (Lipschitz terms) ≤ δ, etc.
  `ang` needs both signs of x near the tip (reflection of ft 0 at 0). 100-150 lines.
- A5 `FrameNumF.contr`, `start`: integrals over [0, xChi1] as sums over cells. Premise per cell c: |∫_c FA i * d0 - n c i 0| ≤ r c i 0, ..., ∫_c |FA i| * (e + 2R|h₂|) ≤ m c i; then the row sums as exact rationals
  (`decide +kernel` over 587 cells x 12 numbers). Integrability of FA * polynomial: from `P2W.CertN`. 100-150 lines + data.
- A6 `lam`: M are step functions, so `∫ stp = Σ v (t_{k+1} - t_k)` (`P2W/CertN` has integrability only), then a rational sum with irrational last knot xChi1 (monotone upper bound). 60-90 lines + data.
- A7 gluing of cells to the `FinTab` functions (last cell extends to the right: sigma = xChi1). 60-100 lines.
Total A: 660-1000 lines.

## B. C6 ray (c6ray.py, 666 cells in x, Y_i = y(x_i))
- B1 `ray_loc`: per cell i numbers x_i, Y_i, dg_i, EPS, mc; premise: |S.rayY (zF q (b.gt x_i)) - Y_i| ≤ ε_i for q in B', mc ≤ cos(b.ft 0 - β) on [x_i - EPS, x_{i+1} + EPS], ε_i + dg/L ≤ mc/L * EPS, Y increasing.
  Conclusion: Adm b x g a, S.rayY (zF q g) ∈ [Y_i, Y_{i+1}] ⟹ x ∈ [x_i - EPS, x_{i+1} + EPS]. (y along the base is increasing on all of [X0, X1], so the premise is needed on all cells.) 80-120 lines.
- B2 `ray_dev`: with y fixed, base point X with rayY = y: |x - X| ≤ dx, |a i - ft i X| ≤ D i. Same as A1, A2. 60-90 lines.
- B3 `bM`, `bM3`: premise per cell: for x in the enlarged cell, |p i| ≤ D i: `28 / y * rayZ α y (HjA (ft + p) ..) j ^ 2 ≤ MR j` with y = rayY at the base point; again value + gradient. The base part must be evaluated
  at the same y (cancellation of the slow part), as the program does. 120-180 lines.
- B4 `h2`, `h2f`, `h3`, `c3`: MR steps in s = ln y with knots ln Y_i. `h2`, `h2f`: sums Σ MR_ij ln(Y_{i+1}/Y_i); logarithms bounded by Y_{i+1}/Y_i - 1 (rational; loss < 1%; smallest room of these clauses 2.45, `h3` j = 3).
  `h3`, `c3` for all yw in [50, 2025/8]: if yw ∈ [Y_i, Y_{i+1}] the window lies in [Y_i, 3/2 Y_{i+1}]; one rational sum per i. 120-200 lines + data.
- B5 `dir`, `rng`, `cos_pos`, `y0`, `yL`, `tipL`, `y1`: end values from B1. 50-80 lines.
Total B: 430-670 lines.

## C. C6 cylinders and norms (c6cyl.py, c6err.py)
- `CylCert.hull`, `NormNumF.jet`, `NormNumF.L2`: U are step functions with four tables on common knots; one inequality per cell with weight bounds at cell ends (`wa_anti`, `sg_le` of P2W2/Cells). `L2`: windows of length 2G for all centres,
  cover by cells as in B4. 130-220 lines + data.

## D. C7 (c7.py, x-cells of half width ≤ 1/8)
- D1 `ctr_shift`: a, a₀ > 0, |a - a₀| ≤ δ, |ctr on the segment| bounds S1 j ≥ |a^j f^(j+1)(π + a' x)|, S0 j ≥ |a'^(j-1) f^(j)(π + a' x)| for a' between ⟹ |ctr a j x - ctr a₀ j x| ≤ δ (x S1 j + j S0 j) (+ δ x for j = 0, δ for j = 1).
  Proof: derivative in a. Removes "for all L". 60-90 lines.
- D2 premise per cell: a polynomial P j (dyadic) with |ctr a₀ j x - P j x| ≤ ρ (one range of a finite sine sum: the Taylor tail of the sine series stays inside the evaluation; as a Lean statement it would be
  the Lagrange remainder for 512 modes: +60 lines) and ∫_cell (P j - th j)² ≤ m, weight ≤ W at the left end. Conclusion: the two `wl2` bounds of `SwitchCert.n0`, `n4` (Minkowski per cell or on the sum; the program uses
  (sqrt I + er sqrt(2d))² per cell). 120-180 lines.
- D3 the weights in the zone (`cz`, `om`) and the reflected base (`rf` of P2W2/Refl). 40-60 lines. D4 `len` from the ends of [L96_lo, L96_hi]. 15 lines.
Total D: 240-350 lines.

## Order and risks
Order: D (smallest, independent), C, B, A. Before Lean: (i) replay of A3, A5, B4 with the exact rational forms (program rooms: `start` 9.1, `contr` 1.4e5, `lam` 360, `h2f` 8.6, `h3` j = 3 2.45; so rounding to rationals is no issue); (ii) output of X, V per cell from c6tip.py
(they are computed but not written). (`duF` depends on zF only through <zF, T>, <zF, nu>: read off its definition, P2T/Frame.lean:25.)
What remains outside after A-D: ranges and integrals of explicit functions (base polynomials, S1, slow functions) on cells, i.e. interval arithmetic (R_WITN item 2) and the reading of the premise by the program (item 1).

# Clauses of `P2W2.BaseCertM` and the program output behind each
[cell] = the clause is a bound that the program evaluates on a cell (or a finite sum of printed numbers); [uniform] = a statement "for all ..." reached from cells by a step that is still outside Lean.
Programs: P2CERT/scripts unless noted. "whole slab" = the time is a box variable; the premise is stated at each time (`∃ G` may depend on the time; the common refinement of the programs' cells serves, a value on a cell is inherited by its subcells).

| clause (CertM.lean / TimeM.lean) | kind | program, output |
|---|---|---|
| `tk0`, `mesh` | cell | c0.py `c0.json`; c4n2.py `ok_meshX` |
| `coer` (C2, frozen `CoerCert`) | uniform in time cell and x cell | P2KA/P2KL tables (reviewed in R_P2CERT) |
| `wt : WtCert` (26 clauses: functions of x on [0,16], of (1/x^2, x/l) outside) | cell | WITN2/scripts/wt2.py `wt2_run1.json`: 508400 comparisons, all true, largest ratio 0.99856 (`ok3`) |
| `time.l0, l1` | cell | c1.py `l` (rounded outward in rows.py) |
| `x0, xn, xN, nN, mono, u0, uR0` | definition of the grid | c4l.py/c4n2.py table `Tn`, zone cells `NR` |
| `uc`, `uz` | cell | c4n2.py `UT` (same formula: weight at the right end, sg at the left end), zone: `u.append(fmax ..)`; its `kb` bounds `kw` from above |
| `kw` | cell | c1.py `kbs`, own and neighbouring subcells (window 1e-4 l; c4n2 `window`); c1h.py is an independent coarse version (not used) |
| `kap` | cell | c1.py `lk` (l abs(th') >= 19 for x >= .998 l); rows.py: 18.9/l1 + uk <= 19/l1 |
| `kz, K3, K3z, gk, kwn, e1, kk2, gx, j1` | cell (integral per cell) | c1.py `norms` (kz, K3, K3z, xk, kw, e1, qR, qF, dk; exact moments) |
| `e2, H0, H1, H2` | cell sums | c1.py `norms`, times 1 + 1e-8 (F-1, c4n2.py) |
| `km` | cell | c1.py `K0` (Kc_0 = 5.61) |
| `Ak` | cell | c1.py `zone.A4` (k-part) |
| `s1, s2, R2` | cell | c3.py `n1, n2, n3` |
| `br` | cell | c1.py `bracket` |
| `m, rm, f, j2` | cell sums | c4n2.py `mx, rmx, f, q2x`, `Dx.X` |
| `g4, g3, g2, g1, a2` | cell | c4n2.py `Gx` (K_j sg^(-(j+1)/2) for the base part) |
| `dI, dO` | cell | c1.py `damp_in`, `damp_out` |
| `joint, jointX, jointLam` | cell (two polynomial families) | c1j.py; c4n2.py `ok_jointX, ok_jointLam` |
| `the` | cell | WITN/scripts/the.py |
| `clock, rate, lamLow` | cell / sum of 179 integrals | c5.py `I, sup_c_plus_dlnlam, lam_min` |
| `start` (C7) | uniform (shift of the arclength; tail of the sine series) | c7.py |
| `fin` (C6: TipCertF, RayCertF, CylCert, NormNumF) | uniform (foot points, admissible tuples, padding) | c6tip.py, c6ray.py, c6cyl.py, c6err.py |
| `finL, finLam`, numbers in `fin` | cell | c4n2.py |

Not in the premise any more: `Arith0, Arith4, FullNum, Pos, Maj.OK` of 179 slabs, `μb, Λb`, slack, `size`, `finWt`, damping with the solution, `cut`, the common coefficients, all statements on the reflected base.
