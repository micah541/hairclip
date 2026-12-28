# Hand reductions inside the P2 certificate programs (task 4, Dec 24)
A row is a mathematical step that a program uses and does not check. "Direct" = can the Lean premise be stated so that the program certifies it as it stands (then the step moves into Lean or disappears).
All are short; none is used in a direction that was found wrong by the reviews. Status: hand [H] unless marked.

| # | statement | program | short proof | direct premise in Lean? |
|---|---|---|---|---|
| 1 | Taylor models: f(s,t) in sum p_n(s) t^n + ball for all t in [-1,1] | all C1, C3, C5, C0 | ball arithmetic, Leibniz remainder; code `tp.py` (proof tree), guarded | no (this is what "certified computation" means); the inputs are compared with `P2K/Base.lean` by `lean_link.py` |
| 2 | an adaptive cover of boxes of [-1,1]^2 gives the sup, and joints of elements are included | C1, C1x, C1k, C3 | closed boxes, union = closed rectangle | yes: premise is "for all x in Icc 0 (19/10 l)" as frozen |
| 3 | zone: values at x in [1.02 l, 1.9 l] from y = 2l - x: k_j(x) = (+-1)k_j(y) | C1, C1x, C1k, C3, C4 | reflection identity of the base; Lean `SlabData.refl` (P2B `treg`, field refl) and its derivatives | yes; only the derivative form of `refl` is needed (chain rule) |
| 4 | L2 norms: int w f^2 <= sum over cells (sup w)(exact moment of f^2) | C1(4), C3, C5 | w >= 0, polynomial f on each element; Lagrange remainder for Taylor pieces of w | yes: premise `wl2 .. <= number` |
| 5 | on cells w <= w(left end), z <= z(left end), sg <= sg(right end) | C1, C4, C4l | w' <= 0 on x >= 0 (ph <= 0), z decreasing | yes: only used inside the program; monotonicity is one line in Lean if wanted |
| 6 | w x^(5/2) constant for x >= 16, so the weight tests are functions of 1/x^2 and rho = x/l | c1w, w4 | ph = -5/(2x) there (`Fixed0`/weights) | yes: `WtN`, `Wt4` are pointwise |
| 7 | damping clause for x >= 16: the term with Q is dropped (sign) | C1(3) | Q = int_0^x k'^2 >= 0 and ph + x/(8 sg) >= 0 there, so -Q(..)/2 <= 0; the c-term is kept exactly | yes: `damp` is pointwise and has the full expression; the program proves something stronger |
| 8 | perturbation of `damp` and `cut` by U: at most 7/2 X + (1.21 rm + 20 Gm)/2 and rm + 1.9 l Gm | C4l | triangle inequality; the two constants 1.21, 20 are certified in C4l | yes (frozen form is used) |
| 9 | pointwise majorants from norms (weighted 1-d Sobolev with the constants kap_a, s_a) | C4, C4l | fundamental theorem for w sg^(a+1/2) z^e u_a^2 | **already Lean**: P2/Sup.lean, P2/Boot.lean |
| 10 | interpolation chain M_j^2 <= M_(j-1) M_(j+1) + s_j M_(j-1) M_j | C4, C4a, lvl4_exact | integration by parts | **already Lean**: `Maj.OK`, `chain4` |
| 11 | zone majorant U_a(2l-x) + hh_a Lb with window 2Wl | C4l | two reflection points differ by 2(lf - l) | **already Lean**: `Far0`, `SupCert.z1, z2, hks` |
| 12 | slack 2 U_(m+1) l^(m+1) <= .0022, 5, 14000 inside ks used for H0, H1, H2, e1, e2 | C1(4) <- C4, C4l | C1 used abs(k_m) + slack l^-(m+1) on zone subcells wider than the window (now asserted in C4l and check.py) | yes: `ks` is a function in the premise; the program would give it as this expression |
| 13 | Young/AM-GM shares of level 0 and level 4 | C4a, lvl4_exact, C4l | exact rationals | **already Lean**: `Arith0`, `Arith4`, `FullNum` are the arithmetic itself; could be `norm_num`/`decide` instead of premises |
| 14 | closing with the jumps summed over all joints | C4l | geometric Gronwall | **already Lean**: `p2_bounds`; premise is the two inequalities |
| 15 | int lam^4 and min/max of lam on a slab from ln lam polynomial | C5 | exp monotone; Taylor models | yes |
| 16 | joints: slack intervals for l, theta, k3; exact reflection at the joint | C1j | difference of two finite polynomial families; l equal exactly at all 178 joints | yes (`JointCert` fields) |
| 17 | start: change of arclength origin s0 and tail of the sine series of the P1 data | C7 | shift <= stated bound; coefficients majorised geometrically | partly: the tail bound is on the P1 enclosure (premise of the switch), the shift can be a premise |
| 18 | foot points, admissible tuples (cell pairs which can contain a foot point), padding PAD/EPS | C6 tip, ray | cell inclusion by monotone ray angle | in P2T (Cert.lean) the premise is "for all x in the arc"; the pairing stays inside the program |
| 19 | rate factor cos(phi)/L, cut-off power ze^8 in the window integrals | C6 ray, cyl | change of variable, 0 <= ze <= 1 | yes |
| 20 | base definition: 12-node interpolation, exact 12-point quadrature, Lebesgue constant 51.98 for the remainder | lean_link | polynomials of degree < 12 equal their interpolant | not a premise: comparison of two definitions; interval identity, see BASE.md |
| 21 | extension of the C^infinity/joint-time regularity from the formula | none | finite products and primitives of polynomials in s and x | **now Lean**: P2B/Family, Time, Slab |

Hand steps which remain after the table: 1 (arithmetic model), 2-6 and 15-20 (inside the programs, statements unchanged). Nothing analytic about the flow or about u is left in the programs: 9-11, 13, 14, 21 are Lean.

## Addendum (WITN2, Dec 26; findings F-1, F-3, F-4 of R_WITN/REVIEW.md, and the premise `P2W2.BaseCertM`)
- Row 12, new state: `ks` is no longer a function of the premise. It is the formula `P2W.ksE` (maximum of abs(th_(m+1)) over the window of half width 2Wl, plus `slk m / l^(m+1)` with 11/10000, 5/2, 7000). The bound of 2 U_(m+1) by the slack was the clause `slack` of `P2W.SupCertN`; in `P2W2` it is a theorem (`slack_aux`, three rational inequalities per slab, `Row.OKu`).
- The joint-sum step for the far end `the` is gone: the clause is certified per slab (WITN/scripts/the.py), nothing is summed over joints.
- F-1: the factor 1 + 1e-8 needs l1 / sup l <= 1 + 1e-8 for the printed end l1 of each slab. Now asserted: WITN2/scripts/c4n2.py, keys `l1_over_sup_l_minus_1` = 8.379e-9, `l1_ok`; two runs with identical output.
- F-3 (only for a replay from files): the centres m of the cells in c6tip.json are dyadic rationals and must be read exactly, not as rounded decimals; component 3 of the step table `MR` is the column `M3_amended` of c6ray.json, not column 4 of `MR`.
- Rows 3-6, 8, 12, 13 (with 14, 19 as before): Lean now (rows 1, 2 stay: time is a box variable in the programs, and a range on one cell is found on smaller boxes), for the premise `P2W2.BaseCertM`: reflection (`P2W2/Refl.lean`), monotonicity and sums over cells (`Cells.lean`, `TimeM.lean`, `TimeC.lean`), weight functions of (1/x^2, x/l) (`Wt.lean`), dropped sign term and the constants 1.21, 20 of the damping (`G_abs`), all per-slab rational arithmetic (`Row.lean`, `RowData.lean`).
