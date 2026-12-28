# P1FIN: the early-phase premise as finite inequalities

Goal: `P1CertF` (finite arrays; finite inequalities between explicit sums) and `p1Cert_of_F : P1CertF -> P1X.P1Cert`. New files `L/P1F/`.

Data. Slab `S`: `K M pr : N`, `C : N -> N -> Z`, `s0 h : Q`; coefficient `C k n / 2^pr`, `c_n(s) = sum_{k<=K} C k n T_k(s)`, `s = 2(sigma-s0)/h - 1`,
centre jets `u j sigma x = sum_{n=1}^M c_n n^j sin(n x + j pi/2)`; `cs` the same with `(2/h) T_k'`. Piece `i` belongs to slab `sl i` and has rational end times and rational `Nums`.

## Hand reductions found (R_RUN1 section 4, own_lib, check_p1data, rate_own, drive) and what replaces them

| # | reduction | used in | statement to prove | size [est] |
|---|---|---|---|---|
| H1 | cJ, csJ, dc | assembly | finite series with coefficients polynomial in sigma: `JF`, time derivative | 80 |
| H2 | all times from nodes | r0, r3 (own_lib: factor `1/cos(d pi/2N)`) | vector polynomial of degree `d < N`: `sup |rho| <= sqrt(N/(N-d)) max_{j<=N} |rho(cos(j pi/N))|`; for N = 2d this is the same factor sqrt 2. Proof: reproducing kernel with `P-2d` extra frequencies + Cauchy-Schwarz (no Riesz/Bernstein) | 150 |
| H3 | parity, product formula, all 3M modes | r0, r3 | `res 0 = sum_{m<=3M} rho_m sin mx`, `rho_m` explicit convolutions; `res 3` by uniqueness of derivatives | 200 |
| H4 | orthogonality | r0, r3, jumps, starts, w | `nm(sum a_n sin(nx+j pi/2)) = sqrt(pi/2 sum a_n^2)` | 40 |
| H5 | l1 bounds | T, last, w | `|T_k| <= 1`; w by the absolute Gram sum | 40 |
| H6 | exact integral of mm (Gauss rule / T-primitive) | mean | integral of `T_k T_l` by the primitive `(T_{m+1}/(m+1) - T_{m-1}/(m-1))/2` (what drive.py computes) | 60 |
| H7 | trapezoid rule, analytic strip | close, slope (and the premise `ClosureSigns`) | Laurent polynomials with weight `e^{a|m|}`; error `<= e^{-aN} B0 e^{B}`; no contour integral | 130 |
| H8 | mode lists -> coefficients | start, last | `sinSum l` as a coefficient function; indices in range by `decide` | 40 |
| H9 | `rate`: v eliminated, Schur/LDL, time variation, Taylor in x, gluing of P, coverage of the time cells | R_RATE | per time cell and x cell: explicit 4x4 matrix with radii, four pivots > 0 | 600 |
| H10 | assembly: pieces, exact times, t n = sigma96 | all | `P1CertF` structure | 200 |

`exp`, `pi`, `cos` of rational multiples of pi stay in the clauses as real numbers; the evaluation of the finitely many inequalities is the certified computation.
Trusted afterwards: evaluation of the clauses (python-flint), transcription Lean -> script, that the arrays are the files of run1.
