# Budget K-B. Everything is [float] unless marked. Base: stored slabs 2..180, tip knots of manifest v42. Scripts and outputs: `scripts/`, `out/`.

## 1. Inputs
| quantity | value | where |
|---|---|---|
| best rate at theta0 = 1/20, K = 8, all slabs, start/mid/end | 0.0716 (slab 180 end); needed 0.06 | rates2.txt |
| same with reserve 1/2 for x >= 40 (mid times) | 0.0716 | rates2.txt |
| abs(xk)_w^2 | 2.998 .. 3.538 | rates2.txt |
| abs(S_1)_w, all 179 slabs, 8 times each | 3.49e-14 .. 4.52e-14 | resid.txt |
| abs(phi' S_1)_w | <= 1.21e-14 | resid.txt |
| abs(rho')_W3, abs(rho'')_W4 | <= 1.83e-10, <= 2.61e-8 (all of it at x < 20) | resid.txt |
| far-end defects D, theta_e' | <= 1.4e-15, <= 1.2e-15 | resid.txt |
| start: N_0, N_3, N_4 | 7.9e-15, 2.0e-12, 1.5e-10 (balls [cert], centre 6.6e-18, 3.7e-14, 3.3e-12) | switch0.txt |
| C_3, C_4 (rate 0.06, dissipation 0.3) | 1.06e4, 9.05e4 | level_all.txt |

## 2. Closing (closure.txt)
| inequality | value | bound | room |
|---|---|---|---|
| coercivity rate | 0.0716 | 0.06 needed (0.04 used after spending 0.02) | x1.19 / x1.79 |
| N_0 | 7.49e-13 | 1e-12 | x1.34 (bound chosen; see section 4) |
| N_3 | 6.22e-9 | 1e-8 | x1.6 (chosen) |
| N_4 | 8.06e-7 | 1.5e-6 | x1.9 (chosen) |
| cubic terms, relative to the reserve 0.01 | 5.7e-8 | 0.01 | x1.8e5 |
| nonlinear source at level 3 / 4 against rho' / rho'' | 4.2e-14 / 5.7e-14 | 1.8e-10 / 2.6e-8 | x4e3 / x4e5 |
| cut-off forcing, l~ = 444 (hand, sampled constants) | 3.1e-27 | 2.2e-26 (residual forcing) | x7; decays |
| scale drift ln(lam/lam~) | 3.0e-10 | - | - |
| clock: relative change | 1.2e-9 | 1.21e-5 (between the slab-wise upper sum [cert] and 8.075e-6) | x1e4 |
| int lam~^4 dtau itself | 7.52e-6 | 8.075e-6 | x1.07; the error in it is only 1e-9 relative |

## 3. Hand-off at the end of slab 180 (transfer_2.txt: norms taken TWICE the computed ones)
| clause | base | change by u | threshold | room |
|---|---|---|---|---|
| lam_1 | 6.4920e-5 | 4e-14 | 6.75e-5 | **x1.04** |
| alpha | 1.1296e-4 | 3.9e-12 | 1.5e-4 | **x1.33** |
| sqrt Lambda | 6.57e-10 | 8.2e-11 | 5e-8 | x68 |
| H2, j = 0,1,2 | 7.0e-11, 3.0e-10, 1.3e-9 | 1.9e-14, 5.0e-12, 2.0e-9 | 1e-8, 1e-6, 1e-3 | x143, x3e3, x3e5 |
| H2f, j = 0,1,2 | 1.00e-7, 3.23e-7, 8.7e-7 | 1.7e-12, 3.8e-10, 1.1e-7 | 1e-6, 5e-6, 1e-5 | x10, x15, x10 |
| H3, j = 0..3 | 1.3e-8, 4.7e-8, 1.5e-7, 4.3e-7 | 2.7e-13, 6.4e-11, 2.0e-8, 6.4e-7 | 2e-7, 1e-5 (three) | x15, x213, x57, x9.4 |
| K4 at 200 | 2.0e-4 | 1.1e-2 | 0.06 | x5.6 |
| cone: slope, h'', h''' (sup), h'''' | 2.54e-2, 8.5e-3, 3.0e-5, 2.1e-5 | 1.5e-8, 1.5e-7, 7.9e-6, 1.0e-3 | 0.08, 0.03, 0.12, 0.12 | x3.1, x3.5, x3e3, x118 |
| cone: abs(h5), abs(h''') in L2 | 1.2e-5, 2.5e-5 | 1.2e-2, 1.0e-5 | 0.12, 0.004 | x10, x114 |
| far: slope, h'', h''' (sup), h'''' | 3.83e-2, 1.92e-2, 1.6e-4, 6.5e-5 | 1.9e-6, 2.9e-7, 2.1e-5, 3.3e-3 | 0.08, 0.04, 0.15, 0.15 | x2.09, x2.08, x834, x45 |
| far: abs(h5), abs(h''') in L2 | 5.1e-5, 2.5e-4 | 4.4e-2, 2.4e-5 | 0.15, 0.004 | x3.4, x14 |
| GS | 1.8e-4, 9.8e-3 | 1e-10, 1e-9 | 1/2, 1 | x2.7e3, x102 |

Far slope and h'' are properties of the base curve; the present proof has the same x2.0.

## 4. How much could go wrong
All residuals and start norms multiplied by f (norms at f times the values of section 2, transfer_f.txt and closure.txt):
f = 4: worst u-dependent room x1.7 (far h5), x2.8 (K4). f = 5: x1.37. f = 10: far h5 fails (x0.69); the energy argument itself still closes at f = 100.

## 5. Rooms below x1.5 (kill rule) and what would repair them
1. lam_1 x1.04, alpha x1.33: these are values of the base at tau_f, not error terms. The error changes them by 1e-9 / 1e-8 of their distance to the threshold. Already improved from
   x1.0015 / x1.28 by taking t_1 at the end of slab 180 instead of anywhere in it. A real x1.5 would need a base continued by about 1.5 units of tau, or a larger threshold in step 3. Not needed.
2. int lam~^4 x1.07: same kind (threshold dtP2_q was rounded up from the old value). Relative error 1.2e-9 against 1.2e-5 free even with the crude sum.
3. Coercivity rate 0.0716 against 0.06, x1.19: reserve for the cell boxes of P2KA, which passes with it. The closing needs only 0.04 plus 0.02 for forcing; at r0 = 0.05 Y grows by about 1.2.
4. N_0 against 1e-12, x1.34: a chosen bound. The true limit is f about 4.5 at room 1.5 in section 3.
Repairs made during this unit: (i) H3 j = 3 failed (x0.36) with a pointwise bound of u_3 and passes in L2; (ii) weights of levels 3, 4 saturated at 0.4-0.6 l~ (otherwise reflection costs up to 1e7);
(iii) longer level-0 cut-off zone and reserve 1/2 in the outer zone; (iv) no combined energy, so the small parameters eps_3, eps_4 of P2PLAN disappear.

## 6. Limits of these numbers
Not certified. Residuals: midpoints at 8 times per slab. C_3, C_4: maximum over a grid of (N_0, B, N_m, D). Transfer: first-order partials x1.1, sampled cylinder centres. Cut-off: hand estimates with sampled sups.
The saturation of the level 3, 4 weights is not in the scripts; it lowers them only for x > 0.4 l~ = 1.4e5 at tau_f, where the bounds above are far from the worst centre (l = 493).
