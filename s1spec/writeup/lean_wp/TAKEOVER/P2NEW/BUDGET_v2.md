# P2NEW budget, version 2 (Dec 23)

Labels: [cert] rigorous and already existing; [float] sampled or floating-point, **not a proof**; [est] sum of the two. "Need" is the value the proof uses; a certificate must give it.

## 1. Level 0
| quantity | value [float] | need | source |
|---|---|---|---|
| rate at theta0 = 1/20, K = 8 | .0716 worst | r0 = .06 | rates2.txt; P2KA reports certified tables |
| s1 = abs(S1)_w on [0, 1.9 l~] | 4.53e-14 | 4.6e-14 | resid.txt, resid_zone.txt (zone part 3.7e-15) |
| s2 = abs(phi' S1)_w | 1.21e-14 | 1.25e-14 | resid.txt |
| forcing from kS | 2.2e-15 | 3.4e-15 | v2num (abs(k)_w, sup 1/(w sigma^2)) |
| cost of the cut-off zone | .0033 N0^2 + .01 B^2 | .0035, .01 | closure2.txt (worst at slab 2) |
| cubic terms eps0 | 5.1e-6 | 1e-4 | nl2.txt |
| moving cut-off bracket | min .01157 | 1/100; used: 2.2e-5 | v2num, nl2.txt |

Ledger. N0^2: .06 = .04 kept + .0035 zone + .0005 cubic + .016 forcing. B^2: .05 = .025 kept + .01 zone + .0005 cubic + .0145 forcing.
With the "need" values: Phi0 = 4.12e-26, **N0 <= 1.0145e-12** (conclusion bound 1.1e-12, bootstrap 2e-12). With the sampled values: 9.91e-13. (`closure3.txt`, `closure2.txt`)

## 2. Level 4
| constant (sup over x and all slabs) | [float] | need |
|---|---|---|
| K0..K4 (sup abs(k^(j)) sigma^{(j+1)/2}) | 5.595, 10.313, 31.58, 383.3, 2737.2 | 5.6, 10.4, 31.6, 384, 2740 |
| KK0..KK3 (same for k^2) | 31.31, 71.17, 260.7, 4225.9 | 31.4, 71.3, 261, 4230 |
| s3, s4, s5 (chain slopes) | .932, 1.494, 2.179 | .94, 1.5, 2.2 |
| o1, o2 | 2.864, 7.252 | 2.9, 7.3 |
| Dd ; qR ; qF ; abs(k'/sqrt w) ; abs(xk)_w ; abs(k)_w | .444 ; 3.445 ; 2.480 ; 61.83 ; 1.881 ; 1.747 | .45 ; 3.5 ; 2.5 ; 62 ; 1.9 ; 1.75 |
| s4 = abs(rho'')_omega | 2.61e-8 (zone part 1.1e-13) | 2.7e-8 |

With the "need" values: C4 = 1.75e10, with the residual cross term **1.85e10 <= 2e10** (`closure4.txt`, r = 12, 17, 37). Then **N4 <= 1.43e-6** (conclusion bound 1.5e-6, bootstrap 3e-6).
Level 3 is dropped. The interpolation gives N3 <= 5.0e-8 (version 1 had 6.2e-9 from an extra energy). This costs a factor in H3 j = 3 and in K4 only.

## 3. Start, drift, clock
| item | value | need |
|---|---|---|
| N0, N4 at tau_a | 7.9e-15, <= 1e-8 [est] (the P1 ball, on [0,1.9 l~] with the unsaturated weight) | 1e-14, 1e-8 |
| abs(ln lam/lam~) | <= 8.1*1.9*2e-12*26.71 = 8.3e-10 | 1 |
| abs(l - l~)/l~ | 7.3e-8 | 1e-3 |
| int lam~^4 dtau, base alone | 7.487e-6 [float]; sum of slab-start values 8.064e-6 | 8.074e-6 (then T - ts <= 8.074e-6 e^{3.4e-9} < 8.075e-6) |
| jumps at 44 joints | u: <= 4e-34, u'''' in N4: <= 1e-20 [est] | 1e-30, 1e-15 |

## 4. Hand-off at tau_f, with N0 = 1.1e-12, N4 = 1.5e-6 (`transfer3.txt`, `reuse.txt`)
Column A: base value sampled [float]. Column B: **existing certified base number** plus the new error [est]. The errors are [float] with factor 1.1.
| clause | threshold | A room | B room |
|---|---|---|---|
| lam | 6.75e-5 | x1.04 | x1.04 |
| abs(alpha) | 1.5e-4 | x1.33 | x1.33 |
| sqrt Lambda | 5e-8 | x70 | x2.18 |
| H2 j=0,1,2 | 1e-8, 1e-6, 1e-3 | x143, x3.2e3, x1e5 | x139, x8.1e3, x1.6e5 |
| H2f j=0,1,2 | 1e-6, 5e-6, 1e-5 | x10, x15, x8.3 | x3.69, x5.68, x3.71 |
| H3 j=0..3 | 2e-7, 1e-5 (three) | x15, x213, x46, x2.30 | x6.7, x92, x24, **x1.79** |
| K4 centre 200 | .06 | x2.78 | x2.76 |
| cone slope, h'', h''', h'''', h5, L2 | .08, .03, .12, .12, .12, .004 | x3.15, 3.5, 2e3, 58, 11, 70 | x3.02, 3.4, 1.7e3, 58, 11, 27 |
| far slope, h'', h''', h'''', h5, L2 | .08, .04, .15, .15, .15, .004 | x2.09, 2.08, 680, 22, 3.67, 12 | x2.00, 2.00, 618, 22, 3.66, 9.2 |

At twice the norms (N0 = 2e-12, N4 = 3e-6) H3 j=3 fails (x.98) and everything else passes. So the true reserve on N0, N4 is about x1.8.

## 5. Rooms below x1.5 (kill rule)
1. lam x1.04 and alpha x1.33: values of the base itself. They do not depend on the error. Repair: none needed; certified numbers exist.
2. N0 x1.08, N4 x1.05 against the conclusion bounds. These bounds are my choice; the hand-off allows about x1.8. Repair if a certificate comes out worse: raise the conclusion bounds, or put the level-3 energy back.
3. C4 x1.08 against 2e10: 6e10 would give N4 = 2.2e-6, still inside the hand-off range (H3 j=3).
4. Clock x1.08 (float value), but only x1.001 for the slab-start sum. Repair: use the exact integral on each slab, not the start value.
5. Coercivity rate x1.19: P2KA reports that it passes.
6. Third group of nonlinear level-4 terms: 8.6e-8 against 1e-7 (x1.16). It is evaluated at the bootstrap norms, twice the final ones. With 2e-7 one gets N4 <= 2.0e-6, still inside.
