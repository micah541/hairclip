# PROOF version 3 (Dec 23): changed sections only

Read together with PROOF_v2.md. Everything not listed here is unchanged. Labels as in version 2. Review: `TAKEOVER/R_P2NEW2/REVIEW.md`; each claim below was checked again by me (how: in brackets).

## Section 1, addition
**[changed]** c~ >= 1/4 on all slabs is a premise (C1(5)). It is used in the outer cells of C2 (`OutCert.hc`). [Read in `P2K/Defs.lean`; smallest value .2500061512, slab 180, float.]
The slow data are concrete: S = `S1Ex.S1`, D = `Main.DF3`. [Read: `Cert4P2 S D` contains `Constraints S D` and `LamOf S D`; for an arbitrary D the third constraint can be made unsolvable near P_c, for example by a slow profile psi3 with zero f3-pairing.]

## Section 6, changes
**[deleted]** "N4 <= M4". It is false in general: om = W Z^8 and the weight of M4 is w sigma^2 Z^4, and sigma^4 Z^8 <= sigma^2 Z^4 fails where sigma Z^2 > 1. It was not used in 6.3: the terms with v use M4 only with their own weight.
**[changed] Lemma 6.3 with the C1 numbers of version 3.** The quadratic form in (D, M2') has D^2 coefficient .3902 and, if 3/4 of D^2 is allotted, constant 5.965e9. [exact rationals, `P2CERT/scripts/lvl4_exact.py`]
**[changed] Ledger for D^2** (version 2 spent exactly 1, with no reserve): 3/4 form + .15 residual + .05 nonlinear = .95; **reserve .05**.
 Residual: s4 (1.5192 D + 2.5736e4 M2') <= .15 D^2 + 3.85 s4^2 + s4^2/2 + (2.5736e4)^2 M2'^2/2.
 Nonlinear group 1, size n <= 1e-10: n(1.5192 D + 2.5736e4 M2') <= .05 D^2 + 11.6 n^2 + .05 (2.5736e4)^2 M2'^2 + 5 n^2.
 Total constant: 3(5.965e9) + 1.65 (2.5736e4)^2 + 1.5e5 = 1.899e10 <= 2e10.
 **A smaller share for the form does not close with 2e10** (share .70 gives 2.11e10). So the order of the shares matters; 2e10 itself may be raised: 6e10 still passes the hand-off (BUDGET_v2 section 5).
**[changed] Ledger for N4^2:** .18 = .04 kept + .10 nonlinear + .01 feedback; reserve .03.
**[changed] Third nonlinear group.** The value 8.6e-8 came from products of global sups taken at different places x. With products at the same x the reviewer has 2.4e-13 [float]; the need is now 1e-9 (C4(3)).
**[changed] Result.** (6.1) holds with 4e10 and Phi4 = 4.4 s4^2 + 1e-17 <= 3.3e-15 (was 2.75e-14).

## Section 7, changes
**[changed]** slopes s' = (1.81, 2.47, 3.2) (version 2: 1.6, 2.4; the zone part of the weight had been left out). Chain at (1.1e-12, 1.5e-6): **4.15e-11, 1.49e-9, 4.97e-8**; at the bootstrap (2e-12, 3e-6): 7.71e-11, 2.83e-9, 9.68e-8. [recomputed, float]

## Section 8, change
**[changed]** (6.1) and Gronwall now give N4^2 <= 1e-16 + 4e10 Y0 (1/.08+1/.05) + Phi4/.04 + jumps <= (1.2e-6)^2. The stated bound N4 <= 1.5e-6 is kept; its room is now x1.25 (was x1.05). N0 is unchanged: 1.0146e-12.

## Section 9a, change
**[changed]** The length tolerance at tau_a is 1e-16 l~, not 1e-12 l~. Reason: in the zone u contains [theta(y+2(l-l~)) - theta(y)], of size 2 k*_0 |l-l~|. With 1e-12 l~ this gives |u| up to 2*5.6*1e-12*|ratio|, far above 1e-14 in N0. [Recomputed: C7 program, relative difference 3.1e-17, so 1e-16 holds.]

## Section 9b, T4 (citations corrected; statement slightly restated)
**[changed]** Two citations of version 2 were wrong. `Lift/WindowRoot.window_root` **assumes** a continuous root on a compact set and gives a smooth one nearby; it does not produce a root. `TipLift.tip_inner` **assumes** `IsTipChart`. [Read both statements.] So neither can be used to build the chart.
**Lemma T (single time; new Lean lemma, about 400-800 lines).** Let c : [0,x_e] -> C be C^2, unit speed up to the constant factor 1/L, with c(0) on the axis and vertical tangent there. Let 0 = s_0 < ... < s_n = 60 and, for each cell j, a map x = L_0 s + b_j,
 numbers d_j, e_j, K_j with: on the cell enlarged by 2d_j at both ends, |c(L_0 s+b_j) - Gamma_S(s)| <= d_j, the angle between c' and T_S is <= e_j < 1/2, |k_S| <= K_j, 3K_jd_j < 1/2; neighbouring cells overlap in x. Then there are x : [0,60] -> [0,x_e], C^2, strictly increasing, x(0) = 0, and
 u : [0,60] -> R, C^2, with c(x(s)) = Gamma_S(s) + u(s) nu_S(s), |u| <= 2d_j, |k_S u| < 1/2, |u'| = |(1-k_Su) tan(angle)| <= 1.
*Proof.* (a) *Root.* Fix x in the x-cell j, s_x := (x-b_j)/L_0, g(s) := <c(x) - Gamma_S(s), T_S(s)>. Then |g(s_x)| <= d_j and g'(s) = -1 + k_S(s) <c(x) - Gamma_S(s), nu_S(s)>. For |s-s_x| <= 2d_j the vector has length <= d_j + 2d_j = 3d_j, so g' <= -1 + 3K_jd_j < -1/2.
 So g(s_x - 2d_j) > 0 > g(s_x + 2d_j): by the intermediate value theorem and monotonicity there is exactly one zero X(x) in the window.
 (b) *Agreement on overlaps.* On an overlap both cells give zeros; the two windows meet, g is strictly decreasing on their union (the bound of g' holds on each), so the zeros agree.
 (c) *Smoothness.* g is C^2 in (x,s) and dg/ds < 0: implicit function theorem (`Chart/IFT1D`), X in C^2, X' = <c',T_S(X)>/(1-k_Su) > 0, because cos e_j > 0 and 1-k_Su > 1/2.
 (d) At a zero the tangential part vanishes: c(x) = Gamma_S(X) + u nu_S(X), u := <c(x)-Gamma_S(X), nu_S(X)>. X(0) = 0: at x = 0 the point s = 0 is a zero since both tips lie on the axis and T_S(0) is vertical. X(x_e) >= 60 by the last cell. x(s) := inverse of X. The slope formula is c' in the frame (T_S, nu_S). QED
 *Mirror half and parameter.* For s < 0 put x(-s) = -x(s), u(-s) = u(s); the curve is symmetric about the axis, and S also. The two halves join in C^1 because x is C^2 with x''(0) = 0 and u'(0) = 0 (u'(0) = tan of the angle at the tip = 0). The parameter is a C^1 decreasing function of arclength (GaugeCore), theta(s) := that function at lam x(s);
 theta(0) = pi. This gives `IsTipChart S c 60 u theta`, `gs_ku`, `gs_du`.
 The transfer paragraph of T4 is unchanged.

## Section 9b, T5 (new; replaces version 2)
**[new]** Version 2 started from "P* exists in the box **B**" (output of an old program) and then needed G~(P*) = 0. Neither is needed. Let P_c, R, B', A, r, e be as in C6(frame).
**Statement.** There is exactly one P_1 in B' with G(P_1) = 0, for the true curve.
*Proof.* For P in B' the tube conditions hold (C6(tip) is for all P in B'), so u_P exists for the true curve, and it is C^1 in P: at fixed s, with z = c_P(x(s)), dz|_{fixed x} = -(dx_c + z dL)/L and x(s) moves so that the point stays on the normal line at s; hence
 du = <dz,nu_S> - u'<dz,T_S>/(1-k_Su). [Check: move the curve by the tangent T_S: dz = eps T_S gives du = -u' eps/(1-k_Su): the graph is shifted by eps/(1-k_Su) in s. Correct sign.] So G is C^1 with derivative J.
 Phi(P) := P - A G(P) has ||DPhi|| <= ||1-AJ~|| + ||A(J-J~)|| <= 1/2 on B', and |Phi(P_c)-P_c| <= r+e <= R/2. So Phi maps B' into B' and is a contraction: one fixed point P_1, A G(P_1) = 0. As ||1-AJ|| < 1, AJ is invertible, so A is, and G(P_1) = 0. QED
 With all base quantities certified for all P in B', nothing else about P_1 is needed. [float] r + e about 3e-11 against R/2 = 5e-10.
 Uniqueness is not needed by `HandOffWith`.

## Section 9b, "Lean theorems to use": corrections
Strike `WindowRoot.window_root` and `TipLift.tip_inner`. New Lean work: Lemma T (above), derivative of u_P in P, contraction T5, h'''' and h^(5) of T3, transfer inequalities.

## Section 9c, changes
**[changed]** `t9_h1_0_coh_tip32.json` is dropped: it is not in manifest v42 or v44 (checked by name in both files) and the new C6(frame), C6(Lam) replace it. `ift_31.json` is dropped too. `win_arb_v32_31` and `jets_180` are pinned but computed over boxes **B** of the old frame: they may be used
only if B' is inside **B** (B' has half width 1e-9; to be asserted by the C6 program). The matrix bound in ift.py is a derivative matrix over the box; the new C6 program makes its own.

## Section 10
**[replaced]** by CERTS_v3.md.

## Section 12, what is not proved here (replaces version 2)
1. C1, C4, C6 have no certificate yet. C3, C5, C7: `TAKEOVER/P2CERT/REPORT.md`.
2. The transfer sums are [float] (first-order partials at the base, factor 1.1) until C6(sum) exists. The thinnest clause is H3 with j = 3 (x1.79).
3. `BaseReg` (CERTS_v3 section 0) is a statement about an explicit piecewise polynomial function, not a numerical one; it needs a Lean definition of the base or stays a qualitative premise. The definition has about 1e4 real numbers per slab. No decision taken here.
4. Lemma T and T5 are proved above by hand, not in Lean.

## Additions of Dec 24 (replace the lines above where they differ)
1. **[changed]** T5 and C6 use the frame z = (g - x_c)/L with the tip of g at 0; R = 2^-32 (not 1e-9). Values: r + e ≤ 1.274e-11 ≤ R/2 = 1.164e-10. `ift_31`, `win_arb_v32_31`, `jets_180` are not used at all.
2. **[changed]** The transfer sums are no longer [float]: they are the pointwise certificates of `P2T/Cert.lean`, made by `P2CERT/scripts/c6tip.py, c6ray.py, c6cyl.py`.
3. **[changed]** T6, clause H3 with j = 3: u''' may not be bounded pointwise there (that fails by a factor 30 in the energy); it has to stay in L2 of the window: (√∫M₃ + C₃ n₃)² ≤ 1e-5, certified 4.08e-6. See the amendment in CERTS_v3.md, C6.
4. **[changed]** |k_2|_om ≤ 3.55 instead of 3.5 (3.5310 at slab 174, 3.5152 at slab 180); the level-4 total becomes 1.8894e10 + 1.0e8 = 1.8994e10 ≤ 2e10.
5. Certificates still open: none of C0, C1, C3-C7 except the amendment in item 3 (Lean side).
