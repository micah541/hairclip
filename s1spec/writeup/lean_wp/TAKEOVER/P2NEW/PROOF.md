# A replacement for step-4 Theorem P2: comparison of tangent angles

Labels: [hand] proved here; [sym] identity checked by `scripts/sym_p2.py` (`out/sym.txt`); [float] number from floating-point evaluation, not a proof;
[cert] rigorous number that already exists. The proof is conditional on the finite certificates C1-C7 of section 8. None of them exists yet in the form
needed here except C2 in the form FORMS v1 (made by unit P2KA, all 179 slabs). So nothing below is a closed theorem yet.

## 1. Setting

**True flow.** gamma is a smooth symmetric CDF flow on (0,T); at ts it is in `P1End`. Let x be arclength from the tip (parameter pi) divided by a scale lam > 0, and
theta(x) = tangent angle minus its value at the tip. theta is odd, smooth, and with kappa = theta', Q(x) = int_0^x theta''^2:
at fixed parameter theta_t = -theta_ssss and the speed changes by (|gamma'|)_t = kappa kappa_ss |gamma'| (V = -kappa_ss), so s_t = kappa kappa_s - int_0^s kappa_s^2.
With dt = lam^4 dtau and c = -lam_tau/lam this gives [sym (7)]

    (T)  theta_tau = -theta'''' - c x theta' - theta'^2 theta'' + theta' Q.

Far end. By symmetry and closedness there is a second tip at half length: lam*l = L/2, theta(2l - x) = 2 theta_e - theta(x), theta_e = theta(l) a fixed number (pi in absolute
value; total turning is constant in time). So theta is defined and satisfies (T) for all x, in particular on [0, 1.9 l~].

**Base.** kap~(tau,x) on 0 <= x <= l~(tau), tau in [tau_a, tau_f] = [0.44048.., 27.15] (slabs 2..180), theta~ = int kap~, lam~ > 0, c~ = -lam~_tau/lam~. In x it is C^4 and
piecewise polynomial, even at 0 and at l~ (kap~' = kap~''' = 0 there). It is continuous in tau and C^1 on each slab. Stored slabs join exactly, so there is **no jump** in u.
(Element insertion refines exactly; the Radau end node is a stored node.) Extend by theta~(2l~ - x) = 2 theta~_e(tau) - theta~(x). The extension of kap~ is C^4 with bounded
fifth derivative. Residual rho := theta~_tau + theta~'''' + c~ x theta~' + kap~^2 kap~' - kap~ Q~. On the extension [sym (6)]

    rho(x) = -rho(2l~-x) + 2 theta~_e' + 2 kap~(2l~-x) (c~ l~ - Q~(l~) - l~_tau).

The last two terms are [float] <= 2.4e-15 and <= 1.4e-15*kap~. The stored base is used as it is; the old "SE bump" is not needed.

**Unknown.** u = theta - theta~: odd, smooth minus C^5 (piecewise C^6) in x. Write k = kap~, V = int_0^x k'''u, R = 2(k'u' - k''u + V) = 2 int k'u'', S = int_0^x u''^2.
Subtracting [sym (1)]:

    (E)  u_tau = L u - (c - c~) x (k + u') + N(u) - rho,
         L u = -u'''' - k^2 u'' + (Q~ - c~x) u' - 2kk''u + 2kV  =  -u'''' - (k^2 u')' + (Q~ - c~x)u' + kR,
         N(u) = -(k u'^2)' - (u'^3/3)' + u'(R + S) + k S.

## 2. Scale and clock

Weight w and form F: FORMS.md. Set g(u) = int_0^{1.9 l~} w zeta^2 x k u dx (zeta: section 4), K = 8, and define lam by

    lam_tau = -lam (c~ + K g(u)),  t_tau = lam^4,  lam(tau_a) = lam~(tau_a),  t(tau_a) = ts.                       (S)

**Existence.** For given (tau,t,lam) the number g is int w zeta^2 x k (theta_abs(t, lam x) - theta~(tau,x)) dx. It is continuous in tau, and C^1 in (t,lam) on (0,T) x (0,inf), because
arclength angle and length are smooth functions of t. So (S) has a unique C^1 solution. It can only stop at tau* < tau_f if (t,lam) leaves every compact subset of (0,T) x (0,inf).
In the bootstrap set |ln lam/lam~| <= K int|g| <= 1 and t is increasing, so the only way to stop is t(tau) -> T. No inverse map and no implicit function theorem is used.

**Control.** |g| <= |xk|_w |u|_w; |xk|_w^2 <= 3.54 [float]. So |ln(lam/lam~)| <= K*1.89*Ybar*26.8 and t(tau_f) - ts <= e^{4|..|} int lam~^4 dtau.

**What the feedback does.** In the energy, -(c-c~)<xk,u>_w = -K g^2, which is the term the coercivity needs. The plus sign is essential; P2PLAN had the opposite sign.

## 3. Energies

Weights: W_m = w sigma^m, sigma(tau,x) = 1 + (l~^2/64) h(x/l~); h(z) = z^2 for z <= 0.4, h constant for z >= 0.6, C^2 and nondecreasing between. (So sigma = 1 + (x/8)^2 up to 0.4 l~.)
N_0^2 = int w zeta^2 u^2, N_j^2 = int W_j zeta_1^2 u_j^2 for j = 3,4 where u_j is the j-th x-derivative; B^2 = int w zeta^2 u''^2.

**Why sigma is saturated.** For m >= 2 the weight w (x/8)^{2m} grows. Reflection of the cut-off zone would then cost a factor up to 10^7. With saturation the reflected weights
are comparable. The saturation costs no damping: sigma_tau + c~ x sigma_x = 2c~(sigma-1) up to Q~-terms, for **every** profile h [sym (8)].

**Level 0** [hand + sym (2),(3),(4)]. Boundary terms at 0 vanish (u = u'' = 0 there), at the cut-off end zeta = zeta' = 0:

    1/2 d/dtau N_0^2 = F_{w zeta^2}(u) - K g^2 + (moving cut-off) + 1/2 K g int (x w zeta^2)' u^2 + NL_0 + int S_1 (w zeta^2 u)',     S_1 = int_0^x rho,
    NL_0 = int (w zeta^2 u)' (k u'^2 + u'^3/3) + int w zeta^2 u ( u'(R+S) + kS ).

**Level m = 3, 4** [hand + sym (8)], omega = W_m zeta_1^2, weak form: the fourth-order term is -int (omega u_m)'' u_{m+2}, the residual term is -int (omega u_m)'' d^{m-2} rho, the
k^2-term is +int (omega u_m)' (k^2u')^{(m)}, and similarly N. So only rho' in L^2 (m=3) and rho'' in L^2 (m=4) are needed; both hold since kap~ is C^4 with bounded fifth derivative.
N_4^2 is absolutely continuous in tau: u_4 is Lipschitz in tau in L^2 (theta~'''' = kap~''' is C^1 in x, piecewise C^1 in tau). Then

    1/2 d/dtau N_m^2 = -int omega u_{m+2}^2 - int (2 omega' u_{m+1} + omega'' u_m) u_{m+2} + int [ 1/2 (omega_tau/omega + c~x omega'/omega) + (1/2 - m) c~ ] omega u_m^2 + (terms with k) + ...

The bracket is **-3/16** (that is -(3/4)c~) for x >> 8 at every level, by the computation for sigma above and w'/w = -(5/2)/x.
All terms with k are products omega f u_a u_b with a+b <= 2m+2 and f = O(k-jets), and the non-local u_m k^{(m)} R with |R| <= 2|k'/sqrt w|_2 B, and the feedback part -K g (xk)^{(m)} u_m.

## 4. Cut-off

zeta(x/l~), zeta_1(x/l~): quintic steps from 1 to 0 on [1.02, 1.9] (level 0) and [1.02, 1.4] (levels 3, 4). The true solution is defined there, so no boundary data are missing.

(a) *Sign of the moving part* [sym (9)]. The tau-derivative of zeta^2 and the transport term add up to 1/2 (zeta^2)' w u^2 [Q~(l~) x/l~ - Q~(x) - xD/l~] with D = l~_tau - c~l~ + Q~(l~).
(zeta^2)' <= 0 and the bracket is >= 0: at x = 1.02 l~ it is about 0.011 against int_{0.98l~}^{l~} k'^2 (tiny); in general one needs
(x/l~ - 1) Q~(l~) >= int_{2l~-x}^{l~} k'^2 + 2|D| for x in [1.02,1.9] l~ (certificate C1). So the term is <= 0 and is dropped.

(b) *Commutator.* F_{w zeta^2}(u) - F_w(zeta u) consists of terms zeta zeta' u'u'', (zeta zeta'' , w'/w zeta zeta') u u'', ... and a V-commutator 2 int w k zeta u int_0^x k'''(zeta(x)-zeta(y))u(y)dy, which is
supported on x >= 1.02 l~ and is smaller still. Coefficients at the smallest l~ = 444: 1.98e-2 for u'u'', 1.94e-4 for uu'', 2.1e-4 for u'^2 (`out/cut.txt`). They are absorbed by the
reserve 1/2 in u'' for x >= 40 (FORMS v2): 0.0198 A^{1/2}B^{3/2} <= 0.1 B^2 + 1.6e-5 A^2.

(c) *Values beyond l~.* On the cut-off zone, u(x) = -u(y) + [theta(2l~-x) - theta(2l-x)] + 2(theta_e - theta~_e), y = 2l~ - x. Also |l - l~| <= |u(l~)|/min|kappa| near l~, so the bracket is
<= 2 (sup|kappa|/min|kappa|) |u(l~)|, ratio <= 5 [float]. For derivatives the same bracket carries |kappa^{(j)}| instead of |kappa|. Since y in [0.1,0.98] l~ lies in the uncut zone and
w(x) <= w(y), the integrals over the cut-off zone are bounded by N_0, B plus w(l~)-weighted |u(l~)|, and |u(l~)|^2 w(l~) <= (2/l~) N_0^2 + 2 N_0 |u'|_{loc}, where |u'|_{loc} <= (16/l~) N_1.
Numbers: the total is a forcing <= 3.1e-27 at l~ = 444 against the residual forcing 2.2e-26 [float], and it falls like l~^{-2}. At levels 3,4 y in [0.6,0.98] l~, sigma(x)/sigma(y) = 1 and the coefficient is 0.045,
which costs 3.3e-3 N_m^2.

## 5. Estimates

**Coercivity** (C2): F(u) + (1/20)|u''|^2_{w,x<40} + (1/2)|u''|^2_{w,x>40} + (3/50)|u|_w^2 <= 8 g^2.

**Interpolation.** int w u'^2 <= N_0 B + (1/2) sup(w''/w)^+ N_0^2 = N_0B + 0.27 N_0^2; for the chain, N_a^2 <= N_{a-1}N_{a+1} + s_a N_{a-1}N_a with s_a = sup|W_a'/W_a| (sigma^{1/2} factors included)
= 0.93, 0.72, 0.51, .. [closed form]. Cell Sobolev: sup_I f^2 <= |I|^{-1} int_I f^2 + 2 |f|_I |f'|_I.

**Level m** (C4): -1/2-form of section 3, with all interior terms estimated by the chain,

    1/2 d/dtau N_m^2 <= -(3/50) N_m^2 - (3/10) |u_{m+2}|^2_{W_m} + C_m (N_0^2 + B^2) + residual + nonlinear,     C_3 = 1.1e4, C_4 = 9.05e4 [float].

**Nonlinear terms.** S <= sup(1/W_2) N_2^2 = 141 N_2^2 (W_2 grows, which is why S is harmless); |int w u u'(R+S)| <= (2|k'/sqrt w| B + S) sup|u'| ..., each cubic term is
<= eps (N_0^2+B^2) with eps = 5.7e-8, and |int w u k S| <= 247 N_0 N_2^2 is 2.5e-17 N_0. At level 3 / 4 the sources |d^{m-2}N| are <= 4.2e-14 / 5.7e-14 against the residuals 1.8e-10 / 2.6e-8 [float].

## 6. Closing by first touch

Bootstrap set on [tau_a, tau]: N_0 <= Y := 1e-12, N_3 <= 1e-8, N_4 <= 1.5e-6 (closed; holds strictly at tau_a). While it holds:

 (i)  (N_0^2)' <= -2(0.04) N_0^2 - 2(0.025) B^2 + 2 Phi,   Phi = max over A,B of [ s_1 (AB + 0.27A^2)^{1/2} + s_2 A - 0.02 A^2 - 0.025 B^2 ] + (section 4 forcing) ,
      s_1 = sup_tau |S_1|_w = 4.52e-14, s_2 = sup_tau |phi'S_1|_w = 1.21e-14 (all 179 slabs, [float]);
      hence N_0^2 + 0.05 int e^{-0.08(tau-s)} B^2 ds <= N_0(tau_a)^2 + Phi/0.04 =: Y_0^2, Y_0 = 7.5e-13.
 (ii) (N_m^2)' <= -0.08 N_m^2 + 2C_m(N_0^2 + B^2) + 2 Phi_m   =>   N_m^2 <= N_m(tau_a)^2 + 2C_m Y_0^2 (1/0.08 + 1/0.05) + Phi_m/0.04 ;  N_3 <= 6.3e-9, N_4 <= 8.1e-7.

Since the results are strictly inside the set, the set cannot be left; N_0, N_3, N_4 are continuous. The levels are triangular: level 0 does not use 3 and 4 except in the tiny nonlinear terms, so
no small parameters eps_3, eps_4 and no combined energy are needed.

**Conclusion.** Either (S) lives to tau_f; then t_1 := t(tau_f) lies in (ts,T), and section 7 gives the hand-off at t_1 with tip parameter pi. Or t(tau) -> T as tau -> tau* <= tau_f. Then
T - ts = int lam^4 dtau <= e^{4*3.1e-10...} int_{tau_a}^{tau_f} lam~^4 <= 8.075e-6 (C5; int lam~^4 = 7.52e-6 [float]; the existing slab-wise upper sum is 8.0749023e-6 [cert]).
And for t in [ts,T): int kappa^2 ds = (2/lam) int_0^l theta'^2 dx with l <= 1.02 l~, lam >= e^{-1} min lam~ and |theta'| <= sup|k| + sup|u'|, all bounded. This is exactly the second
alternative of `Cert4P2`. (If tau_f is reached and t_1 = T formally, we are in the second case, since (S) lives only while t < T.)

## 7. Parts (a) and (c)

**(a)** P1Gauge gives theta(x) in terms of alpha = pi - s x, s = 2 pi lam/L, lam = lam~(tau_a). So u(tau_a,x) = [centre at t_c = 982986695892350/2^50 of slab 2, minus base] + [ball]. The ball in x-units is
|d^j| <= s^j e96_j = 4.6e-15, 3.2e-15, 3.2e-15, 4.1e-15, 6.4e-15 (s = 6.826e-3); the L-interval (relative width 3e-17) adds <= 2e-16. No scale or clock shift is solved for:
the base was started from this centre with the same scale. Result [float]: N_0 = 6.6e-18 (centre) + 7.9e-15 (ball); N_3 <= 2.1e-12; N_4 <= 1.6e-10. The switch is negligible against Y = 1e-12.

**(c)** At tau_f = 27.15 (END of slab 180; the end is better than the start: alpha 1.130e-4 instead of 1.174e-4, lam 6.49e-5 instead of 6.74e-5).
Step 1, positions: with both tips at the origin and tangent i, |Gamma - Gamma~|(x) <= int_0^x |u| <= N_0 (int_0^x 1/w)^{1/2}. The change of scale is part of the frame lam_1.
Step 2, pointwise |u_j|(x), j <= 3, by cell Sobolev from N_j, N_{j+1} with the local minimum of W_j; u_3, u_4 in L^2 with the local minimum of W_3, W_4.
Step 3, frame: the three constraints are C^1 in (xi, lam_1, alpha). At the base frame the defect is <= (1.9, 2.8, 0.06)e-12 and |J^{-1}| <= 141, so a contraction gives the exact frame with
shift <= (1.6, 0.9, 0.2)e-11. The base itself needs a frame with defect <= 1e-14 (C6).
Step 4, charts: tip chart u_c over S1 from x_sigma = (1-ku_c)/cos d, u_c' = (1-ku_c) tan d; ray chart by monotone projection. The jets are explicit algebraic functions of (tangent angle, K, K_s, K_ss) at the foot point.
Table: which quantity controls which clause.

| clause | controlled by | base certificate (C6) |
|---|---|---|
| 0<P.t<T, lam_pos | section 6 | - |
| lam <= 6.75e-5 | int abs(g), frame | lam~(tau_f) L_1 <= 6.7e-5 |
| charts, link, dir, gs_ku, gs_du | u, u' pointwise and position | base charts on [-60,60], [14,700], foot-point slope bounded away from 0, k u, u' sups |
| h1_constr | step 3 | 3x3 matrix, approximate inverse, defect |
| h1_alpha | step 3 | alpha~ <= 1.13e-4 |
| h1_Lam | u..u'' pointwise on x <= 60 (chart jets to order 3) | Lambda~ |
| h2, h2f, h3 (j<=2) | position, u, u', u'' pointwise | three shell energies, windows |
| h3 (j=3) | in addition **N_3 as an L^2 bound**: 28 sup_{y in window}(y^4/W_3) N_3^2 | windows with j=3 |
| h3_K4, h5 derivatives 1..4 | u..u_3 pointwise from N_3, N_4 | jets on cells |
| h5, fifth derivative in L^2 | **N_4**, local min of W_4 | int h5^2 |
| h5 members up to the far end | same, with reflection x -> 2l~-x; HandOffFar | monotone arc, l~ |
| h6, far_end | symmetry and smoothness of gamma, theta_end = 0 | - |

Two things decided the choice of energies: H3 with j=3 fails (x0.36) if u_3 is taken pointwise, and passes (x9) in L^2; the fifth derivative in H5 forces level 4.

## 8. Certificate list (cell inequalities on an abstract base)

C1 BaseNum: cell bounds of k, k', k'', k''', k'''' on (time piece) x (x-cell); int k'^2, |k'/sqrt w|, |xk|_w; kap~(l~) lower bound; moving cut-off inequality of 4(a); l~ >= 444; |D|, |theta~_e'|.
C2 CoerCert: FORMS v2 inequality (P2KA; Riccati tables). P2KA reports all 179 slabs ok for FORMS v1 (inner and outer). Still to do there: outer zone to 1.9 l~ and the outer reserve 1/2 (FORMS v2).
C3 Residual: s_1, s_2 and |rho'|_{W_3} <= 1.9e-10, |rho''|_{W_4} <= 2.7e-8 for each slab.
C4 ClosureNum: C_3, C_4 from C1 (sup over cells of the listed coefficients) and about 30 rational inequalities.
C5 Clock: int lam~^4 dtau <= 8.0749e-6; min lam~ > 0.
C6 HandOffCert at tau_f: right column of the table in section 7.
C7 SwitchCert: |centre - base| on x-cells at t_c for j <= 4, L-interval.

## 9. What is not finished

1. C_3, C_4 come from a grid maximisation over (A,B,N_m,D) with base values of every second slab, start and end (`out/level_all.txt`). The coefficient maxima do not depend on the slab. The inequality is monotone, so an exact version is a finite computation, but it is not done.
2. The cut-off terms are estimated by hand with sup values from sampled base points; levels 3, 4 are only sketched there (same algebra, coefficients O(1/l~)).
3. The transfer uses first-order partials times 1.1, not a Taylor bound with remainder. Second-order terms are about 1e-9 of the first. Cylinder centres are sampled (9 and 44), not covered.
4. Foot-point and arc statements (IsTipChart, IsRayChart, ArcAt) are outlined by formula, not proved in detail.
5. No number of the budget is certified, except the coercivity in the form FORMS v1 (P2KA) and the clock sum.
