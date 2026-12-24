# A replacement for step-4 Theorem P2: comparison of tangent angles. Version 2 (Dec 23)

Labels: [hand] proved here; [sym] identity checked by `scripts/sym_p2.py`, `sym_v2.py`, `reuse.py`; [float] floating-point value, not a proof; [cert] existing rigorous number.
**Status.** The hand proof below is complete under the certificates C1-C7 of section 10. C2 exists (unit P2KA). C1, C3-C5, C7 do not exist yet; most of C6 exists.
So the theorem is conditional. All numbers of the form "need" are in BUDGET_v2.md. FORMS_v3.md fixes the weights. Changes from version 1: section 11.

## 1. Setting

**True flow.** gamma is a smooth CDF flow on (0,T), 2 pi-periodic in the parameter and symmetric about the axis; at t_s it is in `P1End`. The tip is the parameter pi. For lam > 0 let x be the arclength
from the tip (increasing when the parameter decreases from pi) divided by lam, and theta(x) the tangent angle minus its value at the tip. theta is smooth and odd; kappa = theta', Q = int_0^x theta''^2.
The normal speed is -kappa_ss, so at a fixed parameter theta_t = -theta_ssss and (|gamma'|)_t = kappa kappa_ss |gamma'|, hence s_t = kappa kappa_s - int_0^s kappa_s^2. With t_tau = lam^4, c = -lam_tau/lam:

    (T)  theta_tau = -theta'''' - c x theta' - theta'^2 theta'' + theta' Q.                                            [sym; Lean P2/Angle.lean]

theta as a function of (t, arclength) uses the inverse of the arclength function. It is smooth (the gauge of unit GAUGEL, or `ang`, `angJ` in P2/Angle.lean).
*Second tip.* With L the length and l = L/(2 lam): theta(2l-x) = 2 theta_e - theta(x), theta_e = theta(l). theta_e does not depend on time (total turning).

**Base.** kap~(tau,x) on 0 <= x <= l~(tau), tau in [tau_a,tau_f] = [.44048..,27.15], slabs 2..180. On each closed slab it is C^1 in tau, piecewise polynomial in x with finitely many C^1 moving knots,
C^4 in x, even at 0 and at l~ up to order 4. theta~ = int_0^x kap~, theta~_e = theta~(l~), lam~ > 0. **c~ is defined once, by the tip formula**; -(ln lam~)_tau differs from it by at most 5e-20 [float],
which enters only the clock (section 8). For x > l~: theta~(x) = 2 theta~_e - theta~(2l~-x).
Residual: rho := theta~_tau + theta~'''' + c~x theta~' + kap~^2 kap~' - kap~ Q~.   With D := l~_tau - c~l~ + Q~(l~):
rho(x) = -rho(2l~-x) + 2 theta~_e' - 2 kap~(2l~-x) D  for x > l~ [sym].

**Joints.** At 44 of the 178 joints (8,11,15,16,19,23,...,174) knots were inserted and the stored values differ by at most 6e-40 (kap~), 2.3e-36 (kap~'''), 1.1e-34 (kap~''''). So u jumps. All statements
below are per slab; the closing lemma allows jumps.

**Regularity in x and tau.** Write k = kap~. At a moving knot xi(tau) the jumps [k^{(j)}], j <= 4, vanish for all tau. Differentiating [k^{(j)}](tau,xi(tau)) = 0 gives [k^{(j)}_tau] = -xi' [k^{(j+1)}] = 0 for j <= 3.
So k_tau is C^3 and theta~_tau is C^4 in x, continuous in (tau,x). theta~ is C^5 and piecewise C^6.
Hence for u = theta - theta~: u, ..., u^{(5)} are continuous, u^{(6)} is piecewise continuous, u_tau is C^4 in x, and (u'''')_tau = (u_tau)'''' is continuous.
u, u_tau are odd: u, u'', u'''', u_tau, (u_tau)'' vanish at 0.

**Equation.** With V = int_0^x k'''u, R = 2(k'u'-k''u+V) = 2 int_0^x k'u'', S = int_0^x u''^2 [sym; Lean `errEq`]:

    (E)  u_tau = Lu - (c-c~)x(k+u') + N(u) - rho,   Lu = -u'''' - (k^2u')' + (Q~-c~x)u' + kR,   N(u) = -(ku'^2)' - (u'^3/3)' + u'(R+S) + kS.

## 2. Scale and clock

    (S)  lam_tau = -lam (c~ + 8.1 g),  t_tau = lam^4,  lam(tau_a) = lam~(tau_a), t(tau_a) = t_s,   g = int_0^{1.9 l~} w zeta^2 x k u dx.

For given (tau,t,lam), g = int w zeta^2 x k (Theta(t,lam x) - theta~(tau,x)) dx with Theta the angle as a function of unscaled arclength. It is continuous in tau on each slab and C^1 in (t,lam).
So on each slab (S) has a unique maximal C^1 solution. lam and t are continuous across joints, where g may jump.
By KC5, if |ln(lam/lam~)| <= 1 on every solution interval, then either the solution reaches tau_f with t(tau_f) < T, or t(tau) -> T at some tau* <= tau_f.

**Bootstrap set** on [tau_a, tau]:   N0 <= 2e-12,   N4 <= 3e-6,   |l - l~| <= 1e-3 l~,   |ln(lam/lam~)| <= 1.
The third member is needed: theta(l) = theta_e alone does not single out the point l. l = L/(2 lam) is continuous, and l = l~(1 + O(1e-16)) at tau_a (C7).

## 3. Level 0: identity

z = zeta u, N0 = |z|_w, B = |z''|_w, N1 = |z'|_w. `N1^2 <= N0 B + .27 N0^2` (1/2 sup (w''/w)^+ <= .27, closed form).

**Lemma 3.1** [hand + sym A, B, C, F, G; Lean `level0_identity`, `form_cut_point`, `moving_nonpos`]. On each slab

    1/2 (N0^2)_tau = F_w(z) - 8.1 g^2 + Z + M + C0 + P0,
    Z  = int (q1 u'^2 + q0 u^2) - int (w' zeta zeta' + w zeta'^2) k^2u^2 + int w z k (zeta R[u] - R[z]),
    M  = 1/2 int w (zeta^2)' u^2 [ Q~(l~)x/l~ - Q~(x) - xD/l~ + (c-c~)x - (R+S) ],
    C0 = int (w zeta^2 u)'(k u'^2 + u'^3/3) - 1/2 int zeta^2 (w(R+S))' u^2 + 1/2 (c-c~) int zeta^2 (xw)' u^2 + int w zeta^2 u k S,
    P0 = int S1 (w zeta^2 u)',  S1 = int_0^x rho,

  q1 = 6(zeta zeta' w' + w zeta'^2),  q3 = zeta''(w''zeta + 2w'zeta' + w zeta''),  q2 = 2zeta zeta'w'' + 4w'zeta'^2 + 4w zeta'zeta'' + 2w'zeta zeta'' + (2zeta zeta'w' + 2w zeta'^2)',  q0 = q3 - q2'/2,
  zeta R[u] - R[z] = 2( -k' zeta' u + int_0^x k'''(y)(zeta(x)-zeta(y))u(y) dy ).

*Proof.* By KC3 the left side is int w zeta^2 u u_tau + 1/2 int w (zeta^2)_tau u^2, (zeta^2)_tau = -(l~_tau/l~) x (zeta^2)'. Insert (E).
 (i) -int w zeta^2 u u'''' = -int (wz)''z'' + int(q1u'^2+q0u^2): two integrations by parts; the boundary terms at 0 contain u(0) or u''(0), those at 1.9 l~ contain zeta or zeta'.
 (ii) -int w zeta^2 u (k^2u')' = int (w zeta^2u)'k^2u'. Replace zeta u' = z' - zeta'u: this gives int (wz)'k^2z' and the second integral of Z. (iii) kR: by definition.
 (iv) Transport: int w zeta^2 (Q~-c~x) u u' = -1/2 int (w zeta^2(Q~-c~x))'u^2. The part with (zeta^2)' and the moving cut-off give (zeta^2)'[c~x - Q~ - x l~_tau/l~], and l~_tau = c~l~ - Q~(l~) + D.
 (v) -(c-c~) int w zeta^2 x k u = -8.1 g^2. The terms -(c-c~)xu' and (R+S)u' are again transport terms; their (zeta^2)' parts are in M. (vi) The remaining parts are integrated by parts once.
 The sum of the forms in z is F_w(z). QED

## 4. Values beyond l~, and the position of l

Let mu = |u(l~)|, d_e = |theta_e - theta~_e|, kap_m = min |k| on |x-l~| <= 2e-3 l~ minus sup |u'| there.

**Lemma 4.1.** d_e <= 3.5e-14.  |l-l~| <= (mu + d_e)/kap_m.  *Proof.* theta_e is constant, |theta~_e'| <= 1.2e-15 (C1), length 26.71, start value <= 1e-15. Second: theta(l) - theta(l~) = (theta_e-theta~_e) - u(l~),
and |theta'| >= kap_m between l and l~, which lies in the window by the bootstrap member. QED

**Lemma 4.2** (reflection). For x in [1.02,1.9]l~, y = 2l~-x in [.1,.98]l~:  |u(x)+u(y)| <= 2d_e + 2k*_0(y)|l-l~|,  |u^{(m)}(x) + (-1)^m u^{(m)}(y)| <= 2k*_m(y)|l-l~|, m >= 1,
k*_m(y) = sup of |theta^{(m+1)}| over |y'-y| <= 2e-3 l~.  *Proof.* KC9 and the mean value theorem. QED

**Lemma 4.3.** w(l~)mu^2 <= (2/l~)N0^2 + 2N0N1.  *Proof.* On I = [l~/2,l~], zeta = 1 and w >= w(l~). mu^2 <= |I|^{-1}int_I u^2 + 2|u|_{L2(I)}|u'|_{L2(I)}. QED

Consequence for a zone integral with weight q >= 0: since w decreases, w(x) <= w(y), so
int_zone q u^2 <= 2 sup(q/w) N0^2 + 2 int_zone q (2d_e + 2k*_0|l-l~|)^2, and the same for u' with N1. Every term is a certified number times N0^2, N1^2, N0N1 or d_e^2.
Also |u'|^2, |u''|^2 integrated over all of [0,1.9l~] with weight w: `<= 3(N0^2+B^2)` =: 3 G^2 (uncut part once, zone once, k*-part below 1e-3) [C4 checks the constant].

**Lemma 4.4** (zone cost). Z + 648 e^2 <= .0035 N0^2 + .01 B^2 + 1e-28,  where e = int w zeta(1-zeta) x k u.
*Proof.* The second integral of Z is <= 0 after sign: -(w'zeta zeta' + w zeta'^2)k^2u^2 <= 0 because w' <= 0, zeta' <= 0. For the others insert 4.1-4.3:
 q1-part <= a1 N1^2 + ..., q0-part <= a0 N0^2 + ..., the k-R part <= 2|zeta w^{1/2}k|_zone (|k'''/sqrt w|_{L2} N0 + zone part) N0 + 2 sup|k k' zeta'| N0^2..., e by Cauchy-Schwarz with y-values.
 The certified inputs are a1, a1h, a0, a0h, UZh, kz, kpz, k3n, k3z, e1, e2, e3, w(l~) of C1, all defined in `scripts/v2num.py` lines 40-46; the inequality is the finite check C4(1). QED

**Lemma 4.5.** M <= 0.  *Proof.* (zeta^2)' <= 0. By C1 the first three terms of the bracket are >= 1/100 on [1.02,1.9]l~. |c-c~|x + |R| + |S| <= 8.1*1.9 N0*1.9 l~ + 2|k'/sqrt w| sqrt3 G + S <= 1e-4 in the bootstrap set
 (l~ <= 3.71e5; [float] 2.2e-5). QED

## 5. Level 0: estimate

**Coercivity** (C2 for z, feedback_split): F_w(z) - 8.1 g^2 <= -(1/20)B^2 - (3/50)N0^2 + 648 e^2.

**Residual.** (w zeta^2u)' = w zeta z' + (w'zeta + w zeta')z, |zeta'| <= .0048: P0 <= s1 N1 + (s2 + .005 s1)N0.

**Forcing kS.** On [0,1.02l~]: S <= int u''^2 <= sup(1/(w sigma^2)) n2^2 (n2: section 7); in the zone at most twice that, times |k| there. So |int w zeta^2ukS| <= 3.4e-15 N0.

**Cubic terms.** |C0 - forcing| <= eps0 (N0^2 + B^2), eps0 <= 1e-4: each term is one of sup|u'|, sup|R+S|, sup|R'+S'|/w-weighted, |c-c~| times N0^2, N1^2 or N0N1.
 For (R+S)' = 2k'u''+u''^2 use int w u^2u''^2 <= sup u^2 B^2 and int w|k'|u^2|u''| <= sup|k'u| N0 B. Sups by cell Sobolev from section 7.

**Result.** With s2' = s2 + .005 s1 + 3.4e-15 and Young's inequality in N0, B (N1 <= (N0B+.27N0^2)^{1/2}):

    (5.1)  (N0^2)_tau <= -.08 N0^2 - .05 B^2 + 2 Phi0,   Phi0 = max_{A,B>=0} [ s1(AB+.27A^2)^{1/2} + s2'A - .016A^2 - .0145B^2 ] + 1e-28  <= 4.12e-26.

## 6. Level 4

v = u'''', W = w sigma^4, sigma = 1+x^2/64, omega = W zeta^8, N4^2 = int omega v^2, D^2 = int omega v''^2. omega is C^{1,1} in x, omega'(0) = 0, omega = omega' = 0 at 1.9 l~.

**Lemma 6.1** [hand + sym D, E, F, I]. On each slab

    1/2 (N4^2)_tau = -D^2 + int omega''v'^2 - int omega''vv'' + int (omega v)''P + int omega d v^2 + int omega v (6Q~''u''' + 4Q~'''u'' + Q~''''u') + M4 + C4F + NL,
    P  = -(k^2u')''' + k''R + 4k'^2u'' + 2kk''u'' + 2kk'u''' - rho'',
    d  = -(7/2)c~ + (7/2)k'^2 + 1/2 (c~x - Q~)W'/W,
    M4 = 1/2 int W (zeta^8)' v^2 [ same bracket as in M ] <= 0,
    C4F = -8.1 g int omega v (x k'''' + 4k''') - (c-c~) int omega (4 - (xW)'/(2W)) v^2.

*Proof.* (N4^2)_tau exists by KC3, with (u'''')_tau = (u_tau)''''. Since omega v is C^1 with piecewise continuous second derivative and (u_tau)'''' is continuous,
int omega v (u_tau)'''' = int (omega v)''(u_tau)''. The boundary terms at 0 are omega v (u_tau)''' and (omega v)'(u_tau)'', zero because v(0) = 0 and (u_tau)''(0) = 0; at 1.9 l~ omega = omega' = 0.
Now insert the second derivative of (E), valid except at finitely many points: all pieces are piecewise continuous (u^{(6)} and rho'' contain k^{(5)}). Single pieces need not vanish at 0, but no further
integration by parts is applied to them, except:
 (i) -int (omega v)''v'' = -D^2 - int omega'(v'^2)' - int omega''vv'' = -D^2 + int omega''v'^2 - int omega''vv''.
 (ii) for T := (Q~-c~x)u', T is odd and C^4, so int (omega v)''T'' = int omega v T'''' ; T'''' = (Q~-c~x)v' + 4(Q~'-c~)v + 6Q~''u'''+4Q~'''u''+Q~''''u', and v v' is integrated once. This gives d and the cut-off part of M4,
 which joins 1/2 int W(zeta^8)_tau v^2 as in Lemma 3.1. The same for -(c-c~)xu' and for (R+S)u' (T C^4, odd). (iii) (kR)'' = k''R + 2k'R' + kR'' with R' = 2k'u'', R'' = 2k''u''+2k'u'''. QED

**Damping.** For x >= 16: 1/2 c~x W'/W = c~(-5/4 + 4 - 4/sigma), so -(7/2)c~ + 1/2 c~xW'/W = -(3/4)c~ - 4c~/sigma [sym E]. With C1:  d <= -9/50 + .45 sigma^{-2} for all x.

**Norms.** M_a^2 = int_0^{1.9l~} w sigma^{a-2} zeta^{2a-4} (u^{(a)})^2, a = 2..6 (zeta^0 = 1). So M6 = D, N4 <= M4, and M2^2, |u'|_w^2 <= 3G^2, G^2 = N0^2+B^2.
Integration by parts (boundary at 0: u^{(a)}u^{(a-1)} = 0 by parity) gives M_a^2 <= M_{a-1}M_{a+1} + s_a M_{a-1}M_a, s_a = sup |(ln(w sigma^{a-2}zeta^{2a-4}))'| sigma^{1/2} zeta.

**Lemma 6.2** (ratio lemma; KC8). For all r > 0:  M5 <= D/r + (r+s3+s4+s5)(r+s4+s5)(r+s5)M2;  M4 <= M5/r + (r+s3+s4)(r+s4)M2;  M3 <= M4/r + (r+s3)M2.
*Proof.* If one of M2..M5 is zero, the chain gives M_a = 0 for the following a <= 5 and the claims hold. Otherwise r_a = M_a/M_{a-1} satisfies r_a <= r_{a+1} + s_a. For M5: if r_6 >= r then M5 = D/r_6 <= D/r.
Otherwise r_5 <= r+s5, r_4 <= r+s4+s5, r_3 <= r+s3+s4+s5, and M5 = r_3r_4r_5M2. The others are the same. QED

**Lemma 6.3.** All terms of 6.1 without rho'', C4F, NL are together <= -(1/4)D^2 - (9/50)N4^2 + 5.9e9 M2'^2, M2'^2 = max(M2^2, |u'|_w^2).
*Proof.* With E := D + 2o1M5 + o2M4 one has |omega^{-1/2}(omega v)''|_{L2} <= E, |omega''|/omega sigma zeta^2 <= o2, and
 |omega^{1/2}P_lin| <= KK0 M4 + (3KK1+2K0K1)M3 + (3KK2+4K1^2+2K0K2+4qR|k'/sqrt w|)M2 + KK3|u'|_w   (|R| <= 2|k'/sqrt w||u''|_w).
 The transport derivatives cost 12K1K2 M4M3 + 8(K2^2+K1K3)M4M2 + (6K2K3+2K1K4)M4|u'|_w. int omega''v'^2 <= o2M5^2; |int omega''vv''| <= o2M4D; .45 int omega sigma^{-2}v^2 <= .45M4^2.
 Insert Lemma 6.2 with r = 12, 17, 37 for M5, M4, M3. The result is a quadratic form in (D, M2') with rational coefficients; its D^2 coefficient is .39 < 3/4, and completing the square gives 5.83e9 (C4(2)). QED

**Residual.** |int (omega v)''rho''| <= s4 E <= s4(1.52 D + 2.6e4 M2') <= .2D^2 + (1.25*1.52^2 + 1/2)s4^2 + 1/2 (2.6e4)^2M2'^2.
**Feedback.** |g| <= 1.9N0, so the first part of C4F is <= 8.1*1.9*2.5 N0N4 <= .01N4^2 + 1.5e5N0^2; the second is <= 1e-9 N4^2.
**Nonlinear terms** NL. With X = R+S: int (omega v)''[-(ku'^2)''' - (u'^3/3)''' + k''S + 2k'u''^2 + 2ku''u'''] + int [ -1/2 (WX)'zeta^8 + 4X'omega ]v^2 + int omega v(6X''u'''+4X'''u''+X''''u').
 Expand by Leibniz. In each product of two or three derivatives the highest one is taken in L2 (M_a or n_a) and the others in sup norm (section 7). X' = 2k'u''+u''^2, ..., X'''' contains u^{(5)} once: it is paired with
 v, u' and costs (2K1 sup|u'| + 2 sup|u'u''|)M5M4. Total [float, bootstrap norms]: |omega^{1/2}(..)| <= 8e-11 for the first group, 8.6e-8 N4 for the third, and a coefficient 4e-5 of v^2 and M5M4.
 Need: <= 1e-10, <= 1e-7 N4, <= 1e-3 (C4(3)). They are absorbed by .05D^2, .1N4^2 and (1e-7)^2/.4.

**Result.** With 5.83e9*3 + 1.5*(2.6e4)^2 + 1.5e5 + ... <= 2e10 and .18 - .1 - .04 >= .04:

    (6.1)  (N4^2)_tau <= -.08 N4^2 + 4e10 (N0^2+B^2) + 2 Phi4,   Phi4 = 3.4 s4^2 + 2.5e-14 <= 2.75e-14.

## 7. Pointwise bounds from N0, N4

n_a^2 = int w sigma^a zeta^{2+3a/2}(u^{(a)})^2, a = 0..4: n0 = N0, n4 = N4, n_a^2 <= n_{a-1}n_{a+1} + s'_a n_{a-1}n_a, s' = (1.6,2.4,3.2) (C1). The largest solution of this finite system bounds n1,n2,n3:
at (1.1e-12, 1.5e-6): 4.2e-11, 1.5e-9, 5.0e-8. *Proof that the iteration gives a bound:* the map n_a -> positive root of n^2 = n_{a-1}n_{a+1}+s'n_{a-1}n is monotone; start from the bootstrap bound of n4 and the ratio lemma, iterate downwards.
**Cell Sobolev:** on a cell I = [x-h,x] (or [0,h]) in [0,1.02l~]: |u^{(a)}(x)|^2 <= n_a^2/(h m_a) + 2n_an_{a+1}/(m_am_{a+1})^{1/2}, m_a = min_I w sigma^a. In the zone: Lemma 4.2.

## 8. Closing, clock, second alternative

**Theorem 8.1.** On every interval on which (S) lives: N0 <= 1.1e-12, N4 <= 1.5e-6, |l-l~| <= 1e-6 l~, |ln(lam/lam~)| <= 1e-9.
*Proof* (Lean `closing`). At tau_a: N0 <= 1e-14, N4 <= 1e-8 (C7). At a joint N0 grows by at most 1e-30 and N4 by at most 1e-15 (triangle inequality, C1), so N0^2 by <= 5e-42 and N4^2 by <= 1e-20.
Let tau^ be the supremum of the times up to which the bootstrap set holds. Up to tau^, (5.1) and Gronwall on each slab give N0^2 + .05 int e^{-.08(tau-s)}B^2 ds <= N0(tau_a)^2 + Phi0/.04 + jumps = Y0^2, Y0 <= 1.0146e-12.
(6.1) gives N4^2 <= N4(tau_a)^2 + 4e10 Y0^2(1/.08 + 1/.05) + Phi4/.04 + jumps <= (1.43e-6)^2.
Then |c-c~| = 8.1|g| <= 8.1*1.9*N0 and |ln lam/lam~| <= 26.71*(1.7e-11 + 5e-20) < 1e-9; Lemmas 4.1, 4.3 give |l-l~| <= 1e-6 l~. All four are strictly inside the bootstrap set (N4 also at joints), the quantities are continuous
on slabs with the stated jumps, so tau^ is the end of the interval. QED   (The levels are triangular: (5.1) uses N4 only through eps0, the forcing 3.4e-15 and Lemma 4.5, at the bootstrap value.)

**Alternatives.** By KC5 with 8.1 (hypothesis (H) holds by 8.1): either t_1 := t(tau_f) in (t_s,T), and section 9 gives `Step4HandOffPi`. Or t(tau) -> T as tau -> tau* <= tau_f. Then
T - t_s = int_{tau_a}^{tau*} lam^4 <= e^{4e-9} int_{tau_a}^{tau_f} lam~^4 <= 8.075e-6 (C5), and for t in [t_s,T): int kappa^2 ds = (2/lam)int_0^l theta'^2dx <= (2e/min lam~)(1.01 max l~)(K0 + sup|u'|)^2, a constant. This is the second case of `Cert4P2`.

## 9. The two ends

### 9a. Start (C7)
`P1End` gives a gauge: arclength/scale x = (pi - a)/s_0, s_0 = 2 pi lam/L, and th with |th^{(j)} - th_c^{(j)}| <= e96_j, j = 0..4, L in the certified interval. So u(tau_a,.) = [centre - base] + ball, with
u^{(j)}-ball <= s_0^j e96_j = 4.6e-15, 3.2e-15, 3.2e-15, 4.1e-15, 6.5e-15 [cert numbers, products float]. Centre minus base: <= 4.2e-12 in u'''' [float], 6.4e-18 in u. This holds on [0,l]; Lemma 4.2 gives it on [l~,1.9l~].

### 9b. Hand-off at tau_f (C6)
Base coordinates: Gamma~(x) = int_0^x tangent, tip at the point p~ of the axis. Gamma(x) = p~ + int_0^x e^{i(theta+theta_0)}dx, theta_0 the angle at the tip.

**T0 (orientation).** The curve is symmetric about the real axis, so its tangent at the tip is vertical: the same as for the base or the opposite. The sign is constant in time, and `P1Gauge` fixes it at t_s. So theta_0 agrees with the base, and Gamma is the curve gamma(t_1,.) translated along the axis and divided by lam.

**T1 (position).** |Gamma-Gamma~|(x) <= int_0^x|u| <= N0 (int_0^x 1/w)^{1/2} =: delta(x) on [0,1.02l~]; need: delta(62) <= 2e-9, delta(725) <= 1.5e-7 (C6; [float] 1.5e-9, 1.1e-7). *Proof.* |e^{ia}-e^{ib}| <= |a-b|, Cauchy-Schwarz. QED

**T2 (curvature jets at a shifted point).** If |x-x~| <= eta then |theta(x)-theta~(x~)| <= |u(x)| + sup|k| eta, |kappa^{(j)}(x)-k^{(j)}(x~)| <= |u^{(j+1)}(x)| + sup|k^{(j+1)}| eta. *Proof.* Mean value theorem. QED

**T3 (algebraic jets, exact partials).** Let a curve with arclength speed have angle psi against a fixed direction, t = tan psi, q = (1+t^2)^{1/2}, curvature jets K0..K3. As a graph h over the direction [sym, reuse.py]:
 h' = t, h'' = q^3K0, h''' = q^4(K1+3K0^2t), h'''' = q^5(K2+10K0K1t+12K0^3t^2+3K0^3q^2),
 h^{(5)} = q^6(K3 + 15K0K2t + 10K1^2t + 19K0^2K1q^2 + 86K0^2K1t^2 + 60K0^4t^3 + 45K0^4tq^2).
 Over the shrinker (tip chart, S1 curvature k_S, a = 1-k_Su, G = aq): u' = at, dx/dsigma = G, t' = q^2(K0G-k_S), and the next jets by the product rule from k_S', k_S'' (all polynomial in t, q, K0..K2, u).
 So every hand-off quantity is a polynomial H(t,q,K,u). For two arguments in a box, |H(A)-H(A~)| <= sum_i sup_box|dH/dA_i| |A_i-A~_i| : the mean value theorem on the segment, no higher-order remainder.
 The derivative that enters linearly with a coefficient (K2 in h'''', K3 in h^{(5)}) is kept in L2: |q^5 u'''|_{L2} etc.
 (The present numbers are first-order partials at the base times 1.1; the certificate must use sup over the box. The box has size <= 1e-6 relative to the arguments, so the factor 1.1 is ample.)

**T4 (tip chart).** *Statement.* For P = (x_c,L,alpha) in the frame box, c = (Gamma-x_c)/L. If on cells covering sigma in [0,60] the curve c is close to S1: |c(L sigma + b_j) - Gamma_S(sigma)| <= delta_j, angle difference <= eta_j < 1/2, 3K_j delta_j < 1/2
 as in `GS_lemma` Lemma T, then there is u in C^1([-60,60]), unique in the tube, and x(sigma) increasing with x(0) = 0, c(x(sigma)) = Gamma_S(sigma)+u(sigma)nu(sigma). With theta(sigma) := pi - (parameter shift of x(sigma)): `IsTipChart S c 60 u theta`, theta(0) = pi.
 *Proof.* Lemma T gives for every x a unique X(x) near sigma_j(x) with <c(x)-Gamma_S(X), T_S(X)> = 0; X is C^1 and X' = <c',T_S(X)>/(1-k_Su) > 0. (The function g(X) = <c(x)-Gamma_S(X),T_S(X)> has g' = -1 + k_S<c-Gamma_S,nu> < -1/2
 on the window |X-sigma_j| <= 2 delta_j and |g(sigma_j)| <= delta_j, so it has exactly one zero there: `Lift/WindowRoot.window_root`; it is C^1 by the implicit function theorem, `Chart/IFT1D`.)
 Its inverse is x(sigma), x' = L(1-k_Su)/cos d > 0. At the zero the tangential part vanishes, so c = Gamma_S + u nu (`TipLift.eq_Psi_of_inner_T`). By symmetry X(0) = 0 (both tips lie on the axis and T_S(0) is vertical), and u is even.
 The parameter is a C^1 decreasing function of arclength with nonzero derivative (GaugeCore), so theta is C^1 and injective with nonzero derivative. |k_Su| <= 3K_j delta_j < 1/2 and |u'| <= 1 follow from the same cells. QED
 *Transfer.* The hypotheses for the true curve follow from those of the base with delta_j + delta(x)/L and eta_j + |u|: C6(tip).
 For the same P and the same sigma let x, x~ be the points of the two curves on the normal line at sigma: zeros of f(x) = <c(x)-Gamma_S(sigma),T_S(sigma)> and of f~. Since |f-f~| <= delta/L and f' = cos(d)/L > 1/(2L) between them, |x-x~| <= 2 delta(x~). With T2, T3 this bounds u-u~ and its first three derivatives. The frame moves P: at a fixed curve point
 d(sigma) = <dz,T_S>/(1-k_Su), du = <dz,nu> - u'<dz,T_S>/(1-k_Su), dz = -(dx_c + c dL)/L.

**T5 (frame).** Let G(P) = (<chi w_P, f_i>)_{i=1,2,3}, w_P = u - alpha psi3 - alpha^2 h2, G~ the same for the base. Existing certificate: for every t_c in a ball that contains the end of slab 180 there is P* in a box **B** with G~(P*) = 0 [cert, t9h/ift.py].
 Let A be an approximate inverse of DG~ with |I - A DG~(P)| <= 1/4 on the 1e-9-neighbourhood **B'** of **B**, |A||DG-DG~| <= 1/4 there and |A||G-G~| <= e with 2e <= 1e-9.
 Then G has exactly one zero P1 with |P1-P*| <= 2e. *Proof.* P -> P - A G(P) has derivative at most 1/2 on **B'** and moves P* by at most e, so it maps the ball of radius 2e into itself; contraction. QED
 Numbers [float]: |G-G~| <= (2.7,4.1,.1)e-12, |A| <= 141, 2e <= 5e-11. So the base frame need not be known to 1e-14 (version 1 said so): knowing that P* exists in **B** is enough, because all base quantities are certified on all of **B**.
 The number alpha in **B** has |alpha| <= 1.1310e-4, L in [.999995,1]. With T1: lam_1 = lam(tau_f)L <= 6.4921e-5.

**T6 (ray chart).** y(x) = Re(conj(e_ray)c(x)), h(x) = Im(...), phi = angle of c' against e_ray. If |phi| <= .13 on [x_0,x_1] and y(x_0) <= 14, y(x_1) >= 700, then `IsRayChart S c 14 700 h vartheta` with h' = tan phi.
 *Proof.* y' = cos(phi)/L > 0, so y is a C^1 bijection onto its image with C^1 inverse (`Chart/IFT1D.invCoord_*`), and rayPt(y,h) = c (`RayFamily.rayPt_rayY_rayH`). The parameter is a C^1 decreasing function of x. QED
 *Transfer.* y changes by at most 2 delta/L + frame shift (below 1e-6, far less than the overlap of the covers), phi by |u| + frame-free: base |phi| <= .1264 [cert]. The foot points of a given y satisfy |x-x~| <= 1.01(...); T2, T3 with D = y d/dy:
 Df = yh'', D^2f = yh''+y^2h''', D^3f = yh''+3y^2h'''+y^3h''''. For j = 3 the part y^3q^5u'''/L^3 is taken in L2: int 28 y^{-2}(..)^2dy <= 28 sup(y^4q^{11}/(w sigma^3)) n3^2.
 The profile U_alpha(y) changes only through alpha. For energies: sqrt E <= sqrt E~ + sqrt(E of the difference).
 *Links.* `link`: y(x(0)) < 14 < y(x(60)), so x_0 with y = 14 is x(sigma_0) with sigma_0 in [0,60]; both charts pass through the same curve parameter there. `dir`: both charts run with decreasing parameter.

**T7 (arcs of the cylinders).** Let the centre be x_c, X, Lc the cylinder data (physical length Lc lam_1), |kappa| <= K on |x-x_c| <= G', K G' <= psi_m < pi/2, G' cos psi_m > X Lc L. Then the points with |xi| <= X near the centre form one parameter interval [a,b] with x_c inside,
 `ArcAt` holds, and the arc is the graph of h with h(0) = h'(0) = 0. *Proof.* The angle against the centre tangent is psi with |psi| <= K|x-x_c|. xi' = cos(psi)/(Lc L) > 0, xi(+-G') is beyond +-X. Take a, b as the two solutions of xi = -+X; then `MonoArc` holds with constant ends
 (`pos`, `left`, `right`; the end points lie strictly inside the window). QED   The jets are those of T3 with K_j multiplied by (Lc L)^{j+1}.
 *All centres at once.* K0..K3 are sups over the whole range that all members of a family can reach, so no centre is sampled. Existing certified sups over all cells of slab 180 [cert, T6 hulls]:
 cone (centres y in [300,380], G' = 150.3, range [145,540]) and far (centres from y = 490 to the end, G' = 226.6, x >= 255): k0 <= 1.7625e-4, k1 <= 1.71e-8 / 1.06e-8, k2 <= 2.33e-10 / 7.6e-11, k3 <= 3.4e-12 / 6.3e-13.
 *Past the second tip.* A far member centred at x_c <= l reaches x_c+226.6 <= l+226.6 < 1.02l~. There kappa(x) = kappa(2l-x) and the derivatives agree up to sign, and u^{(j)}(x) is given by Lemma 4.2, so all sups and L2 norms are those on [255,l] (the L2 norm over a window is at most twice the one on the folded window).
 The parameter passes through 0 there; this is allowed because gamma(t,.) is defined on all of R.

**T8 (far end and centres).** theta_end = 0 = pi - pi. The parameter decreases along the arm and vartheta(700) > 0 because x(y=700) < 730 < l; so vartheta(700) lies between 0 and vartheta(490): `HandOffFar`. The sign condition 0 <= (0-pi)(theta(60)-theta(0)) holds since theta decreases.

**Clause table.**
| clause of `HandOffWith` / `Step4HandOffPi` | proof | base certificate |
|---|---|---|
| 0 < P.t < T; lam_pos; lam <= 6.75e-5 | section 8; T5 | lam~(tau_f), box **B** |
| charts.tip, tip0; gs_ku, gs_du | T4 | C6(tip) |
| charts.ray, link, dir | T6 | cover and |phi| |
| h1_constr | T5 | C6(frame) |
| h1_alpha, h1_Lam | T5; T3, T4 for u..u''', and the triangle inequality for sqrt(Lam) (Lam is a sum of squares: E + .08 E_I) | alpha, sqrt Lam~ on **B** |
| h2, h2f, h3 | T6 | shell energies on **B** |
| h3_K4, h5 | T7 (the centre vartheta(200) by T6) | hull sups |
| h6 | supplied by the hypothesis of `Step4HandOffPi` | - |
| far_end, HandOffFar | T8 | l~ > 730 |

**Lean theorems to use** (names read in the repo): GaugeCore/GaugeJet/`LiftSmooth.contDiffOn_lift` (arclength and its inverse); `P2/Angle.ang`, `ang_odd`, `symAbout_pi`; `WindowRoot.window_root`; `TipLift.footEq, footN, eq_Psi_of_inner_T, tip_inner`;
 `IFT1D.MonoArc, invCoord_spec, invCoord_contDiffOn`; `RayFamily.rayPt_rayY_rayH`; `Gauge/Reparam.curv_graph, dS_curv_graph` (h'', h'''); `Zone3V2.far_end_pi_of_decreasing`. Missing: T4 at a single time from cell data (Lemma T of GS_lemma is only in tex), the frame contraction T5, h'''' and h^{(5)} of T3, and the transfer inequalities.

### 9c. Existing certified outputs: what can be reused
The base here and in the old proof is the same stored curve (stored tip knots, manifest v42). The old scripts bound quantities of the base for t_c in balls of slab 180. The last ball contains the end t_c = 1.
| old output | content | use here |
|---|---|---|
| `t9h/ift.py`: `out/h1slab/ift_31.json` (t_c in [.9375,1]), `out/t9_h1_0_coh_tip32.json` (t_c in [.99994,1]) | a zero of the three constraints in a box: alpha [-1.13098e-4,-1.12960e-4], x_c, L | **unchanged** for T5 |
| `t9_h1_0_coh_tip32.json` | sqrt Lam~ <= 2.2875e-8 on t_c in [.99994,1] | **unchanged** (x2.18) |
| `out_v42/.../out_v33/m9/win_arb_v32_31.json` | base part only: windows j <= 3, shells [14,60] j <= 2, [60,700] j <= 2, |phi|, covers y in [11.3,61.6] and [43.2,720] | **unchanged**, field by field (`with_error` files are not used) |
| `p2/t6c/jets/jets_180.npz` | hulls of k0..k5 on cells over the slab | **unchanged** for T7 and for the far part of C1 at slab 180 |
| `HandOffFar` assert (v40) | l~ >= 3.5e5, x(700) < 730 | **unchanged** |
| `GS_tau1.py` | Lemma T hypotheses on [0,60] with the old error added | argument unchanged; **rerun** with the new error (43 s) |
| `t9.py`, `t9_far.py`, `t9_lemmaO_far.py`, `h2f_result_arb.json`, `t9_cone_kch.json` | base plus old error, some with old cylinder lengths | not reusable as they stand (base part comes from the hulls) |
| `switch_s2.json`, `t1clock.json` | old error norms | not reusable; the slab ranges of ln lam~ are |
**To be made for C6:** the matrix bound |I - A DG~| <= 1/4 on **B'** (the old IFT run contains such a matrix; I did not check that it is stored), the tip cells with the new error, and the closed inequalities T3-T7 with the sups over boxes.
Pins: `win_arb_v32_31`, `ift_31`, `jets_180` occur in manifest v44. `t9_h1_0_coh_tip32.json` does **not** occur there by name; it must be pinned or remade.

## 10. Certificates as statements about an abstract base

Structure (Lean-shaped; one per slab, times tau in [a_i,b_i], all functions jointly continuous, jets in x):

    structure BaseSlab (a b : R) where
      l c lam the : R -> R                       -- l~, c~, lam~, theta~_e;  l, the C^1, lam > 0
      th : N -> R -> R -> R                      -- th j tau x, j-th x-derivative of theta~, j <= 5 continuous, j = 6 off a finite set
      thT : N -> R -> R -> R                     -- x-jet of theta~_tau, j <= 4
      -- parity: th 0, th 2, th 4 vanish at 0;  th 2, th 4 vanish at l;  the = th 0 tau l;  extension by reflection

Write k^(j) = th (j+1); sup and integrals are over x in [0,1.9 l] with the extension; "cells" = time pieces x x-cells, each with an interval enclosure valid for **all** points of the cell.

**C1 BaseNum** (for all tau in the slab, all x):
 (1) |k^(j)| sigma^{(j+1)/2} <= 5.6, 10.4, 31.6, 384, 2740 (j=0..4); |(k^2)^(i)| sigma^{(i+2)/2} <= 31.4, 71.3, 261, 4230 (i=0..3).
 (2) weights only (closed form plus l >= 444): s3,s4,s5 <= .94,1.5,2.2; s'_1..3 <= 1.6,2.4,3.2; |omega'/omega|sigma^{1/2}zeta <= 2.9; |omega''/omega|sigma zeta^2 <= 7.3; 1/2 (w''/w)^+ <= .27.
 (3) d(tau,x) <= -9/50 + .45 sigma^{-2} (d of Lemma 6.1).
 (4) L2 norms: |k'/sqrt w| <= 62, |xk|_w <= 1.9, |k|_w <= 1.75, |k''|_omega <= 3.5, |xk''''+4k'''|_omega <= 2.5, sup 1/(w sigma^2) <= 141; zone constants of Lemma 4.4.
 (5) for x in [1.02,1.9]l: Q~(l)x/l - Q~(x) - xD/l >= 1/100;  l|k(x)| >= 19 for |x-l| <= 2e-3 l;  444 <= l <= 3.71e5;  |D| <= 2e-15 (at every tau; my values at three late slabs reach 1.4e-15), |the'| <= 1.2e-15.
 (6) joints: |jump of theta~|_w <= 1e-30, |jump of k'''|_omega <= 1e-15, l and lam continuous up to 1e-30 relative.
 Cells: x-cells of T6 (about 4 per element) are fine enough for (1), which has 1e-3 relative room in some rows: these rows need local refinement at the maximum, or a larger bound (C4 has x1.08 room in total).
**C2 CoerCert:** for all tau, z in C^1 with z'' piecewise continuous, z(0)=0, z=z'=0 at 1.9l:  F_w(z) + (1/20)|z''|_w^2 + (3/50)|z|_w^2 <= 8(int w x k z)^2. (Riccati tables; `coer_of_tables`.)
**C3 Residual:** |int_0^x rho|_w <= 4.6e-14, |(w'/w) int_0^x rho|_w <= 1.25e-14, |rho''|_omega <= 2.7e-8 (norms over [0,1.9l], the zone by the reflection formula for rho; its share is <= 3.8e-15 and 1.2e-13 [float]).
**C4 ClosureNum** (rational inequalities in the constants of C1-C3, no functions): (1) Lemma 4.4: for all B >= 0 the zone polynomial is <= .0035+.01B^2; (2) Lemma 6.3: the 2x2 form is <= 3/4 D^2-part with constant 5.9e9, total <= 2e10;
 (3) nonlinear sources, eps0 <= 1e-4, bracket need <= 1e-4, forcing 3.4e-15, by the cell Sobolev table of section 7; (4) Phi0 <= 4.12e-26 [two-variable quadratic after N1 <= eps B + N0/(4eps)+..]; (5) the numbers of Theorem 8.1.
**C5 Clock:** sum over slabs of int lam^4 dtau <= 8.074e-6 for the **base alone**; min lam >= 6.4e-5; |c + (ln lam)'| <= 1e-19.
**C6 HandOffCert** at tau_f: (frame) box **B**, A, |I - A DG~| <= 1/4 on **B'**; (tip) cells (delta_j, eta_j, K_j) of Lemma T with x reaching sigma = 60; (Lam) sqrt Lam~ <= 2.3e-8; (ray) |phi| <= .1264, cover [14,700];
 (shells) base energies of the table in BUDGET_v2 section 4, column B, for all P in **B**; (cyl) hull sups k0..k3 of T7; (pos) delta(725) <= 1.5e-7, delta(62) <= 2e-9;  (sum) the transfer inequalities with sup of the partials over the boxes.
**C7 Switch:** at tau_a, on x-cells covering [0,l~]: |theta_c^{(j)} - theta~^{(j)}| for the P1 centre, j = 0..4, such that together with the ball N0 <= 1e-14, N4 <= 1e-8, |L/(2lam~) - l~| <= 1e-12 l~, |theta_e-theta~_e| <= 1e-15.

## 11. Changes from version 1 and answers to the review
F-1: 8.1 against 8 (section 2, 5). F-2: |l-l~| member (section 2, Lemma 4.1), d_e kept. F-3: jumps, one definition of c~. F-4: KC_UNITS_v2.md. F-5: section 1. F-6: 62 used. F-7: C5. F-8: Lemma 6.1 with the full cut-off.
Level 3 dropped: agreed, after a recomputation of every clause (BUDGET_v2 section 4). Saturation of sigma dropped: not needed, because no top-order term is reflected any more. Version 1 listed a term zeta zeta'u'u'' that does not exist.

## 12. What is not proved here
1. No certificate of C1, C3, C4, C5, C7 exists. All "need" values rest on grid values with small rooms chosen by me.
2. The transfer sums (C6 "sum") are [float]: first-order partials at the base with factor 1.1. The method in T3 is exact, but the sup over boxes has not been computed.
3. The nonlinear level-4 list was bounded by one script (`nl2.py`, at 4 slabs) with room above 1e2 against the needs in L2 products and x1.16 for the third group (8.6e-8 against 1e-7). If a certificate gives 2e-7 instead, N4 <= 2.0e-6, which still passes the hand-off by the scaling in BUDGET_v2 section 5.
4. T4 uses Lemma T of `GS_lemma.tex` (hand proof, not in Lean).
