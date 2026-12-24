# The pointwise coercivity lemma (hand proof; the two algebraic identities are checked by sympy, scripts/sym.py -> out/sym.txt)

Fixed time tau. k = base curvature (even, C^3, k''' continuous), c > 0 the base scale rate, Q(x) = int_0^x k'^2, w > 0 of class C^{1,1}, w(0)=1, w'(0)=0,
om = sqrt w, ph = w'/w. u real, u, u', u'' locally absolutely continuous or C^2 with u'' locally AC, u(0) = 0, u''(0) = 0 (u odd).
V(x) = int_0^x k''' u,  G(x) = int_0^x w y k u dy,  G(oo) = <xk,u>_w.

    L u = -u'''' - k^2 u'' + (Q - c x) u' - 2 k k'' u + 2 k V .

**Claim.** Let th in (0,1), r, K >= 0, Rc = 1-th. Let W(x) be a symmetric 4x4 matrix, continuous, piecewise C^1 on [0,oo). Put

    s  = (a, b, Vt, G),   a = om u,  b = om u',  Vt = om V ,        control  p = om u'' ,
    A  = [[ph/2, 1, 0, 0], [0, ph/2, 0, 0], [k''', 0, ph/2, 0], [om x k, 0, 0, 0]]        (s' = A s + p e_b),
    Sa = (ph^2 + ph' + k^2)/2,   al = -(c - k'^2)/2 - ph (c x - Q)/2 + 2 k k'' - r,
    Q0 = al e_a e_a^T - k (e_a e_V^T + e_V e_a^T),    sg = W e_b + Sa e_a + ph e_b,
    N  = W' + W A + A^T W + Q0 - sg sg^T / Rc .

If (i) N(x) >= 0 for (almost) every x >= 0, (ii) W_bb(0) >= 0, (iii) Wt(X) := W(X) - (cX-Q)/2 e_a e_a^T <= diag(0,0,0,K) for all large X, and u has the decay
that makes the integrals converge and the flux w u u''' - (wu)' u'' vanish along a sequence X -> oo, then

    <Lu,u>_w + th |u''|_w^2 + r |u|_w^2 <= K <xk,u>_w^2 .                                                   (*)

**Proof.** Integration by parts (identity (1)), flux F = w u u''' - (wu)' u'', F(0) = 0 because u(0) = u''(0) = 0:
 -<Lu,u>_w - th|u''|^2 - r|u|^2 = int ell,  ell = Rc p^2 + 2 ph b p + 2 Sa a p - (Q - c x) a b + (2 k k'' - r) a^2 - 2 k a Vt.
Identity (2): ell + d/dx (s^T Wt s) = Rc (p + sg.s/Rc)^2 + s^T N s >= 0.  Hence int_0^X ell >= s^T Wt s |_0 - s^T Wt s |_X.
At 0: a(0)=0 (u odd), V(0)=G(0)=0, so s^T Wt s = W_bb(0) b(0)^2 >= 0.  At X: s^T Wt s <= K G(X)^2.  Let X -> oo.  QED

**Where the two delicate points are.**
1. *Non-local term.* 2 k w u V is not a function of (u,u',u'') at x. V is a new state with its own first-order equation V' = k''' u; multiplied by om, so that
   its equation Vt' = (ph/2) Vt + k''' a contains no exponential and is DAMPED (ph < 0): N_VV = W_VV' + ph W_VV = |ph| nu > 0 for W_VV = -nu constant.
   V(oo) is free, so (iii) forces W_VV(oo) <= 0; the table has W_VV < 0 everywhere. No bound on V is used.
2. *Unstable mode.* No constraint is imposed. G is a state, its end value enters with weight K. The feedback c_true = c + K G(oo) puts -(c_true - c)<xk,u>_w = -K G(oo)^2
   into d/dtau |u|^2/2 (sign as in P2NEW/FORMS.md; the minus sign in PLAN section 0 is wrong), so (*) is exactly what the energy estimate needs.
   Lagrange form of the same fact: on {G(oo)=0} K may be arbitrarily large.
Test with a known answer: scripts/selftest.py, out/selftest.txt (constant weight, V-term with exact value mu <sin,u>^2, mode sin x removed by K): critical values agree
with min(1+(mu+K) pi/2, 16) to 4e-3 in all 7 cases [float].

**Correction to PLAN section 5.** The end condition at the tip is W_bb(0) >= 0, not W_aa(0) >= 0: u is odd, so a(0) = 0 and b(0) is free. W_aa(0) is irrelevant.

**Time.** (*) is a statement at one tau. W may therefore be chosen separately for every tau; no derivative in tau and no continuity in tau is needed.
Used here: W = (1-t) W_n + t W_{n+1} with two consecutive stored tables and any number t = t(tau) in [0,1]. N is concave in W, so the mixture only loses the
second-order error of the coefficients between the table times.

**Outer zone x >= 35 (FORMS v2: reserve 1/2 in u'', reflected base up to 1.9 ell).** W is explicit: W_aa = 0 (so Wt_aa = -(cx-Q)/2), W_ab = .06, W_bb = -.05,
W_VV = -10 x/35 (then N_VV = -W_VV' ... = (q-1) 10/35 = 3/7, constant), all other off-diagonals 0,
1/W_GG = 1/K + r0 [ f sqrt(35/x) + (1-f)(sqrt X1 - sqrt x)/(sqrt X1 - sqrt 35) ] on [35, X1], X1 = 1.9 ell(tau); r0 is fixed by continuity at 35, f = .15 + (min(slab,38)-2)/180.
The last entry is the only one with a budget: N_GG >= (W_GG om x k)^2/N_aa integrates to 1/W_GG(35) - 1/K >= int w x^2 k^2 / N_aa ~ 0.4 at slab 2, i.e. W_GG(35) <= 1.9 of K = 8.
For x >= X1 the test function is zero (cut-off); the program also covers [X1,oo) with k = 0. (iii): (cX-Q)/2 * .05 >= .06^2.
Different reserves th on different x-intervals are allowed: Rc = 1-th(x) enters pointwise only.
**A cut-off that vanishes cannot be put into w.** If w = eta(x) w_0 with eta -> 0 at a finite point Xc then ph -> -oo; near Xc the scale-invariant part of the form is
int z^p u''^2 - 2p(p-1) z^{p-2} u'^2 + (1/2)p(p-1)(p-2)(p-3) z^{p-4} u^2 (z = Xc - x), which is negative for suitable u (p=4: symbol om^4 - 21.5 om^2 + 6.6; for large p the leading symbol is y^2-2y+1/2, y>=1/4, also negative somewhere),
while transport gives only c Xc p/(2z). So cut-off terms must be handled as in P2NEW/PROOF section 4 (extra term) or by a weight with bounded w'/w. The lemma allows the second.
