# P2L1 log (resumable). New Lean directory `lean/CWFlow/Hairclip/P2/`, compile with lq_hc.sh only.

## Statements fixed before coding (Dec 23)
Convention: a function with its derivatives is a jet `f : N -> R -> R` (`f j` = j-th derivative), `Jet n X f`: `HasDerivAt (f j) (f (j+1) x) x` for j<n, x in [0,X],
and `f n` continuous on [0,X]. Weights: W has derivative W1 (continuous), W1 has a RIGHT derivative W2 on (0,X), W2 integrable (= piecewise C^2 with no node list).
Everything is at one fixed time on a fixed [0,X]. No d/dtau under the integral (that is KC3, not cleared).

1. KC1 `errEq`: theta, theta~ jets of order 4, k_j = theta~_{j+1}, u = theta-theta~, u(0)=0, k'(0)=0, theta satisfies (T) with rate c, rho = theta~_tau - (T-side of theta~ with rate cb):
   u_tau = Lop - (c-cb) x (k+u') + Nop - rho.
   Falsity test: u=0, c=cb gives u_tau = -rho. ok (sign of rho as in PROOF (E)). Dimensions: k ~ 1/x, u ~ 1, all terms 1/x^4. ok
2. KC2 `static_form`: u(0)=u''(0)=0, W(X)=W'(X)=0: int W u Lop = int Fint. W'(0)=0 is NOT needed. sympy: scripts/id.py residual 0.
   `residual_pairing`, `nonlin_pairing`, `feedback_pairing`; `level0_identity` = sum. W(X)=W'(X)=0 is needed (test W=1,u=sin on [0,pi/2]: fails without).
3. `form_cut`: F_{w z^2}(u) = F_w(z u) + int Com + int w z z' (cx-Q) u^2 with explicit Com. Finding: there is NO u'u'' term in Com (hand proof 4(b) lists zeta zeta' u'u'' with 1.98e-2).
4. `moving_nonpos`: pointwise sign from (x/l) Q(l) - Q(x) - x D/l >= 0, D = l' - c l + Q(l).
5. KC4 `coer_of_tables`: test function v with v(0)=0, v(X)=v'(X)=0, v'' continuous (no v''', so v = zeta u is allowed; v''(0)=0 is not needed in the form version),
   matrix inequality for a.e. replaced by all x in (0,X) with right derivatives; M_bb(0)>=0; end block (V,G) <= K G^2; reserve th(x) depends on x.
   Test M=0,k=0,c=0,r0=0,w=1: N = -Rc^{-1} sigma sigma^T = 0, statement -int v''^2 + th int v''^2 <= 0 for th<1. ok
   `coer_zeta`: applied to v = zeta u. F-1 of the review: `feedback_split` K a^2 - K'(a-e)^2 <= K K'/(K'-K) e^2 (8, 8.1: 648).
6. KC6 `gron_b`, `chain`, `close_box`: slabs t 0 <= ... <= t n, energy Y i on slab i, jump Y (i+1) (t(i+1)) <= Y i (t (i+1)) + J i. Box assumption only on earlier times (half-open).
7. Angle equation: IsCDF I gamma, symmetric about parameter p in I x R. ang(t,s) = turning angle from p at arclength s from p. Jointly smooth on I x R, (T) unscaled, then scaled by lam, t.

## Progress
- Defs (KC1), Energy (KC2), Close (KC6) compile rc=0 (Dec 23 15:2x). Coer, Angle written, compiling. Then Pair (bounds), Level0 (combination), All.
- Angle, Coer rc=0. P2NEW/STATEMENT_CHANGES.md (version 2) read: no change requested for KC1, KC2, KC4, KC6, pairings. Level0, Pair written, queued.
- Incident: a `timeout` around run.sh left two of my own queue waiters (Level0 PID 63332, Pair PID 69916; both only waiting, not holding the lock); I stopped exactly these two and requeued without timeout.
- DONE: all 8 files rc=0, REPORT.md, SOURCES_SHA256.txt written. Nothing running.

# Round 2 (Dec 23, evening): KC3, KC9, KC8, KC5, P2Base, level-0 summary; then KC7 and the first-touch assembly
Files planned: Ratio (KC8), TimeDer (KC3), Clock (KC5), Zone (KC9, position, |u(l)|), ZoneBound (commutator, feedback defect e, zone norms), Slab0 (P2Base, certificate fields, level-0 summary), Level4*, Assemble.
P2/Coer.lean is NOT changed. R_P2NEW2/REVIEW.md: KC3,5,7,8,9 cleared, ALL constants must be parameters of certificate structures; "N4 <= M4" is false, not stated. CERTS_v3.md (P2NEW) will fix the certificate statements: match P2Base to it.

## Statements (before coding)
R1 `ratio5/4/3` (KC8) as in KC_UNITS_v2. Test M_a=q^a, s=0: ok. M2=0 => all 0: ok.
R2 `param_int`: F, F_tau jointly continuous on [a,b]x[0,X], F(.,x) differentiable on (a,b) with derivative F_tau => int F continuous on [a,b], derivative int F_tau inside. `cut_energy`: applied to w Z u^2, Z = zeta^2.
   `angRHS_eq_fderiv`: right side of (T) is D(ang)(t, l x)(l^4, -c l x), hence jointly continuous: no regularity of theta_tau has to be assumed for the flow.
R3 `clock` (KC5). G(tau,t,lam) continuous, Lipschitz in (t,lam) on boxes [t_s,T-d]x[m,M], every d>0, 0<m<=M (box-Lipschitz instead of locally Lipschitz: what a C^1 integral gives directly).
   (H): every solution on [a,s], s<=b, has |ln(lam/lam~)| <= 1. Conclusion: solution on [a,b] with t<T, or for EVERY d>0 (small) a solution on some [a,s] with t(s) = T-d.
   Change against KC_UNITS: the second alternative is given for each d instead of one solution on [a,s*) with t -> T. That is all section 8 uses (T-t_s = lim (t(s_d)-t_s) = int lam^4; every t<T is reached by the solution for d<T-t). No uniqueness needed.
   Test: G=0,lam~=1: t=t_s+(tau-a): first alternative iff b-a<T-t_s. ok
R4 KC9 `refl_jet`: f 0 (2l-x) = 2E - f 0 x on the zone, jets => f m (2l-x) = (-1)^(m+1) f m x (m>=1). `zone_diff`: |u_m(x)| <= |u_m(2lb-x)| + 2 ks |l-lb| (+2 d_e for m=0).
   Test: f = sin(pi x/2l)-like: f'(2l-x) = f'(x): sign (-1)^(1+1)=+. ok
R5 `end_value`: w(l) u(l)^2 <= (2/l) int w u^2 + 2 |u|_w |u'|_w, w decreasing on [l/2,l]. Test u=1,w=1: 1 <= 2/l * l = 2. ok
R6 zone cost WITHOUT further integration by parts (differs from PROOF_v2 Lemma 3.1 Z): Com vanishes on [0,x1]; in the zone the coefficients are A1,A3,A4 times w. Zone norms: int_zone w u_m^2 <= 2 N_m^2 + 2 L H_m^2
   (N_m = |(zeta u)^(m)|_w, L = Lambda^2, H_m^2 >= int_zone w h_m^2, |u_m(x)| <= |u_m(2l-x)| + h_m(x) Lambda).
   e: NOT Cauchy-Schwarz with w(x) (|xk(1-zeta)|_w = .029 at slab 2, 648*.029^2 = .55, fails) but with w(2l-x): e <= e1 N0 + e2 Lambda, e1 = 2.1e-4, e2 = 1.8e-3.
   [float] scripts/zone2.py: total zone + cubic cost <= .0074 (N0^2 + B^2) at slab 2, decreasing to .00026 at slab 180. Budget .02 N0^2, .025 B^2 minus the residual. ok
R7 summary `slab_level0`: P2Base + fields + sup hypotheses from level 4 (|u'|<=m, |R+S|<=rm, S<=sm, ks windows) + box N0<=Nb => E' <= -a E - beta B^2 + 2 Phi on the slab, E continuous: exactly hypotheses `SlabFun`, `iy` of `closing`.

### Round 2, state Dec 24
- rc=0: Ratio (KC8), Zone (KC9 reflection, tip position, end value), Clock (KC5: `clock`, `clock_slabs`).
- Written: ZoneBound (Cut, zone norms, defect, `com_bound`), Fixed0 (`level0_closed`, one time, all constants in structure `C0`), Cutoff (concrete zeta), Slab0 (`BaseSlab`, `FlowSlab`, `slab_level0`), TimeDer (KC3).
- BaseSlab vs CERTS_v3 section 0: same content in the time tau, but regularity on a FIXED interval [0,X_i], 1.9 l <= X_i <= 2 l (continuation by reflection a little past 1.9 l; needed because the energies are integrals over a fixed interval). th^(5) has a right derivative th 6, bounded + measurable (instead of "off a finite set").
- KC7 plan (differs from PROOF_v2 6.1, same quantity): write theta'^3-k^3, theta''^2-k'^2 as (difference)*(coefficient in theta and k). Then every term is linear in u with sups of coefficients; no list of nonlinear terms, no 4th/5th derivative of u in sup norm.
  A := int_0^x theta''^2 - c_f x. T := A u' - K' g x k (transport + feedback), PL = -(theta1^2 u4 + 6 th1 th2 u3 + ...) + ((R+S)k)''. t := sqrt(sigma) zeta, omega = w t^8, M_a = |w^{1/2} t^{a-2} u^(a)|.
  (u_tau)'' = -u6 + T'' + PL - rho2;  int omega v (u_tau)'''' = int (omega v)''(u_tau)'';  int (omega v)'' T'' = int omega v T''''.

# State Dec 24, 17:45 (after the usage limit)
Files rc=0: Defs Energy Coer Level0 Pair Close Angle Ratio Clock Zone ZoneBound Cutoff Fixed0 TimeDer Four Arith4. In work, in this order (scripts/q2.sh): Slab0 FourPt Slab4 Time4 Sup Joint Close2 Boot BootAt Assemble Flow Window Feedback Final.
New since the last entry:
- `Joint.lean`: `JointCert` allows |l' - l| <= eps l (was l = l'); the jump of the cut-off on the zone is paid by the exact reflection of the flow (theorem `jumps`).
- `Close2.lean`: `closing` with jumps that may use the box at the joint. `Close.lean` itself is NOT changed (P1X imports it).
- `Boot.lean` (majorants U1,U2,U3 from A0,A4), `BootAt.lean` (`Cert0`, `Cert4`), `Assemble.lean` (`SlabCert`, `p2_bounds`), `Flow.lean` (`flowSlab`: the real flow is a FlowSlab).
- `Window.lean`: `window_norms` (a = 0..4: int_0^XB w sg^a u_a^2 <= Y0, A1^2, A2^2, A3^2, Z0; XB <= 51/50 l) and `window_n3` (int_p^q u_3^2 <= (A3/m)^2 when m^2 <= w sg^3 on [p,q]). This is what P2T asked for.
- `Feedback.lean`: feedback as right side of the clock system (for theta = +scJ), `half_len` (arclength tip -> opposite axis point = L/2), `kap_refl`, `energy_le` (bending energy <= (K/lam)^2 L).
- `Final.lean`: `run_bounds` (p2_bounds when the run stops at any s), `run_log` (|ln(lam/lam~)| <= eta), `run_clock` (flow time used <= e^{4 eta} sum int lam~^4). Abstract flow (`FlowSlab`), so they do not depend on the orientation.

## Relation to P2ASM (read Dec 24: P2A/{Gauge,Rhs,BaseCert}.lean; INTERFACES.md did not exist when I looked)
- ORIENTATION: the base has theta going 0 -> -pi, the flow angle `scJ gamma pi` goes 0 -> +pi. P2A uses `fth = -scJ` (`flowSlab_neg`, `feed`, `clockRHS_feed`). My `Grhs` is the same with +scJ: for the assembly use P2A's `feed`. No statement of P2 other than `Feedback.Grhs/grhs_*` uses a sign: `energy_le` takes |scJ 1|, `run_*` an abstract flow.
- P2A's planned "Run" = `Final.run_bounds/run_log/run_clock`; please use these instead of writing them again.

# FROZEN: constants of level 4 (`Arith4`, `Cert4`, `SupCert`), for the certificates agent
Lean text = definition (Arith4.lean, FourPt.lean `Wt4`, BootAt.lean `Cert4`, Boot.lean `Maj`, `SupCert`, Slab4 `FullNum`). In words, one slab, all tau of the slab, x in [0, 1.9 l] unless said otherwise.
Notation: k_j = th (j+1) (so th 1 = curvature k, th 2 = k', th 3 = k'', th 4 = k'''), sg = 1+x^2/64, z,z1,z2 = cut-off cz l and its two x-derivatives, w = r^2, ph = (ln w)', ph1 = ph',
|f|_w = (int_0^{1.9 l} w f^2)^{1/2}, Q(x) = int_0^x k'^2 (`Qf (kOf th)`), J = record `Maj`, C = record `C0` (level 0), D = record `C4`.
(U) Majorants (`Maj.OK`, `SupCert`). Numbers A0 = 2e-12, A4 = 3e-6 (the box), A1,A2,A3 > 0 with
      A0 A2 + s1 A0 A1 < A1^2,  A1 A3 + s2 A1 A2 < A2^2,  A2 A4 + s3 A2 A3 < A3^2      (strict, exact rationals)
    s1,s2,s3 (`WtN`; other cut-off powers than C1(2)):  ((ph sg + a x/32) z + e sg z1)^2 <= s_a^2 sg [for a = 3: s_3^2 sg z],  (a,e) = (1,4),(2,6),(3,7);
    kap1,kap2,kap3:  -((ph sg + b x/32) z + e sg z1) <= kap_a sqrt(sg),  (b,e) = (3/2,5),(5/2,7),(7/2,8).
    U1,U2,U3 : R -> [0,inf) functions of x (free to choose; smallest choice below):
      [0,1.02 l]:  w sg^{a+1/2} U_a^2 >= kap_a A_a^2 + 2 A_a A_{a+1}, a = 1,2;     [0,1.9 l]: w sg^{7/2} U_3^2 >= kap3 A3^2 + 2 A3 A4   (U3 bounds z^4 |u'''|)
      [1.02 l,1.9 l]:  U_a(x) >= U_a(2l-x) + hh_a(x) Lb, a = 1,2, with hh_a = (2 ks_a/km)/sqrt(w(l)),  Lb >= sqrt(w(l)) (mub + 1000 de),  w(l) mub^2 >= (2/l) A0^2 + 2 A0 A1
      ks_m(x) >= |th(m+1)(y)| + U_{m+1}(y) for |y-(2l-x)| <= 2 W l, m = 0,1,2;   km + U1(y) <= |k(y)| for |y-l| <= W l;   de + mub < km W l/2.
(W) weights (`Wt4`): |(ph sg + 4 x/32) z + 8 sg z1| <= p1 sqrt(sg);   |om2p| <= p2 sg  (om2p = z^{-6} sg^{-2} om''/w as polynomial in ph,ph1,sg,z,z1,z2, `Slab4.om2p`);
      |(ph sg + a x/32) z + 2a sg z1| <= s_{a+2} sqrt(sg), a = 1,2,3 (these are C1(2), first line, denominators multiplied out).
(S) sources (`Cert4`), sup over x in [0,1.9 l]:
      g4 = sup sg (|k| + U1)^2
      g3 = sup sg^{3/2} (4|k| + 6 U1)(|k'| + U2)
      g2 = sup sg^2 ( |2 k'^2 + 4 k k''| + 4|k'| U2 + 2 U2^2 + 6 U1 |k''| )
      g1 = sup sg^2 ( |4 k' k'' + 2 k k'''| + 2|k'| U3 + 2 U2 |k''| + 2 U2 U3 + U1 |k'''| )
      a2 = sup sg^{5/2} 2 (|k'| + U2)(|k''| + U3)
      qJ >= q1 + q2,  q1 = (int 4 k'^2/w)^{1/2} = 2 (int k'^2/w)^{1/2},  q2 = (int U2^2/w)^{1/2}
      kk2 = |sg^2 z^4 k''|_w,   gx = |sg^2 z^4 (x k'' + 2 k')|_w,   R2 = |sg^2 z^4 rho''|_w      (= |k''|_om, |x k''+2k'|_om, |rho''|_om)
      damping, pointwise:  (7/2)(k'^2 + 2|k'|U2 + U2^2 - c + Gm) sg^2 - (1/2)(Q - c x)(ph sg + 4 x/32) sg + (1/2)(rm + Gm x)|ph sg + 4 x/32| sg <= -m sg^2 + n
      cut, 1.02 l <= x:  Q - c x + rm + Gm x + x lT/l <= 0,     Gm >= K' gk A0,   rm of level 0 (C.rm).
(A) Arithmetic (exact rationals), parameters r3,r4,r5,eta1,eta2,eta3 > 0 free:
      e5 = 1/r5, f5 = (r5+s3+s4+s5)(r5+s4+s5)(r5+s5);  e4 = e5/r4, f4 = f5/r4 + (r4+s3+s4)(r4+s4);  e3 = e4/r3, f3 = f4/r3 + r3 + s3
      uD = 1+2 p1 e5+p2 e4,  uF = 2 p1 f5+p2 f4;  hD = g4 e4+g3 e3,  hF = g4 f4+g3 f3+(g2+kk2 qJ)+g1
      cDD = p2 e5^2+p2 e4+uD hD+3 a2 e4 e3+n e4^2
      cDF = 2 p2 e5 f5+p2 f4+uD hF+uF hD+2 a2 (e5+p1 e4)+3 a2 (e4 f3+f4 e3)+2 n e4 f4
      cFF = p2 f5^2+uF hF+2 a2 (f5+p1 f4)+3 a2 f4 f3+n f4^2
      Kf = cDF^2/(4 eta1)+cFF+eta3 uF^2,   Ks = uD^2/(4 eta2)+1/(4 eta3)
      NEEDED:  cDD+eta1+eta2 <= 1;   alpha/2 <= m;   Kf kF + 2 Ks (K' gk gx)^2 <= Cc/2;   Kf dF + 2 Ks R2^2 <= Phi4.
      kF, dF (`FullNum`, from level 0 numbers H1,H2,L0,L1,kap,delta): (3+2 H1 L1)/2 <= kF;  (3+2 H1 L1)(1/2+kap)+2 H1 L0 <= kF;  3+H2 L1 <= kF;  2 H2 (L0+L1(1/2+kap)) <= kF;  2 H1 delta, 2 H2 delta <= dF.
(E) End (once): Y0 = y00 + sum_j(2 A0 D0_j + D0_j^2) + 2 Phi/alpha < A0^2;   Z0 = z00 + sum_j(2 A4 D4_j + D4_j^2) + Cc Y0/beta + (Cc Y0 + 2 Phi4)/alpha < A4^2.
      With Kf = 3.1e9, Ks = 4 [est, R_P2CERT], kF = 3.0..3.2: Cc = 2.1e10, Phi4 = 6e-15 give: Cc Y0 (1/.05+1/.08) = 7.0e-13, 2 Phi4/.08 = 1.5e-13, sum 8.5e-13 < (1.2e-6)^2 = 1.44e-12 [est].
      So Phi4 = 3.3e-15 must become 6e-15 (or 7e-15), and Cc = 4e10 must be LOWERED to about 2.1e10..2.6e10: with Cc = 4e10 the sum is 1.49e-12 > 1.44e-12 (hand-off value 1.2e-6 missed, box 3e-6 kept).
      The hand-off uses n4 = 1.5e-6 (`nF`): (1.5e-6)^2 = 2.25e-12, so Cc = 4e10, Phi4 = 6e-15 passes against that.
Changes to these definitions only with a dated note here.

## Question from P2CERT (Dec 24, evening): `Cert0.f` cannot be certified in its present form
`Cert0.f`: |k(x) int_0^x U2^2|_w <= C.f, with U2 the pointwise majorant, U2^2 >= (kap2 A2^2 + 2 A2 A3)/(w sg^{5/2}).
[float] A0 = 2e-12, A4 = 3e-6: smallest A1, A2, A3 = 7.8e-11, 2.9e-9, 1.02e-7, so int U2^2 >= 7.5e-13 and C.f >= 1.3e-12; Arith0 allows about 3.4e-15 (Phi = 4.12e-26).
Even with the final sizes (1.1e-12, 1.3e-6) it is 3.0e-13: no choice of the box closes it. (A pointwise majorant squared and integrated loses a factor of about 600.)
Proposal: use the norm of `Mid` that `boot` already returns.  On [0, 1.02 l] z = 1, so int_0^x u2^2 <= iw A2^2 with `iw : forall x in [0, 1.02 l], 1 <= iw * (w sg^2)` (certified, iw = 141); in the zone
int_{1.02 l}^x u2^2 <= int_{1.02 l}^{1.9 l} U2^2.  Field:  `f : iw * A2^2 * |k|_w + kz * int_{1.02 l}^{1.9 l} U2^2 <= C.f` (or the same inside the norm).  Then C.f = 2.1e-15 [float].
All other fields of `Cert0` and the frozen level-4 fields look closable at A0 = 2e-12, A4 = 3e-6 [float]; I certify the level-4 fields as frozen and `f` in the proposed form.
Dec 24, 17:55: Slab0 rc=0. P2ASM/INTERFACES.md read. No open mismatch is mine; 1-6 are certificate rows (the frozen section above is the definition for them; it uses Cc = 2.6e10, Phi4 = 7e-15 as in BaseCert: compatible with (E)). P2A/Run and P2/Final do the same truncation; P2ASM uses its own, Final stays as the version for an abstract flow.

## Second finding from P2CERT (Dec 24): `Cert4.gx` with `Arith4.hC` fails on the late slabs
`gx = |sg^2 z^4 (x k'' + 2 k')|_w` is not small: on the cone x k'' + 2k' is not zero in the zone (the reflected k' has the other sign) and w sg^4 grows like x^{11/2}.
[float] slab 2 / 20 / 80 / 130 / 180: gx = 310 / 700 / 1.2e4 / 1.2e5 / 1.3e6.  `hC` needs 2 Ks (K' gk gx)^2 <= Cc/2, i.e. gx <= about 2e3 (K' gk = 18.8, Ks = 4, Cc = 4e10).
Proposal (as in PROOF_v2/v3, norm qF): do not move the two derivatives off this one term.  With f = x th3 + 2 th2, f'' = x th5 + 4 th4 (th 5 is continuous: `Jet 5`), and
  int (om u4)'' f = int om u4 f''      (no boundary terms: om = 0 at 1.9 l; at x = 0: u4 = 0 and f = 0).
Then the G-term is at most 2 |G| N4 gx' with  gx' = |sg^2 z^4 (x th5 + 4 th4)|_w <= 2.5  [cert, C1(4) norm qF, all slabs], and by Young
  2 g0 gx' N0 N4 <= eta4 N4^2 + (g0 gx')^2/eta4 N0^2.   Suggested arithmetic: `hm : alpha/2 + eta4/2 <= m` (m = 17/100 is certified, alpha/2 = 1/25) and `hC : Kf kF + (g0 gx')^2/(2 eta4) <= Cc/2`:
with eta4 = 1/10 the new term is 1.1e4, negligible.  Ks then multiplies only R2^2.
All other frozen fields are being certified as written.

## CORRECTION by P2CERT (Dec 24): the first question above (`Cert0.f`) is WITHDRAWN. `Cert0.f` is fine as it stands.
I had multiplied the total integral int_0^{1.9 l} U2^2 = 7.5e-13 by |k|_w; but the weight w is concentrated at x < 8, where int_0^x U2^2 is still small.
The norm itself is |k(x) int_0^x U2^2|_w = 1.88e-15 (slab 2), 1.28e-15 (slab 180) [float], below the 3.4e-15 allowed.  No change needed; it will be certified in the frozen form.
The second finding (`gx`) stays: there the weight sg^4 is part of the norm and the numbers 310 ... 1.3e6 are the norm itself.


## Step 1 resolution: per-slab Young parameters and tighter single-pass bootstrap box (Dec 25, 2026)
`P2CERT/out/c4l.json` failed `Arith4.hC` and `Arith4.hB` for two compounding reasons:
1. `c4l.py` optimized one global Young tuple `(r3, r4, r5, eta1, eta2, eta3)` against the worst-case envelope across all 179 slabs with an obsolete `Ks <= 3.2` penalty (`eta3 ~ 0.4`), whereas `P2.p2_bounds` (`D : Nat -> C4`) and `P2A.SlabCertN` already quantify `Q : P2.C4` per slab and constrain `Ks` only through `hPhi : Kf * dF + 2 * Ks * R2^2 <= Phi4`.
2. The first-touch box `(nA0 = 2e-12, nA4 = 3e-6)` enlarged the zone majorant `U2` on late slabs, while `BaseCert.lean` had `nW = 1e-7` (failing `SupCert.pos` on slabs 80..180) whereas `c4l.py` used `W = 5e-5` (which also satisfies `fin` and `finL`: `(1 + 5e-5) * 369990.4053 = 370008.91 <= 370100 = XmF`).

Frozen constants (verified in Python with outward-rounded `arb` and exact `Fraction` end sums across all 179 slabs `2..180`, 0 failures):
- Moved-derivative `gx` in `At4`, `Cert4`, `Arith4` (implementing the Dec 24 second finding above):
  - `gx : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * (x * th 5 x + 4 * th 4 x)) <= C.gx`
  - `C4.eta4 : R` (`0 < C.eta4` in `C4.Pos`, `eta4 = 1/10`), `Arith4.hm : alpha / 2 + C.eta4 / 2 <= C.m`, `Arith4.hC : C.Kf * C.kF + (g0 * C.gx) ^ 2 / (2 * C.eta4) <= Cc / 2`.
- `P2A/BaseCert.lean` frozen numbers:
  - `nA0 = 1.1e-12`, `nA4 = 1.4e-6`, `nW = 5e-5`, `nde = 3.5e-14`, `nalpha = 8/100`, `nbeta = 5/100`, `nPhi = 4.12e-26`, `nCc = 4.8e10`, `nPhi4 = 7e-15`, `nY0 = 1.0302e-24`, `nD0 = 1e-27`, `nD4 = 2e-15`.
  - Worst-case `2 * (Kf * kF + (g0 * gx')^2 / (2 * eta4))` over slabs `2..180` (with per-slab Young parameters) is `< 4.511e10 <= 4.8e10 = nCc`.
  - Exact end sums: `Y0 = 1.0301e-24 <= nY0 < nA0^2 = 1.21e-24`; `Z0 = 1.782213e-12 = (1.3350e-6)^2 <= (1.35e-6)^2 < nA4^2 = 1.96e-12`.
- `P2A/Run.lean` and `P2A/Assembly.lean`: `Good.n4` uses `(1.35e-6)^2` (was `(1.2e-6)^2`), and `final_norms` applies `P2.sup_bounds` with `A0 = 1.1e-12`, `A1 = nF 1`, `A2 = nF 2`, `A3 = nF 3`, `A4 = 1.35e-6` (`S3` ratio `0.9096 < 1`, `(1.35e-6)^2 <= (nF 4)^2 = (1.5e-6)^2`), keeping `nF` and all C6 certificates unchanged.
- Also updated `P2A/BaseCert.lean` `finWt` (Dec 25, 2026) from `P2.WtN 1.81 2.47 3.2` (old fractional-cutoff `s_j` numbers, false for integer-cutoff `WtN.s3` where sup = `5.3803`) to `P2.WtN 1.61 2.29 5.4` (certified by `P2CERT/out/w4.json`; `Assembly.final_norms` `S1, S2, S3` pass at `A4 = 1.35e-6` with `nF` unchanged, ratios `0.9946, 0.9948, 0.9755 < 1`).
