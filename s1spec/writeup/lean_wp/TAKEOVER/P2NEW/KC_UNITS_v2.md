# Lean units, version 2 (Dec 23). Names in `code` exist in lean/CWFlow/Hairclip/P2/ (read, not compiled by me)

| unit | statement | status | size (est) |
|---|---|---|---|
| KC1 | `errEq`: equation (E) for jets | exists | - |
| KC2 | `static_form`, `residual_pairing`, `nonlin_pairing`, `feedback_pairing`, `level0_identity`, `form_cut_point`, `moving_nonpos`, `feedback_split` | exists | - |
| KC3 | derivative of N0^2 and N4^2 in tau, see below | restated | 400-700 |
| KC4 | `coer_of_tables`, `cut_wgt`, `zjet` | exists | - |
| KC5 | existence and second alternative for (S), see below | restated | 500-900 |
| KC6 | `gron_b`, `chain`, `close_box`, `closing` | exists | - |
| KC7 | level-4 identity and bound (PROOF_v2 Lemma 6.1, 6.3) | new | 700-1200 |
| KC8 | ratio lemma (PROOF_v2 Lemma 6.2) | new | 150-250 |
| KC9 | reflection lemma for the zone (PROOF_v2 Lemma 5.2, 5.3) | new | 300-500 |
| KC10 | geometry: position, foot point, ray, arcs, frame (PROOF_v2 T1-T7) | new | 2.5-4.5k |
| KC11 | assembly: `Cert4P2` from C1-C7 | new | 800-1500 |

**KC3.** Fix a slab [a,b] and X with 1.9 l~(tau) < X on [a,b]. Let u, u_tau and the x-jets of u up to order 4 be continuous on [a,b]x[0,X], u'''' differentiable in tau with continuous derivative
(u_tau)''''; let zeta be C^1 in tau with zeta = 0 for x >= 1.9 l~(tau). Then tau -> int_0^X w zeta^2 u^2 and int_0^X W zeta^8 u''''^2 are C^1 on [a,b] (one-sided at the ends) with derivatives
int (w (zeta^2)_tau u^2 + 2 w zeta^2 u u_tau) and int (W (zeta^8)_tau u''''^2 + 2 W zeta^8 u''''(u_tau)''''), where u_tau is the **full right side of (E)**
Lu - (c-c~)x(k+u') + N(u) - rho, and (zeta^m)_tau = -(l~_tau/l~) x (zeta^m)_x. No integral has a moving end.

**KC5.** Let G : [a,b] x (0,T) x (0,inf) -> R be continuous and locally Lipschitz in (t,lam), lam~ > 0 continuous on [a,b]. Consider lam' = -lam G(tau,t,lam), t' = lam^4, start (t_s, lam~(a)).
*Hypothesis (H):* every solution on a subinterval [a,s) satisfies |ln(lam/lam~)| <= 1 there.
*Conclusion:* either there is a solution on [a,b] with t(b) < T, or there are s* <= b and a solution on [a,s*) with t(tau) -> T for tau -> s*. (The case s* = b, t -> T belongs to the second alternative.)
On finitely many slabs: apply it slab by slab. The end value of one slab is the start of the next; G may jump at the joint.
Proof: by (H) lam stays in [e^{-1}min lam~, e max lam~]; t is increasing. If t stays <= T - delta the solution stays in a compact set and extends to b.

**KC8.** Let M2,...,M6 >= 0 with Ma^2 <= M(a-1)M(a+1) + s_a M(a-1)Ma, a = 3,4,5, s_a >= 0. Then for all r > 0:
 M5 <= M6/r + (r+s3+s4+s5)(r+s4+s5)(r+s5) M2,   M4 <= M5/r + (r+s3+s4)(r+s4) M2,   M3 <= M4/r + (r+s3) M2.
Falsity test: s=0, Ma = q^a: q^5 <= q^6/r + r^3 q^2, i.e. q^3 <= q^4/r + r^3: true (q <= r or q >= r).

**KC9.** Let th(2l-x) = 2E - th(x), tb(2lb-x) = 2Eb - tb(x), u = th - tb, y = 2lb - x. Then u(x) = -u(y) + 2(E-Eb) - [th(y+2(l-lb)) - th(y)], and for m >= 1
u^{(m)}(x) = (-1)^{m+1}{u^{(m)}(y) + [th^{(m)}(y+2(l-lb)) - th^{(m)}(y)]}.   Also th(l) - th(lb) = (E - Eb) - u(lb).
