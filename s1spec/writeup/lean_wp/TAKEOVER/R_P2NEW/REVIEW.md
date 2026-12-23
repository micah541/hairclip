# R_P2NEW: adversarial review of TAKEOVER/P2NEW (replacement for step-4 Theorem P2)

**Verdict: SOUND AFTER FIXES.** No finding breaks the argument. The method closes in my own computation, including the cut-off and the reflection past the far tip.
It is still a proof scheme: C1, C3-C7 do not exist as certificates. Labels: [hand] derived by me, [float] computed by my scripts (`scripts/chk1..6.py`, `out/`), [read].

## 1. Checked and right
* [hand] (T): theta_t at fixed parameter = -theta_ssss, speed law, s_t = kappa kappa_s - int kappa_s^2, -c x theta'. Autonomous, invariant under reversal of the traversal (alpha = pi - s x). 
* [hand] (E), feedback sign (c = c~ + K g gives -K g^2; P2PLAN's sign was wrong). The base's own scale law enters only through ln(lam/lam~)' = -K g. The nonlocal terms are complete.
  Spectrum of L on the end base [float]: 1.0000, -0.2561, -0.6998 (S1: 1, -0.25615, -0.69989). 1/4 is absent because translations do not change the angle. The other eigenvalues I see (-0.663 twice) come from the truncation at x = 120.
* [hand] Level 0: every boundary term at the tip vanishes (u, u'' = 0). S_1 pairing has the right sign and no end term. Moving cut-off bracket Q(l)x/l - Q(x) - xD/l is right and positive: min 0.0112..0.0132, at x = 1.02 l [float].
* [hand] Levels 3, 4: weak form is legitimate (u_4 Lipschitz in tau, rho'' in L^2, test function in W^{2,inf}). Boundary terms at 0 vanish by parity, m=3 because u_4(0) = 0 and all odd derivatives of even functions vanish, m=4 because u_4(0) = u_6(0) = 0.
  Damping -5/4 + m + 1/2 - m = -3/4 (times c~) at every level, also in the saturated zone.
* **P1End gives enough at the start.** Its five balls bound th^(j), j = 0..4, i.e. theta itself up to the 4th derivative = five derivatives of the curve. So N_4(tau_a) is controlled, and the balls are the right ones (e_j s^j).
* Periodicity in the parameter is part of `IsCDF`, so the second tip exists. Second alternative of `Cert4P2`: t(tau) -> T, int kappa^2 bounded on [ts,T), T - ts <= int lam^4. Correct.
* t_1 at the end of slab 180: `Step4HandOffPi` asks only 0 < t_1 < T and lam <= 6.75e-5 (6.492e-5). Nothing in Lean conflicts.
* The bootstrap is triangular; the C_m do not feed back into level 0 except through cubic terms (relative size 1e-7). No circular constant found.

## 2. Own numbers [float]
| quantity | mine | theirs |
|---|---|---|
| best level-0 rate WITH zeta^2, moving cut-off and u extended past l by the true reflection law; slabs 2, 3, 6, 20, 60, 120, 180 | .0810 .0827 .0868 .0915 .0788 .0724 .0717 | .0716 worst, without cut-off, computed only on x <= 300 |
| abs(S_1)_w, slabs 2/90/180 | 4.49e-14, 3.53e-14, 3.49e-14 | 4.51e-14, 3.53e-14, 3.49e-14 |
| abs(rho')_W3, slabs 2/90/180 | 1.82e-10, 1.43e-10, 1.41e-10 | same |
| sharp C_3 / C_4 (generalised eigenvalue, with cut-off, saturation, reflection, feedback) | 9 / 27 at slabs 2, 3, 20; 41 / not obtained at slab 180 | 1.06e4 / 9.05e4 |
| switch, centre minus base, u_4 at x = .7 | 2.8e-12 | sup 4.1e-12 |
| ball norms N_0, N_3, N_4 with their own cut-offs | 7.9e-15, 7.4e-13, 3.2e-11 | 7.9e-15, 2.0e-12, 1.5e-10 (no saturation) |
| int lam~^4 | 7.487e-6; slab-start sum 8.064e-6 | 7.52e-6; 8.0749e-6 |
| abs(k'/sqrt w)_{L2} on [0, 1.9 l] | **61.8** (slab 2) | 26.9 (grid stops at x = 500) |

## 3. Findings
**F-1 (medium; a dropped term).** The feedback energy is -K g^2 with g = int w zeta^2 x k u. The coercivity is applied to v = zeta u and gives K g_w(v)^2 with g_w(v) = int w **zeta** x k u.
The difference e = int w zeta(1-zeta) x k u is mentioned nowhere. |xk zeta(1-zeta)|_w = 6.5e-4 at slab 2, so the direct bound 2*8*1.73*6.5e-4 A^2 = 0.018 A^2 is as large as the whole Phi reserve (0.02).
*Repair:* feedback constant K' = 8.1 in (S), certificate unchanged with K = 8: 8 g_w^2 - 8.1 (g_w - e)^2 <= 648 e^2 <= 2.8e-4 A^2. Drift changes by 1%.

**F-2 (medium; missing bootstrap member).** Section 4(c) takes |l - l~| <= |u(l~)|/min|kappa| and evaluates kappa at 2l - x. This presupposes that l is already near l~; theta = theta_e alone does not single out l.
Add |l - l~| <= 1e-3 l~ to the bootstrap set (l is continuous in tau, l = l~ within 1e-17 at tau_a), or integrate l_tau = c l - Q(l). The bound of the bending energy (l <= 1.02 l~) needs it too.
Also bound the constant 2(theta_e - theta~_e): it is listed and then dropped. It is <= about 6e-14 (drift of theta~_e) and harmless.

**F-3 (medium for Lean, tiny as a number): "no jump" is false as an exact statement.** At 44 slabs with element insertion (8, 11, 15, .., 174) the stored bases differ by up to 6e-40 in kappa, 2e-36 in kappa''', 1e-34 in kappa'''' (192-bit check). The other joints are identical.
So N_m is not continuous. *Repair:* per-slab energy lemma plus a jump bound (total <= 1e-32), and closing lemmas that allow jumps, or a base redefined after each insertion. KC6 must allow it from the start.
c~ must be defined once (tip formula); -(ln lam~)_tau differs from it by up to 5e-20 at slab 2, one more term of the clock estimate.

**F-4 (medium; wrong or incomplete Lean statements).**
* KC4 is false as written: no hypothesis on u. It needs u(0) = u''(0) = 0 and compact support (use v = zeta u) and the x-dependent reserve.
* KC5 is false as written: from "g is C^1" only "(t,lam) leaves every compact set" follows. Add |ln(lam/lam~)| <= 1 on every solution interval as a hypothesis, or a third alternative. At tau_s = tau_f with t -> T it must return the second alternative.
* KC2: W undefined, W(X) = W'(X) = 0 missing, Q' = k'^2 and V' = k'''u missing, hw speaks about w and not about W. Use piecewise C^2 weights with a finite node list instead of "a.e. derivative of a Lipschitz function".
* KC3: integrate to a fixed X above all 1.9 l~ on the slab instead of X(tau); state the full right side.
* KC6: `levelm_close` lacks the hypothesis y + 0.05 int <= Y0^2, positivity of b, C, Phi, and continuity. The inequalities themselves are right.

**F-5 (low).** "No inverse map is used" in section 2 is not right: theta as a function of (t, arclength) is an inverse of arclength. The gauge built in unit GAUGEL can be reused; say so.
**F-6 (low).** |k'/sqrt w| is 61.8, not 26.9 (the far bend of the clip was cut off by the grid), so |R| <= 124 B. "The maxima do not depend on the slab" is false for this one. Effects: cubic eps_0 x2.3 (room 1e5), C_m still far below the need.
**F-7 (low).** C5: the quoted 8.0749e-6 is `dt_true` of the old P2 (read in Statements.lean), hence uses the old error bound. Certify int lam~^4 for the base alone.
**F-8 (low).** Cut-off for levels 3, 4: terms with zeta_1' u_{m-1} are not covered by the chain with zeta_1. The reflection (y in [.6,.98] l~) or the level-0 cut-off covers them; my sharp C_m contain them and stay small, so this is writing work.

## 4. The four declared open points
1. C_3, C_4: harmless. Allowed values: C_3 up to about 7e5, C_4 up to about 1e10 before they matter (the levels are residual dominated). Any crude hand bound will do.
2. Cut-off: confirmed by the full computation of section 2 at level 0. Repairable with F-1, F-2.
3. Transfer by first-order partials: repairable, the changes are 1e-9..1e-2 of the thresholds. The largest item, far h5, I recomputed by hand: 113^{3.5} N_4 / W_4(264)^{1/2} = .0405 against their .0438 (threshold .15).
4. Charts and arcs: not a hidden failure, but it is the largest remaining piece of work (5-10k lines) and has no written proof. Clauses checked one by one against `HandOffWith`: all are covered by u..u_4 at one time; the far members reach only l + 226 (< 1.02 l) past the tip,
   where reflection gives everything. h6 is supplied by the implication in `Step4HandOffPi`. Before Lean: a written lemma "tangent-angle closeness => IsTipChart, IsRayChart, ArcAt".

## 5. Simplification: drop level 3
C_4 uses only N_0 and B as sources, and N_3 is used only for transfer and cubic terms. Interpolation alone, N_a^2 <= N_{a-1}N_{a+1} + s_a N_{a-1}N_a with s = .93, .72, .51, gives from N_0 = 7.5e-13, N_4 = 8.1e-7: **N_3 <= 2.6e-8** (level 3 energy: 6.2e-9).
That is the N_3 of their factor-4 run (2.49e-8, with N_4 four times larger), where every clause still passes (H3 j=3 x5, K4 x2.8). So one higher level is enough: one energy identity, one residual norm (rho'' in L^2) and one constant less. Level 4 cannot be dropped (fifth derivative in H5).
With C_4 allowed up to 1e10, the lower-order coefficients can be bounded by the crudest suprema, no split at x = 14.

## 6. May Lean start?
Yes: KC1, KC2 (corrected as in F-4), residual and nonlinear pairings, KC6 (with jumps), KC4 with v = zeta u. Not yet: KC3, KC5 (restate first), level 4 (write the cut-off version once), part (c) (needs a written proof).

## 7. Not checked
P2KA's certificate and tables (only its lemma was read; its v2 run was in progress). Interval versions of anything. Level 4 at slab 180. rho'' norm. Slabs other than those named. Their C2 constants in the Lean form. The transfer table except far h5 and the N_3 scaling.
The S1 side of C6 (frame, f3). The sympy script was read, not rerun; identities (6), (8), (9) were re-derived in outline. No Lean compile.
